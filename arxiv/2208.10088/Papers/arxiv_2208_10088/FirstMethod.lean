module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Diophantine
   Equation $n(x^4+y^4)=z^4+w^4$", arXiv:2208.10088 (v1), https://arxiv.org/abs/2208.10088.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10088.FirstMethodOrder

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_10088.QuadricPencil

/-!
# Section 2: Unconditional Theorem 1, $2Q$/$3Q$ Families, and Table 1

This module completes Section 2 of Tomita and Couto (`arXiv:2208.10088v1`, lines 40–138): it
proves Theorem 1 (`theorem1_first_method`) unconditionally for **all** same-parity integers $m, n$
(combining the elliptic-curve proof for $m \neq 0, n \neq 0, |m| \neq |n|$ with direct parametric
families for $|m| = |n|$ and scaling from $n = 8$ for $m = 0 \neq n$ or $n = 0 \neq m$), proves the
equivalent $\frac{a^4 + b^4}{2}$ formulation from Section 1 (`theorem1_half_fourth_power_sum`),
records counterexamples showing where the proof's elliptic-curve and Nagell–Lutz claims require
nondegeneracy, and verifies the $2Q$ and $3Q$ parametric families together with all $13$ rows of
Table 1.

## Main declarations

- `Papers.arxiv_2208_10088.theorem1_first_method`:
  unconditional proof of Theorem 1 for all same-parity integers $m, n \in \mathbb{Z}$.
- `Papers.arxiv_2208_10088.theorem1_half_fourth_power_sum`:
  infinitude of primitive integer solutions whenever $2 \mid a^4 + b^4$ (Section 1, line 26).
- `Papers.arxiv_2208_10088.firstMethod_errata_m_eq_zero`,
  `Papers.arxiv_2208_10088.firstMethod_errata_abs_m_eq_abs_n`:
  explicit counterexamples to the proof's unqualified claim (lines 72–79) that $E$ is elliptic and
  $P$ has infinite order for arbitrary same-parity $m, n$.
- `Papers.arxiv_2208_10088.firstMethod2QX`, `Papers.arxiv_2208_10088.firstMethod2QY`,
  `Papers.arxiv_2208_10088.firstMethod2QZ`, `Papers.arxiv_2208_10088.firstMethod2QW`,
  `Papers.arxiv_2208_10088.firstMethod2Q_from_point`,
  `Papers.arxiv_2208_10088.firstMethod3QX`, `Papers.arxiv_2208_10088.firstMethod3QY`,
  `Papers.arxiv_2208_10088.firstMethod3QZ`, `Papers.arxiv_2208_10088.firstMethod3QW`,
  `Papers.arxiv_2208_10088.firstMethod3Q_from_point`,
  `Papers.arxiv_2208_10088.firstMethodTable1`, `Papers.arxiv_2208_10088.firstMethodTable1_spec`:
  the $2Q$ and $3Q$ parametric families (derived from $2P$ and $3P$ on $E$) and all $13$
  numerical solutions in Table 1.

## Source correspondence

* Section 1 (`main.tex`, line 26):
  infinitude for $n = (a^4 + b^4) / 2$ (`theorem1_half_fourth_power_sum`).
* Section 2 (`main.tex`, lines 40–84):
  Theorem 1 (`theorem1_first_method`) and elliptic-curve proof.
* Section 2 (`main.tex`, lines 87–138):
  Parametric families $2Q$ and $3Q$ and Table 1.

## Formalization Notes

The proof of Theorem 1 (`main.tex`, lines 72–79) asserts that $E$
is an elliptic curve and $P$ has infinite order without noting $m \neq 0$, $n \neq 0$, and
$|m| \neq |n|$ (`firstMethod_errata_m_eq_zero`, `firstMethod_errata_abs_m_eq_abs_n`). Theorem 1
itself holds unconditionally (`theorem1_first_method`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

/-! ### Theorem 1 (unconditional) and Section 2 proof-step counterexamples -/

private lemma finite_quartic_fibers_u {a b c d e : ℚ} (s : Set ℚ) (hs : s.Finite) :
    {p : ℚ × ℚ | WeierstrassCurve.QuarticEquation a b c d e p.1 p.2 ∧ p.1 ∈ s}.Finite := by
  classical
  let pairFinset : ℚ → Finset (ℚ × ℚ) := fun u ↦
    (Polynomial.X ^ 2 -
      Polynomial.C (a * u ^ 4 + b * u ^ 3 + c * u ^ 2 + d * u + e)).roots.toFinset.image
      (fun v ↦ (u, v))
  refine ((hs.toFinset.biUnion pairFinset).finite_toSet).subset ?_
  rintro ⟨u, v⟩ ⟨heq, hus⟩
  rw [WeierstrassCurve.quarticEquation_iff] at heq
  rw [Finset.mem_coe, Finset.mem_biUnion]
  refine ⟨u, hs.mem_toFinset.mpr hus, ?_⟩
  rw [Finset.mem_image]
  refine ⟨v, ?_, rfl⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots
    (Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).ne_zero,
    Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]
  linarith

private theorem theorem1_first_method_nondegen {m n : ℤ} (hpar : m % 2 = n % 2)
    (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.natAbs ≠ n.natAbs) :
    HasInfinitelyManySolutions (firstMethodIntA m n ^ 2 + firstMethodIntB m n ^ 2) := by
  classical
  have : (firstMethodCurve (m : ℚ) (n : ℚ)).IsElliptic := isElliptic_firstMethodCurve_rat hn hmn
  set mq : ℚ := (m : ℚ)
  set nq : ℚ := (n : ℚ)
  have hmq : mq ≠ 0 := Int.cast_ne_zero.mpr hm
  have hnq : nq ≠ 0 := Int.cast_ne_zero.mpr hn
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  set a : ℚ := firstMethodA mq nq
  set b : ℚ := firstMethodB mq nq
  set N : ℤ := firstMethodIntA m n ^ 2 + firstMethodIntB m n ^ 2
  have hNq : (N : ℚ) = a ^ 2 + b ^ 2 := by
    simp only [N, a, b, mq, nq]
    push_cast
    rw [firstMethodIntA_cast_rat hpar, firstMethodIntB_cast_rat hpar]
  have hcurve : firstMethodCurve mq nq =
      WeierstrassCurve.quarticWeierstrass (firstMethodQuarticA mq nq) (firstMethodQuarticB mq nq)
        (firstMethodQuarticC mq nq) (firstMethodQuarticD mq) nq :=
    firstMethodCurve_eq_quarticWeierstrass h2 hnq
  have hinf_E : Infinite (firstMethodCurve mq nq).toAffine.Point :=
    (firstMethodPoint_not_isOfFinAddOrder hm hn hmn).2
  have : (WeierstrassCurve.quarticWeierstrass (firstMethodQuarticA mq nq)
      (firstMethodQuarticB mq nq) (firstMethodQuarticC mq nq)
      (firstMethodQuarticD mq) nq).IsElliptic := by
    rwa [← hcurve]
  have hinf_W : Infinite (WeierstrassCurve.quarticWeierstrass (firstMethodQuarticA mq nq)
      (firstMethodQuarticB mq nq) (firstMethodQuarticC mq nq)
      (firstMethodQuarticD mq) nq).toAffine.Point := by
    rwa [← hcurve]
  set QSet : Set (ℚ × ℚ) :=
    {p : ℚ × ℚ | WeierstrassCurve.QuarticEquation (firstMethodQuarticA mq nq)
      (firstMethodQuarticB mq nq) (firstMethodQuarticC mq nq)
      (firstMethodQuarticD mq) (nq ^ 2) p.1 p.2}
  have hQSet_inf : QSet.Infinite :=
    (WeierstrassCurve.infinite_quarticEquation_iff_infinite_point h2 hnq).mpr hinf_W
  let Py : Polynomial ℚ :=
    -Polynomial.X ^ 2 - Polynomial.C (2 * mq) * Polynomial.X + Polynomial.C (4 * a - mq ^ 2)
  have hPy_ne : Py ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : Polynomial ℚ ↦ P.coeff 2) h0
    simp only [Py, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc
    norm_num at hc
  set UBad : Set ℚ :=
    {0} ∪ ((Py.roots.toFinset.image (fun k ↦ 1 / k) : Finset ℚ) : Set ℚ)
  have hUBad_fin : UBad.Finite :=
    (Set.finite_singleton 0).union (Finset.finite_toSet _)
  set Bad : Set (ℚ × ℚ) :=
    {p : ℚ × ℚ | WeierstrassCurve.QuarticEquation (firstMethodQuarticA mq nq)
      (firstMethodQuarticB mq nq) (firstMethodQuarticC mq nq)
      (firstMethodQuarticD mq) (nq ^ 2) p.1 p.2 ∧ p.1 ∈ UBad}
  have hBad_fin : Bad.Finite := finite_quartic_fibers_u UBad hUBad_fin
  set Good : Set (ℚ × ℚ) := QSet \ Bad
  have hGood_inf : Good.Infinite := hQSet_inf.sdiff hBad_fin
  have hGood_props : ∀ p ∈ Good,
      WeierstrassCurve.QuarticEquation (firstMethodQuarticA mq nq)
        (firstMethodQuarticB mq nq) (firstMethodQuarticC mq nq)
        (firstMethodQuarticD mq) (firstMethodQuarticE nq) p.1 p.2 ∧
      p.1 ≠ 0 ∧ firstMethodParamY mq a (1 / p.1) ≠ 0 := by
    rintro ⟨U, V⟩ ⟨hQ, hnotBad⟩
    refine ⟨hQ, ?_, ?_⟩
    · intro hU0
      apply hnotBad
      exact ⟨hQ, Or.inl hU0⟩
    · intro hy0
      apply hnotBad
      refine ⟨hQ, Or.inr ?_⟩
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨1 / U, ?_, one_div_one_div U⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPy_ne, Polynomial.IsRoot.def]
      simp only [Py, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]
      rw [firstMethodParamY_def] at hy0
      linarith
  let φ : ℚ × ℚ → ℚ × ℚ × ℚ × ℚ := fun p ↦
    let k := 1 / p.1
    (firstMethodParamX mq a k, firstMethodParamY mq a k, firstMethodParamU mq a k, p.2 * k ^ 2)
  have hfib_Good : ∀ r : ℚ, {p ∈ Good | (φ p).1 / (φ p).2.1 = r}.Finite := by
    intro r
    let Rr : Polynomial ℚ :=
      Polynomial.C (1 + r) * Polynomial.X ^ 2 +
        Polynomial.C (-2 * mq * (1 - r)) * Polynomial.X +
        Polynomial.C (4 * a - 3 * mq ^ 2 - r * (4 * a - mq ^ 2))
    have hRr_ne : Rr ≠ 0 := by
      by_cases hr1 : 1 + r = 0
      · have hr_eq : r = -1 := eq_neg_of_add_eq_zero_right hr1
        intro h0
        have hc := congrArg (fun P : Polynomial ℚ ↦ P.coeff 1) h0
        simp only [Rr, hr_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
        norm_num at hc
        exact hmq hc
      · intro h0
        have hc := congrArg (fun P : Polynomial ℚ ↦ P.coeff 2) h0
        simp only [Rr, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hc
        norm_num at hc
        exact hr1 hc
    let Ur : Set ℚ := ((Rr.roots.toFinset.image (fun k ↦ 1 / k) : Finset ℚ) : Set ℚ)
    refine (finite_quartic_fibers_u (a := firstMethodQuarticA mq nq)
      (b := firstMethodQuarticB mq nq) (c := firstMethodQuarticC mq nq)
      (d := firstMethodQuarticD mq) (e := firstMethodQuarticE nq)
      Ur (Finset.finite_toSet _)).subset ?_
    rintro p ⟨hpGood, hrat⟩
    obtain ⟨hQ, hU0, hy0⟩ := hGood_props p hpGood
    refine ⟨hQ, ?_⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨1 / p.1, ?_, one_div_one_div p.1⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hRr_ne, Polynomial.IsRoot.def]
    dsimp only [φ] at hrat
    rw [div_eq_iff hy0] at hrat
    simp only [Rr, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [firstMethodParamX_def, firstMethodParamY_def] at hrat
    linear_combination hrat
  set S : Set (ℚ × ℚ × ℚ × ℚ) := φ '' Good
  have hS_inf : S.Infinite := by
    intro hS_fin
    apply hGood_inf
    refine Set.Finite.of_finite_fibers φ hS_fin ?_
    rintro q ⟨p₀, hp₀, rfl⟩
    refine (hfib_Good ((φ p₀).1 / (φ p₀).2.1)).subset ?_
    rintro p ⟨hpGood, hfp⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hfp
    exact ⟨hpGood, by rw [hfp]⟩
  have hS_sol : ∀ q ∈ S,
      IsRationalFourthPowerSumEq (N : ℚ) q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.2.1 ≠ 0 := by
    rintro _ ⟨p, hpGood, rfl⟩
    obtain ⟨hQ, hU0, hy0⟩ := hGood_props p hpGood
    refine ⟨?_, hy0⟩
    rw [isRationalFourthPowerSumEq_iff, hNq]
    exact firstMethod_ratSol_of_quarticEquation h2 hU0 hQ
  have hS_fin : ∀ r : ℚ, {q ∈ S | q.1 / q.2.1 = r}.Finite := by
    intro r
    refine ((hfib_Good r).image φ).subset ?_
    rintro _ ⟨⟨p, hpGood, rfl⟩, hrat⟩
    exact ⟨p, ⟨hpGood, hrat⟩, rfl⟩
  exact hasInfinitelyManySolutions_of_infinite_rat_x_div_y hS_inf hS_sol hS_fin

/-- For all same-parity integers $m, n \in \mathbb{Z}$, the equation
$(a^2 + b^2)(x^4 + y^4) = z^4 + w^4$ with
$(a, b) = \bigl(\frac{m^2 - n^2}{2}, \frac{m^2 + n^2}{2}\bigr)$ has infinitely many primitive
nonzero integer solutions. -/
theorem theorem1_first_method {m n : ℤ} (hpar : m % 2 = n % 2) :
    HasInfinitelyManySolutions (firstMethodIntA m n ^ 2 + firstMethodIntB m n ^ 2) := by
  by_cases hmn : m.natAbs = n.natAbs
  · have hsq : m ^ 2 = n ^ 2 := by
      have hm_abs : ((m.natAbs : ℤ) ^ 2) = m ^ 2 := Int.natAbs_sq m
      have hn_abs : ((n.natAbs : ℤ) ^ 2) = n ^ 2 := Int.natAbs_sq n
      rw [← hm_abs, ← hn_abs, hmn]
    have hA : firstMethodIntA m n = 0 := by
      rw [firstMethodIntA_def, hsq, sub_self, Int.zero_ediv]
    have hB : firstMethodIntB m n = m ^ 2 := by
      rw [firstMethodIntB_def, ← hsq]
      have h2m : m ^ 2 + m ^ 2 = 2 * m ^ 2 := by ring1
      rw [h2m, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    have hN : firstMethodIntA m n ^ 2 + firstMethodIntB m n ^ 2 = m ^ 4 := by
      rw [hA, hB]; ring1
    rw [hN, hasInfinitelyManySolutions_def]
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℤ ↦ (k, (1 : ℤ), m * k, m)) (fun k₁ k₂ h ↦ congrArg Prod.fst h) fun k ↦ ?_
    change IsPrimitiveFourthPowerSol (m ^ 4) k 1 (m * k) m
    rw [isPrimitiveFourthPowerSol_iff, isFourthPowerSumEq_iff]
    refine ⟨by ring1, Or.inr (Or.inl one_ne_zero), ?_⟩
    simp only [Int.natAbs_one, Nat.gcd_one_right, Nat.gcd_one_left]
  · by_cases hm0 : m = 0
    · have hn0 : n ≠ 0 := by
        intro hn0
        apply hmn
        simp [hm0, hn0]
      have hn_even : (2 : ℤ) ∣ n := by
        have : n % 2 = 0 := by rw [← hpar, hm0]; rfl
        exact Int.dvd_of_emod_eq_zero this
      obtain ⟨c, rfl⟩ := hn_even
      have hc0 : c ≠ 0 := fun hc ↦ hn0 (by simp [hc])
      have hN2 : 2 * (firstMethodIntA 0 (2 * c) ^ 2 + firstMethodIntB 0 (2 * c) ^ 2) =
          2 * (8 * c ^ 4) := by
        rw [two_mul_firstMethodIntA_sq_add_sq (by omega)]
        ring1
      have hN : firstMethodIntA 0 (2 * c) ^ 2 + firstMethodIntB 0 (2 * c) ^ 2 = 8 * c ^ 4 :=
        mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hN2
      rw [hm0, hN]
      exact hasInfinitelyManySolutions_eight.mul_pow_four (by decide : (8 : ℤ) ≠ 0) hc0
    · by_cases hn0 : n = 0
      · have hm_even : (2 : ℤ) ∣ m := by
          have : m % 2 = 0 := by rw [hpar, hn0]; rfl
          exact Int.dvd_of_emod_eq_zero this
        obtain ⟨c, rfl⟩ := hm_even
        have hc0 : c ≠ 0 := fun hc ↦ hm0 (by simp [hc])
        have hN2 : 2 * (firstMethodIntA (2 * c) 0 ^ 2 + firstMethodIntB (2 * c) 0 ^ 2) =
            2 * (8 * c ^ 4) := by
          rw [two_mul_firstMethodIntA_sq_add_sq (by omega)]
          ring1
        have hN : firstMethodIntA (2 * c) 0 ^ 2 + firstMethodIntB (2 * c) 0 ^ 2 = 8 * c ^ 4 :=
          mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hN2
        rw [hn0, hN]
        exact hasInfinitelyManySolutions_eight.mul_pow_four (by decide : (8 : ℤ) ≠ 0) hc0
      · exact theorem1_first_method_nondegen hpar hm0 hn0 hmn

/-- For all integers $a, b \in \mathbb{Z}$ with $2 \mid a^4 + b^4$, the equation
$\frac{a^4 + b^4}{2}(x^4 + y^4) = z^4 + w^4$ has infinitely many primitive nonzero integer
solutions. -/
theorem theorem1_half_fourth_power_sum {a b : ℤ} (hdvd : (2 : ℤ) ∣ a ^ 4 + b ^ 4) :
    HasInfinitelyManySolutions ((a ^ 4 + b ^ 4) / 2) := by
  have hpar : a % 2 = b % 2 := by
    rcases Int.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩ <;>
      rcases Int.even_or_odd b with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · omega
    · exfalso
      obtain ⟨t, ht⟩ := hdvd
      have hodd : 2 * (t - 8 * r ^ 4 - 8 * s ^ 4 - 16 * s ^ 3 - 12 * s ^ 2 - 4 * s) = 1 := by
        linear_combination -ht
      omega
    · exfalso
      obtain ⟨t, ht⟩ := hdvd
      have hodd : 2 * (t - 8 * r ^ 4 - 16 * r ^ 3 - 12 * r ^ 2 - 4 * r - 8 * s ^ 4) = 1 := by
        linear_combination -ht
      omega
    · omega
  have h2 : 2 * (firstMethodIntA a b ^ 2 + firstMethodIntB a b ^ 2) = a ^ 4 + b ^ 4 :=
    two_mul_firstMethodIntA_sq_add_sq hpar
  have hdiv : (a ^ 4 + b ^ 4) / 2 = firstMethodIntA a b ^ 2 + firstMethodIntB a b ^ 2 := by
    rw [← h2, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  rw [hdiv]
  exact theorem1_first_method hpar

/-- Counterexample for $m = 0$: for the same-parity pair $(m, n) = (0, 2)$, the point
$P = (0, 0)$ on `firstMethodCurve 0 2` satisfies $2 P = 0$ and thus has finite order $2$. -/
theorem firstMethod_errata_m_eq_zero :
    let m : ℤ := 0
    let n : ℤ := 2
    m % 2 = n % 2 ∧
      (firstMethodCurve (m : ℚ) (n : ℚ)).IsElliptic ∧
      firstMethodPX (m : ℚ) (n : ℚ) = 0 ∧
      firstMethodPY (m : ℚ) (n : ℚ) = 0 ∧
      ∀ hns : (firstMethodCurve (m : ℚ) (n : ℚ)).toAffine.Nonsingular 0 0,
        (2 : ℕ) • Affine.Point.some 0 0 hns = 0 ∧
          IsOfFinAddOrder (Affine.Point.some 0 0 hns) := by
  dsimp only
  refine ⟨by decide, isElliptic_firstMethodCurve_rat (by decide) (by decide),
    by rw [firstMethodPX_def]; norm_num, by rw [firstMethodPY_def]; norm_num, fun hns ↦ ?_⟩
  have h2P : (2 : ℕ) • Affine.Point.some 0 0 hns = 0 := by
    rw [two_nsmul]
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    simp only [WeierstrassCurve.Affine.negY, firstMethodCurve_def]
    norm_num
  refine ⟨h2P, ?_⟩
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨2, by decide, h2P⟩

/-- Counterexample for $|m| = |n|$: for the same-parity pair $(m, n) = (1, 1)$,
`firstMethodCurve 1 1` has discriminant $0$ (singular) and $P = (6, 0)$ has $Y = 0$. -/
theorem firstMethod_errata_abs_m_eq_abs_n :
    let m : ℤ := 1
    let n : ℤ := 1
    m % 2 = n % 2 ∧
      (firstMethodCurve (m : ℚ) (n : ℚ)).Δ = 0 ∧
      ¬ (firstMethodCurve (m : ℚ) (n : ℚ)).IsElliptic ∧
      firstMethodPX (m : ℚ) (n : ℚ) = 6 ∧
      firstMethodPY (m : ℚ) (n : ℚ) = 0 := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [firstMethodCurve_Δ (by norm_num)]
    norm_num
  · rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, firstMethodCurve_Δ (by norm_num)]
    norm_num
  · rw [firstMethodPX_def]; norm_num
  · rw [firstMethodPY_def]; norm_num

/-! ### Parametric families $2Q$, $3Q$, and Table 1 -/

/-- The $x$-polynomial $-n^4 + 4 m^2 n^2 + m^4$ of the $2Q$ family. -/
@[expose] def firstMethod2QX {R : Type*} [Ring R] (m n : R) : R :=
  -n ^ 4 + 4 * m ^ 2 * n ^ 2 + m ^ 4

/-- The $y$-polynomial $n^4 + 4 m^2 n^2 - m^4$ of the $2Q$ family. -/
@[expose] def firstMethod2QY {R : Type*} [Ring R] (m n : R) : R :=
  n ^ 4 + 4 * m ^ 2 * n ^ 2 - m ^ 4

/-- The $z$-polynomial $(3 n^4 + m^4) m$ of the $2Q$ family. -/
@[expose] def firstMethod2QZ {R : Type*} [Ring R] (m n : R) : R :=
  (3 * n ^ 4 + m ^ 4) * m

/-- The $w$-polynomial $(n^4 + 3 m^4) n$ of the $2Q$ family. -/
@[expose] def firstMethod2QW {R : Type*} [Ring R] (m n : R) : R :=
  (n ^ 4 + 3 * m ^ 4) * n

/-- Evaluation of the quartic coordinate $U = -2 n^2 m / (n^4 + m^4)$ from the coordinates of
$2P$ on $E$. -/
theorem firstMethod2Q_U_coord {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m n : K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hm8n8 : m ^ 8 - n ^ 8 ≠ 0) (h3mn4 : 3 * m ^ 4 + n ^ 4 ≠ 0) :
    let X₂ := (m ^ 8 + 4 * m ^ 4 * n ^ 4 + n ^ 8) / (m ^ 2 * n ^ 2)
    let Y₂ := (m ^ 4 - n ^ 4) * (m ^ 4 + n ^ 4) * (3 * m ^ 4 + n ^ 4) / (m ^ 3 * n ^ 3)
    WeierstrassCurve.weierstrassToQuarticU (firstMethodQuarticC m n) (firstMethodQuarticD m)
        n X₂ Y₂ =
      -2 * n ^ 2 * m / (n ^ 4 + m ^ 4) := by
  dsimp only
  simp only [WeierstrassCurve.weierstrassToQuarticU_def, firstMethodQuarticC_def,
    firstMethodQuarticD_def]
  have hprod : (m ^ 4 - n ^ 4) * (m ^ 4 + n ^ 4) ≠ 0 := by
    intro h0
    apply hm8n8
    linear_combination h0
  have hmn4_sub : m ^ 4 - n ^ 4 ≠ 0 := left_ne_zero_of_mul hprod
  have hmn4_add : m ^ 4 + n ^ 4 ≠ 0 := right_ne_zero_of_mul hprod
  have hnm4_add : n ^ 4 + m ^ 4 ≠ 0 := by
    intro h0
    apply hmn4_add
    linear_combination h0
  have hdenA : m ^ 4 * 3 + n ^ 4 ≠ 0 := by convert h3mn4 using 1; ring1
  field_simp [h2, hm, hn, hmn4_sub, hmn4_add, hnm4_add, h3mn4, hdenA]
  field_simp [hdenA]
  ring1

/-- Substituting $k = 1 / U$ at $(U, V) = 2Q$ into `firstMethodParamX`, `firstMethodParamY`,
`firstMethodParamU`, and $V k^2$ yields `(firstMethod2QX, firstMethod2QY, firstMethod2QZ,
-firstMethod2QW)` up to the factor $(m^4 - n^4) / (4 m^2 n^4)$. -/
theorem firstMethod2Q_from_param {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m n : K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hnm4 : n ^ 4 + m ^ 4 ≠ 0) :
    let U₂ : K := -2 * n ^ 2 * m / (n ^ 4 + m ^ 4)
    let V₂ : K := -n * (m ^ 4 - n ^ 4) * (3 * m ^ 4 + n ^ 4) / (n ^ 4 + m ^ 4) ^ 2
    let k : K := 1 / U₂
    let a : K := firstMethodA m n
    let c : K := (m ^ 4 - n ^ 4) / (4 * m ^ 2 * n ^ 4)
    (firstMethodParamX m a k, firstMethodParamY m a k, firstMethodParamU m a k, V₂ * k ^ 2) =
      (c * firstMethod2QX m n, c * firstMethod2QY m n, c * firstMethod2QZ m n,
        -c * firstMethod2QW m n) := by
  dsimp only
  simp only [firstMethodParamX_def, firstMethodParamY_def, firstMethodParamU_def,
    firstMethodA_def, firstMethod2QX, firstMethod2QY, firstMethod2QZ, firstMethod2QW,
    Prod.mk.injEq]
  have h4 : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; ring1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [h2, h4, hm, hn, hnm4] <;> ring1

/-- Derivation of the $2Q$ family directly from `2 • firstMethodPoint` via
`weierstrassToQuarticU`, `weierstrassToQuarticV`, and `k = 1 / U` substitution into
`firstMethodParamX`, `firstMethodParamY`, `firstMethodParamU`. -/
theorem firstMethod2Q_from_point {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.natAbs ≠ n.natAbs) :
    let mq : ℚ := (m : ℚ)
    let nq : ℚ := (n : ℚ)
    let X₂ : ℚ := (mq ^ 8 + 4 * mq ^ 4 * nq ^ 4 + nq ^ 8) / (mq ^ 2 * nq ^ 2)
    let Y₂ : ℚ := (mq ^ 4 - nq ^ 4) * (mq ^ 4 + nq ^ 4) * (3 * mq ^ 4 + nq ^ 4) /
      (mq ^ 3 * nq ^ 3)
    let U₂ : ℚ := WeierstrassCurve.weierstrassToQuarticU (firstMethodQuarticC mq nq)
      (firstMethodQuarticD mq) nq X₂ Y₂
    let V₂ : ℚ := WeierstrassCurve.weierstrassToQuarticV (firstMethodQuarticD mq) nq X₂ U₂
    let k : ℚ := 1 / U₂
    let a : ℚ := firstMethodA mq nq
    let c : ℚ := (mq ^ 4 - nq ^ 4) / (4 * mq ^ 2 * nq ^ 4)
    (∃ hns₂ : (firstMethodCurve mq nq).toAffine.Nonsingular X₂ Y₂,
      (2 : ℕ) • firstMethodPoint hn hmn = Affine.Point.some X₂ Y₂ hns₂) ∧
      U₂ = -2 * nq ^ 2 * mq / (nq ^ 4 + mq ^ 4) ∧
      (firstMethodParamX mq a k, firstMethodParamY mq a k, firstMethodParamU mq a k, V₂ * k ^ 2) =
        (c * firstMethod2QX mq nq, c * firstMethod2QY mq nq, c * firstMethod2QZ mq nq,
          -c * firstMethod2QW mq nq) := by
  dsimp only
  set mq : ℚ := (m : ℚ)
  set nq : ℚ := (n : ℚ)
  have hmq : mq ≠ 0 := Int.cast_ne_zero.mpr hm
  have hnq : nq ≠ 0 := Int.cast_ne_zero.mpr hn
  have hm4n4_sub : mq ^ 4 - nq ^ 4 ≠ 0 := by
    intro h0
    have h0' : (m : ℚ) ^ 4 = (n : ℚ) ^ 4 := sub_eq_zero.mp h0
    have heq4 : m ^ 4 = n ^ 4 := by exact_mod_cast h0'
    have habs4 : m.natAbs ^ 4 = n.natAbs ^ 4 := by
      simpa [Int.natAbs_pow] using congrArg Int.natAbs heq4
    exact hmn (Nat.pow_left_injective (by decide : 4 ≠ 0) habs4)
  have hnm4 : nq ^ 4 + mq ^ 4 ≠ 0 := by positivity
  have hm8n8 : mq ^ 8 - nq ^ 8 ≠ 0 := by
    have hfac : mq ^ 8 - nq ^ 8 = (mq ^ 4 - nq ^ 4) * (mq ^ 4 + nq ^ 4) := by ring1
    rw [hfac]
    exact mul_ne_zero hm4n4_sub (by positivity)
  have h3mn4 : 3 * mq ^ 4 + nq ^ 4 ≠ 0 := by positivity
  have hU := firstMethod2Q_U_coord (by norm_num) hmq hnq hm8n8 h3mn4
  have hV : WeierstrassCurve.weierstrassToQuarticV (firstMethodQuarticD mq) nq
      ((mq ^ 8 + 4 * mq ^ 4 * nq ^ 4 + nq ^ 8) / (mq ^ 2 * nq ^ 2))
      (-2 * nq ^ 2 * mq / (nq ^ 4 + mq ^ 4)) =
      -nq * (mq ^ 4 - nq ^ 4) * (3 * mq ^ 4 + nq ^ 4) / (nq ^ 4 + mq ^ 4) ^ 2 := by
    rw [WeierstrassCurve.weierstrassToQuarticV_def, firstMethodQuarticD_def]
    field_simp [hmq, hnq, hnm4]
    ring1
  refine ⟨firstMethodPoint_two_nsmul hm hn hmn, hU, ?_⟩
  rw [hU, hV]
  exact firstMethod2Q_from_param (by norm_num) hmq hnq hnm4

/-- Polynomial identity for the $2Q$ parametric family. -/
theorem firstMethod2Q_poly_identity {R : Type*} [CommRing R] (m n : R) :
    (firstMethod2QX m n ^ 4 + firstMethod2QY m n ^ 4) *
        ((m ^ 2 - n ^ 2) ^ 2 + (m ^ 2 + n ^ 2) ^ 2) =
      4 * (firstMethod2QZ m n ^ 4 + firstMethod2QW m n ^ 4) := by
  simp only [firstMethod2QX, firstMethod2QY, firstMethod2QZ, firstMethod2QW]
  ring1

/-- Rational solution verification for the $2Q$ parametric family over $\mathbb{Q}$. -/
theorem firstMethod2Q_rat_sol (m n : ℚ) :
    IsRationalFourthPowerSumEq (firstMethodA m n ^ 2 + firstMethodB m n ^ 2)
      (firstMethod2QX m n) (firstMethod2QY m n) (firstMethod2QZ m n) (firstMethod2QW m n) := by
  rw [isRationalFourthPowerSumEq_iff, firstMethodA_def, firstMethodB_def]
  have hid := firstMethod2Q_poly_identity m n
  linear_combination (norm := ring1) hid / 4

/-- Integer solution verification for the $2Q$ parametric family for same-parity integers $m, n$. -/
theorem firstMethod2Q_int_sol {m n : ℤ} (hpar : m % 2 = n % 2) :
    IsFourthPowerSumEq (firstMethodIntA m n ^ 2 + firstMethodIntB m n ^ 2)
      (firstMethod2QX m n) (firstMethod2QY m n) (firstMethod2QZ m n) (firstMethod2QW m n) := by
  rw [isFourthPowerSumEq_iff]
  apply Int.cast_injective (α := ℚ)
  have hrat := firstMethod2Q_rat_sol (m : ℚ) (n : ℚ)
  rw [isRationalFourthPowerSumEq_iff] at hrat
  simp only [firstMethod2QX, firstMethod2QY, firstMethod2QZ, firstMethod2QW] at hrat ⊢
  push_cast
  rw [firstMethodIntA_cast_rat hpar, firstMethodIntB_cast_rat hpar]
  exact hrat

/-- The $x$-polynomial of the $3Q$ parametric family. -/
@[expose] def firstMethod3QX {R : Type*} [Ring R] (m n : R) : R :=
  m ^ 12 + 12 * n ^ 2 * m ^ 10 - 19 * m ^ 8 * n ^ 4 + 40 * n ^ 6 * m ^ 6 +
    19 * m ^ 4 * n ^ 8 + 12 * n ^ 10 * m ^ 2 - n ^ 12

/-- The $y$-polynomial of the $3Q$ parametric family. -/
@[expose] def firstMethod3QY {R : Type*} [Ring R] (m n : R) : R :=
  -m ^ 12 + 12 * n ^ 2 * m ^ 10 + 19 * m ^ 8 * n ^ 4 + 40 * n ^ 6 * m ^ 6 -
    19 * m ^ 4 * n ^ 8 + 12 * n ^ 10 * m ^ 2 + n ^ 12

/-- The $z$-polynomial of the $3Q$ parametric family. -/
@[expose] def firstMethod3QZ {R : Type*} [Ring R] (m n : R) : R :=
  m * (m ^ 12 + 41 * m ^ 8 * n ^ 4 + 27 * m ^ 4 * n ^ 8 - 5 * n ^ 12)

/-- The $w$-polynomial of the $3Q$ parametric family. -/
@[expose] def firstMethod3QW {R : Type*} [Ring R] (m n : R) : R :=
  n * (-n ^ 12 - 41 * m ^ 4 * n ^ 8 - 27 * m ^ 8 * n ^ 4 + 5 * m ^ 12)

/-- Polynomial identity for the $3Q$ parametric family. -/
theorem firstMethod3Q_poly_identity {R : Type*} [CommRing R] (m n : R) :
    (firstMethod3QX m n ^ 4 + firstMethod3QY m n ^ 4) *
        ((m ^ 2 - n ^ 2) ^ 2 + (m ^ 2 + n ^ 2) ^ 2) =
      4 * (firstMethod3QZ m n ^ 4 + firstMethod3QW m n ^ 4) := by
  simp only [firstMethod3QX, firstMethod3QY, firstMethod3QZ, firstMethod3QW]
  ring1

/-- Rational solution verification for the $3Q$ parametric family over $\mathbb{Q}$. -/
theorem firstMethod3Q_rat_sol (m n : ℚ) :
    IsRationalFourthPowerSumEq (firstMethodA m n ^ 2 + firstMethodB m n ^ 2)
      (firstMethod3QX m n) (firstMethod3QY m n) (firstMethod3QZ m n) (firstMethod3QW m n) := by
  rw [isRationalFourthPowerSumEq_iff, firstMethodA_def, firstMethodB_def]
  have hid := firstMethod3Q_poly_identity m n
  linear_combination (norm := ring1) hid / 4

/-- Integer solution verification for the $3Q$ parametric family for same-parity integers $m, n$. -/
theorem firstMethod3Q_int_sol {m n : ℤ} (hpar : m % 2 = n % 2) :
    IsFourthPowerSumEq (firstMethodIntA m n ^ 2 + firstMethodIntB m n ^ 2)
      (firstMethod3QX m n) (firstMethod3QY m n) (firstMethod3QZ m n) (firstMethod3QW m n) := by
  rw [isFourthPowerSumEq_iff]
  apply Int.cast_injective (α := ℚ)
  have hrat := firstMethod3Q_rat_sol (m : ℚ) (n : ℚ)
  rw [isRationalFourthPowerSumEq_iff] at hrat
  simp only [firstMethod3QX, firstMethod3QY, firstMethod3QZ, firstMethod3QW] at hrat ⊢
  push_cast
  rw [firstMethodIntA_cast_rat hpar, firstMethodIntB_cast_rat hpar]
  exact hrat

/-- Evaluation of the quartic coordinate $U = 2 m n^2 (n^4 + 3 m^4) /
(n^8 - 8 m^4 n^4 - m^8)$ from the coordinates of $3P$ on $E$. -/
theorem firstMethod3Q_U_coord {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m n : K}
    (hm : m ≠ 0) (hn : n ≠ 0) (hm8n8 : m ^ 8 - n ^ 8 ≠ 0) (h3mn4 : 3 * m ^ 4 + n ^ 4 ≠ 0)
    (hden : n ^ 8 - 8 * m ^ 4 * n ^ 4 - m ^ 8 ≠ 0) :
    let X₃ := 2 * m ^ 2 * (2 * m ^ 12 + 37 * m ^ 8 * n ^ 4 + 24 * m ^ 4 * n ^ 8 - 15 * n ^ 12) /
      (n ^ 2 * (3 * m ^ 4 + n ^ 4) ^ 2)
    let Y₃ := -32 * m * (m ^ 4 - n ^ 4) ^ 2 * (m ^ 4 + n ^ 4) *
      (n ^ 8 - 8 * m ^ 4 * n ^ 4 - m ^ 8) / (n ^ 3 * (3 * m ^ 4 + n ^ 4) ^ 3)
    WeierstrassCurve.weierstrassToQuarticU (firstMethodQuarticC m n) (firstMethodQuarticD m)
        n X₃ Y₃ =
      2 * m * n ^ 2 * (n ^ 4 + 3 * m ^ 4) / (n ^ 8 - 8 * m ^ 4 * n ^ 4 - m ^ 8) := by
  simp only [WeierstrassCurve.weierstrassToQuarticU_def, firstMethodQuarticC_def,
    firstMethodQuarticD_def]
  have hprod : (m ^ 4 - n ^ 4) * (m ^ 4 + n ^ 4) ≠ 0 := by
    intro h0
    apply hm8n8
    linear_combination h0
  have hmn4_sub : m ^ 4 - n ^ 4 ≠ 0 := left_ne_zero_of_mul hprod
  have hmn4_add : m ^ 4 + n ^ 4 ≠ 0 := right_ne_zero_of_mul hprod
  have h32 : (-32 : K) ≠ 0 := by
    convert neg_ne_zero.mpr (pow_ne_zero 5 h2) using 1
    ring1
  have hY₃ : (-32 * m * (m ^ 4 - n ^ 4) ^ 2 * (m ^ 4 + n ^ 4) *
      (n ^ 8 - 8 * m ^ 4 * n ^ 4 - m ^ 8) / (n ^ 3 * (3 * m ^ 4 + n ^ 4) ^ 3)) ≠ 0 :=
    div_ne_zero
      (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero h32 hm) (pow_ne_zero 2 hmn4_sub)) hmn4_add)
        hden)
      (mul_ne_zero (pow_ne_zero 3 hn) (pow_ne_zero 3 h3mn4))
  rw [div_eq_div_iff hY₃ hden]
  generalize hD_def : 3 * m ^ 4 + n ^ 4 = D
  have hD : D ≠ 0 := hD_def ▸ h3mn4
  field_simp [hn, hD]
  rw [← hD_def]
  ring1

/-- Substituting $k = 1 / U$ at $(U, V) = 3Q$ into `firstMethodParamX`, `firstMethodParamY`,
`firstMethodParamU`, and $V k^2$ yields `(firstMethod3QX, firstMethod3QY, firstMethod3QZ,
-firstMethod3QW)` up to the factor $(m^4 - n^4) / (4 m^2 n^4 (3 m^4 + n^4)^2)$. -/
theorem firstMethod3Q_from_param {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m n : K}
    (hm : m ≠ 0) (hn : n ≠ 0) (h3mn4 : 3 * m ^ 4 + n ^ 4 ≠ 0)
    (hden : n ^ 8 - 8 * m ^ 4 * n ^ 4 - m ^ 8 ≠ 0) :
    let U₃ : K := 2 * m * n ^ 2 * (n ^ 4 + 3 * m ^ 4) / (n ^ 8 - 8 * m ^ 4 * n ^ 4 - m ^ 8)
    let V₃ : K := -n * (m ^ 4 - n ^ 4) *
      (5 * m ^ 12 - 27 * m ^ 8 * n ^ 4 - 41 * m ^ 4 * n ^ 8 - n ^ 12) /
      (n ^ 8 - 8 * m ^ 4 * n ^ 4 - m ^ 8) ^ 2
    let k : K := 1 / U₃
    let a : K := firstMethodA m n
    let c : K := (m ^ 4 - n ^ 4) / (4 * m ^ 2 * n ^ 4 * (3 * m ^ 4 + n ^ 4) ^ 2)
    (firstMethodParamX m a k, firstMethodParamY m a k, firstMethodParamU m a k, V₃ * k ^ 2) =
      (c * firstMethod3QX m n, c * firstMethod3QY m n, c * firstMethod3QZ m n,
        -c * firstMethod3QW m n) := by
  dsimp only
  simp only [firstMethodParamX_def, firstMethodParamY_def, firstMethodParamU_def,
    firstMethodA_def, firstMethod3QX, firstMethod3QY, firstMethod3QZ, firstMethod3QW,
    Prod.mk.injEq]
  have h4 : (4 : K) ≠ 0 := by convert mul_ne_zero h2 h2 using 1; ring1
  have hcomm : n ^ 4 + 3 * m ^ 4 = 3 * m ^ 4 + n ^ 4 := add_comm _ _
  rw [hcomm]
  generalize hD_def : 3 * m ^ 4 + n ^ 4 = D
  generalize hE_def : n ^ 8 - 8 * m ^ 4 * n ^ 4 - m ^ 8 = E
  have hD : D ≠ 0 := hD_def ▸ h3mn4
  have hE : E ≠ 0 := hE_def ▸ hden
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · field_simp [h2, h4, hm, hn, hD, hE]
      try simp only [← hD_def, ← hE_def]
      ring1

/-- Derivation of the $3Q$ family directly from `3 • firstMethodPoint` via
`weierstrassToQuarticU`, `weierstrassToQuarticV`, and `k = 1 / U` substitution into
`firstMethodParamX`, `firstMethodParamY`, `firstMethodParamU`. -/
theorem firstMethod3Q_from_point {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.natAbs ≠ n.natAbs)
    (hden : (n : ℚ) ^ 8 - 8 * (m : ℚ) ^ 4 * (n : ℚ) ^ 4 - (m : ℚ) ^ 8 ≠ 0) :
    let mq : ℚ := (m : ℚ)
    let nq : ℚ := (n : ℚ)
    let X₃ : ℚ := 2 * mq ^ 2 * (2 * mq ^ 12 + 37 * mq ^ 8 * nq ^ 4 + 24 * mq ^ 4 * nq ^ 8 -
      15 * nq ^ 12) / (nq ^ 2 * (3 * mq ^ 4 + nq ^ 4) ^ 2)
    let Y₃ : ℚ := -32 * mq * (mq ^ 4 - nq ^ 4) ^ 2 * (mq ^ 4 + nq ^ 4) *
      (nq ^ 8 - 8 * mq ^ 4 * nq ^ 4 - mq ^ 8) / (nq ^ 3 * (3 * mq ^ 4 + nq ^ 4) ^ 3)
    let U₃ : ℚ := WeierstrassCurve.weierstrassToQuarticU (firstMethodQuarticC mq nq)
      (firstMethodQuarticD mq) nq X₃ Y₃
    let V₃ : ℚ := WeierstrassCurve.weierstrassToQuarticV (firstMethodQuarticD mq) nq X₃ U₃
    let k : ℚ := 1 / U₃
    let a : ℚ := firstMethodA mq nq
    let c : ℚ := (mq ^ 4 - nq ^ 4) / (4 * mq ^ 2 * nq ^ 4 * (3 * mq ^ 4 + nq ^ 4) ^ 2)
    (∃ hns₃ : (firstMethodCurve mq nq).toAffine.Nonsingular X₃ Y₃,
      (3 : ℕ) • firstMethodPoint hn hmn = Affine.Point.some X₃ Y₃ hns₃) ∧
      U₃ = 2 * mq * nq ^ 2 * (nq ^ 4 + 3 * mq ^ 4) / (nq ^ 8 - 8 * mq ^ 4 * nq ^ 4 - mq ^ 8) ∧
      (firstMethodParamX mq a k, firstMethodParamY mq a k, firstMethodParamU mq a k, V₃ * k ^ 2) =
        (c * firstMethod3QX mq nq, c * firstMethod3QY mq nq, c * firstMethod3QZ mq nq,
          -c * firstMethod3QW mq nq) := by
  dsimp only
  set mq : ℚ := (m : ℚ)
  set nq : ℚ := (n : ℚ)
  have hmq : mq ≠ 0 := Int.cast_ne_zero.mpr hm
  have hnq : nq ≠ 0 := Int.cast_ne_zero.mpr hn
  have hm4n4_sub : mq ^ 4 - nq ^ 4 ≠ 0 := by
    intro h0
    have h0' : (m : ℚ) ^ 4 = (n : ℚ) ^ 4 := sub_eq_zero.mp h0
    have heq4 : m ^ 4 = n ^ 4 := by exact_mod_cast h0'
    have habs4 : m.natAbs ^ 4 = n.natAbs ^ 4 := by
      simpa [Int.natAbs_pow] using congrArg Int.natAbs heq4
    exact hmn (Nat.pow_left_injective (by decide : 4 ≠ 0) habs4)
  have hm8n8 : mq ^ 8 - nq ^ 8 ≠ 0 := by
    have hfac : mq ^ 8 - nq ^ 8 = (mq ^ 4 - nq ^ 4) * (mq ^ 4 + nq ^ 4) := by ring1
    rw [hfac]
    exact mul_ne_zero hm4n4_sub (by positivity)
  have h3mn4 : 3 * mq ^ 4 + nq ^ 4 ≠ 0 := by positivity
  have hU := firstMethod3Q_U_coord (by norm_num) hmq hnq hm8n8 h3mn4 hden
  have hV : WeierstrassCurve.weierstrassToQuarticV (firstMethodQuarticD mq) nq
      (2 * mq ^ 2 * (2 * mq ^ 12 + 37 * mq ^ 8 * nq ^ 4 + 24 * mq ^ 4 * nq ^ 8 -
        15 * nq ^ 12) / (nq ^ 2 * (3 * mq ^ 4 + nq ^ 4) ^ 2))
      (2 * mq * nq ^ 2 * (nq ^ 4 + 3 * mq ^ 4) / (nq ^ 8 - 8 * mq ^ 4 * nq ^ 4 - mq ^ 8)) =
      -nq * (mq ^ 4 - nq ^ 4) *
        (5 * mq ^ 12 - 27 * mq ^ 8 * nq ^ 4 - 41 * mq ^ 4 * nq ^ 8 - nq ^ 12) /
        (nq ^ 8 - 8 * mq ^ 4 * nq ^ 4 - mq ^ 8) ^ 2 := by
    rw [WeierstrassCurve.weierstrassToQuarticV_def, firstMethodQuarticD_def]
    have hcomm : nq ^ 4 + 3 * mq ^ 4 = 3 * mq ^ 4 + nq ^ 4 := add_comm _ _
    rw [hcomm]
    generalize hD_def : 3 * mq ^ 4 + nq ^ 4 = D
    generalize hE_def : nq ^ 8 - 8 * mq ^ 4 * nq ^ 4 - mq ^ 8 = E
    have hD : D ≠ 0 := hD_def ▸ h3mn4
    have hE : E ≠ 0 := hE_def ▸ hden
    field_simp [hmq, hnq, hD, hE]
    simp only [← hD_def, ← hE_def]
    ring1
  refine ⟨firstMethodPoint_three_nsmul hm hn hmn, hU, ?_⟩
  rw [hU, hV]
  exact firstMethod3Q_from_param (by norm_num) hmq hnq h3mn4 hden

/-- List of $13$ primitive numerical solutions $(m, n, a^2 + b^2, x, y, z, w)$ for
$m, n < 10$. -/
@[expose] def firstMethodTable1 : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [ (3, 1, 41, 29, 11, 63, 61),
    (4, 2, 136, 31, 1, 76, 98),
    (5, 1, 313, 181, 131, 785, 469),
    (5, 3, 353, 361, 89, 1085, 1467),
    (6, 4, 776, 209, 79, 774, 1036),
    (7, 1, 1201, 649, 551, 4207, 1801),
    (7, 3, 1241, 1021, 139, 4627, 5463),
    (7, 5, 1513, 1669, 781, 7483, 9785),
    (8, 2, 2056, 319, 191, 2072, 1538),
    (8, 6, 2696, 751, 401, 3992, 5094),
    (9, 1, 3281, 1721, 1559, 14769, 4921),
    (9, 5, 3593, 3509, 541, 18981, 25385),
    (9, 7, 4481, 5009, 2929, 30969, 38647) ]

/-- Every row of `firstMethodTable1` has same-parity $(m, n)$, matching value of
$a^2 + b^2$, and gives a primitive nonzero integer solution of
$(a^2 + b^2)(x^4 + y^4) = z^4 + w^4$. -/
theorem firstMethodTable1_spec :
    ∀ row ∈ firstMethodTable1,
      row.1 % 2 = row.2.1 % 2 ∧
        firstMethodIntA row.1 row.2.1 ^ 2 + firstMethodIntB row.1 row.2.1 ^ 2 = row.2.2.1 ∧
        IsPrimitiveFourthPowerSol row.2.2.1
          row.2.2.2.1 row.2.2.2.2.1 row.2.2.2.2.2.1 row.2.2.2.2.2.2 := by
  simp only [firstMethodTable1, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, isPrimitiveFourthPowerSol_iff, isFourthPowerSumEq_iff,
    firstMethodIntA_def, firstMethodIntB_def]
  norm_num

end Papers.arxiv_2208_10088
