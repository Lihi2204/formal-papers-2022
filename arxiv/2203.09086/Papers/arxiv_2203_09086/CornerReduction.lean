module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyin Chen, Marjan Sheibani, "Group
   inverse for anti-triangular block operator matrices", arXiv:2203.09086v1,
   https://arxiv.org/abs/2203.09086. Original paper copyright (c) 2022 Huanyin Chen, Marjan
   Sheibani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09086.Defs

/-!
# Cline's Formula and Corner Drazin Reduction Under $F E F^{\pi} = 0$

This module develops the two key algebraic reductions underlying Sections 2 and 3 of Huanyin Chen
and Marjan Sheibani, *"Group inverse for anti-triangular block operator matrices"*
(`arXiv:2203.09086v1`):

1. **Cline's formula for Drazin and group inverses**: if $a b$ has Drazin inverse $x$ of index $k$,
   then $b a$ has Drazin inverse $b x^2 a$ of index $k + 1$ (`isDrazinInverseOf_cline`,
   `isDrazinInvertible_mul_comm_iff`, `drazinInverse_cline`), and if $a (b a)^{\pi} b = 0$, then
   $a b$ is group invertible with $(a b)^{\#} = a ((b a)^D)^2 b$
   (`isDrazinInverseOf_one_cline_of_mul_drazinSpectralIdempotent_mul_eq_zero`).
2. **Corner Drazin inverse reduction under $F E F^{\pi} = 0$**: if $E$ and $E F^{\pi}$ are Drazin
   invertible and $F E F^{\pi} = 0$, then $F^{\pi} E F^{\pi} = E F^{\pi}$,
   $(E F^{\pi})^m = E^m F^{\pi}$ for $m \ge 1$, $(E F^{\pi})^D = E^D F^{\pi}$,
   $F^{\pi} E^D F^{\pi} = E^D F^{\pi}$, and $E F^{\pi}$ is group invertible if and only if
   $E E^{\pi} F^{\pi} = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2203_09086

/-! ### 1. Cline's Formula for Drazin and Group Inverses -/

section ClineFormula

variable {A : Type*} [Monoid A]

/-- **Cline's formula for algebraic Drazin inverses**: if $x$ is an index-$k$ Drazin inverse of
$a b$, then $b x^2 a$ is an index-$(k + 1)$ Drazin inverse of $b a$. -/
theorem isDrazinInverseOf_cline {a b x : A} {k : ℕ}
    (h : IsDrazinInverseOf (a * b) x k) :
    IsDrazinInverseOf (b * a) (b * x ^ 2 * a) (k + 1) := by
  have hpow : ∀ m : ℕ, (b * a) ^ (m + 1) = b * (a * b) ^ m * a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (b * a) (m + 1), ih, pow_succ (a * b) m]
      simp only [mul_assoc]
  have hcomm : Commute (b * a) (b * x ^ 2 * a) := by
    rw [Commute, SemiconjBy]
    calc (b * a) * (b * x ^ 2 * a)
        = b * ((a * b) * x ^ 2) * a := by simp only [mul_assoc]
      _ = b * (x ^ 2 * (a * b)) * a := by rw [(h.commute.pow_right 2).eq]
      _ = (b * x ^ 2 * a) * (b * a) := by simp only [mul_assoc]
  have hx2 : x ^ 2 * (a * b) ^ 2 * x ^ 2 = x ^ 2 :=
    (h.pow 2).mul_self
  refine ⟨hcomm, ?_, ?_⟩
  · calc (b * x ^ 2 * a) * (b * a) * (b * x ^ 2 * a)
        = b * (x ^ 2 * (a * b) ^ 2 * x ^ 2) * a := by
          rw [sq (a * b)]; simp only [mul_assoc]
      _ = b * x ^ 2 * a := by rw [hx2]
  · calc (b * a) ^ (k + 1) * (b * x ^ 2 * a) * (b * a)
        = b * ((a * b) ^ k * ((a * b) * x ^ 2 * (a * b))) * a := by
          rw [hpow k]; simp only [mul_assoc]
      _ = b * (a * b) ^ k * a := by
          have habx : (a * b) * x ^ 2 * (a * b) = x * (a * b) := by
            calc (a * b) * x ^ 2 * (a * b)
                = ((a * b) * x) * x * (a * b) := by rw [sq x, mul_assoc (a * b) x x]
              _ = (x * (a * b) * x) * (a * b) := by rw [h.commute.eq]
              _ = x * (a * b) := by rw [h.mul_self]
          rw [habx, ← mul_assoc ((a * b) ^ k), h.pow_mul_self]
      _ = (b * a) ^ (k + 1) := (hpow k).symm

/-- **Cline's Drazin invertibility theorem**: if $a b$ is Drazin invertible, then $b a$ is Drazin
invertible. -/
theorem isDrazinInvertible_cline {a b : A} (h : IsDrazinInvertible (a * b)) :
    IsDrazinInvertible (b * a) :=
  let ⟨x, k, hx⟩ := h; ⟨b * x ^ 2 * a, k + 1, isDrazinInverseOf_cline hx⟩

/-- $a b$ is Drazin invertible if and only if $b a$ is Drazin invertible. -/
theorem isDrazinInvertible_mul_comm_iff {a b : A} :
    IsDrazinInvertible (a * b) ↔ IsDrazinInvertible (b * a) :=
  ⟨isDrazinInvertible_cline, isDrazinInvertible_cline⟩

/-- **Cline's formula for `drazinInverse`**: in a monoid with zero, if $a b$ is Drazin invertible,
then $(b a)^D = b ((a b)^D)^2 a$. -/
theorem drazinInverse_cline [Zero A] {a b : A}
    (h : IsDrazinInvertible (a * b)) :
    drazinInverse (b * a) = b * drazinInverse (a * b) ^ 2 * a :=
  (isDrazinInverseOf_cline h.isDrazinInverseOf_drazinInverse).eq_drazinInverse.symm

end ClineFormula

section ClineGroupInverse

variable {R : Type*} [Ring R]

/-- **Cline's group-inverse criterion** (used in the proof of Theorem 3.1, lines 775–834 of
`arXiv:2203.09086`): if $b a$ is Drazin invertible and $a (b a)^{\pi} b = 0$, then $a b$ is group
invertible and $(a b)^{\#} = a ((b a)^D)^2 b$. -/
theorem isDrazinInverseOf_one_cline_of_mul_drazinSpectralIdempotent_mul_eq_zero {a b : R}
    (hba : IsDrazinInvertible (b * a))
    (hzero : a * drazinSpectralIdempotent (b * a) * b = 0) :
    IsDrazinInverseOf (a * b) (a * drazinInverse (b * a) ^ 2 * b) 1 := by
  have hd : IsDrazinInverseOf (a * b) (a * drazinInverse (b * a) ^ 2 * b)
      (drazinIndex (b * a) + 1) :=
    isDrazinInverseOf_cline hba.isDrazinInverseOf_drazinInverse
  refine ⟨hd.commute, hd.mul_self, ?_⟩
  rw [pow_one]
  have h1 : (b * a) * drazinInverse (b * a) ^ 2 * (b * a) = (b * a) * drazinInverse (b * a) := by
    calc (b * a) * drazinInverse (b * a) ^ 2 * (b * a)
        = (b * a) * (drazinInverse (b * a) ^ 2 * (b * a)) := by rw [mul_assoc]
      _ = (b * a) * drazinInverse (b * a) := by rw [← drazinInverse_eq_sq_mul (b * a)]
  calc (a * b) * (a * drazinInverse (b * a) ^ 2 * b) * (a * b)
      = a * ((b * a) * drazinInverse (b * a) ^ 2 * (b * a)) * b := by simp only [mul_assoc]
    _ = a * ((b * a) * drazinInverse (b * a)) * b := by rw [h1]
    _ = a * (1 - drazinSpectralIdempotent (b * a)) * b := by
        rw [one_sub_drazinSpectralIdempotent_eq_mul_drazinInverse]
    _ = a * b - a * drazinSpectralIdempotent (b * a) * b := by noncomm_ring
    _ = a * b := by rw [hzero, sub_zero]

end ClineGroupInverse

/-! ### 2. Corner Drazin Reduction Under $F E F^{\pi} = 0$ -/

section CornerDrazinReduction

variable {R : Type*} [Ring R]

/-- If $F E F^{\pi} = 0$, then $F^D E F^{\pi} = 0$. -/
theorem drazinInverse_mul_mul_drazinSpectralIdempotent_eq_zero {E F : R}
    (h : F * E * drazinSpectralIdempotent F = 0) :
    drazinInverse F * E * drazinSpectralIdempotent F = 0 := by
  calc drazinInverse F * E * drazinSpectralIdempotent F
      = drazinInverse F ^ 2 * (F * E * drazinSpectralIdempotent F) := by
        conv_lhs => rw [drazinInverse_eq_sq_mul F]
        simp only [mul_assoc]
    _ = 0 := by rw [h, mul_zero]

/-- If $F E F^{\pi} = 0$, then $F F^D E F^{\pi} = 0$. -/
theorem mul_drazinInverse_mul_mul_drazinSpectralIdempotent_eq_zero {E F : R}
    (h : F * E * drazinSpectralIdempotent F = 0) :
    F * drazinInverse F * E * drazinSpectralIdempotent F = 0 := by
  rw [(commute_drazinInverse F).eq, mul_assoc (drazinInverse F) F E,
    mul_assoc (drazinInverse F) (F * E), h, mul_zero]

/-- If $F E F^{\pi} = 0$, then $F^{\pi} E F^{\pi} = E F^{\pi}$. -/
theorem drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq {E F : R}
    (h : F * E * drazinSpectralIdempotent F = 0) :
    drazinSpectralIdempotent F * E * drazinSpectralIdempotent F =
      E * drazinSpectralIdempotent F := by
  calc drazinSpectralIdempotent F * E * drazinSpectralIdempotent F
      = E * drazinSpectralIdempotent F -
          F * drazinInverse F * E * drazinSpectralIdempotent F := by
        rw [drazinSpectralIdempotent_def]; noncomm_ring
    _ = E * drazinSpectralIdempotent F := by
        rw [mul_drazinInverse_mul_mul_drazinSpectralIdempotent_eq_zero h, sub_zero]

/-- If $F E F^{\pi} = 0$, then $(E F^{\pi})^m = E^m F^{\pi}$ for every $m \ge 1$. -/
theorem mul_drazinSpectralIdempotent_pow_eq {E F : R}
    (h : F * E * drazinSpectralIdempotent F = 0) {m : ℕ} (hm : 1 ≤ m) :
    (E * drazinSpectralIdempotent F) ^ m = E ^ m * drazinSpectralIdempotent F := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq h
    calc (E * drazinSpectralIdempotent F) ^ (n + 2)
        = (E * drazinSpectralIdempotent F) ^ (n + 1) * (E * drazinSpectralIdempotent F) :=
          pow_succ _ (n + 1)
      _ = E ^ (n + 1) * (drazinSpectralIdempotent F * E * drazinSpectralIdempotent F) := by
          rw [ih (Nat.succ_pos n)]; simp only [mul_assoc]
      _ = E ^ (n + 2) * drazinSpectralIdempotent F := by
          rw [h1, ← mul_assoc, ← pow_succ E (n + 1)]

/-- **Corner Drazin inverse reduction**: if $E$ and $E F^{\pi}$ are Drazin invertible and
$F E F^{\pi} = 0$, then $(E F^{\pi})^D = E^D F^{\pi}$. -/
theorem drazinInverse_mul_drazinSpectralIdempotent_eq {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (h : F * E * drazinSpectralIdempotent F = 0) :
    drazinInverse (E * drazinSpectralIdempotent F) =
      drazinInverse E * drazinSpectralIdempotent F := by
  let p := drazinSpectralIdempotent F
  let y := E * p
  let k := max (drazinIndex E) (drazinIndex y) + 1
  have hk1 : 1 ≤ k := Nat.succ_pos _
  have hkE : drazinIndex E ≤ k := le_trans (le_max_left _ _) (Nat.le_succ _)
  have hky : drazinIndex y ≤ k := le_trans (le_max_right _ _) (Nat.le_succ _)
  have hdE : IsDrazinInverseOf E (drazinInverse E) k :=
    hE.isDrazinInverseOf_drazinInverse.mono hkE
  have hdy : IsDrazinInverseOf y (drazinInverse y) k :=
    hEF.isDrazinInverseOf_drazinInverse.mono hky
  have hpy : p * y = y := by
    change drazinSpectralIdempotent F * (E * drazinSpectralIdempotent F) =
      E * drazinSpectralIdempotent F
    rw [← mul_assoc]
    exact drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq h
  have hpyD : p * drazinInverse y = drazinInverse y := by
    calc p * drazinInverse y
        = p * (y * drazinInverse y ^ 2) := by rw [← drazinInverse_eq_mul_sq y]
      _ = (p * y) * drazinInverse y ^ 2 := (mul_assoc p y (drazinInverse y ^ 2)).symm
      _ = drazinInverse y := by rw [hpy, ← drazinInverse_eq_mul_sq y]
  have hpyD_pow : p * drazinInverse y ^ (k + 1) = drazinInverse y ^ (k + 1) := by
    rw [pow_succ' (drazinInverse y) k, ← mul_assoc, hpyD]
  calc drazinInverse y
      = y ^ k * drazinInverse y ^ (k + 1) :=
        eq_pow_mul_pow_succ_of_commute_of_mul_self (commute_drazinInverse y)
          (drazinInverse_mul_self y) k
    _ = E ^ k * p * drazinInverse y ^ (k + 1) := by
        rw [mul_drazinSpectralIdempotent_pow_eq h hk1]
    _ = E ^ k * drazinInverse y ^ (k + 1) := by
        rw [mul_assoc, hpyD_pow]
    _ = (drazinInverse E ^ (k + 1) * E ^ (k + (k + 1))) * drazinInverse y ^ (k + 1) := by
        rw [hdE.pow_mul_pow_add_eq (k + 1)]
    _ = drazinInverse E ^ (k + 1) *
          ((E ^ (k + (k + 1)) * p) * drazinInverse y ^ (k + 1)) := by
        simp only [mul_assoc, hpyD_pow]
    _ = drazinInverse E ^ (k + 1) * (y ^ (k + (k + 1)) * drazinInverse y ^ (k + 1)) := by
        rw [← mul_drazinSpectralIdempotent_pow_eq h (by omega)]
    _ = drazinInverse E ^ (k + 1) * y ^ k := by
        rw [hdy.pow_add_mul_pow_eq (k + 1)]
    _ = (drazinInverse E ^ (k + 1) * E ^ k) * p := by
        rw [mul_drazinSpectralIdempotent_pow_eq h hk1, mul_assoc]
    _ = drazinInverse E * p := by
        rw [← eq_pow_succ_mul_pow_of_commute_of_mul_self (commute_drazinInverse E)
          (drazinInverse_mul_self E) k]

/-- Under the hypotheses of `drazinInverse_mul_drazinSpectralIdempotent_eq`,
$F^{\pi} E^D F^{\pi} = E^D F^{\pi}$. -/
theorem drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (h : F * E * drazinSpectralIdempotent F = 0) :
    drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F =
      drazinInverse E * drazinSpectralIdempotent F := by
  let y := E * drazinSpectralIdempotent F
  have h1 : drazinInverse E * drazinSpectralIdempotent F = drazinInverse y :=
    (drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF h).symm
  have hpy : drazinSpectralIdempotent F * y = y := by
    change drazinSpectralIdempotent F * (E * drazinSpectralIdempotent F) =
      E * drazinSpectralIdempotent F
    rw [← mul_assoc]
    exact drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq h
  calc drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F
      = drazinSpectralIdempotent F * drazinInverse y := by rw [mul_assoc, h1]
    _ = drazinSpectralIdempotent F * (y * drazinInverse y ^ 2) := by
        rw [← drazinInverse_eq_mul_sq y]
    _ = (drazinSpectralIdempotent F * y) * drazinInverse y ^ 2 :=
        (mul_assoc (drazinSpectralIdempotent F) y (drazinInverse y ^ 2)).symm
    _ = drazinInverse E * drazinSpectralIdempotent F := by
        rw [hpy, ← drazinInverse_eq_mul_sq y, h1]

/-- Under $F E F^{\pi} = 0$, $F F^D E^D F^{\pi} = 0$. -/
theorem mul_drazinInverse_mul_drazinInverse_mul_drazinSpectralIdempotent_eq_zero {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (h : F * E * drazinSpectralIdempotent F = 0) :
    F * drazinInverse F * drazinInverse E * drazinSpectralIdempotent F = 0 := by
  have h1 := drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF h
  rw [drazinSpectralIdempotent_def, sub_mul, one_mul, sub_mul, sub_eq_self] at h1
  exact h1

/-- Under $F E F^{\pi} = 0$, $F^D E^D F^{\pi} = 0$. -/
theorem drazinInverse_mul_drazinInverse_mul_drazinSpectralIdempotent_eq_zero {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (h : F * E * drazinSpectralIdempotent F = 0) :
    drazinInverse F * drazinInverse E * drazinSpectralIdempotent F = 0 := by
  have h1 := mul_drazinInverse_mul_drazinInverse_mul_drazinSpectralIdempotent_eq_zero hE hEF h
  calc drazinInverse F * drazinInverse E * drazinSpectralIdempotent F
      = drazinInverse F * (F * drazinInverse F * drazinInverse E * drazinSpectralIdempotent F) := by
        simp only [← mul_assoc, drazinInverse_mul_self]
    _ = 0 := by rw [h1, mul_zero]

/-- Under $F E F^{\pi} = 0$ and `IsGroupInvertible F`, $F E^D F^{\pi} = 0$. -/
theorem mul_drazinInverse_mul_drazinSpectralIdempotent_eq_zero {E F : R}
    (hF : IsGroupInvertible F) (hE : IsDrazinInvertible E)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (h : F * E * drazinSpectralIdempotent F = 0) :
    F * drazinInverse E * drazinSpectralIdempotent F = 0 := by
  calc F * drazinInverse E * drazinSpectralIdempotent F
      = F * (drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F) := by
        rw [drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF h,
          mul_assoc]
    _ = (F * drazinSpectralIdempotent F) * (drazinInverse E * drazinSpectralIdempotent F) := by
        simp only [mul_assoc]
    _ = 0 := by rw [mul_drazinSpectralIdempotent_eq_zero hF, zero_mul]

/-- Under $F E F^{\pi} = 0$ and `IsGroupInvertible F`, $F E^{\pi} F^{\pi} = 0$. -/
theorem mul_drazinSpectralIdempotent_mul_drazinSpectralIdempotent_eq_zero
    {E F : R} (hF : IsGroupInvertible F) (hE : IsDrazinInvertible E)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (h : F * E * drazinSpectralIdempotent F = 0) :
    F * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 := by
  have h1 := drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF h
  calc F * drazinSpectralIdempotent E * drazinSpectralIdempotent F
      = F * drazinSpectralIdempotent F -
          F * E * (drazinInverse E * drazinSpectralIdempotent F) := by
        rw [drazinSpectralIdempotent_def E]; noncomm_ring
    _ = F * drazinSpectralIdempotent F -
          (F * E * drazinSpectralIdempotent F) *
            (drazinInverse E * drazinSpectralIdempotent F) := by
        conv_lhs => rw [← h1]
        noncomm_ring
    _ = 0 := by
        rw [mul_drazinSpectralIdempotent_eq_zero hF, h, zero_mul, sub_zero]

/-- Under $F E F^{\pi} = 0$, $F^D E^{\pi} F^{\pi} = 0$. -/
theorem drazinInverse_mul_drazinSpectralIdempotent_mul_drazinSpectralIdempotent_eq_zero
    {E F : R} (hE : IsDrazinInvertible E)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (h : F * E * drazinSpectralIdempotent F = 0) :
    drazinInverse F * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 := by
  have h1 := drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF h
  calc drazinInverse F * drazinSpectralIdempotent E * drazinSpectralIdempotent F
      = drazinInverse F * drazinSpectralIdempotent F -
          drazinInverse F * E * (drazinInverse E * drazinSpectralIdempotent F) := by
        rw [drazinSpectralIdempotent_def E]; noncomm_ring
    _ = drazinInverse F * drazinSpectralIdempotent F -
          (drazinInverse F * E * drazinSpectralIdempotent F) *
            (drazinInverse E * drazinSpectralIdempotent F) := by
        conv_lhs => rw [← h1]
        noncomm_ring
    _ = 0 := by
        rw [drazinInverse_mul_drazinSpectralIdempotent,
          drazinInverse_mul_mul_drazinSpectralIdempotent_eq_zero h, zero_mul, sub_zero]

/-- Under $F E F^{\pi} = 0$, $(E F^{\pi}) (E^D F^{\pi}) = E E^D F^{\pi}$. -/
theorem mul_drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq
    {E F : R} (hE : IsDrazinInvertible E)
    (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (h : F * E * drazinSpectralIdempotent F = 0) :
    (E * drazinSpectralIdempotent F) * (drazinInverse E * drazinSpectralIdempotent F) =
      E * drazinInverse E * drazinSpectralIdempotent F := by
  have h1 := drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF h
  calc (E * drazinSpectralIdempotent F) * (drazinInverse E * drazinSpectralIdempotent F)
      = E * (drazinSpectralIdempotent F * drazinInverse E * drazinSpectralIdempotent F) := by
        simp only [mul_assoc]
    _ = E * drazinInverse E * drazinSpectralIdempotent F := by
        rw [h1, ← mul_assoc]

/-- Under $F E F^{\pi} = 0$, $(E^D F^{\pi}) (E F^{\pi}) = E E^D F^{\pi}$. -/
theorem drazinInverse_mul_drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq
    {E F : R} (h : F * E * drazinSpectralIdempotent F = 0) :
    (drazinInverse E * drazinSpectralIdempotent F) * (E * drazinSpectralIdempotent F) =
      E * drazinInverse E * drazinSpectralIdempotent F := by
  have h1 := drazinSpectralIdempotent_mul_mul_drazinSpectralIdempotent_eq h
  calc (drazinInverse E * drazinSpectralIdempotent F) * (E * drazinSpectralIdempotent F)
      = drazinInverse E * (drazinSpectralIdempotent F * E * drazinSpectralIdempotent F) := by
        simp only [mul_assoc]
    _ = E * drazinInverse E * drazinSpectralIdempotent F := by
        rw [h1, ← mul_assoc, (commute_drazinInverse E).eq]

/-- Under $F E F^{\pi} = 0$ with $E, E F^{\pi}$ Drazin invertible, $E F^{\pi}$ is group invertible
(with group inverse $E^D F^{\pi}$) if and only if $E E^{\pi} F^{\pi} = 0$. -/
theorem isGroupInvertible_mul_drazinSpectralIdempotent_iff {E F : R}
    (hE : IsDrazinInvertible E) (hEF : IsDrazinInvertible (E * drazinSpectralIdempotent F))
    (h : F * E * drazinSpectralIdempotent F = 0) :
    IsGroupInvertible (E * drazinSpectralIdempotent F) ↔
      E * drazinSpectralIdempotent E * drazinSpectralIdempotent F = 0 := by
  rw [isGroupInvertible_iff_mul_drazinSpectralIdempotent_eq_zero hEF]
  have hd : drazinInverse (E * drazinSpectralIdempotent F) =
      drazinInverse E * drazinSpectralIdempotent F :=
    drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF h
  have hsq : (E * drazinSpectralIdempotent F) * (E * drazinSpectralIdempotent F) =
      E ^ 2 * drazinSpectralIdempotent F := by
    rw [← sq]; exact mul_drazinSpectralIdempotent_pow_eq h (by omega)
  have h1 := drazinSpectralIdempotent_mul_drazinInverse_mul_drazinSpectralIdempotent_eq hE hEF h
  have hprod : (E * drazinSpectralIdempotent F) *
      drazinSpectralIdempotent (E * drazinSpectralIdempotent F) =
      E * drazinSpectralIdempotent E * drazinSpectralIdempotent F := by
    calc (E * drazinSpectralIdempotent F) *
          drazinSpectralIdempotent (E * drazinSpectralIdempotent F)
        = E * drazinSpectralIdempotent F -
            ((E * drazinSpectralIdempotent F) * (E * drazinSpectralIdempotent F)) *
              (drazinInverse E * drazinSpectralIdempotent F) := by
          rw [drazinSpectralIdempotent_def (E * drazinSpectralIdempotent F), hd]
          noncomm_ring
      _ = E * drazinSpectralIdempotent F -
            E ^ 2 * (drazinSpectralIdempotent F * drazinInverse E *
              drazinSpectralIdempotent F) := by
          rw [hsq]; noncomm_ring
      _ = E * drazinSpectralIdempotent E * drazinSpectralIdempotent F := by
          rw [h1, drazinSpectralIdempotent_def E]
          noncomm_ring
  rw [hprod]

end CornerDrazinReduction

end Papers.arxiv_2203_09086
