module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kritzer, Onyekachi Osisiogu, "On a
   reduced digit-by-digit component-by-component construction of lattice point sets",
   arXiv:2211.12237, https://arxiv.org/abs/2211.12237v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12237.TargetEstimate

/-!
# Upper-Bit Averaging and Digit-Wise Quality Function (`arXiv:2211.12237`, Subsect. 3.2 & 4.1)

Formalization of the second half of Subsection 3.2 (Lemma 3 and Definition 2) and the product
representation in Subsection 4.1 of Peter Kritzer and Onyekachi Osisiogu, *"On a reduced
digit-by-digit component-by-component construction of lattice point sets"* (`arXiv:2211.12237`,
`v1`, 2022-11-22), using standard Lean axioms.

## Main declarations

- `tailTermS`, `tailTermS_def`: the `z_bit`-independent remainder term
  `S_{N, v, γ, w}(z)` appearing in Lemma 3.
- `avg_sum`: Lemma 3, expressing the average of `H_{s+1, N, γ, w}` over the
  remaining `m - w s - v` upper bits of coordinate `s`.
- `qualityFunc`, `qualityFunc_def`: Definition 2, the digit-wise quality
  function `h_{s, v, m, γ, w}(x)`.
- `qualityFunc_eq_prod`: product-weight representation of `qualityFunc` from Subsection 4.1.
- `qualityConst`, `avg_totalTargetH_eq_qualityFunc_add_tailTermS`,
  `qualityFunc_le_iff_avg_totalTargetH_le`: bridge showing that minimizing `qualityFunc` over
  the next bit minimizes the upper-bit average of `totalTargetH`.

## Source correspondence

- `arXiv:2211.12237` `\label{avg_sum}` (Lemma 3): `tailTermS` and `avg_sum` (with 0-based
  coordinate `s` corresponding to 1-based `s + 1 ∈ [d*]`).
- `arXiv:2211.12237` `\label{def:h_rv}` (Definition 2): `qualityFunc`.
- `arXiv:2211.12237` Subsection 4.1 (display before `\label{eq:fast-eval-h_sw}`):
  `qualityFunc_eq_prod`.

## Formalization Notes

None in `avg_sum` or `def:h_rv` (routine standing assumptions that previously chosen coordinates
`z_j` for `j < s` and `z_tilde` are odd are made explicit in `avg_sum`, matching Subsection 2.1).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_12237

/-! ### 1. Remainder Term `S_{N, v, γ, w}` and Upper-Bit Averaging -/

/-- The `z_bit`-independent remainder term `S_{N, v, γ, w}(z)` appearing in Lemma 3, indexed
with 0-based coordinate `s` (corresponding to `s + 1` in 1-based
notation). -/
noncomputable def tailTermS (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s v : ℕ) (z : ℕ → ℤ)
    (z_prev : ℤ) : ℝ :=
  (∑ r ∈ Finset.range s,
    ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w r) ∣ k)),
      ∑ u ∈ ((Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅).filter
          (fun u ↦ ⟨r, Nat.lt_succ_self r⟩ ∈ u),
        productWeight γ u *
          ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
            (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) +
  (∑ ℓ ∈ Finset.range (2 ^ w s),
    ∑ t ∈ Finset.Icc 1 (v - 1),
      ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
        ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
            (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
          productWeight γ u *
            (∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
              Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) *
            Real.log ((Real.sin (Real.pi * (z_prev : ℝ) * (k : ℝ) /
              (2 ^ t : ℝ))) ^ 2)⁻¹) +
  (∑ ℓ ∈ Finset.range (2 ^ w s),
    ∑ t ∈ Finset.Icc v (m - w s),
      (((2 : ℝ) ^ (t - v) - 1) / (2 : ℝ) ^ (t - v)) * Real.log 4 *
        ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
          ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
              (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
            productWeight γ u *
              ∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                  ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹)

lemma tailTermS_def (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s v : ℕ) (z : ℕ → ℤ) (z_prev : ℤ) :
    tailTermS m γ w s v z z_prev =
      (∑ r ∈ Finset.range s,
        ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w r) ∣ k)),
          ∑ u ∈ ((Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅).filter
              (fun u ↦ ⟨r, Nat.lt_succ_self r⟩ ∈ u),
            productWeight γ u *
              ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) +
      (∑ ℓ ∈ Finset.range (2 ^ w s),
        ∑ t ∈ Finset.Icc 1 (v - 1),
          ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
            ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
              productWeight γ u *
                (∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                  Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                    ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) *
                Real.log ((Real.sin (Real.pi * (z_prev : ℝ) * (k : ℝ) /
                  (2 ^ t : ℝ))) ^ 2)⁻¹) +
      (∑ ℓ ∈ Finset.range (2 ^ w s),
        ∑ t ∈ Finset.Icc v (m - w s),
          (((2 : ℝ) ^ (t - v) - 1) / (2 : ℝ) ^ (t - v)) * Real.log 4 *
            ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
              ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                  (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
                productWeight γ u *
                  ∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                    Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                      ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) :=
  rfl

private lemma sin_sq_pi_mul_add_int {x : ℝ} (n : ℤ) :
    (Real.sin (Real.pi * (x + (n : ℝ)))) ^ 2 = (Real.sin (Real.pi * x)) ^ 2 := by
  rw [mul_add, mul_comm Real.pi (n : ℝ), Real.sin_add_int_mul_pi, mul_pow]
  rcases Int.even_or_odd n with hn | hn <;> simp [hn.neg_one_zpow]

private lemma sum_Icc_split_at {M : Type*} [AddCommMonoid M] {v p : ℕ}
    (hv1 : 1 ≤ v) (hvp : v ≤ p) (f : ℕ → M) :
    ∑ t ∈ Finset.Icc 1 p, f t =
      (∑ t ∈ Finset.Icc 1 (v - 1), f t) + ∑ t ∈ Finset.Icc v p, f t := by
  have hdisj : Disjoint (Finset.Icc 1 (v - 1)) (Finset.Icc v p) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Finset.mem_Icc] at ht1 ht2
    omega
  have hunion : Finset.Icc 1 p = Finset.Icc 1 (v - 1) ∪ Finset.Icc v p := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_range_pow_add_split {M : Type*} [AddCommMonoid M] (a b : ℕ)
    (f : ℕ → M) :
    ∑ z_bar ∈ Finset.range (2 ^ (a + b)), f z_bar =
      ∑ r ∈ Finset.range (2 ^ a), ∑ q ∈ Finset.range (2 ^ b), f (r + q * 2 ^ a) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 + p.2 * 2 ^ a) ?_ ?_ ?_ ?_).symm
  · rintro ⟨r, q⟩ hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range, pow_add]
    calc r + q * 2 ^ a < 2 ^ a + q * 2 ^ a := Nat.add_lt_add_right hp.1 _
      _ = (q + 1) * 2 ^ a := by ring
      _ ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right (2 ^ a) hp.2
      _ = 2 ^ a * 2 ^ b := mul_comm _ _
  · rintro ⟨r₁, q₁⟩ h₁ ⟨r₂, q₂⟩ h₂ heq
    dsimp only at heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at h₁ h₂
    have hdiv1 : (r₁ + q₁ * 2 ^ a) / 2 ^ a = q₁ := by
      rw [add_comm, mul_comm q₁ (2 ^ a), Nat.mul_add_div (Nat.two_pow_pos a),
        Nat.div_eq_of_lt h₁.1, add_zero]
    have hdiv2 : (r₂ + q₂ * 2 ^ a) / 2 ^ a = q₂ := by
      rw [add_comm, mul_comm q₂ (2 ^ a), Nat.mul_add_div (Nat.two_pow_pos a),
        Nat.div_eq_of_lt h₂.1, add_zero]
    have hq : q₁ = q₂ := by rw [← hdiv1, ← hdiv2, heq]
    subst hq
    have hr : r₁ = r₂ := by omega
    exact Prod.ext hr rfl
  · intro x hx
    rw [Finset.mem_range, pow_add] at hx
    refine ⟨(x % 2 ^ a, x / 2 ^ a), Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (Nat.mod_lt x (Nat.two_pow_pos a)), Finset.mem_range.mpr ?_⟩, ?_⟩
    · exact Nat.div_lt_of_lt_mul hx
    · dsimp only; rw [mul_comm (x / 2 ^ a) (2 ^ a), Nat.mod_add_div]
  · intro _ _; rfl

/-- **Lemma 3**: averaging `H_{s+1, N, γ, w}` over the remaining `m - w s - v`
upper bits of coordinate `s`, where `1 ≤ v ≤ m - w s`, `z_prev` fixes the lower bits
`0, ..., v - 2`, and `z_prev + z_bit * 2 ^ (v - 1)` is odd. -/
theorem avg_sum (m s v : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ} (hv1 : 1 ≤ v) (hv2 : v ≤ m - w s)
    (hw : Monotone w) (hw_lt : w s < m) (z : ℕ → ℤ) (z_prev z_bit : ℤ)
    (hz_tilde : Odd (z_prev + z_bit * (2 : ℤ) ^ (v - 1))) :
    (1 / (2 ^ (m - w s - v) : ℝ)) *
      ∑ z_bar ∈ Finset.range (2 ^ (m - w s - v)),
        totalTargetH m γ w (s + 1)
          (Function.update z s (z_prev + z_bit * (2 : ℤ) ^ (v - 1) +
            (z_bar : ℤ) * (2 : ℤ) ^ v)) =
      (∑ t ∈ Finset.Icc v (m - w s),
        (1 / (2 ^ (t - v) : ℝ)) *
          ∑ ℓ ∈ Finset.range (2 ^ w s),
            ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
              ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                  (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
                productWeight γ u *
                  Real.log ((Real.sin (Real.pi * (k : ℝ) *
                    ((z_prev + z_bit * (2 : ℤ) ^ (v - 1) : ℤ) : ℝ) / (2 ^ v : ℝ))) ^ 2)⁻¹ *
                  ∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                    Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                      ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) +
        tailTermS m γ w s v z z_prev := by
  let z_tilde : ℤ := z_prev + z_bit * (2 : ℤ) ^ (v - 1)
  let sFin : Fin (s + 1) := ⟨s, Nat.lt_succ_self s⟩
  let S_rem := Finset.range (2 ^ (m - w s - v))
  have hs_lt : ∀ j < s + 1, w j < m := fun j hj ↦
    lt_of_le_of_lt (hw (Nat.le_of_lt_succ hj)) hw_lt
  have h2rem_ne : (2 ^ (m - w s - v) : ℝ) ≠ 0 := by positivity
  have havg_const (C : ℝ) :
      (1 / (2 ^ (m - w s - v) : ℝ)) * ∑ _z_bar ∈ Finset.range (2 ^ (m - w s - v)), C = C := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div]
    push_cast
    field_simp [h2rem_ne]
  have hrew (z_bar : ℕ) :
      totalTargetH m γ w (s + 1)
          (Function.update z s (z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v)) =
        (∑ r ∈ Finset.range s,
          ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w r) ∣ k)),
            ∑ u ∈ ((Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅).filter
                (fun u ↦ ⟨r, Nat.lt_succ_self r⟩ ∈ u),
              productWeight γ u *
                ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                  (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) +
        ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
          ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
              (fun u ↦ sFin ∈ u),
            productWeight γ u *
              (∏ j ∈ u.erase sFin,
                Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                  (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) *
              Real.log ((Real.sin (Real.pi * ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
                (k : ℝ) / (2 ^ (m - w s) : ℝ))) ^ 2)⁻¹ := by
    rw [totalTargetH_eq_sum_lt m γ hw hs_lt, Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : j.1 ≠ s := by omega
      rw [Function.update_of_ne hne]
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
      have hs_mem : sFin ∈ u := (Finset.mem_filter.mp hu).2
      rw [← Finset.mul_prod_erase u _ hs_mem]
      have hself : Function.update z s (z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v) sFin.1 =
          z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v := Function.update_self s _ z
      have hothers :
          ∏ j ∈ u.erase sFin,
            Real.log ((Real.sin (Real.pi *
              (Function.update z s (z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v) j.1 : ℝ) *
              (k : ℝ) / (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹ =
          ∏ j ∈ u.erase sFin,
            Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
              (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹ := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : j.1 ≠ s := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        rw [Function.update_of_ne hne]
      rw [hself, hothers]
      ring
  have hrew' (z_bar : ℕ) :
      totalTargetH m γ w (s + 1)
          (Function.update z s (z_prev + z_bit * (2 : ℤ) ^ (v - 1) +
            (z_bar : ℤ) * (2 : ℤ) ^ v)) =
        (∑ r ∈ Finset.range s,
          ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w r) ∣ k)),
            ∑ u ∈ ((Finset.univ : Finset (Fin (r + 1))).powerset.erase ∅).filter
                (fun u ↦ ⟨r, Nat.lt_succ_self r⟩ ∈ u),
              productWeight γ u *
                ∏ j ∈ u, Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                  (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) +
        ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
          ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
              (fun u ↦ sFin ∈ u),
            productWeight γ u *
              (∏ j ∈ u.erase sFin,
                Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                  (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) *
              Real.log ((Real.sin (Real.pi * ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
                (k : ℝ) / (2 ^ (m - w s) : ℝ))) ^ 2)⁻¹ := hrew z_bar
  simp_rw [hrew', Finset.sum_add_distrib, mul_add]
  rw [havg_const]
  let innerDyadic (z_bar : ℕ) (q : ℝ) : ℝ :=
    ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter (fun u ↦ sFin ∈ u),
      productWeight γ u *
        (∏ j ∈ u.erase sFin,
          Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * q *
            ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) *
        Real.log ((Real.sin (Real.pi *
          ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) * q)) ^ 2)⁻¹
  have hblock_rw (z_bar : ℕ) :
      (∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ ¬ (2 ^ (m - w s) ∣ k)),
        ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter (fun u ↦ sFin ∈ u),
          productWeight γ u *
            (∏ j ∈ u.erase sFin,
              Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) *
            Real.log ((Real.sin (Real.pi * ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
              (k : ℝ) / (2 ^ (m - w s) : ℝ))) ^ 2)⁻¹) =
      ∑ ℓ ∈ Finset.range (2 ^ w s),
        ∑ t ∈ Finset.Icc 1 (m - w s),
          ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
            innerDyadic z_bar ((k : ℝ) / (2 ^ t : ℝ)) := by
    rw [← sum_range_blocks_eq_sum_filter_not_dvd hw_lt.le]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have h2mws_ne : (2 ^ (m - w s) : ℝ) ≠ 0 := by positivity
    have hmatch :
        ∑ k ∈ Finset.Icc (ℓ * 2 ^ (m - w s) + 1) ((ℓ + 1) * 2 ^ (m - w s) - 1),
          ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter (fun u ↦ sFin ∈ u),
            productWeight γ u *
              (∏ j ∈ u.erase sFin,
                Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * (k : ℝ) /
                  (2 ^ (m - w j.1) : ℝ))) ^ 2)⁻¹) *
              Real.log ((Real.sin (Real.pi * ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
                (k : ℝ) / (2 ^ (m - w s) : ℝ))) ^ 2)⁻¹ =
        ∑ k ∈ Finset.Icc (ℓ * 2 ^ (m - w s) + 1) ((ℓ + 1) * 2 ^ (m - w s) - 1),
          innerDyadic z_bar ((k : ℝ) / (2 ^ (m - w s) : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      · congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 3
        field_simp [h2mws_ne]
      · congr 4
        ring
    rw [hmatch, QMC.sum_Icc_dyadic_block_eq_sum_odd (innerDyadic z_bar) ℓ (m - w s)]
  simp_rw [hblock_rw]
  have hswap1 :
      (1 / (2 ^ (m - w s - v) : ℝ)) *
        ∑ z_bar ∈ S_rem, ∑ ℓ ∈ Finset.range (2 ^ w s),
          ∑ t ∈ Finset.Icc 1 (m - w s),
            ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
              innerDyadic z_bar ((k : ℝ) / (2 ^ t : ℝ)) =
      ∑ ℓ ∈ Finset.range (2 ^ w s),
        ∑ t ∈ Finset.Icc 1 (m - w s),
          ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
            ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                (fun u ↦ sFin ∈ u),
              productWeight γ u *
                (∏ j ∈ u.erase sFin,
                  Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                    ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) *
                ((1 / (2 ^ (m - w s - v) : ℝ)) * ∑ z_bar ∈ S_rem,
                  Real.log ((Real.sin (Real.pi *
                    ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
                    ((k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [innerDyadic]
    conv_lhs => arg 2; ext z_bar; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_congr rfl fun z_bar _ ↦ ?_
    ring
  rw [hswap1]
  have hlow (t : ℕ) (ht : t ∈ Finset.Icc 1 (v - 1)) (k : ℕ) :
      (1 / (2 ^ (m - w s - v) : ℝ)) * ∑ z_bar ∈ S_rem,
        Real.log ((Real.sin (Real.pi *
          ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹ =
        Real.log ((Real.sin (Real.pi * (z_prev : ℝ) * (k : ℝ) / (2 ^ t : ℝ))) ^ 2)⁻¹ := by
    rw [Finset.mem_Icc] at ht
    have hshift (z_bar : ℕ) :
        (Real.sin (Real.pi * ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
          ((k : ℝ) / (2 ^ t : ℝ)))) ^ 2 =
          (Real.sin (Real.pi * (z_prev : ℝ) * (k : ℝ) / (2 ^ t : ℝ))) ^ 2 := by
      let n : ℤ := (z_bit * (2 : ℤ) ^ (v - 1 - t) + (z_bar : ℤ) * (2 : ℤ) ^ (v - t)) * (k : ℤ)
      have h2t_ne : (2 ^ t : ℝ) ≠ 0 := by positivity
      have hv1_pow : (2 : ℝ) ^ (v - 1) = (2 : ℝ) ^ (v - 1 - t) * (2 : ℝ) ^ t := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hv_pow : (2 : ℝ) ^ v = (2 : ℝ) ^ (v - t) * (2 : ℝ) ^ t := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have harg :
          Real.pi * ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) =
            Real.pi * (((z_prev : ℝ) * (k : ℝ) / (2 ^ t : ℝ)) + (n : ℝ)) := by
        simp only [z_tilde, n]
        push_cast
        rw [hv1_pow, hv_pow]
        field_simp [h2t_ne]
        ring
      rw [harg, sin_sq_pi_mul_add_int]
      congr 2; ring
    dsimp only [S_rem]
    simp_rw [hshift]
    exact havg_const _
  have hhigh (t : ℕ) (ht : t ∈ Finset.Icc v (m - w s)) {k : ℕ} (hk_odd : Odd k) :
      (1 / (2 ^ (m - w s - v) : ℝ)) * ∑ z_bar ∈ S_rem,
        Real.log ((Real.sin (Real.pi *
          ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹ =
        (((2 : ℝ) ^ (t - v) - 1) / (2 : ℝ) ^ (t - v)) * Real.log 4 +
          (1 / (2 ^ (t - v) : ℝ)) *
            Real.log ((Real.sin (Real.pi * (k : ℝ) * (z_tilde : ℝ) / (2 ^ v : ℝ))) ^ 2)⁻¹ := by
    rw [Finset.mem_Icc] at ht
    have hms_eq : m - w s - v = (t - v) + (m - w s - t) := by omega
    have havg_eq :
        (1 / (2 ^ (m - w s - v) : ℝ)) * ∑ z_bar ∈ S_rem,
          Real.log ((Real.sin (Real.pi *
            ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
            ((k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹ =
          (1 / (2 ^ (t - v) : ℝ)) * ∑ r ∈ Finset.range (2 ^ (t - v)),
            Real.log ((Real.sin (Real.pi *
              (((z_tilde : ℝ) + (r : ℝ) * (2 ^ v : ℝ)) * (k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹ := by
      dsimp only [S_rem]
      rw [hms_eq, sum_range_pow_add_split]
      have hterm_per (r q : ℕ) :
          Real.log ((Real.sin (Real.pi *
            ((z_tilde + ((r + q * 2 ^ (t - v) : ℕ) : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
            ((k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹ =
          Real.log ((Real.sin (Real.pi *
            (((z_tilde : ℝ) + (r : ℝ) * (2 ^ v : ℝ)) * (k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹ := by
        congr 2
        have h2t_ne : (2 ^ t : ℝ) ≠ 0 := by positivity
        have htv : (2 : ℝ) ^ (t - v) * (2 : ℝ) ^ v = (2 : ℝ) ^ t := by
          rw [← pow_add, Nat.sub_add_cancel ht.1]
        have harg :
            Real.pi * ((z_tilde + ((r + q * 2 ^ (t - v) : ℕ) : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
              ((k : ℝ) / (2 ^ t : ℝ)) =
              Real.pi * ((((z_tilde : ℝ) + (r : ℝ) * (2 ^ v : ℝ)) * (k : ℝ) / (2 ^ t : ℝ)) +
                ((q * k : ℕ) : ℝ)) := by
          push_cast
          rw [add_mul, mul_assoc (q : ℝ) ((2 : ℝ) ^ (t - v)) ((2 : ℝ) ^ v), htv]
          field_simp [h2t_ne]
          ring
        rw [harg]
        simpa using sin_sq_pi_mul_add_int ((q * k : ℕ) : ℤ)
      simp_rw [hterm_per, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      set S_sum : ℝ := ∑ r ∈ Finset.range (2 ^ (t - v)),
        Real.log ((Real.sin (Real.pi *
          (((z_tilde : ℝ) + (r : ℝ) * (2 ^ v : ℝ)) * (k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹
      have h2m_ne : (2 ^ (m - w s - t) : ℝ) ≠ 0 := by positivity
      have h2tv_ne : (2 ^ (t - v) : ℝ) ≠ 0 := by positivity
      have hpow_mul : (2 ^ (t - v + (m - w s - t)) : ℝ) =
          (2 ^ (t - v) : ℝ) * (2 ^ (m - w s - t) : ℝ) := by
        rw [pow_add]
      rw [hpow_mul]
      push_cast
      field_simp [h2m_ne, h2tv_ne]
    rw [havg_eq]
    have hk_int : Odd (k : ℤ) := by
      rcases hk_odd with ⟨q, rfl⟩
      exact ⟨q, by push_cast; ring⟩
    have hdy := QMC.sum_range_log_inv_sin_sq_dyadic hv1 ht.1 hz_tilde hk_int
    simp only [Int.cast_natCast] at hdy
    change ∑ z_bar ∈ Finset.range (2 ^ (t - v)),
        Real.log ((Real.sin (Real.pi *
          (((z_tilde : ℝ) + (z_bar : ℝ) * (2 ^ v : ℝ)) * (k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹ =
      ((2 ^ (t - v) : ℝ) - 1) * Real.log 4 +
        Real.log ((Real.sin (Real.pi * ((z_tilde : ℝ) * (k : ℝ) / (2 ^ v : ℝ)))) ^ 2)⁻¹ at hdy
    rw [hdy, mul_add]
    have h2tv_ne : (2 ^ (t - v) : ℝ) ≠ 0 := by positivity
    have hdiv :
        (1 / (2 ^ (t - v) : ℝ)) * (((2 ^ (t - v) : ℝ) - 1) * Real.log 4) =
          (((2 : ℝ) ^ (t - v) - 1) / (2 : ℝ) ^ (t - v)) * Real.log 4 := by
      field_simp [h2tv_ne]
    rw [hdiv, show Real.pi * ((z_tilde : ℝ) * (k : ℝ) / (2 ^ v : ℝ)) =
      Real.pi * (k : ℝ) * (z_tilde : ℝ) / (2 ^ v : ℝ) by ring]
  have hsplit_t (ℓ : ℕ) :
      (∑ t ∈ Finset.Icc 1 (m - w s),
        ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
          ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
              (fun u ↦ sFin ∈ u),
            productWeight γ u *
              (∏ j ∈ u.erase sFin,
                Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                  ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) *
              ((1 / (2 ^ (m - w s - v) : ℝ)) * ∑ z_bar ∈ S_rem,
                Real.log ((Real.sin (Real.pi *
                  ((z_tilde + (z_bar : ℤ) * (2 : ℤ) ^ v : ℤ) : ℝ) *
                  ((k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹)) =
      (∑ t ∈ Finset.Icc 1 (v - 1),
        ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
          ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
              (fun u ↦ sFin ∈ u),
            productWeight γ u *
              (∏ j ∈ u.erase sFin,
                Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                  ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) *
              Real.log ((Real.sin (Real.pi * (z_prev : ℝ) * (k : ℝ) /
                (2 ^ t : ℝ))) ^ 2)⁻¹) +
      (∑ t ∈ Finset.Icc v (m - w s),
        (((2 : ℝ) ^ (t - v) - 1) / (2 : ℝ) ^ (t - v)) * Real.log 4 *
          ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
            ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                (fun u ↦ sFin ∈ u),
              productWeight γ u *
                ∏ j ∈ u.erase sFin,
                  Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                    ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) +
      (∑ t ∈ Finset.Icc v (m - w s),
        (1 / (2 ^ (t - v) : ℝ)) *
          ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
            ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                (fun u ↦ sFin ∈ u),
              productWeight γ u *
                Real.log ((Real.sin (Real.pi * (k : ℝ) * (z_tilde : ℝ) / (2 ^ v : ℝ))) ^ 2)⁻¹ *
                ∏ j ∈ u.erase sFin,
                  Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                    ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) := by
    rw [sum_Icc_split_at hv1 (by omega : v ≤ m - w s), add_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hlow t ht k]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hhigh t ht (Finset.mem_filter.mp hk).2]
      ring
  simp_rw [hsplit_t, Finset.sum_add_distrib]
  rw [tailTermS_def]
  have hmain_swap :
      (∑ ℓ ∈ Finset.range (2 ^ w s),
        ∑ t ∈ Finset.Icc v (m - w s),
          (1 / (2 ^ (t - v) : ℝ)) *
            ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
              ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                  (fun u ↦ sFin ∈ u),
                productWeight γ u *
                  Real.log ((Real.sin (Real.pi * (k : ℝ) * (z_tilde : ℝ) / (2 ^ v : ℝ))) ^ 2)⁻¹ *
                  ∏ j ∈ u.erase sFin,
                    Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                      ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) =
      ∑ t ∈ Finset.Icc v (m - w s),
        (1 / (2 ^ (t - v) : ℝ)) *
          ∑ ℓ ∈ Finset.range (2 ^ w s),
            ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
              ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                  (fun u ↦ sFin ∈ u),
                productWeight γ u *
                  Real.log ((Real.sin (Real.pi * (k : ℝ) * (z_tilde : ℝ) / (2 ^ v : ℝ))) ^ 2)⁻¹ *
                  ∏ j ∈ u.erase sFin,
                    Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                      ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hmain_swap]
  simp only [sFin, z_tilde]
  ring

/-! ### 2. Digit-Wise Quality Function `h_{s, v, m, γ, w}` -/

/-- Digit-wise quality function `h_{s, v, m, γ, w}(x)` (`\label{def:h_rv}`, Definition 2),
with 0-based coordinate `s` (corresponding to `s + 1 ∈ [d*]`) and `1 ≤ v ≤ m - w s`. -/
noncomputable def qualityFunc (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s v : ℕ)
    (z : ℕ → ℤ) (x : ℤ) : ℝ :=
  ∑ t ∈ Finset.Icc v (m - w s),
    (1 / (2 ^ (t - v) : ℝ)) *
      ∑ ℓ ∈ Finset.range (2 ^ w s),
        ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
          ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
              (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
            productWeight γ (u.erase ⟨s, Nat.lt_succ_self s⟩) *
              (∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                  ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) *
              (1 + γ s * Real.log ((Real.sin (Real.pi * (k : ℝ) * (x : ℝ) /
                (2 ^ v : ℝ))) ^ 2)⁻¹)

lemma qualityFunc_def (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s v : ℕ) (z : ℕ → ℤ) (x : ℤ) :
    qualityFunc m γ w s v z x =
      ∑ t ∈ Finset.Icc v (m - w s),
        (1 / (2 ^ (t - v) : ℝ)) *
          ∑ ℓ ∈ Finset.range (2 ^ w s),
            ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
              ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                  (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
                productWeight γ (u.erase ⟨s, Nat.lt_succ_self s⟩) *
                  (∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                    Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                      ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) *
                  (1 + γ s * Real.log ((Real.sin (Real.pi * (k : ℝ) * (x : ℝ) /
                    (2 ^ v : ℝ))) ^ 2)⁻¹) :=
  rfl

private lemma sum_subset_contains_eq_prod_one_add {s : ℕ} (γ : ℕ → ℝ) (A : ℕ → ℝ) :
    (∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
        (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
      productWeight γ (u.erase ⟨s, Nat.lt_succ_self s⟩) *
        ∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩, A j.1) =
      ∏ j : Fin s, (1 + γ j.1 * A j.1) := by
  let sFin : Fin (s + 1) := ⟨s, Nat.lt_succ_self s⟩
  let f : Fin s → ℝ := fun j ↦ γ j.1 * A j.1
  have hprod : ∏ j : Fin s, (1 + f j) =
      ∑ u' ∈ (Finset.univ : Finset (Fin s)).powerset, ∏ j ∈ u', f j := by
    rw [Finset.prod_one_add]
  rw [hprod]
  have hnot_mem (u' : Finset (Fin s)) : sFin ∉ u'.map Fin.castSuccEmb := by
    simp only [sFin, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _ hx
    exact Nat.ne_of_lt x.2 (congrArg Fin.val hx)
  refine (Finset.sum_bij (fun (u' : Finset (Fin s)) _ ↦
      insert sFin (u'.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_).symm
  · intro u' _
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨Finset.insert_ne_empty _ _, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩,
      Finset.mem_insert_self _ _⟩
  · intro u₁ _ u₂ _ heq
    have hmap : u₁.map Fin.castSuccEmb = u₂.map Fin.castSuccEmb := by
      have h1 := congrArg (fun S : Finset (Fin (s + 1)) ↦ S.erase sFin) heq
      simpa [Finset.erase_insert (hnot_mem u₁), Finset.erase_insert (hnot_mem u₂)] using h1
    exact Finset.map_injective Fin.castSuccEmb hmap
  · intro u hu
    rw [Finset.mem_filter] at hu
    have hs_mem : sFin ∈ u := hu.2
    let u' : Finset (Fin s) :=
      (u.erase sFin).attach.image fun j ↦ ⟨j.1.1, by
        have hlt : j.1.1 < s + 1 := j.1.2
        have hne : j.1.1 ≠ s := fun h ↦ (Finset.mem_erase.mp j.2).1 (Fin.ext h)
        omega⟩
    refine ⟨u', Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    ext ⟨j, hj⟩
    simp only [u', Finset.mem_insert, Finset.mem_map, Finset.mem_image, Finset.mem_attach,
      Fin.castSuccEmb_apply, true_and]
    constructor
    · rintro (hjs | ⟨a, ⟨b, rfl⟩, hab⟩)
      · have : (⟨j, hj⟩ : Fin (s + 1)) = sFin := hjs
        simpa [this] using hs_mem
      · have hne : b.1.1 ≠ s := fun h ↦ (Finset.mem_erase.mp b.2).1 (Fin.ext h)
        have hlt : b.1.1 < s + 1 := b.1.2
        have heq : (⟨b.1.1, by omega⟩ : Fin s).castSucc = ⟨j, hj⟩ := hab
        have hval : b.1 = ⟨j, hj⟩ := by ext; exact congrArg Fin.val heq
        exact hval ▸ Finset.mem_of_mem_erase b.2
    · intro hju
      by_cases hjs : j = s
      · left; ext; exact hjs
      · right
        have hne : (⟨j, hj⟩ : Fin (s + 1)) ≠ sFin := fun h ↦ hjs (congrArg Fin.val h)
        have hj_er : (⟨j, hj⟩ : Fin (s + 1)) ∈ u.erase sFin := Finset.mem_erase.mpr ⟨hne, hju⟩
        exact ⟨⟨j, by omega⟩, ⟨⟨⟨j, hj⟩, hj_er⟩, rfl⟩, by ext; rfl⟩
  · intro u' _
    have her : (insert sFin (u'.map Fin.castSuccEmb)).erase sFin = u'.map Fin.castSuccEmb :=
      Finset.erase_insert (hnot_mem u')
    have hpw : productWeight γ (u'.map Fin.castSuccEmb) = productWeight γ u' := by
      rw [productWeight_def, productWeight_def, Finset.prod_map]
      rfl
    have hA : (∏ j ∈ u'.map Fin.castSuccEmb, A j.1) = ∏ j ∈ u', A j.1 := by
      rw [Finset.prod_map]; rfl
    rw [her, hpw, hA, productWeight_def, ← Finset.prod_mul_distrib]

/-- Product-weight representation of `qualityFunc` (`arXiv:2211.12237`, Subsection 4.1). -/
theorem qualityFunc_eq_prod (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s v : ℕ) (z : ℕ → ℤ) (x : ℤ) :
    qualityFunc m γ w s v z x =
      ∑ t ∈ Finset.Icc v (m - w s),
        (1 / (2 ^ (t - v) : ℝ)) *
          ∑ ℓ ∈ Finset.range (2 ^ w s),
            ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
              (1 + γ s * Real.log ((Real.sin (Real.pi * (k : ℝ) * (x : ℝ) /
                  (2 ^ v : ℝ))) ^ 2)⁻¹) *
                ∏ j : Fin s, (1 + γ j.1 * Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) *
                  ((k : ℝ) / (2 ^ t : ℝ)) *
                  ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹) := by
  rw [qualityFunc_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  exact sum_subset_contains_eq_prod_one_add γ fun j ↦
    Real.log ((Real.sin (Real.pi * (z j : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
      ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j) : ℝ)))) ^ 2)⁻¹

/-- Congruence in prior coordinates: `qualityFunc m γ w s v z x` depends only on `z j` for
`j < s`. -/
lemma qualityFunc_congr_lt (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s v : ℕ) {z₁ z₂ : ℕ → ℤ}
    (hz : ∀ j < s, z₁ j = z₂ j) (x : ℤ) :
    qualityFunc m γ w s v z₁ x = qualityFunc m γ w s v z₂ x := by
  rw [qualityFunc_eq_prod, qualityFunc_eq_prod]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [hz j.1 j.2]

/-- Constant term subtracted when passing from `avg_sum` to `qualityFunc`. -/
noncomputable def qualityConst (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s v : ℕ) (z : ℕ → ℤ) : ℝ :=
  ∑ t ∈ Finset.Icc v (m - w s),
    (1 / (2 ^ (t - v) : ℝ)) *
      ∑ ℓ ∈ Finset.range (2 ^ w s),
        ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
          ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
              (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
            productWeight γ (u.erase ⟨s, Nat.lt_succ_self s⟩) *
              ∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                  ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹

lemma qualityConst_def (m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (s v : ℕ) (z : ℕ → ℤ) :
    qualityConst m γ w s v z =
      ∑ t ∈ Finset.Icc v (m - w s),
        (1 / (2 ^ (t - v) : ℝ)) *
          ∑ ℓ ∈ Finset.range (2 ^ w s),
            ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
              ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                  (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
                productWeight γ (u.erase ⟨s, Nat.lt_succ_self s⟩) *
                  ∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                    Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                      ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹ :=
  rfl

/-- Bridge connecting `avg_sum` and `qualityFunc`: for `1 ≤ v ≤ m - w s`,
the upper-bit average of `totalTargetH m γ w (s + 1)` equals
`qualityFunc m γ w s v z z_tilde - qualityConst m γ w s v z + tailTermS m γ w s v z z_prev`. -/
theorem avg_totalTargetH_eq_qualityFunc_add_tailTermS (m s v : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ}
    (hv1 : 1 ≤ v) (hv2 : v ≤ m - w s) (hw : Monotone w) (hw_lt : w s < m)
    (z : ℕ → ℤ) (z_prev z_bit : ℤ)
    (hz_tilde : Odd (z_prev + z_bit * (2 : ℤ) ^ (v - 1))) :
    (1 / (2 ^ (m - w s - v) : ℝ)) *
      ∑ z_bar ∈ Finset.range (2 ^ (m - w s - v)),
        totalTargetH m γ w (s + 1)
          (Function.update z s (z_prev + z_bit * (2 : ℤ) ^ (v - 1) +
            (z_bar : ℤ) * (2 : ℤ) ^ v)) =
      qualityFunc m γ w s v z (z_prev + z_bit * (2 : ℤ) ^ (v - 1)) -
        qualityConst m γ w s v z + tailTermS m γ w s v z z_prev := by
  rw [avg_sum m s v γ hv1 hv2 hw hw_lt z z_prev z_bit hz_tilde]
  have hsplit :
      qualityFunc m γ w s v z (z_prev + z_bit * (2 : ℤ) ^ (v - 1)) =
        qualityConst m γ w s v z +
          ∑ t ∈ Finset.Icc v (m - w s),
            (1 / (2 ^ (t - v) : ℝ)) *
              ∑ ℓ ∈ Finset.range (2 ^ w s),
                ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
                  ∑ u ∈ ((Finset.univ : Finset (Fin (s + 1))).powerset.erase ∅).filter
                      (fun u ↦ ⟨s, Nat.lt_succ_self s⟩ ∈ u),
                    productWeight γ u *
                      Real.log ((Real.sin (Real.pi * (k : ℝ) *
                        ((z_prev + z_bit * (2 : ℤ) ^ (v - 1) : ℤ) : ℝ) / (2 ^ v : ℝ))) ^ 2)⁻¹ *
                      ∏ j ∈ u.erase ⟨s, Nat.lt_succ_self s⟩,
                        Real.log ((Real.sin (Real.pi * (z j.1 : ℝ) * ((k : ℝ) / (2 ^ t : ℝ)) *
                          ((2 ^ (m - w s) : ℝ) / (2 ^ (m - w j.1) : ℝ)))) ^ 2)⁻¹ := by
    rw [qualityFunc_def, qualityConst_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hs_mem : ⟨s, Nat.lt_succ_self s⟩ ∈ u := (Finset.mem_filter.mp hu).2
    have hpw :
        productWeight γ u = productWeight γ (u.erase ⟨s, Nat.lt_succ_self s⟩) * γ s := by
      rw [productWeight_def, productWeight_def, ← Finset.mul_prod_erase u _ hs_mem]
      ring
    rw [hpw]
    ring
  linarith [hsplit]

/-- Minimizing `qualityFunc m γ w s v z` over `z_bit ∈ {0, 1}` is equivalent to minimizing the
upper-bit average of `totalTargetH m γ w (s + 1)`. -/
theorem qualityFunc_le_iff_avg_totalTargetH_le (m s v : ℕ) (γ : ℕ → ℝ) {w : ℕ → ℕ}
    (hv1 : 1 ≤ v) (hv2 : v ≤ m - w s) (hw : Monotone w) (hw_lt : w s < m)
    (z : ℕ → ℤ) (z_prev a b : ℤ)
    (ha : Odd (z_prev + a * (2 : ℤ) ^ (v - 1)))
    (hb : Odd (z_prev + b * (2 : ℤ) ^ (v - 1))) :
    qualityFunc m γ w s v z (z_prev + a * (2 : ℤ) ^ (v - 1)) ≤
        qualityFunc m γ w s v z (z_prev + b * (2 : ℤ) ^ (v - 1)) ↔
      (1 / (2 ^ (m - w s - v) : ℝ)) *
          ∑ z_bar ∈ Finset.range (2 ^ (m - w s - v)),
            totalTargetH m γ w (s + 1)
              (Function.update z s (z_prev + a * (2 : ℤ) ^ (v - 1) +
                (z_bar : ℤ) * (2 : ℤ) ^ v)) ≤
        (1 / (2 ^ (m - w s - v) : ℝ)) *
          ∑ z_bar ∈ Finset.range (2 ^ (m - w s - v)),
            totalTargetH m γ w (s + 1)
              (Function.update z s (z_prev + b * (2 : ℤ) ^ (v - 1) +
                (z_bar : ℤ) * (2 : ℤ) ^ v)) := by
  rw [avg_totalTargetH_eq_qualityFunc_add_tailTermS m s v γ hv1 hv2 hw hw_lt z z_prev a ha,
    avg_totalTargetH_eq_qualityFunc_add_tailTermS m s v γ hv1 hv2 hw hw_lt z z_prev b hb]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2211_12237
