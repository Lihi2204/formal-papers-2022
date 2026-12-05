module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "On the Almkvist-Meurman
   theorem for Bernoulli polynomials", arXiv:2207.11326, https://arxiv.org/abs/2207.11326.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.RingTheory.HurwitzSeries.Basic

/-!
# Formal Hurwitz Series and Exponential Geometric Quotients

This module develops formal Hurwitz power series (`IsHurwitzSeries`) in `ℚ⟦X⟧` and the exponential
geometric quotients used throughout `main.tex` (Sections 1 and 3):
* canonical-carrier bridge identifying `IsHurwitzSeries` with the image of `HurwitzSeries ℤ`
  under `HurwitzSeries.toPowerSeriesEquiv`;
* subring closure (`add`, `neg`, `sub`, `zsmul`, `nsmul`, `sum`, `mul`, `pow`), formal derivatives,
  divided powers $f^k / k!$ for series with constant term $0$, and multiplicative inverses $f^{-1}$
  for series with constant term $1$;
* Hurwitz integrality of $\exp(m X)$ and Stirling generating series $(e^X - 1)^k / k!$;
* signed exponential geometric quotients $(e^{hX} - 1) / (e^X - 1)$ (`expQuotInt`) and signed
  alternating exponential quotients $(e^{rX} - (-1)^r) / (e^X + 1)$ (`altExpQuotInt`).

## Main declarations

- `IsHurwitzSeries`, `isHurwitzSeries_toPowerSeriesEquiv_map_int`,
  `isHurwitzSeries_iff_mem_range_hurwitzSeries`:
  definition of Hurwitz series in `ℚ⟦X⟧` and canonical-carrier bridge with `HurwitzSeries ℤ`
- `IsHurwitzSeries.add`, `IsHurwitzSeries.mul`,
  `IsHurwitzSeries.pow_div_factorial`, `IsHurwitzSeries.inv_of_constantCoeff_one`:
  ring operations, divided powers, and unit-constant-term inverses for Hurwitz series
- `isHurwitzSeries_exp`, `isHurwitzSeries_rescale_exp_int`, `isHurwitzSeries_stirlingSecondPow`:
  Hurwitz integrality of exponential and Stirling generating series
- `expGeomPos`, `expQuotInt`, `expQuotInt_mul_exp_sub_one`, `isHurwitzSeries_expQuotInt`:
  exponential geometric sums and signed quotients $(e^{hX} - 1) / (e^X - 1)$
- `altExpGeomPos`, `altExpQuotInt`, `altExpQuotInt_mul_exp_add_one`,
  `isHurwitzSeries_altExpQuotInt`, `constantCoeff_altExpQuotInt_of_odd`:
  alternating exponential geometric sums and signed quotients $(e^{rX} - (-1)^r) / (e^X + 1)$

## Source correspondence

- `main.tex`, Section 1 (, lines 125–162):
  `IsHurwitzSeries`, `IsHurwitzSeries.add`, `IsHurwitzSeries.mul`,
  `IsHurwitzSeries.pow_div_factorial`, `isHurwitzSeries_stirlingSecondPow`, `expGeomPos`,
  `expQuotInt`, `isHurwitzSeries_expQuotInt`
- `main.tex`, Section 3 (lines 424–445):
  `IsHurwitzSeries.inv_of_constantCoeff_one`, `altExpGeomPos`, `altExpQuotInt`,
  `isHurwitzSeries_altExpQuotInt`, `constantCoeff_altExpQuotInt_of_odd`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11326

open Finset PowerSeries

/-! ### Hurwitz power series over `ℚ` -/

/-- A formal power series
$f(X) = \sum_{n=0}^\infty r_n \frac{X^n}{n!} \in \mathbb{Q}\llbracket X \rrbracket$ is a
*Hurwitz series* if $r_n = n! [X^n] f(X) \in \mathbb{Z}$ for every $n \in \mathbb{N}$. -/
def IsHurwitzSeries (f : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n f * (n.factorial : ℚ) = (z : ℚ)

/-- Definitional characterization of `IsHurwitzSeries`. -/
theorem isHurwitzSeries_def (f : PowerSeries ℚ) :
    IsHurwitzSeries f ↔ ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n f * (n.factorial : ℚ) = (z : ℚ) :=
  Iff.rfl

/-- An exponential generating series $\sum_{n=0}^\infty a_n \frac{X^n}{n!}$ with integer sequence
$a : \mathbb{N} \to \mathbb{Z}$ is a Hurwitz series. -/
theorem isHurwitzSeries_mk_div_factorial (a : ℕ → ℤ) :
    IsHurwitzSeries (PowerSeries.mk fun n ↦ (a n : ℚ) / (n.factorial : ℚ)) := by
  intro n
  refine ⟨a n, ?_⟩
  rw [PowerSeries.coeff_mk, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Every integer Hurwitz series in `HurwitzSeries ℤ` maps under `HurwitzSeries.toPowerSeriesEquiv`
to a Hurwitz power series in `ℚ⟦X⟧`. -/
theorem isHurwitzSeries_toPowerSeriesEquiv_map_int (a : HurwitzSeries ℤ) :
    IsHurwitzSeries
      (HurwitzSeries.toPowerSeriesEquiv (HurwitzSeries.map (Int.castRingHom ℚ) a)) := by
  intro n
  refine ⟨a.coeff n, ?_⟩
  rw [HurwitzSeries.coeff_toPowerSeriesEquiv, HurwitzSeries.coeff_map,
    Algebra.algebraMap_self, RingHom.id_apply, mul_comm,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  rfl

/-- A formal power series $f \in \mathbb{Q}\llbracket X \rrbracket$ is a Hurwitz series if and
only if it lies in the range of the canonical ring `HurwitzSeries ℤ` under
`HurwitzSeries.toPowerSeriesEquiv`. -/
theorem isHurwitzSeries_iff_mem_range_hurwitzSeries (f : PowerSeries ℚ) :
    IsHurwitzSeries f ↔
      f ∈ Set.range
        (HurwitzSeries.toPowerSeriesEquiv.toRingHom.comp
          (HurwitzSeries.map (Int.castRingHom ℚ))) := by
  constructor
  · intro hf
    choose z hz using hf
    refine ⟨HurwitzSeries.mk z, ?_⟩
    ext n
    change PowerSeries.coeff n
      (HurwitzSeries.toPowerSeriesEquiv
        (HurwitzSeries.map (Int.castRingHom ℚ) (HurwitzSeries.mk z))) =
      PowerSeries.coeff n f
    rw [HurwitzSeries.coeff_toPowerSeriesEquiv, HurwitzSeries.coeff_map, HurwitzSeries.coeff_mk,
      Algebra.algebraMap_self, RingHom.id_apply]
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hz' : (Int.castRingHom ℚ) (z n) = PowerSeries.coeff n f * (n.factorial : ℚ) :=
      (hz n).symm
    rw [hz', mul_comm, mul_inv_cancel_right₀ hfac]
  · rintro ⟨a, rfl⟩
    exact isHurwitzSeries_toPowerSeriesEquiv_map_int a

/-- The zero power series is a Hurwitz series. -/
theorem isHurwitzSeries_zero : IsHurwitzSeries 0 := fun _ ↦ ⟨0, by simp⟩

/-- The multiplicative identity $1 \in \mathbb{Q}\llbracket X \rrbracket$ is a Hurwitz series. -/
theorem isHurwitzSeries_one : IsHurwitzSeries 1 := by
  intro n
  cases n with
  | zero => exact ⟨1, by simp⟩
  | succ n => exact ⟨0, by simp⟩

/-- Any integer constant series $C(z)$ is a Hurwitz series. -/
theorem isHurwitzSeries_C_int (z : ℤ) : IsHurwitzSeries (PowerSeries.C (z : ℚ)) := by
  intro n
  cases n with
  | zero => exact ⟨z, by simp⟩
  | succ n =>
    refine ⟨0, ?_⟩
    rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n), zero_mul, Int.cast_zero]

/-- The indeterminate $X \in \mathbb{Q}\llbracket X \rrbracket$ is a Hurwitz series. -/
theorem isHurwitzSeries_X : IsHurwitzSeries PowerSeries.X := by
  intro n
  rcases eq_or_ne n 1 with rfl | hn
  · exact ⟨1, by simp⟩
  · refine ⟨0, ?_⟩
    rw [PowerSeries.coeff_X, ite_eq_right hn, zero_mul, Int.cast_zero]

/-- Hurwitz series are closed under addition. -/
theorem IsHurwitzSeries.add {f g : PowerSeries ℚ} (hf : IsHurwitzSeries f)
    (hg : IsHurwitzSeries g) : IsHurwitzSeries (f + g) := by
  intro n
  rcases hf n with ⟨a, ha⟩
  rcases hg n with ⟨b, hb⟩
  refine ⟨a + b, ?_⟩
  rw [map_add, add_mul, ha, hb, Int.cast_add]

/-- Hurwitz series are closed under negation. -/
theorem IsHurwitzSeries.neg {f : PowerSeries ℚ} (hf : IsHurwitzSeries f) :
    IsHurwitzSeries (-f) := by
  intro n
  rcases hf n with ⟨a, ha⟩
  refine ⟨-a, ?_⟩
  rw [map_neg, neg_mul, ha, Int.cast_neg]

/-- Hurwitz series are closed under subtraction. -/
theorem IsHurwitzSeries.sub {f g : PowerSeries ℚ} (hf : IsHurwitzSeries f)
    (hg : IsHurwitzSeries g) : IsHurwitzSeries (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Hurwitz series are closed under integer scalar multiplication. -/
theorem IsHurwitzSeries.zsmul {f : PowerSeries ℚ} (hf : IsHurwitzSeries f) (c : ℤ) :
    IsHurwitzSeries ((c : ℚ) • f) := by
  intro n
  rcases hf n with ⟨a, ha⟩
  refine ⟨c * a, ?_⟩
  rw [map_smul, smul_eq_mul, mul_assoc, ha, Int.cast_mul]

/-- Hurwitz series are closed under natural-number scalar multiplication. -/
theorem IsHurwitzSeries.nsmul {f : PowerSeries ℚ} (hf : IsHurwitzSeries f) (c : ℕ) :
    IsHurwitzSeries ((c : ℚ) • f) := by
  simpa using hf.zsmul (c : ℤ)

/-- Finite sums of Hurwitz series are Hurwitz series. -/
theorem IsHurwitzSeries.sum {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℚ}
    (hf : ∀ i ∈ s, IsHurwitzSeries (f i)) : IsHurwitzSeries (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHurwitzSeries_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma factorial_mul_choose_eq (n i : ℕ) (hi : i ≤ n) :
    (n.factorial : ℚ) = (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hi
  exact_mod_cast h.symm

/-- Hurwitz series are closed under Cauchy product multiplication. -/
theorem IsHurwitzSeries.mul {f g : PowerSeries ℚ} (hf : IsHurwitzSeries f)
    (hg : IsHurwitzSeries g) : IsHurwitzSeries (f * g) := by
  intro n
  choose a ha using hf
  choose b hb using hg
  refine ⟨∑ p ∈ Finset.antidiagonal n, (n.choose p.1 : ℤ) * a p.1 * b p.2, ?_⟩
  rw [PowerSeries.coeff_mul, Finset.sum_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_eq : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  have hp1 : p.1 ≤ n := hp_eq ▸ Nat.le_add_right p.1 p.2
  have hsub : n - p.1 = p.2 := by omega
  rw [factorial_mul_choose_eq n p.1 hp1, hsub]
  push_cast
  calc PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g *
        ((n.choose p.1 : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ))
      = (n.choose p.1 : ℚ) * (PowerSeries.coeff p.1 f * (p.1.factorial : ℚ)) *
          (PowerSeries.coeff p.2 g * (p.2.factorial : ℚ)) := by ring
    _ = (n.choose p.1 : ℚ) * (a p.1 : ℚ) * (b p.2 : ℚ) := by rw [ha p.1, hb p.2]

/-- Natural-number powers of a Hurwitz series are Hurwitz series. -/
theorem IsHurwitzSeries.pow {f : PowerSeries ℚ} (hf : IsHurwitzSeries f) (k : ℕ) :
    IsHurwitzSeries (f ^ k) := by
  induction k with
  | zero => simpa using isHurwitzSeries_one
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hf

/-- The formal derivative of a Hurwitz series is a Hurwitz series. -/
theorem IsHurwitzSeries.derivative {f : PowerSeries ℚ} (hf : IsHurwitzSeries f) :
    IsHurwitzSeries (d⁄dX f) := by
  intro n
  rcases hf (n + 1) with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [PowerSeries.coeff_derivative]
  have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  calc PowerSeries.coeff (n + 1) f * ((n : ℚ) + 1) * (n.factorial : ℚ)
      = PowerSeries.coeff (n + 1) f * (((n : ℚ) + 1) * (n.factorial : ℚ)) := by ring
    _ = PowerSeries.coeff (n + 1) f * ((n + 1).factorial : ℚ) := by rw [← hfac]
    _ = (a : ℚ) := ha

/-- A formal power series with zero constant term whose derivative is a Hurwitz series is
itself a Hurwitz series. -/
theorem isHurwitzSeries_of_derivative {f : PowerSeries ℚ}
    (hf0 : PowerSeries.constantCoeff f = 0) (hdf : IsHurwitzSeries (d⁄dX f)) :
    IsHurwitzSeries f := by
  intro n
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff, hf0, zero_mul, Int.cast_zero]
  | succ n =>
    rcases hdf n with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [PowerSeries.coeff_derivative] at ha
    have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, ← mul_assoc]
    exact ha

/-- If $f(X)$ is a Hurwitz series with constant term $0$, then $f(X)^k / k!$ is a Hurwitz series
for every $k \in \mathbb{N}$. -/
theorem IsHurwitzSeries.pow_div_factorial {f : PowerSeries ℚ} (hf : IsHurwitzSeries f)
    (hf0 : PowerSeries.constantCoeff f = 0) (k : ℕ) :
    IsHurwitzSeries (((k.factorial : ℚ)⁻¹) • (f ^ k)) := by
  induction k with
  | zero => simpa using isHurwitzSeries_one
  | succ k ih =>
    apply isHurwitzSeries_of_derivative
    · simp [hf0]
    · have hd : d⁄dX (((k + 1).factorial : ℚ)⁻¹ • (f ^ (k + 1))) =
          (((k.factorial : ℚ)⁻¹) • (f ^ k)) * d⁄dX f := by
        rw [Derivation.map_smul, PowerSeries.derivative_pow, Nat.add_sub_cancel]
        have hfac : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
        have hc : (((k + 1 : ℕ) : PowerSeries ℚ) * f ^ k) = ((k : ℚ) + 1) • f ^ k := by
          rw [smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
        rw [hc]
        ext n
        simp only [map_smul, coeff_mul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [hfac]
        field_simp [hk, hk1]
      rw [hd]
      exact ih.mul hf.derivative

/-- If $f(X)$ is a Hurwitz series with constant term $1$, then its multiplicative inverse
$f(X)^{-1}$ is also a Hurwitz series. -/
theorem IsHurwitzSeries.inv_of_constantCoeff_one {f : PowerSeries ℚ} (hf : IsHurwitzSeries f)
    (hf0 : PowerSeries.constantCoeff f = 1) : IsHurwitzSeries f⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨1, ?_⟩
      rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv, hf0, inv_one]
      norm_num
    | succ m =>
      have hu : PowerSeries.constantCoeff f ≠ 0 := by rw [hf0]; exact one_ne_zero
      have hmul : PowerSeries.coeff (m + 1) (f * f⁻¹) = 0 := by
        rw [PowerSeries.mul_inv_cancel f hu, PowerSeries.coeff_one,
          ite_eq_right (Nat.succ_ne_zero m)]
      have hsum : PowerSeries.coeff (m + 1) (f * f⁻¹) * ((m + 1).factorial : ℚ) = 0 := by
        rw [hmul, zero_mul]
      rw [PowerSeries.coeff_mul, Finset.sum_mul] at hsum
      have hmem0 : (0, m + 1) ∈ Finset.antidiagonal (m + 1) :=
        Finset.mem_antidiagonal.mpr (by simp)
      have hsplit := Finset.add_sum_erase (Finset.antidiagonal (m + 1))
        (fun p : ℕ × ℕ ↦ PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f⁻¹ *
          ((m + 1).factorial : ℚ)) hmem0
      rw [← hsplit] at hsum
      have h0 : PowerSeries.coeff 0 f * PowerSeries.coeff (m + 1) f⁻¹ *
          ((m + 1).factorial : ℚ) = PowerSeries.coeff (m + 1) f⁻¹ * ((m + 1).factorial : ℚ) := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hf0, one_mul]
      rw [h0] at hsum
      have hex : ∀ p ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1),
          ∃ z : ℤ, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f⁻¹ *
            ((m + 1).factorial : ℚ) = (z : ℚ) := by
        intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_mem⟩
        have hp_eq : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp_mem
        have hp1_ne : p.1 ≠ 0 := by
          intro h1
          apply hp_ne
          ext
          · exact h1
          · omega
        have hp2_lt : p.2 < m + 1 := by omega
        have hp1_le : p.1 ≤ m + 1 := hp_eq ▸ Nat.le_add_right p.1 p.2
        have hsub : m + 1 - p.1 = p.2 := by omega
        rcases hf p.1 with ⟨a, ha⟩
        rcases ih p.2 hp2_lt with ⟨b, hb⟩
        refine ⟨((m + 1).choose p.1 : ℤ) * a * b, ?_⟩
        rw [factorial_mul_choose_eq (m + 1) p.1 hp1_le, hsub]
        push_cast
        calc PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f⁻¹ *
              (((m + 1).choose p.1 : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ))
            = ((m + 1).choose p.1 : ℚ) * (PowerSeries.coeff p.1 f * (p.1.factorial : ℚ)) *
                (PowerSeries.coeff p.2 f⁻¹ * (p.2.factorial : ℚ)) := by ring
          _ = ((m + 1).choose p.1 : ℚ) * (a : ℚ) * (b : ℚ) := by rw [ha, hb]
      choose c hc using hex
      refine ⟨-∑ p ∈ ((Finset.antidiagonal (m + 1)).erase (0, m + 1)).attach, c p.1 p.2, ?_⟩
      have hrest : ∑ p ∈ (Finset.antidiagonal (m + 1)).erase (0, m + 1),
          PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f⁻¹ * ((m + 1).factorial : ℚ) =
          ((∑ p ∈ ((Finset.antidiagonal (m + 1)).erase (0, m + 1)).attach, c p.1 p.2 : ℤ) : ℚ) := by
        rw [Int.cast_sum, ← Finset.sum_attach]
        exact Finset.sum_congr rfl fun p _ ↦ hc p.1 p.2
      rw [hrest] at hsum
      rw [Int.cast_neg]
      linarith

/-- Rescaling a Hurwitz series by an integer $m \in \mathbb{Z}$ yields a Hurwitz series. -/
theorem IsHurwitzSeries.rescale_int {f : PowerSeries ℚ} (hf : IsHurwitzSeries f) (m : ℤ) :
    IsHurwitzSeries (PowerSeries.rescale (m : ℚ) f) := by
  intro n
  rcases hf n with ⟨a, ha⟩
  refine ⟨m ^ n * a, ?_⟩
  rw [PowerSeries.coeff_rescale]
  push_cast
  calc (m : ℚ) ^ n * PowerSeries.coeff n f * (n.factorial : ℚ)
      = (m : ℚ) ^ n * (PowerSeries.coeff n f * (n.factorial : ℚ)) := by ring
    _ = (m : ℚ) ^ n * (a : ℚ) := by rw [ha]

/-- If $f(X)$ is a Hurwitz series with constant term $0$ and $m \in \mathbb{Z}$, then every
coefficient of $f(m X)$ is divisible by $m$ as an exponential generating coefficient. -/
theorem IsHurwitzSeries.exists_mul_coeff_rescale_of_constantCoeff_zero {f : PowerSeries ℚ}
    (hf : IsHurwitzSeries f) (hf0 : PowerSeries.constantCoeff f = 0) (m : ℤ) (n : ℕ) :
    ∃ z : ℤ, PowerSeries.coeff n (PowerSeries.rescale (m : ℚ) f) * (n.factorial : ℚ) =
      ((m * z : ℤ) : ℚ) := by
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff, hf0]
    simp
  | succ k =>
    rcases hf (k + 1) with ⟨a, ha⟩
    refine ⟨m ^ k * a, ?_⟩
    rw [PowerSeries.coeff_rescale, pow_succ']
    push_cast
    calc (m : ℚ) * (m : ℚ) ^ k * PowerSeries.coeff (k + 1) f * ((k + 1).factorial : ℚ)
        = (m : ℚ) *
            ((m : ℚ) ^ k * (PowerSeries.coeff (k + 1) f * ((k + 1).factorial : ℚ))) := by
          ring
      _ = (m : ℚ) * ((m : ℚ) ^ k * (a : ℚ)) := by rw [ha]

/-- The formal exponential series $\exp(X) \in \mathbb{Q}\llbracket X \rrbracket$ is a Hurwitz
series. -/
theorem isHurwitzSeries_exp : IsHurwitzSeries (PowerSeries.exp ℚ) := by
  intro n
  refine ⟨1, ?_⟩
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div_mul_cancel
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Int.cast_one]

/-- For every integer $m \in \mathbb{Z}$, $\exp(m X)$ is a Hurwitz series. -/
theorem isHurwitzSeries_rescale_exp_int (m : ℤ) :
    IsHurwitzSeries (PowerSeries.rescale (m : ℚ) (PowerSeries.exp ℚ)) :=
  isHurwitzSeries_exp.rescale_int m

/-- The Stirling exponential generating series $(e^X - 1)^k / k!$ is a Hurwitz series. -/
theorem isHurwitzSeries_stirlingSecondPow (k : ℕ) :
    IsHurwitzSeries (PowerSeries.stirlingSecondPow ℚ k) := by
  intro n
  refine ⟨(Nat.stirlingSecond n k : ℤ), ?_⟩
  rw [PowerSeries.coeff_stirlingSecondPow, Algebra.algebraMap_self, RingHom.id_apply,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Int.cast_natCast]

/-! ### Finite exponential geometric series and signed quotients -/

private lemma constantCoeff_rescale_apply (a : ℚ) (f : PowerSeries ℚ) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- The finite exponential geometric sum
$\sum_{r=0}^{m-1} e^{r X} \in \mathbb{Q}\llbracket X \rrbracket$ for $m \in \mathbb{N}$. -/
noncomputable def expGeomPos (m : ℕ) : PowerSeries ℚ :=
  ∑ r ∈ Finset.range m, PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ)

/-- Definitional expansion of `expGeomPos`. -/
theorem expGeomPos_def (m : ℕ) :
    expGeomPos m = ∑ r ∈ Finset.range m, PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) := rfl

/-- Telescoping product $(\sum_{r=0}^{m-1} e^{r X})(e^X - 1) = e^{m X} - 1$. -/
theorem expGeomPos_mul_exp_sub_one (m : ℕ) :
    expGeomPos m * (PowerSeries.exp ℚ - 1) =
      PowerSeries.rescale (m : ℚ) (PowerSeries.exp ℚ) - 1 := by
  induction m with
  | zero => simp [expGeomPos]
  | succ m ih =>
    rw [expGeomPos, Finset.sum_range_succ, add_mul, ← expGeomPos_def, ih]
    have hexp : PowerSeries.rescale ((m + 1 : ℕ) : ℚ) (PowerSeries.exp ℚ) =
        PowerSeries.rescale (m : ℚ) (PowerSeries.exp ℚ) * PowerSeries.exp ℚ := by
      rw [Nat.cast_add, Nat.cast_one, ← PowerSeries.exp_mul_exp_eq_exp_add,
        PowerSeries.rescale_one, RingHom.id_apply]
    rw [hexp]
    ring

/-- Every `expGeomPos m` is a Hurwitz series. -/
theorem isHurwitzSeries_expGeomPos (m : ℕ) : IsHurwitzSeries (expGeomPos m) :=
  IsHurwitzSeries.sum _ fun r _ ↦ isHurwitzSeries_rescale_exp_int (r : ℤ)

/-- Constant term of `expGeomPos m` is $m$. -/
theorem constantCoeff_expGeomPos (m : ℕ) : PowerSeries.constantCoeff (expGeomPos m) = m := by
  simp [expGeomPos, constantCoeff_rescale_apply]

/-- The formal power series quotient
$(e^{hX} - 1) / (e^X - 1) \in \mathbb{Q}\llbracket X \rrbracket$
for an arbitrary integer $h \in \mathbb{Z}$. -/
noncomputable def expQuotInt (h : ℤ) : PowerSeries ℚ :=
  if 0 ≤ h then expGeomPos h.toNat
  else -PowerSeries.rescale (h : ℚ) (PowerSeries.exp ℚ) * expGeomPos (-h).toNat

/-- Multiplicative identity $(e^{hX} - 1) / (e^X - 1) \cdot (e^X - 1) = e^{hX} - 1$ for all
$h \in \mathbb{Z}$. -/
theorem expQuotInt_mul_exp_sub_one (h : ℤ) :
    expQuotInt h * (PowerSeries.exp ℚ - 1) =
      PowerSeries.rescale (h : ℚ) (PowerSeries.exp ℚ) - 1 := by
  dsimp only [expQuotInt]
  split_ifs with hh
  · have hcast : ((h.toNat : ℕ) : ℚ) = (h : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hh
    rw [expGeomPos_mul_exp_sub_one, hcast]
  · have hcast : (((-h).toNat : ℕ) : ℚ) = -(h : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -h)
    rw [mul_assoc, expGeomPos_mul_exp_sub_one, hcast, neg_mul, mul_sub, mul_one,
      PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one]
    ring

/-- For every integer $h \in \mathbb{Z}$, $(e^{hX} - 1) / (e^X - 1)$ is a Hurwitz series. -/
theorem isHurwitzSeries_expQuotInt (h : ℤ) : IsHurwitzSeries (expQuotInt h) := by
  dsimp only [expQuotInt]
  split_ifs with hh
  · exact isHurwitzSeries_expGeomPos h.toNat
  · exact (isHurwitzSeries_rescale_exp_int h).neg.mul (isHurwitzSeries_expGeomPos (-h).toNat)

/-- Constant term of `expQuotInt h` is $h$ for every $h \in \mathbb{Z}$. -/
theorem constantCoeff_expQuotInt (h : ℤ) : PowerSeries.constantCoeff (expQuotInt h) = h := by
  dsimp only [expQuotInt]
  split_ifs with hh
  · have hcast : ((h.toNat : ℕ) : ℚ) = (h : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hh
    rw [constantCoeff_expGeomPos, hcast]
  · have hcast : (((-h).toNat : ℕ) : ℚ) = -(h : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -h)
    rw [map_mul, map_neg, constantCoeff_rescale_apply, PowerSeries.constantCoeff_exp,
      constantCoeff_expGeomPos, hcast]
    ring

/-- The alternating exponential geometric sum
$\sum_{r=0}^{m-1} (-1)^r e^{r X} \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def altExpGeomPos (m : ℕ) : PowerSeries ℚ :=
  ∑ r ∈ Finset.range m, (-1 : ℚ) ^ r • PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ)

/-- Telescoping product $(\sum_{r=0}^{m-1} (-1)^r e^{r X})(e^X + 1) = 1 - (-1)^m e^{m X}$. -/
theorem altExpGeomPos_mul_exp_add_one (m : ℕ) :
    altExpGeomPos m * (PowerSeries.exp ℚ + 1) =
      1 - (-1 : ℚ) ^ m • PowerSeries.rescale (m : ℚ) (PowerSeries.exp ℚ) := by
  induction m with
  | zero => simp [altExpGeomPos]
  | succ m ih =>
    rw [altExpGeomPos, Finset.sum_range_succ, add_mul, ← altExpGeomPos, ih]
    have hexp : PowerSeries.rescale ((m + 1 : ℕ) : ℚ) (PowerSeries.exp ℚ) =
        PowerSeries.rescale (m : ℚ) (PowerSeries.exp ℚ) * PowerSeries.exp ℚ := by
      rw [Nat.cast_add, Nat.cast_one, ← PowerSeries.exp_mul_exp_eq_exp_add,
        PowerSeries.rescale_one, RingHom.id_apply]
    rw [hexp, pow_succ]
    simp only [smul_eq_C_mul, map_mul, map_neg, map_one]
    ring

/-- Every `altExpGeomPos m` is a Hurwitz series. -/
theorem isHurwitzSeries_altExpGeomPos (m : ℕ) : IsHurwitzSeries (altExpGeomPos m) :=
  IsHurwitzSeries.sum _ fun r _ ↦ by
    have h := (isHurwitzSeries_rescale_exp_int (r : ℤ)).zsmul ((-1 : ℤ) ^ r)
    simpa using h

/-- For odd $m \in \mathbb{N}$, `altExpGeomPos m` has constant term $1$. -/
theorem constantCoeff_altExpGeomPos_of_odd {m : ℕ} (hm : Odd m) :
    PowerSeries.constantCoeff (altExpGeomPos m) = 1 := by
  have h := congr_arg (PowerSeries.constantCoeff (R := ℚ)) (altExpGeomPos_mul_exp_add_one m)
  rw [map_mul, map_add, PowerSeries.constantCoeff_exp, map_one, one_add_one_eq_two, map_sub,
    map_one, PowerSeries.constantCoeff_smul, constantCoeff_rescale_apply,
    PowerSeries.constantCoeff_exp, smul_eq_mul, mul_one, hm.neg_one_pow] at h
  linarith

/-- The formal power series quotient
$(e^{rX} - (-1)^r) / (e^X + 1) \in \mathbb{Q}\llbracket X \rrbracket$ for an arbitrary integer
$r \in \mathbb{Z}$. -/
noncomputable def altExpQuotInt (r : ℤ) : PowerSeries ℚ :=
  if 0 ≤ r then ((-1 : ℚ) ^ (r.toNat + 1)) • altExpGeomPos r.toNat
  else PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) * altExpGeomPos (-r).toNat

/-- Multiplicative identity $(e^{rX} - (-1)^r) / (e^X + 1) \cdot (e^X + 1) = e^{rX} - (-1)^r$
for every $r \in \mathbb{Z}$. -/
theorem altExpQuotInt_mul_exp_add_one (r : ℤ) :
    altExpQuotInt r * (PowerSeries.exp ℚ + 1) =
      PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) - PowerSeries.C ((-1 : ℚ) ^ r) := by
  dsimp only [altExpQuotInt]
  split_ifs with hr
  · have hcast : ((r.toNat : ℕ) : ℚ) = (r : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hr
    rw [smul_mul_assoc, altExpGeomPos_mul_exp_add_one, hcast]
    have hpow : (-1 : ℚ) ^ (r.toNat + 1) * (-1 : ℚ) ^ r.toNat = -1 := by
      rw [← pow_add, show r.toNat + 1 + r.toNat = 2 * r.toNat + 1 by omega,
        Odd.neg_one_pow ⟨r.toNat, rfl⟩]
    have hzpow : (-1 : ℚ) ^ r = (-1 : ℚ) ^ r.toNat := by
      conv_lhs => rw [← Int.toNat_of_nonneg hr, zpow_natCast]
    have hsucc : (-1 : ℚ) ^ (r.toNat + 1) = -((-1 : ℚ) ^ r.toNat) := by
      rw [pow_succ', neg_one_mul]
    rw [hzpow]
    simp only [smul_eq_C_mul, mul_sub, mul_one, ← mul_assoc, ← map_mul, hpow]
    rw [hsucc, map_neg, map_neg, map_one]
    ring
  · have hcast : (((-r).toNat : ℕ) : ℚ) = -(r : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -r)
    rw [mul_assoc, altExpGeomPos_mul_exp_add_one, hcast, mul_sub, mul_one,
      smul_eq_C_mul, mul_left_comm, PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel,
      PowerSeries.rescale_zero_apply, PowerSeries.constantCoeff_exp, map_one, mul_one]
    have hzpow : (-1 : ℚ) ^ r = (-1 : ℚ) ^ (-r).toNat := by
      have hr_eq : r + ((-r).toNat : ℤ) = 0 := by omega
      have hmul1 : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (-r).toNat = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hr_eq, zpow_zero]
      have hsq : (-1 : ℚ) ^ (-r).toNat * (-1 : ℚ) ^ (-r).toNat = 1 := by
        rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul (-r).toNat)]
      calc (-1 : ℚ) ^ r = (-1 : ℚ) ^ r * ((-1 : ℚ) ^ (-r).toNat * (-1 : ℚ) ^ (-r).toNat) := by
            rw [hsq, mul_one]
        _ = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ (-r).toNat) * (-1 : ℚ) ^ (-r).toNat := by ring
        _ = (-1 : ℚ) ^ (-r).toNat := by rw [hmul1, one_mul]
    rw [hzpow]

/-- For every integer $r \in \mathbb{Z}$, $(e^{rX} - (-1)^r) / (e^X + 1)$ is a Hurwitz series. -/
theorem isHurwitzSeries_altExpQuotInt (r : ℤ) : IsHurwitzSeries (altExpQuotInt r) := by
  dsimp only [altExpQuotInt]
  split_ifs with hr
  · have h := (isHurwitzSeries_altExpGeomPos r.toNat).zsmul ((-1 : ℤ) ^ (r.toNat + 1))
    simpa using h
  · exact (isHurwitzSeries_rescale_exp_int r).mul (isHurwitzSeries_altExpGeomPos (-r).toNat)

/-- For odd $s \in \mathbb{Z}$, `altExpQuotInt s` has constant term $1$. -/
theorem constantCoeff_altExpQuotInt_of_odd {s : ℤ} (hs : Odd s) :
    PowerSeries.constantCoeff (altExpQuotInt s) = 1 := by
  have h := congr_arg (PowerSeries.constantCoeff (R := ℚ)) (altExpQuotInt_mul_exp_add_one s)
  rcases hs with ⟨k, rfl⟩
  have hpow : (-1 : ℚ) ^ (2 * k + 1) = -1 := by
    rw [zpow_add₀ (by norm_num), zpow_mul, show (-1 : ℚ) ^ (2 : ℤ) = 1 by norm_num, one_zpow,
      one_mul, zpow_one]
  rw [map_mul, map_add, PowerSeries.constantCoeff_exp, map_one, one_add_one_eq_two, map_sub,
    constantCoeff_rescale_apply, PowerSeries.constantCoeff_exp, PowerSeries.constantCoeff_C,
    hpow] at h
  linarith

end Papers.arxiv_2207_11326
