module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Exponential
   automorphisms and a problem of Mycielski", arXiv:2209.01027,
   https://arxiv.org/abs/2209.01027. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2209_01027.Basic
public import Papers.arxiv_2209_01027.FieldAutomorphisms
public import Papers.arxiv_2209_01027.Logarithm

/-!
# Multiplicativity, Roots of Rational Numbers, and Mycielski's Problem

This module formalizes Sections 3 and 4 of Melvyn B. Nathanson, *Exponential automorphisms and a
problem of Mycielski* (`arXiv:2209.01027`, lines 361–451):

1. **Exponential automorphisms are field endomorphisms**: using the product formula for
   `Complex.log`, every exponential automorphism `α : ℂ → ℂ` satisfies
   `α (z₁ * z₂) = α z₁ * α z₂` and hence defines an injective unital ring endomorphism
   `ℂ →+* ℂ`.
2. **Action on positive `k`-th roots of positive rationals**: for every positive rational
   `r : ℚ` and positive integer `k : ℕ`, `α (r ^ (1 / k)) = ζ * r ^ (1 / k)` for some `k`-th
   root of unity `ζ`.
3. **Conditional affirmative resolution of Mycielski's problem**: if an exponential automorphism
   `α` maps `ℝ` into `ℝ` or is continuous, then `α = id` or `α = starRingEnd ℂ`, and hence
   `α (Real.log 2) = Real.log 2` and `α (2 ^ (1 / k)) = 2 ^ (1 / k)` for every positive
   integer `k` (in particular `k = 2, 3, 4`).
4. **Equivalence of the three open questions in Section 4**: every exponential automorphism is
   `id` or `starRingEnd ℂ` iff every exponential automorphism is real-valued on `ℝ` iff every
   exponential automorphism is continuous.

## Main declarations

- `Papers.arxiv_2209_01027.IsExponentialAutomorphism.map_mul`,
  `Papers.arxiv_2209_01027.IsExponentialAutomorphism.toRingHom`: every exponential automorphism
  is a unital ring endomorphism of `ℂ`.
- `Papers.arxiv_2209_01027.IsExponentialAutomorphism.exists_rootOfUnity_map_ratCast_rpow`,
  `Papers.arxiv_2209_01027.IsExponentialAutomorphism.exists_mem_rootsOfUnity_map_ratCast_rpow`:
  action of `α` on `r ^ (1 / k)` up to a `k`-th root of unity.
- `Papers.arxiv_2209_01027.IsExponentialAutomorphism.mycielski_yes_of_mapsTo_real_or_continuous`,
  `Papers.arxiv_2209_01027.IsExponentialAutomorphism.mycielski_yes_two_three_four`: affirmative
  answer to Mycielski's problem when `α` preserves `ℝ` or is continuous.
- `Papers.arxiv_2209_01027.open_problem_iff_mapsTo_real`,
  `Papers.arxiv_2209_01027.open_problem_iff_continuous`: equivalence of the three open
  questions posed in Section 4.

## Source correspondence

- Theorem `\ref{Myc:theorem:automorphism}` (`main.tex:363-392`):
  `IsExponentialAutomorphism.map_mul`, `IsExponentialAutomorphism.toRingHom`.
- Theorem on $r^{1/k}$ (`main.tex:394-413`):
  `IsExponentialAutomorphism.exists_rootOfUnity_map_ratCast_rpow`,
  `IsExponentialAutomorphism.exists_mem_rootsOfUnity_map_ratCast_rpow`,
  `IsExponentialAutomorphism.exists_rootOfUnity_map_two_rpow_inv`.
- Theorem on real-valued or continuous exponential automorphisms (`main.tex:418-442`):
  `IsExponentialAutomorphism.eq_id_or_conj_of_mapsTo_real`,
  `IsExponentialAutomorphism.eq_id_or_conj_of_continuous`,
  `IsExponentialAutomorphism.mycielski_yes_of_mapsTo_real_or_continuous`,
  `IsExponentialAutomorphism.mycielski_yes_two_three_four`.
- Open questions equivalence (`main.tex:447-450`):
  `open_problem_iff_mapsTo_real`, `open_problem_iff_continuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01027

/-- Every exponential automorphism preserves multiplication (`\ref{Myc:theorem:automorphism}`):
for nonzero `z₁, z₂`, writing `Complex.log (z₁ * z₂) = Complex.log z₁ + Complex.log z₂ + 2πδi`
with `δ ∈ {0, 1, -1}` yields `α (z₁ * z₂) = α z₁ * α z₂`. -/
theorem IsExponentialAutomorphism.map_mul {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α)
    (z₁ z₂ : ℂ) : α (z₁ * z₂) = α z₁ * α z₂ := by
  by_cases hz₁ : z₁ = 0
  · subst hz₁
    rw [zero_mul, hα.map_zero, zero_mul]
  by_cases hz₂ : z₂ = 0
  · subst hz₂
    rw [mul_zero, hα.map_zero, mul_zero]
  obtain ⟨δ, ⟨_, hlog⟩, _⟩ := principal_log_mul_eq_add_delta hz₁ hz₂
  have h2pi : Complex.exp (2 * Real.pi * (δ : ℂ) * Complex.I) = 1 := by
    have hmul : 2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I =
        (δ : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [hmul, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
  calc
    α (z₁ * z₂) = α (Complex.exp (Complex.log (z₁ * z₂))) := by
      rw [Complex.exp_log (mul_ne_zero hz₁ hz₂)]
    _ = Complex.exp (α (Complex.log (z₁ * z₂))) := hα.map_exp _
    _ = Complex.exp (α (Complex.log z₁ + Complex.log z₂ +
          2 * Real.pi * (δ : ℂ) * Complex.I)) := by rw [hlog]
    _ = Complex.exp (α (Complex.log z₁) + α (Complex.log z₂) +
          α (2 * Real.pi * (δ : ℂ) * Complex.I)) := by
      rw [hα.map_add, hα.map_add]
    _ = Complex.exp (α (Complex.log z₁)) * Complex.exp (α (Complex.log z₂)) *
          Complex.exp (α (2 * Real.pi * (δ : ℂ) * Complex.I)) := by
      rw [Complex.exp_add, Complex.exp_add]
    _ = α (Complex.exp (Complex.log z₁)) * α (Complex.exp (Complex.log z₂)) *
          α (Complex.exp (2 * Real.pi * (δ : ℂ) * Complex.I)) := by
      rw [← hα.map_exp, ← hα.map_exp, ← hα.map_exp]
    _ = α z₁ * α z₂ * α 1 := by
      rw [Complex.exp_log hz₁, Complex.exp_log hz₂, h2pi]
    _ = α z₁ * α z₂ := by
      rw [hα.map_one, mul_one]

/-- Every exponential automorphism `α : ℂ → ℂ` is a unital ring endomorphism of `ℂ`
(`\ref{Myc:theorem:automorphism}`). -/
@[expose] def IsExponentialAutomorphism.toRingHom {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α) :
    ℂ →+* ℂ where
  toFun := α
  map_one' := hα.map_one
  map_mul' := hα.map_mul
  map_zero' := hα.map_zero
  map_add' := hα.map_add

/-- Evaluation lemma for `IsExponentialAutomorphism.toRingHom`. -/
@[simp, grind =]
theorem IsExponentialAutomorphism.toRingHom_apply {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α) (z : ℂ) :
    hα.toRingHom z = α z :=
  rfl

/-- Every exponential automorphism `α : ℂ → ℂ` is injective, as a unital ring endomorphism of a
field. -/
theorem IsExponentialAutomorphism.injective {α : ℂ → ℂ} (hα : IsExponentialAutomorphism α) :
    Function.Injective α :=
  RingHom.injective hα.toRingHom

/-- For every exponential automorphism `α`, positive rational `r : ℚ`, and positive integer
`k : ℕ`, there exists a `k`-th root of unity `ζ : ℂ` (`ζ ^ k = 1`) such that
`α (r ^ (1 / k)) = ζ * r ^ (1 / k)`. -/
theorem IsExponentialAutomorphism.exists_rootOfUnity_map_ratCast_rpow {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α) {r : ℚ} (hr : 0 < r) {k : ℕ} (hk : 0 < k) :
    ∃ ζ : ℂ, ζ ^ k = 1 ∧
      α (((r : ℝ) ^ ((1 : ℝ) / k) : ℝ) : ℂ) = ζ * ((r : ℝ) ^ ((1 : ℝ) / k) : ℝ) := by
  have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  set tR : ℝ := (r : ℝ) ^ ((1 : ℝ) / k)
  set t : ℂ := (tR : ℂ)
  have htR_pow : tR ^ k = (r : ℝ) := by
    calc
      tR ^ k = tR ^ (k : ℝ) := (Real.rpow_natCast tR k).symm
      _ = (r : ℝ) ^ (((1 : ℝ) / k) * k) := (Real.rpow_mul hrR.le _ _).symm
      _ = (r : ℝ) ^ (1 : ℝ) := by rw [one_div_mul_cancel hkR]
      _ = (r : ℝ) := Real.rpow_one _
  have ht_pow : t ^ k = (r : ℂ) := by
    calc
      t ^ k = ((tR ^ k : ℝ) : ℂ) := (Complex.ofReal_pow tR k).symm
      _ = ((r : ℝ) : ℂ) := by rw [htR_pow]
      _ = (r : ℂ) := Complex.ofReal_ratCast r
  have ht_ne : t ≠ 0 := by
    intro h0
    have hpow0 : t ^ k = 0 := by rw [h0, zero_pow hk.ne']
    rw [ht_pow] at hpow0
    exact (Rat.cast_ne_zero.mpr hr.ne') hpow0
  have hαt_pow : α t ^ k = t ^ k := by
    calc
      α t ^ k = hα.toRingHom t ^ k := rfl
      _ = hα.toRingHom (t ^ k) := (map_pow hα.toRingHom t k).symm
      _ = α (r : ℂ) := by rw [ht_pow]; rfl
      _ = (r : ℂ) := hα.map_ratCast r
      _ = t ^ k := ht_pow.symm
  refine ⟨α t / t, ?_, ?_⟩
  · rw [div_pow, hαt_pow, div_self (pow_ne_zero k ht_ne)]
  · rw [div_mul_cancel₀ _ ht_ne]

/-- Bundled `rootsOfUnity k ℂ` formulation of `exists_rootOfUnity_map_ratCast_rpow`. -/
theorem IsExponentialAutomorphism.exists_mem_rootsOfUnity_map_ratCast_rpow {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α) {r : ℚ} (hr : 0 < r) (k : ℕ) [NeZero k] :
    ∃ ζ : rootsOfUnity k ℂ,
      α (((r : ℝ) ^ ((1 : ℝ) / k) : ℝ) : ℂ) =
        ((ζ : ℂˣ) : ℂ) * ((r : ℝ) ^ ((1 : ℝ) / k) : ℝ) := by
  obtain ⟨ζ, hζ_pow, hζ_eq⟩ := hα.exists_rootOfUnity_map_ratCast_rpow hr (NeZero.pos k)
  have hζ_mul : ζ * ζ ^ (k - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos k), hζ_pow]
  have hζ_unit : IsUnit ζ :=
    ⟨⟨ζ, ζ ^ (k - 1), hζ_mul, by rw [mul_comm, hζ_mul]⟩, rfl⟩
  obtain ⟨u, rfl⟩ := hζ_unit
  refine ⟨⟨u, ?_⟩, hζ_eq⟩
  rw [mem_rootsOfUnity]
  ext
  exact hζ_pow

/-- Specialization to `r = 2` and `k ∈ {2, 3, 4}` (Mycielski's cases):
`α (2 ^ (1 / k)) = ζ * 2 ^ (1 / k)` for a `k`-th root of unity `ζ`. -/
theorem IsExponentialAutomorphism.exists_rootOfUnity_map_two_rpow_inv {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α) {k : ℕ} (hk : k ∈ ({2, 3, 4} : Set ℕ)) :
    ∃ ζ : ℂ, ζ ^ k = 1 ∧
      α (((2 : ℝ) ^ ((1 : ℝ) / k) : ℝ) : ℂ) = ζ * ((2 : ℝ) ^ ((1 : ℝ) / k) : ℝ) := by
  have hk_pos : 0 < k := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega
  simpa using hα.exists_rootOfUnity_map_ratCast_rpow (by norm_num : (0 : ℚ) < 2) hk_pos

/-- An exponential automorphism mapping `ℝ` into `ℝ` is either `id` or complex conjugation. -/
theorem IsExponentialAutomorphism.eq_id_or_conj_of_mapsTo_real {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α) (hreal : ∀ x : ℝ, ∃ y : ℝ, α x = y) :
    α = id ∨ α = starRingEnd ℂ := by
  rcases complex_ringHom_eq_id_or_conj_of_mapsTo_real hα.toRingHom hreal with hid | hconj
  · left
    ext z
    exact DFunLike.congr_fun hid z
  · right
    ext z
    exact DFunLike.congr_fun hconj z

/-- A continuous exponential automorphism is either `id` or complex conjugation. -/
theorem IsExponentialAutomorphism.eq_id_or_conj_of_continuous {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α) (hcont : Continuous α) :
    α = id ∨ α = starRingEnd ℂ := by
  rcases complex_ringHom_eq_id_or_conj_of_continuous hα.toRingHom hcont with hid | hconj
  · left
    ext z
    exact DFunLike.congr_fun hid z
  · right
    ext z
    exact DFunLike.congr_fun hconj z

/-- If an exponential automorphism `α` maps `ℝ` into `ℝ` or is continuous, then `α` fixes
`Real.log 2` and `(2 : ℝ) ^ ((1 : ℝ) / k)` for every positive integer `k`. -/
theorem IsExponentialAutomorphism.mycielski_yes_of_mapsTo_real_or_continuous {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α)
    (h : (∀ x : ℝ, ∃ y : ℝ, α x = y) ∨ Continuous α) :
    α (Real.log 2) = Real.log 2 ∧
      ∀ k : ℕ, 0 < k →
        α (((2 : ℝ) ^ ((1 : ℝ) / k) : ℝ) : ℂ) = ((2 : ℝ) ^ ((1 : ℝ) / k) : ℝ) := by
  have hclass : α = id ∨ α = starRingEnd ℂ := by
    rcases h with hreal | hcont
    · exact hα.eq_id_or_conj_of_mapsTo_real hreal
    · exact hα.eq_id_or_conj_of_continuous hcont
  rcases hclass with rfl | rfl
  · exact ⟨rfl, fun _ _ ↦ rfl⟩
  · exact ⟨Complex.conj_ofReal _, fun _ _ ↦ Complex.conj_ofReal _⟩

/-- Specialization of `mycielski_yes_of_mapsTo_real_or_continuous` to `Real.log 2` and
`2 ^ (1 / k)` for `k = 2, 3, 4`. -/
theorem IsExponentialAutomorphism.mycielski_yes_two_three_four {α : ℂ → ℂ}
    (hα : IsExponentialAutomorphism α)
    (h : (∀ x : ℝ, ∃ y : ℝ, α x = y) ∨ Continuous α) :
    α (Real.log 2) = Real.log 2 ∧
      α (((2 : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) : ℝ) : ℂ) = ((2 : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) : ℝ) ∧
      α (((2 : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) : ℝ) : ℂ) = ((2 : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) : ℝ) ∧
      α (((2 : ℝ) ^ ((1 : ℝ) / (4 : ℕ)) : ℝ) : ℂ) = ((2 : ℝ) ^ ((1 : ℝ) / (4 : ℕ)) : ℝ) := by
  obtain ⟨hlog, hrpow⟩ := hα.mycielski_yes_of_mapsTo_real_or_continuous h
  exact ⟨hlog, hrpow 2 (by norm_num), hrpow 3 (by norm_num), hrpow 4 (by norm_num)⟩

/-- Equivalence of the first two open questions in Section 4: every exponential automorphism is
the identity or complex conjugation if and only if every exponential automorphism maps `ℝ` into
`ℝ`. -/
theorem open_problem_iff_mapsTo_real :
    (∀ α : ℂ → ℂ, IsExponentialAutomorphism α → α = id ∨ α = starRingEnd ℂ) ↔
      (∀ α : ℂ → ℂ, IsExponentialAutomorphism α → ∀ x : ℝ, ∃ y : ℝ, α x = y) := by
  constructor
  · intro hall α hα x
    rcases hall α hα with rfl | rfl
    · exact ⟨x, rfl⟩
    · exact ⟨x, Complex.conj_ofReal x⟩
  · intro hreal α hα
    exact hα.eq_id_or_conj_of_mapsTo_real (hreal α hα)

/-- Equivalence of the first and third open questions in Section 4: every exponential
automorphism is the identity or complex conjugation if and only if every exponential automorphism
is continuous. -/
theorem open_problem_iff_continuous :
    (∀ α : ℂ → ℂ, IsExponentialAutomorphism α → α = id ∨ α = starRingEnd ℂ) ↔
      (∀ α : ℂ → ℂ, IsExponentialAutomorphism α → Continuous α) := by
  constructor
  · intro hall α hα
    rcases hall α hα with rfl | rfl
    · exact continuous_id
    · exact Complex.continuous_conj
  · intro hcont α hα
    exact hα.eq_id_or_conj_of_continuous (hcont α hα)

/-- Unconditional non-degenerate joint-hypothesis witness: complex conjugation is a non-identity
exponential automorphism of `ℂ` that maps `ℝ` into `ℝ` and is continuous. -/
theorem exists_nontrivial_exponentialAutomorphism_mapsTo_real_and_continuous :
    ∃ α : ℂ → ℂ, α ≠ id ∧ IsExponentialAutomorphism α ∧
      (∀ x : ℝ, ∃ y : ℝ, α x = y) ∧ Continuous α := by
  refine ⟨starRingEnd ℂ, ?_, isExponentialAutomorphism_conj,
    fun x ↦ ⟨x, Complex.conj_ofReal x⟩, Complex.continuous_conj⟩
  intro h
  have hI : starRingEnd ℂ Complex.I = Complex.I := congrFun h Complex.I
  rw [Complex.conj_I] at hI
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -hI
  have hne : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  exact hne h2I

end Papers.arxiv_2209_01027
