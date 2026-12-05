module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chouaib Bencheikh Lehocine, Erik G. Ström,
   Fredrik Brännström, "Antenna Combiner for Periodic Broadcast V2V Communication Under Relaxed
   Worst-Case Propagation", arXiv:2208.00851 (v1), https://arxiv.org/abs/2208.00851. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Finset.Interval

/-!
# Phase Sets and Dirichlet Quotients

This module formalizes the phase-slope sets from Sections II and IV and the trigonometric
auxiliary functions $f_1, f_2$ from Appendix A of Lehocine–Ström–Brännström
(`arXiv:2208.00851v1`), under standard Lean axioms:

1. **Critical phase and slope sets**: `badPhaseSet` ($\mathcal{X}$), `optimalPhaseSet`
   ($\mathcal{X}^\star$), `phaseSlopeSet` ($\mathcal{A}^\star$), $\pi$-periodicity and
   $\pi/2$-symmetry of $\mathcal{X}$, and the canonical bijection between $\mathcal{A}^\star$
   and $\mathcal{X}^\star / \pi\mathbb{Z}$.
2. **Dirichlet quotient and its derivative (Appendix A)**: `dirichletQuotient` ($f_1$),
   `dirichletQuotientDeriv` ($f_2$), `hasDerivAt_dirichletQuotient`, and $\pi$-periodicity /
   $\pi/2$-symmetry of $|f_1|$, $f_1^2$, and $f_2^2$.

## Main declarations

* `Papers.arxiv_2208_00851.badPhaseSet`, `Papers.arxiv_2208_00851.optimalPhaseSet`,
  `Papers.arxiv_2208_00851.phaseSlopeSet`
* `Papers.arxiv_2208_00851.dirichletQuotient`, `Papers.arxiv_2208_00851.dirichletQuotientDeriv`
* `Papers.arxiv_2208_00851.hasDerivAt_dirichletQuotient`
* `Papers.arxiv_2208_00851.abs_dirichletQuotient_periodic_pi`,
  `Papers.arxiv_2208_00851.abs_dirichletQuotient_sym_pi_div_two`
* `Papers.arxiv_2208_00851.sq_dirichletQuotientDeriv_periodic_pi`,
  `Papers.arxiv_2208_00851.sq_dirichletQuotientDeriv_sym_pi_div_two`

## Source correspondence

* `def:Xstar`, `eq:appen:X`, `eq:appen:Xstar`: `badPhaseSet`, `optimalPhaseSet`
* `eq:appen:basic:per:X`, `eq:appen:basic:sym:X`: `badPhaseSet_add_pi_iff`,
  `badPhaseSet_pi_div_two_sub_iff`
* `def:Astar`: `phaseSlopeSet`, `mem_phaseSlopeSet_mul_div_two_mem_optimal`,
  `exists_phaseSlopeSet_of_mem_optimalPhaseSet`
* `eq:appen:f1`, `eq:f1`, `eq:appen:f2`, `eq:f2`: `dirichletQuotient`, `dirichletQuotientDeriv`,
  `hasDerivAt_dirichletQuotient`
* `lem:appen:f1`: `abs_dirichletQuotient_periodic_pi`, `sq_dirichletQuotient_periodic_pi`,
  `abs_dirichletQuotient_sym_pi_div_two`, `sq_dirichletQuotient_sym_pi_div_two`
* `lem:appen:f2`: `sq_dirichletQuotientDeriv_periodic_pi`,
  `sq_dirichletQuotientDeriv_sym_pi_div_two`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_00851

open Real Finset Set

/-! ### Phase Sets $\mathcal{X}$, $\mathcal{X}^\star$, and $\mathcal{A}^\star$ -/

section PhaseSets

/-- The critical phase set $\mathcal{X} = \{ q \pi \mid q \in \mathbb{Z} \}$ where the
loss function attains its maximum value `1`. -/
def badPhaseSet : Set ℝ := {x | ∃ q : ℤ, x = (q : ℝ) * π}

lemma mem_badPhaseSet_iff {x : ℝ} :
    x ∈ badPhaseSet ↔ ∃ q : ℤ, x = (q : ℝ) * π := Iff.rfl

@[simp]
lemma mem_badPhaseSet_iff_sin_eq_zero {x : ℝ} :
    x ∈ badPhaseSet ↔ Real.sin x = 0 := by
  rw [mem_badPhaseSet_iff, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩
  · rintro ⟨q, hq⟩; exact ⟨q, hq.symm⟩

/-- Periodicity of $\mathcal{X}$ with period $\pi$ (`eq:appen:basic:per:X`). -/
theorem badPhaseSet_add_pi_iff (x : ℝ) :
    x ∈ badPhaseSet ↔ x + π ∈ badPhaseSet := by
  simp only [mem_badPhaseSet_iff]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q + 1, by push_cast; ring⟩
  · rintro ⟨q, hq⟩
    refine ⟨q - 1, ?_⟩
    push_cast
    linarith

/-- Symmetry of $\mathcal{X}$ around $\pi / 2$ (`eq:appen:basic:sym:X`). -/
theorem badPhaseSet_pi_div_two_sub_iff (x : ℝ) :
    π / 2 - x ∈ badPhaseSet ↔ π / 2 + x ∈ badPhaseSet := by
  simp only [mem_badPhaseSet_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨1 - q, ?_⟩
    push_cast
    linarith
  · rintro ⟨q, hq⟩
    refine ⟨1 - q, ?_⟩
    push_cast
    linarith

/-- The optimal worst-case phase set
$\mathcal{X}^\star = \{ q \pi / K \mid q \in \mathbb{Z} \} \setminus \mathcal{X}$. -/
def optimalPhaseSet (K : ℕ) : Set ℝ :=
  {x | ∃ q : ℤ, x = (q : ℝ) * π / K} \ badPhaseSet

lemma mem_optimalPhaseSet_iff {K : ℕ} {x : ℝ} :
    x ∈ optimalPhaseSet K ↔ (∃ q : ℤ, x = (q : ℝ) * π / K) ∧ x ∉ badPhaseSet :=
  Iff.rfl

lemma optimalPhaseSet_disjoint_badPhaseSet (K : ℕ) :
    Disjoint (optimalPhaseSet K) badPhaseSet :=
  Set.disjoint_sdiff_left

@[simp]
lemma mem_optimalPhaseSet_iff_sin_eq_zero {K : ℕ} (hK : 0 < K) {x : ℝ} :
    x ∈ optimalPhaseSet K ↔ Real.sin ((K : ℝ) * x) = 0 ∧ Real.sin x ≠ 0 := by
  rw [mem_optimalPhaseSet_iff, mem_badPhaseSet_iff_sin_eq_zero]
  conv_rhs => rw [Real.sin_eq_zero_iff]
  have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  constructor
  · rintro ⟨⟨q, hq⟩, hsin⟩
    refine ⟨⟨q, ?_⟩, hsin⟩
    rw [hq]
    field_simp [hKpos]
  · rintro ⟨⟨q, hq⟩, hsin⟩
    refine ⟨⟨q, ?_⟩, hsin⟩
    field_simp [hKpos]
    linarith

/-- Finite set of unique representative optimal phase slopes
$\mathcal{A}^\star = \{ q \cdot \frac{2\pi}{K T} \mid 1 \le q \le K - 1 \}$. -/
noncomputable def phaseSlopeSet (K : ℕ) (T : ℝ) : Finset ℝ :=
  (Finset.Icc 1 (K - 1)).image (fun q : ℕ ↦ (q : ℝ) * (2 * π / ((K : ℝ) * T)))

lemma mem_phaseSlopeSet_iff {K : ℕ} {T α : ℝ} :
    α ∈ phaseSlopeSet K T ↔
      ∃ q ∈ Finset.Icc 1 (K - 1), (q : ℝ) * (2 * π / ((K : ℝ) * T)) = α :=
  Finset.mem_image

/-- Every slope in $\mathcal{A}^\star$ maps to a phase in $\mathcal{X}^\star \cap (0, \pi)$
and in particular belongs to $\mathcal{X}^\star$. -/
theorem mem_phaseSlopeSet_mul_div_two_mem_optimal {K : ℕ} {T α : ℝ} (hK : 1 < K) (hT : 0 < T)
    (hα : α ∈ phaseSlopeSet K T) :
    α * T / 2 ∈ optimalPhaseSet K ∧ 0 < α * T / 2 ∧ α * T / 2 < π := by
  rw [mem_phaseSlopeSet_iff] at hα
  rcases hα with ⟨q, hq, rfl⟩
  rw [Finset.mem_Icc] at hq
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hK)
  have hTne : T ≠ 0 := hT.ne'
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hval : (q : ℝ) * (2 * π / ((K : ℝ) * T)) * T / 2 = (q : ℝ) * π / K := by
    field_simp [hKne, hTne]
  rw [hval]
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hq.1)
  have hqK : (q : ℝ) < K := by
    exact_mod_cast (lt_of_le_of_lt hq.2 (Nat.sub_lt (lt_trans Nat.zero_lt_one hK) Nat.zero_lt_one))
  have hgt0 : 0 < (q : ℝ) * π / K := div_pos (mul_pos hq0 Real.pi_pos) hKpos
  have hltpi : (q : ℝ) * π / K < π := by
    rw [div_lt_iff₀ hKpos, mul_comm π (K : ℝ)]
    exact mul_lt_mul_of_pos_right hqK Real.pi_pos
  have hnot : (q : ℝ) * π / K ∉ badPhaseSet := by
    rintro ⟨m, hm⟩
    have hm0 : (0 : ℝ) < (m : ℝ) * π := hm ▸ hgt0
    have hm1 : (m : ℝ) * π < 1 * π := by
      rw [one_mul]
      exact hm ▸ hltpi
    have hpos : (0 : ℝ) < m := (mul_pos_iff_of_pos_right Real.pi_pos).mp hm0
    have hlt1 : (m : ℝ) < 1 := (mul_lt_mul_iff_left₀ Real.pi_pos).mp hm1
    have : (0 : ℤ) < m ∧ m < 1 := by exact_mod_cast And.intro hpos hlt1
    omega
  refine ⟨⟨⟨(q : ℤ), by simp⟩, hnot⟩, hgt0, hltpi⟩

/-- For `1 < K` and `0 < T`, `phaseSlopeSet K T` has cardinality `K - 1`. -/
theorem card_phaseSlopeSet {K : ℕ} {T : ℝ} (hK : 1 < K) (hT : 0 < T) :
    (phaseSlopeSet K T).card = K - 1 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : 2 * π / ((K : ℝ) * T) ≠ 0 := by positivity
  rw [phaseSlopeSet, Finset.card_image_of_injective _]
  · simp [Nat.card_Icc]
  · intro a b hab
    exact Nat.cast_injective (mul_right_cancel₀ hfac hab)

/-- Every element of $\mathcal{X}^\star$ can be written uniquely as $\alpha T / 2 + m \pi$
with $\alpha \in \mathcal{A}^\star$ and $m \in \mathbb{Z}$. -/
theorem exists_phaseSlopeSet_of_mem_optimalPhaseSet {K : ℕ} {T x : ℝ} (hK : 1 < K) (hT : 0 < T)
    (hx : x ∈ optimalPhaseSet K) :
    ∃! p : {α // α ∈ phaseSlopeSet K T} × ℤ, x = p.1.1 * T / 2 + (p.2 : ℝ) * π := by
  rw [mem_optimalPhaseSet_iff] at hx
  rcases hx with ⟨⟨q, rfl⟩, hxnot⟩
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKdvd : ¬ ((K : ℤ) ∣ q) := by
    rintro ⟨m, rfl⟩
    apply hxnot
    rw [mem_badPhaseSet_iff]
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hKne]
  let m : ℤ := q / K
  let r : ℤ := q % K
  have hKint : (0 : ℤ) < K := by omega
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg q hKint.ne'
  have hr_lt : r < K := Int.emod_lt_of_pos q hKint
  have hr_ne : r ≠ 0 := by
    intro h0
    apply hKdvd
    exact Int.dvd_of_emod_eq_zero h0
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ (K : ℤ) - 1 := by omega
  let rNat : ℕ := r.toNat
  have hrNat_eq : (rNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hrNat_mem : rNat ∈ Finset.Icc 1 (K - 1) := by
    rw [Finset.mem_Icc]
    omega
  let α₀ : ℝ := (rNat : ℝ) * (2 * π / ((K : ℝ) * T))
  have hα₀ : α₀ ∈ phaseSlopeSet K T :=
    mem_phaseSlopeSet_iff.mpr ⟨rNat, hrNat_mem, rfl⟩
  have hq_eq : q = r + m * K := by
    dsimp [r, m]
    linarith [Int.emod_add_mul_ediv q K]
  have hx_eq : (q : ℝ) * π / K = α₀ * T / 2 + (m : ℝ) * π := by
    have hr_real : (rNat : ℝ) = (r : ℝ) := by exact_mod_cast hrNat_eq
    have hqr : (q : ℝ) = (r : ℝ) + (m : ℝ) * (K : ℝ) := by exact_mod_cast hq_eq
    dsimp [α₀]
    rw [hqr, hr_real]
    field_simp [hKne, hT.ne']
  refine ⟨(⟨α₀, hα₀⟩, m), hx_eq, ?_⟩
  rintro ⟨⟨α₁, hα₁⟩, m₁⟩ h1
  dsimp only at h1
  rcases mem_phaseSlopeSet_iff.mp hα₁ with ⟨q₁, hq₁, rfl⟩
  rw [Finset.mem_Icc] at hq₁
  have hq₁_val : (q₁ : ℝ) * (2 * π / ((K : ℝ) * T)) * T / 2 = (q₁ : ℝ) * π / K := by
    field_simp [hKne, hT.ne']
  rw [hq₁_val] at h1
  have hr_real : (rNat : ℝ) = (r : ℝ) := by exact_mod_cast hrNat_eq
  have hq_real : (q : ℝ) = (rNat : ℝ) + (m : ℝ) * (K : ℝ) := by
    rw [hr_real]
    exact_mod_cast hq_eq
  have hq_div : (q : ℝ) * π / K = (rNat : ℝ) * π / K + (m : ℝ) * π := by
    rw [hq_real]
    field_simp [hKne]
  have hdiff : ((rNat : ℝ) - q₁) * π / K = ((m₁ : ℝ) - m) * π := by
    calc ((rNat : ℝ) - q₁) * π / K
        = ((rNat : ℝ) * π / K + (m : ℝ) * π) - ((q₁ : ℝ) * π / K + (m : ℝ) * π) := by ring
      _ = (q : ℝ) * π / K - ((q₁ : ℝ) * π / K + (m : ℝ) * π) := by rw [← hq_div]
      _ = ((m₁ : ℝ) - m) * π := by rw [h1]; ring
  have hdiff_int : ((rNat : ℤ) - q₁ : ℤ) = (m₁ - m) * K := by
    have hmul : ((rNat : ℝ) - q₁) = ((m₁ : ℝ) - m) * K := by
      have h1' : ((rNat : ℝ) - q₁) * π = (((m₁ : ℝ) - m) * K) * π := by
        calc ((rNat : ℝ) - q₁) * π
            = (((rNat : ℝ) - q₁) * π / K) * K := by field_simp [hKne]
          _ = (((m₁ : ℝ) - m) * π) * K := by rw [hdiff]
          _ = (((m₁ : ℝ) - m) * K) * π := by ring
      exact mul_right_cancel₀ Real.pi_ne_zero h1'
    exact_mod_cast hmul
  have hm_eq : m₁ = m := by
    have hbound : -((K : ℤ)) < (rNat : ℤ) - q₁ ∧ (rNat : ℤ) - q₁ < K := by omega
    rw [hdiff_int] at hbound
    nlinarith
  subst hm_eq
  have hq_eq' : q₁ = rNat := by omega
  subst hq_eq'
  rfl

end PhaseSets

/-! ### Dirichlet Quotient $f_1$ and its Derivative $f_2$ (Appendix A) -/

section DirichletQuotient

/-- The Dirichlet quotient $f_1(x) = \frac{\sin(Kx)}{\sin(x)}$ (`eq:f1`, `eq:appen:f1`). -/
noncomputable def dirichletQuotient (K : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((K : ℝ) * x) / Real.sin x

/-- The derivative function
$f_2(x) = \frac{K\cos(Kx)}{\sin(x)} - \frac{\sin(Kx)}{\sin(x)}\cot(x)$ (`eq:f2`, `eq:appen:f2`). -/
noncomputable def dirichletQuotientDeriv (K : ℕ) (x : ℝ) : ℝ :=
  (K : ℝ) * Real.cos ((K : ℝ) * x) / Real.sin x -
    (Real.sin ((K : ℝ) * x) / Real.sin x) * Real.cot x

lemma dirichletQuotient_def (K : ℕ) (x : ℝ) :
    dirichletQuotient K x = Real.sin ((K : ℝ) * x) / Real.sin x := rfl

lemma dirichletQuotientDeriv_def (K : ℕ) (x : ℝ) :
    dirichletQuotientDeriv K x =
      (K : ℝ) * Real.cos ((K : ℝ) * x) / Real.sin x -
        (Real.sin ((K : ℝ) * x) / Real.sin x) * Real.cot x := rfl

/-- Alternative expression
$f_2(x) = \frac{K \cos(Kx)\sin(x) - \sin(Kx)\cos(x)}{\sin^2(x)}$ for $x \notin \mathcal{X}$. -/
theorem dirichletQuotientDeriv_eq_div_sq {K : ℕ} {x : ℝ} (hx : x ∉ badPhaseSet) :
    dirichletQuotientDeriv K x =
      ((K : ℝ) * Real.cos ((K : ℝ) * x) * Real.sin x -
        Real.sin ((K : ℝ) * x) * Real.cos x) / Real.sin x ^ 2 := by
  have hsin : Real.sin x ≠ 0 := by simpa using hx
  rw [dirichletQuotientDeriv, Real.cot_eq_cos_div_sin]
  field_simp [hsin]

/-- For $x \notin \mathcal{X}$, $f_1$ is differentiable at $x$ with derivative $f_2(x)$. -/
theorem hasDerivAt_dirichletQuotient {K : ℕ} {x : ℝ} (hx : x ∉ badPhaseSet) :
    HasDerivAt (dirichletQuotient K) (dirichletQuotientDeriv K x) x := by
  have hsin : Real.sin x ≠ 0 := by simpa using hx
  have hnum : HasDerivAt (fun t ↦ Real.sin ((K : ℝ) * t)) ((K : ℝ) * Real.cos ((K : ℝ) * x)) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (K : ℝ) * t) (K : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (K : ℝ)
    have hc := (Real.hasDerivAt_sin ((K : ℝ) * x)).comp x hlin
    have hfn : (Real.sin ∘ fun t : ℝ ↦ (K : ℝ) * t) = fun t ↦ Real.sin ((K : ℝ) * t) := rfl
    rw [hfn, mul_comm] at hc
    exact hc
  have hden : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
  change HasDerivAt (fun t ↦ Real.sin ((K : ℝ) * t) / Real.sin t) (dirichletQuotientDeriv K x) x
  convert hnum.div hden hsin using 1
  rw [dirichletQuotientDeriv_eq_div_sq hx]

/-- Periodicity of $|f_1(x)|$ with period $\pi$ (`lem:appen:f1`). -/
theorem abs_dirichletQuotient_periodic_pi (K : ℕ) (x : ℝ) :
    |dirichletQuotient K (x + π)| = |dirichletQuotient K x| := by
  rw [dirichletQuotient, dirichletQuotient]
  have hnum : Real.sin ((K : ℝ) * (x + π)) = (-1 : ℝ) ^ K * Real.sin ((K : ℝ) * x) := by
    rw [mul_add, Real.sin_add_nat_mul_pi]
  have hden : Real.sin (x + π) = -Real.sin x := Real.sin_add_pi x
  rw [hnum, hden, abs_div, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← abs_div]

/-- Periodicity of $f_1(x)^2$ with period $\pi$ (`lem:appen:f1`). -/
theorem sq_dirichletQuotient_periodic_pi (K : ℕ) (x : ℝ) :
    dirichletQuotient K (x + π) ^ 2 = dirichletQuotient K x ^ 2 := by
  rw [← sq_abs, abs_dirichletQuotient_periodic_pi, sq_abs]

/-- Symmetry of $|f_1(x)|$ around $\pi / 2$ (`lem:appen:f1`). -/
theorem abs_dirichletQuotient_sym_pi_div_two (K : ℕ) (x : ℝ) :
    |dirichletQuotient K (π / 2 + x)| = |dirichletQuotient K (π / 2 - x)| := by
  rw [dirichletQuotient, dirichletQuotient]
  have hden1 : Real.sin (π / 2 + x) = Real.cos x := by
    rw [add_comm, Real.sin_add_pi_div_two]
  have hden2 : Real.sin (π / 2 - x) = Real.cos x := Real.sin_pi_div_two_sub x
  rw [hden1, hden2]
  have hnum1 : Real.sin ((K : ℝ) * (π / 2 + x)) =
      Real.sin ((K : ℝ) * (π / 2)) * Real.cos ((K : ℝ) * x) +
        Real.cos ((K : ℝ) * (π / 2)) * Real.sin ((K : ℝ) * x) := by
    rw [mul_add, Real.sin_add]
  have hnum2 : Real.sin ((K : ℝ) * (π / 2 - x)) =
      Real.sin ((K : ℝ) * (π / 2)) * Real.cos ((K : ℝ) * x) -
        Real.cos ((K : ℝ) * (π / 2)) * Real.sin ((K : ℝ) * x) := by
    rw [mul_sub, Real.sin_sub]
  rw [hnum1, hnum2]
  rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsin : Real.sin (((m : ℝ) + m) * (π / 2)) = 0 := by
      have : ((m : ℝ) + m) * (π / 2) = (m : ℝ) * π := by ring
      rw [this, Real.sin_nat_mul_pi]
    push_cast
    rw [hsin]
    simp [neg_div, abs_neg]
  · have hcos : Real.cos ((2 * (m : ℝ) + 1) * (π / 2)) = 0 := by
      have : (2 * (m : ℝ) + 1) * (π / 2) = π / 2 + (m : ℝ) * π := by ring
      rw [this, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    push_cast
    rw [hcos]
    simp

/-- Symmetry of $f_1(x)^2$ around $\pi / 2$ (`lem:appen:f1`). -/
theorem sq_dirichletQuotient_sym_pi_div_two (K : ℕ) (x : ℝ) :
    dirichletQuotient K (π / 2 + x) ^ 2 = dirichletQuotient K (π / 2 - x) ^ 2 := by
  rw [← sq_abs, abs_dirichletQuotient_sym_pi_div_two, sq_abs]

/-- Periodicity of $f_2(x)^2$ with period $\pi$ (`lem:appen:f2`). -/
theorem sq_dirichletQuotientDeriv_periodic_pi (K : ℕ) (x : ℝ) :
    dirichletQuotientDeriv K (x + π) ^ 2 = dirichletQuotientDeriv K x ^ 2 := by
  rw [dirichletQuotientDeriv, dirichletQuotientDeriv]
  have hsin : Real.sin (x + π) = -Real.sin x := Real.sin_add_pi x
  have hcot : Real.cot (x + π) = Real.cot x := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_add_pi, hsin, neg_div_neg_eq]
  have hsinK : Real.sin ((K : ℝ) * (x + π)) = (-1 : ℝ) ^ K * Real.sin ((K : ℝ) * x) := by
    rw [mul_add, Real.sin_add_nat_mul_pi]
  have hcosK : Real.cos ((K : ℝ) * (x + π)) = (-1 : ℝ) ^ K * Real.cos ((K : ℝ) * x) := by
    rw [mul_add, Real.cos_add_nat_mul_pi]
  have hneg1 : ((-1 : ℝ) ^ K) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hsin, hcot, hsinK, hcosK]
  have hfac : (K : ℝ) * ((-1 : ℝ) ^ K * Real.cos ((K : ℝ) * x)) / (-Real.sin x) -
      (-1 : ℝ) ^ K * Real.sin ((K : ℝ) * x) / (-Real.sin x) * Real.cot x =
      (-(-1 : ℝ) ^ K) * ((K : ℝ) * Real.cos ((K : ℝ) * x) / Real.sin x -
        Real.sin ((K : ℝ) * x) / Real.sin x * Real.cot x) := by
    ring
  rw [hfac, mul_pow, neg_sq, hneg1, one_mul]

/-- Symmetry of $f_2(x)^2$ around $\pi / 2$ (`lem:appen:f2`). -/
theorem sq_dirichletQuotientDeriv_sym_pi_div_two (K : ℕ) (x : ℝ) :
    dirichletQuotientDeriv K (π / 2 + x) ^ 2 = dirichletQuotientDeriv K (π / 2 - x) ^ 2 := by
  rw [dirichletQuotientDeriv, dirichletQuotientDeriv]
  have hs1 : Real.sin (π / 2 + x) = Real.cos x := by
    rw [add_comm, Real.sin_add_pi_div_two]
  have hs2 : Real.sin (π / 2 - x) = Real.cos x := Real.sin_pi_div_two_sub x
  have hcot1 : Real.cot (π / 2 + x) = -Real.tan x := by
    rw [Real.cot_eq_cos_div_sin, add_comm (π / 2) x, Real.cos_add_pi_div_two,
      ← add_comm (π / 2) x, hs1, Real.tan_eq_sin_div_cos, neg_div]
  have hcot2 : Real.cot (π / 2 - x) = Real.tan x := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, hs2, Real.tan_eq_sin_div_cos]
  rw [hs1, hs2, hcot1, hcot2]
  have hsin_add : Real.sin ((K : ℝ) * (π / 2 + x)) =
      Real.sin ((K : ℝ) * (π / 2)) * Real.cos ((K : ℝ) * x) +
        Real.cos ((K : ℝ) * (π / 2)) * Real.sin ((K : ℝ) * x) := by
    rw [mul_add, Real.sin_add]
  have hsin_sub : Real.sin ((K : ℝ) * (π / 2 - x)) =
      Real.sin ((K : ℝ) * (π / 2)) * Real.cos ((K : ℝ) * x) -
        Real.cos ((K : ℝ) * (π / 2)) * Real.sin ((K : ℝ) * x) := by
    rw [mul_sub, Real.sin_sub]
  have hcos_add : Real.cos ((K : ℝ) * (π / 2 + x)) =
      Real.cos ((K : ℝ) * (π / 2)) * Real.cos ((K : ℝ) * x) -
        Real.sin ((K : ℝ) * (π / 2)) * Real.sin ((K : ℝ) * x) := by
    rw [mul_add, Real.cos_add]
  have hcos_sub : Real.cos ((K : ℝ) * (π / 2 - x)) =
      Real.cos ((K : ℝ) * (π / 2)) * Real.cos ((K : ℝ) * x) +
        Real.sin ((K : ℝ) * (π / 2)) * Real.sin ((K : ℝ) * x) := by
    rw [mul_sub, Real.cos_sub]
  rw [hsin_add, hsin_sub, hcos_add, hcos_sub]
  rcases Nat.even_or_odd K with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsin : Real.sin (((m : ℝ) + m) * (π / 2)) = 0 := by
      have : ((m : ℝ) + m) * (π / 2) = (m : ℝ) * π := by ring
      rw [this, Real.sin_nat_mul_pi]
    push_cast
    rw [hsin]
    simp only [zero_mul, sub_zero, add_zero, zero_add]
    ring_nf
  · have hcos : Real.cos ((2 * (m : ℝ) + 1) * (π / 2)) = 0 := by
      have : (2 * (m : ℝ) + 1) * (π / 2) = π / 2 + (m : ℝ) * π := by ring
      rw [this, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    push_cast
    rw [hcos]
    simp only [zero_mul, zero_sub, zero_add]
    ring_nf

end DirichletQuotient

end Papers.arxiv_2208_00851
