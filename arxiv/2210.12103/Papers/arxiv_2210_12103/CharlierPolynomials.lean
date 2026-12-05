module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Charlier Polynomials, Orthogonality, and Joint Factorial Moment Convergence

This module develops the Charlier-polynomial and truncated Bonferroni machinery used in the
small subgraph conditioning method (Delcourt–Huq–Prałat, `arXiv:2210.12103`, Subsection 1.1):

1. **Charlier polynomials & orthogonality (`charlierPoly`, `hasSum_poisson_charlierPoly_mul`)**:
   explicit falling-factorial expansion, truncated exponential generating bound, and
   $\mathrm{Poisson}(\lambda)$ orthogonality.
2. **Polynomial expansions in falling factorials
   (`exists_descFactorial_poly_expansion`, `exists_sq_charlier_descFactorial_expansion`)**:
   expansion of truncated Charlier products and squared Charlier products in joint falling
   factorials.
3. **Convergence in distribution via joint falling factorials
   (`tendsto_prob_eq_of_descFactorial_moments`)**:
   truncated Bonferroni / inclusion-exclusion proof that convergence of joint falling factorial
   moments implies convergence of finite-dimensional cell probabilities to independent Poisson
   laws.

## Main declarations

* `Papers.arxiv_2210_12103.charlierPoly`,
  `Papers.arxiv_2210_12103.hasSum_poisson_charlierPoly_mul`,
  `Papers.arxiv_2210_12103.exists_descFactorial_poly_expansion`,
  `Papers.arxiv_2210_12103.exists_sq_charlier_descFactorial_expansion`,
  `Papers.arxiv_2210_12103.tendsto_prob_eq_of_descFactorial_moments`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Subsection 1.1
`(a)`–`(d)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2210_12103

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∏ i ∈ s, f i n) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; exact integrable_zero _ _ _
    | @insert i t hi ih =>
      intro hft
      simp only [Finset.sum_insert hi]
      exact (hft i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hft j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (hint s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-! ### 1. Charlier Polynomials and Elementary $L^2$ Small Subgraph Conditioning -/

/-- The `s`-th Charlier polynomial
$C_s(\lambda; x) = \sum_{u=0}^s \binom{s}{u} (-\lambda)^{s-u} [x]_u$ evaluated at `x : ℕ`. -/
def charlierPoly (lam : ℝ) (s x : ℕ) : ℝ :=
  ∑ u ∈ Finset.range (s + 1), (s.choose u : ℝ) * (-lam) ^ (s - u) * (x.descFactorial u : ℝ)

@[simp]
lemma charlierPoly_zero (lam : ℝ) (x : ℕ) :
    charlierPoly lam 0 x = 1 := by
  simp [charlierPoly]

/-- Tilted expectation identity $\sum_{u=0}^s \binom{s}{u} (-\lambda)^{s-u} (\lambda(1+\delta))^u
= (\lambda \delta)^s$. -/
lemma sum_choose_mul_neg_pow_mul_tilted_pow (lam delta : ℝ) (s : ℕ) :
    ∑ u ∈ Finset.range (s + 1),
      (s.choose u : ℝ) * (-lam) ^ (s - u) * (lam * (1 + delta)) ^ u =
      (lam * delta) ^ s := by
  have hbin : (lam * (1 + delta) + -lam) ^ s =
      ∑ u ∈ Finset.range (s + 1),
        (lam * (1 + delta)) ^ u * (-lam) ^ (s - u) * (s.choose u : ℝ) :=
    add_pow (lam * (1 + delta)) (-lam) s
  have hbase : lam * (1 + delta) + -lam = lam * delta := by ring
  rw [hbase] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Truncated exponential generating expansion of Charlier polynomials:
$$\sum_{s=0}^D \frac{\delta^s}{s!} C_s(\lambda; x) =
  \sum_{u=0}^D \frac{\delta^u [x]_u}{u!} \sum_{t=0}^{D - u} \frac{(-\lambda \delta)^t}{t!}.$$ -/
theorem sum_charlierPoly_mul_pow_div_factorial (lam delta : ℝ) (D x : ℕ) :
    ∑ s ∈ Finset.range (D + 1), (delta ^ s / (s ! : ℝ)) * charlierPoly lam s x =
      ∑ u ∈ Finset.range (D + 1),
        ((delta ^ u * (x.descFactorial u : ℝ)) / (u ! : ℝ)) *
          (∑ t ∈ Finset.range (D + 1 - u), ((-lam * delta) ^ t / (t ! : ℝ))) := by
  simp only [charlierPoly, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨s, u⟩ hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢
    dsimp only at hp ⊢
    exact ⟨by omega, by omega⟩
  · rintro ⟨s₁, u₁⟩ hp₁ ⟨s₂, u₂⟩ hp₂ heq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
    dsimp only at hp₁ hp₂ heq
    rw [Sigma.mk.inj_iff] at heq
    rcases heq with ⟨rfl, ht⟩
    have ht' : s₁ - u₁ = s₂ - u₁ := eq_of_heq ht
    have hs : s₁ = s₂ := by omega
    subst hs
    rfl
  · rintro ⟨u, t⟩ hq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
    dsimp only at hq
    refine ⟨⟨u + t, u⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
      dsimp only
      exact ⟨by omega, by omega⟩
    · dsimp only
      simp
  · rintro ⟨s, u⟩ hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
    dsimp only at hp
    have hu_le : u ≤ s := Nat.le_of_lt_succ hp.2
    have hfac : ((s.choose u : ℝ) * (u ! : ℝ) * ((s - u)! : ℝ)) = (s ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hu_le
    have hpow : delta ^ s * (-lam) ^ (s - u) = delta ^ u * (-lam * delta) ^ (s - u) := by
      calc delta ^ s * (-lam) ^ (s - u)
          = delta ^ (u + (s - u)) * (-lam) ^ (s - u) := by rw [Nat.add_sub_of_le hu_le]
        _ = delta ^ u * (delta ^ (s - u) * (-lam) ^ (s - u)) := by rw [pow_add]; ring
        _ = delta ^ u * (-lam * delta) ^ (s - u) := by rw [← mul_pow, mul_comm delta (-lam)]
    have hfac_u : (u ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    have hfac_t : ((s - u)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - u))
    have hfac_s : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hch_ne : (s.choose u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hu_le).ne'
    rw [← hfac]
    field_simp [hfac_u, hfac_t, hfac_s, hch_ne]
    rw [← neg_mul]
    linear_combination (x.descFactorial u : ℝ) * hpow

/-- Uniform strict positivity of the truncated Charlier generating polynomial on `{x | x ≤ B}`
whenever `0 < lam` and `0 < 1 + delta`. -/
theorem exists_trunc_charlier_lower_bound {lam delta : ℝ} (hdelta : 0 < 1 + delta) (B : ℕ) :
    ∃ (D₀ : ℕ) (c : ℝ), B ≤ D₀ ∧ 0 < c ∧
      ∀ D ≥ D₀, ∀ x ≤ B,
        c ≤ ∑ s ∈ Finset.range (D + 1), (delta ^ s / (s ! : ℝ)) * charlierPoly lam s x := by
  let limVal (x : ℕ) : ℝ := Real.exp (-lam * delta) * (1 + delta) ^ x
  have hlim_pos : ∀ x ≤ B, 0 < limVal x := fun x _ ↦
    mul_pos (Real.exp_pos _) (pow_pos hdelta x)
  have hne_img : ((Finset.range (B + 1)).image limVal).Nonempty :=
    Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos B)⟩ _
  let c : ℝ := ((Finset.range (B + 1)).image limVal).min' hne_img / 2
  have hc_pos : 0 < c := by
    dsimp only [c]
    have hmin_pos : 0 < ((Finset.range (B + 1)).image limVal).min' hne_img := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact hlim_pos x (Nat.le_of_lt_succ (Finset.mem_range.mp hx))
    linarith
  have ht : ∀ u : ℕ,
      Tendsto (fun D : ℕ ↦ ∑ t ∈ Finset.range (D + 1 - u), ((-lam * delta) ^ t / (t ! : ℝ)))
        atTop (𝓝 (Real.exp (-lam * delta))) := by
    intro u
    have hexp := (hasSum_pow_div_factorial (-lam * delta)).tendsto_sum_nat
    exact hexp.comp (tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + u, fun D hD ↦ by omega⟩)
  have hconv : ∀ x ≤ B,
      Tendsto (fun D : ℕ ↦
        ∑ s ∈ Finset.range (D + 1), (delta ^ s / (s ! : ℝ)) * charlierPoly lam s x)
        atTop (𝓝 (limVal x)) := by
    intro x hxB
    have hlim_eq : limVal x =
        ∑ u ∈ Finset.range (B + 1),
          ((delta ^ u * (x.descFactorial u : ℝ)) / (u ! : ℝ)) * Real.exp (-lam * delta) := by
      have hsub : Finset.range (x + 1) ⊆ Finset.range (B + 1) :=
        Finset.range_mono (by omega)
      have hsum_x : (1 + delta) ^ x =
          ∑ u ∈ Finset.range (x + 1), (delta ^ u * (x.descFactorial u : ℝ)) / (u ! : ℝ) := by
        rw [add_comm 1 delta, add_pow delta 1 x]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hdf : (x.descFactorial u : ℝ) = (u ! : ℝ) * (x.choose u : ℝ) := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose x u
        have hfac_u : (u ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
        rw [hdf, one_pow, mul_one]
        field_simp [hfac_u]
      have hsum_B :
          (∑ u ∈ Finset.range (x + 1), (delta ^ u * (x.descFactorial u : ℝ)) / (u ! : ℝ)) =
          ∑ u ∈ Finset.range (B + 1), (delta ^ u * (x.descFactorial u : ℝ)) / (u ! : ℝ) := by
        refine Finset.sum_subset hsub fun u _ hnot ↦ ?_
        have hlt : x < u := by rw [Finset.mem_range] at hnot; omega
        simp [Nat.descFactorial_of_lt hlt]
      dsimp only [limVal]
      rw [hsum_x, hsum_B, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hlim_eq]
    have hsum_t :
        Tendsto (fun D : ℕ ↦ ∑ u ∈ Finset.range (B + 1),
          ((delta ^ u * (x.descFactorial u : ℝ)) / (u ! : ℝ)) *
            (∑ t ∈ Finset.range (D + 1 - u), ((-lam * delta) ^ t / (t ! : ℝ))))
          atTop
          (𝓝 (∑ u ∈ Finset.range (B + 1),
            ((delta ^ u * (x.descFactorial u : ℝ)) / (u ! : ℝ)) * Real.exp (-lam * delta))) :=
      tendsto_finset_sum _ fun u _ ↦ tendsto_const_nhds.mul (ht u)
    refine hsum_t.congr' ?_
    filter_upwards [eventually_ge_atTop B] with D hD
    rw [sum_charlierPoly_mul_pow_div_factorial]
    have hB_cut : (∑ u ∈ Finset.range (B + 1),
        ((delta ^ u * (x.descFactorial u : ℝ)) / (u ! : ℝ)) *
          (∑ t ∈ Finset.range (D + 1 - u), ((-lam * delta) ^ t / (t ! : ℝ)))) =
        ∑ u ∈ Finset.range (x + 1),
          ((delta ^ u * (x.descFactorial u : ℝ)) / (u ! : ℝ)) *
            (∑ t ∈ Finset.range (D + 1 - u), ((-lam * delta) ^ t / (t ! : ℝ))) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hnot ↦ ?_
      have hlt : x < u := by
        rw [Finset.mem_range] at hnot
        omega
      simp [Nat.descFactorial_of_lt hlt]
    rw [hB_cut]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hnot ↦ ?_
    have hlt : x < u := by
      rw [Finset.mem_range] at hnot
      omega
    simp [Nat.descFactorial_of_lt hlt]
  have hev_all : ∀ᶠ D : ℕ in atTop, ∀ x ∈ Finset.range (B + 1),
      c ≤ ∑ s ∈ Finset.range (D + 1), (delta ^ s / (s ! : ℝ)) * charlierPoly lam s x := by
    rw [eventually_all_finset]
    intro x hx
    have hxB : x ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    have hcle : c < limVal x := by
      have hmin_le : ((Finset.range (B + 1)).image limVal).min' hne_img ≤ limVal x :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      dsimp only [c]
      linarith [hlim_pos x hxB]
    exact (hconv x hxB).eventually (Ici_mem_nhds hcle)
  rcases eventually_atTop.mp hev_all with ⟨D₁, hD₁⟩
  refine ⟨max B D₁, c, le_max_left _ _, hc_pos, fun D hD x hx ↦ ?_⟩
  exact hD₁ D ((le_max_right B D₁).trans hD) x (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))

/-- Poisson expectation of falling factorials:
$e^{-\lambda} \sum_{x=0}^{\infty} \frac{\lambda^x}{x!} [x]_u = \lambda^u$. -/
lemma hasSum_poisson_descFactorial (lam : ℝ) (u : ℕ) :
    HasSum (fun x : ℕ ↦ Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * (x.descFactorial u : ℝ))
      (lam ^ u) := by
  have hexp := (hasSum_pow_div_factorial lam).mul_left (Real.exp (-lam) * lam ^ u)
  have hval : Real.exp (-lam) * lam ^ u * Real.exp lam = lam ^ u := by
    calc Real.exp (-lam) * lam ^ u * Real.exp lam
        = (Real.exp (-lam) * Real.exp lam) * lam ^ u := by ring
      _ = 1 * lam ^ u := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ = lam ^ u := one_mul _
  rw [hval] at hexp
  have h0 : ∑ i ∈ Finset.range u,
      Real.exp (-lam) * (lam ^ i / (i ! : ℝ)) * (i.descFactorial u : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hi)]
  have hshift := (hasSum_nat_add_iff u
    (f := fun x : ℕ ↦ Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * (x.descFactorial u : ℝ))
    (g := lam ^ u)).mp
  rw [h0, add_zero] at hshift
  refine hshift ?_
  convert hexp using 1
  ext y
  have hdf : ((y + u).descFactorial u : ℝ) * (y ! : ℝ) = ((y + u)! : ℝ) := by
    have h1 : (y + u).descFactorial u = (u ! : ℕ) * (y + u).choose u :=
      Nat.descFactorial_eq_factorial_mul_choose (y + u) u
    have h2 : (y + u).choose u * (u ! : ℕ) * (y ! : ℕ) = (y + u)! := by
      simpa [Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left u y)
    have h3 : (y + u).descFactorial u * (y !) = (y + u)! := by
      calc (y + u).descFactorial u * (y !)
          = (u !) * (y + u).choose u * (y !) := by rw [h1]
        _ = (y + u).choose u * (u !) * (y !) := by ring
        _ = (y + u)! := h2
    exact_mod_cast h3
  have hfac_y : (y ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
  have hfac_yu : ((y + u)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y + u))
  rw [pow_add, mul_comm (lam ^ y) (lam ^ u)]
  field_simp [hfac_y, hfac_yu]
  calc lam ^ u * lam ^ y * ((y + u).descFactorial u : ℝ) * (y ! : ℝ)
      = lam ^ u * lam ^ y * (((y + u).descFactorial u : ℝ) * (y ! : ℝ)) := by ring
    _ = lam ^ u * lam ^ y * ((y + u)! : ℝ) := by rw [hdf]

/-- Forward difference of Charlier polynomials:
$C_{s+1}(\lambda; x + 1) - C_{s+1}(\lambda; x) = (s + 1) C_s(\lambda; x)$. -/
lemma charlierPoly_succ_sub_charlierPoly (lam : ℝ) (s x : ℕ) :
    charlierPoly lam (s + 1) (x + 1) - charlierPoly lam (s + 1) x =
      ((s + 1 : ℕ) : ℝ) * charlierPoly lam s x := by
  dsimp only [charlierPoly]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.descFactorial_zero, sub_self,
    add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_le : u ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  have hsub_df : (((x + 1).descFactorial (u + 1) : ℝ) - (x.descFactorial (u + 1) : ℝ)) =
      ((u + 1 : ℕ) : ℝ) * (x.descFactorial u : ℝ) := by
    have h1 : (x + 1).descFactorial (u + 1) = (x + 1) * x.descFactorial u :=
      Nat.succ_descFactorial_succ x u
    have h2 : x.descFactorial (u + 1) = (x - u) * x.descFactorial u :=
      Nat.descFactorial_succ x u
    by_cases hux : u ≤ x
    · have hnat : (x + 1).descFactorial (u + 1) - x.descFactorial (u + 1) =
          (u + 1) * x.descFactorial u := by
        rw [h1, h2, ← Nat.sub_mul]
        congr 1
        omega
      have hle_df : x.descFactorial (u + 1) ≤ (x + 1).descFactorial (u + 1) := by
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ (by omega)
      have hcast : (((x + 1).descFactorial (u + 1) - x.descFactorial (u + 1) : ℕ) : ℝ) =
          ((x + 1).descFactorial (u + 1) : ℝ) - (x.descFactorial (u + 1) : ℝ) :=
        Nat.cast_sub hle_df
      rw [← hcast, hnat]
      push_cast
      ring
    · rw [Nat.descFactorial_of_lt (by omega : x + 1 < u + 1),
        Nat.descFactorial_of_lt (by omega : x < u + 1),
        Nat.descFactorial_of_lt (by omega : x < u)]
      simp
  have hchoose : (((s + 1).choose (u + 1) : ℝ) * ((u + 1 : ℕ) : ℝ)) =
      ((s + 1 : ℕ) : ℝ) * (s.choose u : ℝ) := by
    have h1 : (s + 1).choose (u + 1) * ((u + 1)!) * ((s - u)!) = (s + 1)! := by
      simpa [Nat.succ_sub_succ] using
        Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hu_le)
    have h2 : s.choose u * (u !) * ((s - u)!) = s ! :=
      Nat.choose_mul_factorial_mul_factorial hu_le
    have h3 : (s + 1).choose (u + 1) * (u + 1) * ((u !) * ((s - u)!)) =
        (s + 1) * s.choose u * ((u !) * ((s - u)!)) := by
      calc (s + 1).choose (u + 1) * (u + 1) * ((u !) * ((s - u)!))
          = (s + 1).choose (u + 1) * ((u + 1) * (u !)) * ((s - u)!) := by ring
        _ = (s + 1).choose (u + 1) * ((u + 1)!) * ((s - u)!) := by rw [← Nat.factorial_succ]
        _ = (s + 1)! := h1
        _ = (s + 1) * (s !) := Nat.factorial_succ s
        _ = (s + 1) * (s.choose u * (u !) * ((s - u)!)) := by rw [← h2]
        _ = (s + 1) * s.choose u * ((u !) * ((s - u)!)) := by ring
    have hpos : 0 < (u !) * ((s - u)!) :=
      Nat.mul_pos (Nat.factorial_pos u) (Nat.factorial_pos (s - u))
    exact_mod_cast Nat.eq_of_mul_eq_mul_right hpos h3
  rw [Nat.succ_sub_succ, ← mul_sub, hsub_df]
  calc ((s + 1).choose (u + 1) : ℝ) * (-lam) ^ (s - u) *
        (((u + 1 : ℕ) : ℝ) * (x.descFactorial u : ℝ))
      = (((s + 1).choose (u + 1) : ℝ) * ((u + 1 : ℕ) : ℝ)) *
          ((-lam) ^ (s - u) * (x.descFactorial u : ℝ)) := by ring
    _ = ((s + 1 : ℕ) : ℝ) * ((s.choose u : ℝ) * (-lam) ^ (s - u) * (x.descFactorial u : ℝ)) := by
        rw [hchoose]; ring

/-- Raising recurrence for Charlier polynomials:
$\lambda C_{s+1}(\lambda; 0) = -\lambda^2 C_s(\lambda; 0)$ and
$\lambda C_{s+1}(\lambda; x + 1) =
  -\lambda^2 C_s(\lambda; x + 1) + \lambda (x + 1) C_s(\lambda; x)$. -/
lemma mul_charlierPoly_succ_zero (lam : ℝ) (s : ℕ) :
    lam * charlierPoly lam (s + 1) 0 = -lam ^ 2 * charlierPoly lam s 0 := by
  simp only [charlierPoly, Finset.sum_range_succ', Nat.descFactorial_zero,
    Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero, Finset.sum_const_zero,
    Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  rw [pow_succ']
  ring

lemma mul_charlierPoly_succ_succ (lam : ℝ) (s x : ℕ) :
    lam * charlierPoly lam (s + 1) (x + 1) =
      -lam ^ 2 * charlierPoly lam s (x + 1) + lam * ((x + 1 : ℕ) : ℝ) * charlierPoly lam s x := by
  dsimp only [charlierPoly]
  rw [Finset.sum_range_succ (n := s + 1), Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
    one_mul, one_mul, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.descFactorial_zero, Nat.sub_zero]
  have hmid :
      ∑ u ∈ Finset.range s,
        ((s + 1).choose (u + 1) : ℝ) * (-lam) ^ (s + 1 - (u + 1)) *
          ((x + 1).descFactorial (u + 1) : ℝ) =
      (∑ u ∈ Finset.range s,
        (-lam) * ((s.choose (u + 1) : ℝ) * (-lam) ^ (s - (u + 1)) *
          ((x + 1).descFactorial (u + 1) : ℝ))) +
      (∑ u ∈ Finset.range s,
        (s.choose u : ℝ) * (-lam) ^ (s - u) * ((x + 1).descFactorial (u + 1) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu_lt : u < s := Finset.mem_range.mp hu
    have hch_nat : (s + 1).choose (u + 1) = s.choose (u + 1) + s.choose u :=
      (Nat.choose_succ_succ s u).trans (Nat.add_comm _ _)
    have hch : ((s + 1).choose (u + 1) : ℝ) =
        (s.choose (u + 1) : ℝ) + (s.choose u : ℝ) := by
      exact_mod_cast hch_nat
    have hsub : s + 1 - (u + 1) = s - u := by omega
    have hsub2 : s - u = (s - (u + 1)) + 1 := by omega
    rw [hch, hsub, add_mul, add_mul]
    congr 1
    rw [hsub2, pow_succ']
    ring
  rw [hmid, ← Finset.mul_sum, Finset.sum_range_succ' (n := s), Nat.choose_zero_right,
    Nat.cast_one, one_mul, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
    Finset.sum_range_succ (n := s), Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
    one_mul, one_mul]
  have hshift :
      ∑ u ∈ Finset.range (s + 1),
        (s.choose u : ℝ) * (-lam) ^ (s - u) * ((x + 1).descFactorial (u + 1) : ℝ) =
      ((x + 1 : ℕ) : ℝ) *
        ∑ u ∈ Finset.range (s + 1),
          (s.choose u : ℝ) * (-lam) ^ (s - u) * (x.descFactorial u : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hdf : ((x + 1).descFactorial (u + 1) : ℝ) =
        ((x + 1 : ℕ) : ℝ) * (x.descFactorial u : ℝ) := by
      exact_mod_cast Nat.succ_descFactorial_succ x u
    rw [hdf]
    ring
  have htot_shift :
      (∑ u ∈ Finset.range s,
        (s.choose u : ℝ) * (-lam) ^ (s - u) * ((x + 1).descFactorial (u + 1) : ℝ)) +
        ((x + 1).descFactorial (s + 1) : ℝ) =
      ∑ u ∈ Finset.range (s + 1),
        (s.choose u : ℝ) * (-lam) ^ (s - u) * ((x + 1).descFactorial (u + 1) : ℝ) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
      one_mul, one_mul]
  have hsum_pos :
      (∑ u ∈ Finset.range s,
        (s.choose u : ℝ) * (-lam) ^ (s - u) * ((x + 1).descFactorial (u + 1) : ℝ)) =
      (∑ u ∈ Finset.range (s + 1),
        (s.choose u : ℝ) * (-lam) ^ (s - u) * ((x + 1).descFactorial (u + 1) : ℝ)) -
        ((x + 1).descFactorial (s + 1) : ℝ) := by
    linarith [htot_shift]
  rw [hsum_pos, hshift, Finset.sum_range_succ (n := s), Nat.choose_self, Nat.sub_self,
    pow_zero, Nat.cast_one, one_mul, one_mul]
  ring

/-- Orthogonality of Charlier polynomials under $\mathrm{Poisson}(\lambda)$ for $\lambda > 0$:
$$e^{-\lambda} \sum_{x=0}^{\infty} \frac{\lambda^x}{x!} C_{s_1}(\lambda; x) C_{s_2}(\lambda; x)
  = \begin{cases}
      s_1! \, \lambda^{s_1} & \text{if } s_1 = s_2, \\
      0 & \text{if } s_1 \ne s_2.
    \end{cases}$$ -/
theorem hasSum_poisson_charlierPoly_mul {lam : ℝ} (hlam : 0 < lam) :
    ∀ (s₁ s₂ : ℕ),
      HasSum (fun x : ℕ ↦
        Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * charlierPoly lam s₁ x * charlierPoly lam s₂ x)
        (if s₁ = s₂ then (s₁ ! : ℝ) * lam ^ s₁ else 0)
  | 0, 0 => by
    simpa using (hasSum_poisson_descFactorial lam 0)
  | 0, s₂ + 1 => by
    have h0 : HasSum (fun x : ℕ ↦
        Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * charlierPoly lam (s₂ + 1) x) 0 := by
      have hsum : HasSum (fun x : ℕ ↦
          ∑ u ∈ Finset.range (s₂ + 2),
            ((s₂ + 1).choose u : ℝ) * (-lam) ^ (s₂ + 1 - u) *
              (Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * (x.descFactorial u : ℝ)))
          (∑ u ∈ Finset.range (s₂ + 2),
            ((s₂ + 1).choose u : ℝ) * (-lam) ^ (s₂ + 1 - u) * lam ^ u) :=
        hasSum_sum fun u _ ↦ (hasSum_poisson_descFactorial lam u).mul_left _
      have hzero : ∑ u ∈ Finset.range (s₂ + 2),
          ((s₂ + 1).choose u : ℝ) * (-lam) ^ (s₂ + 1 - u) * lam ^ u = 0 := by
        simpa [sub_self, zero_pow (Nat.succ_ne_zero s₂)] using
          sum_choose_mul_neg_pow_mul_tilted_pow lam 0 (s₂ + 1)
      rw [hzero] at hsum
      convert hsum using 1
      ext x
      dsimp only [charlierPoly]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    simpa using h0
  | s₁ + 1, 0 => by
    have h0 := hasSum_poisson_charlierPoly_mul hlam 0 (s₁ + 1)
    simpa [mul_comm, mul_left_comm, mul_assoc] using h0
  | s₁ + 1, s₂ + 1 => by
    have ih1 := (hasSum_poisson_charlierPoly_mul hlam s₁ (s₂ + 1)).mul_left (-lam)
    have hshift :
        HasSum (fun x : ℕ ↦
          Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * (x : ℝ) *
            charlierPoly lam s₁ (x - 1) * charlierPoly lam (s₂ + 1) x)
          (lam * ((if s₁ = s₂ + 1 then (s₁ ! : ℝ) * lam ^ s₁ else 0) +
            ((s₂ + 1 : ℕ) : ℝ) * (if s₁ = s₂ then (s₁ ! : ℝ) * lam ^ s₁ else 0))) := by
      have hshift_zero :
          (∑ i ∈ Finset.range 1,
            Real.exp (-lam) * (lam ^ i / (i ! : ℝ)) * (i : ℝ) *
              charlierPoly lam s₁ (i - 1) * charlierPoly lam (s₂ + 1) i) = 0 := by
        simp
      have hshift_imp := (hasSum_nat_add_iff 1
        (f := fun x : ℕ ↦
          Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * (x : ℝ) *
            charlierPoly lam s₁ (x - 1) * charlierPoly lam (s₂ + 1) x)
        (g := lam * ((if s₁ = s₂ + 1 then (s₁ ! : ℝ) * lam ^ s₁ else 0) +
          ((s₂ + 1 : ℕ) : ℝ) * (if s₁ = s₂ then (s₁ ! : ℝ) * lam ^ s₁ else 0)))).mp
      rw [hshift_zero, add_zero] at hshift_imp
      refine hshift_imp ?_
      have htot := ((hasSum_poisson_charlierPoly_mul hlam s₁ (s₂ + 1)).add
        ((hasSum_poisson_charlierPoly_mul hlam s₁ s₂).mul_left ((s₂ + 1 : ℕ) : ℝ))).mul_left lam
      convert htot using 1
      ext y
      have hfac : ((y + 1)! : ℝ) = ((y + 1 : ℕ) : ℝ) * (y ! : ℝ) := by
        exact_mod_cast Nat.factorial_succ y
      have hy_ne : ((y + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac_y : (y ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
      have hdiff := charlierPoly_succ_sub_charlierPoly lam s₂ y
      have hc2 : charlierPoly lam (s₂ + 1) (y + 1) =
          charlierPoly lam (s₂ + 1) y + ((s₂ + 1 : ℕ) : ℝ) * charlierPoly lam s₂ y := by
        linarith
      rw [Nat.add_sub_cancel, pow_succ', hfac, hc2]
      field_simp [hy_ne, hfac_y]
    have hcomb := ih1.add hshift
    convert hcomb using 1
    · ext x
      cases x with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        have hrec := mul_charlierPoly_succ_zero lam s₁
        have hrec' : charlierPoly lam (s₁ + 1) 0 = -lam * charlierPoly lam s₁ 0 := by
          have : lam * (charlierPoly lam (s₁ + 1) 0 - -lam * charlierPoly lam s₁ 0) = 0 := by
            linarith [hrec]
          rcases mul_eq_zero.mp this with h0 | h1
          · exact absurd h0 hlam.ne'
          · linarith
        rw [hrec']
        ring
      | succ x =>
        have hrec := mul_charlierPoly_succ_succ lam s₁ x
        have hrec' : charlierPoly lam (s₁ + 1) (x + 1) =
            -lam * charlierPoly lam s₁ (x + 1) + ((x + 1 : ℕ) : ℝ) * charlierPoly lam s₁ x := by
          have : lam * (charlierPoly lam (s₁ + 1) (x + 1) -
              (-lam * charlierPoly lam s₁ (x + 1) +
                ((x + 1 : ℕ) : ℝ) * charlierPoly lam s₁ x)) = 0 := by
            linarith [hrec]
          rcases mul_eq_zero.mp this with h0 | h1
          · exact absurd h0 hlam.ne'
          · linarith
        rw [Nat.add_sub_cancel, hrec']
        ring
    · by_cases heq : s₁ = s₂
      · subst heq
        simp [Nat.factorial_succ, pow_succ']
        ring
      · by_cases heq2 : s₁ = s₂ + 1
        · subst heq2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          ring
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq,
            ite_eq_right_iff.mpr fun h ↦ absurd h heq2,
            ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          ring

/-! ### 2. Main Theorems for Random `9`-Regular Graphs (`Theorem 1.1` & Corollary) -/

/-- Auxiliary polynomial-moment transfer: any polynomial in `X_{m, 0}, …, X_{m, K - 1}` converges in
expectation under `ℙ_m` (when falling factorials converge to `∏ λ_r^{j_r}`) and under the
`Y_m`-tilted measure (when falling factorials converge to `∏ μ_r^{j_r}`). -/
lemma exists_descFactorial_poly_expansion (K D : ℕ) (lam delta : Fin K → ℝ) :
    ∃ (M : ℕ) (coeff : (Fin K → Fin (M + 1)) → ℝ),
      (∀ x : Fin K → ℕ,
        (∏ r : Fin K, ∑ s ∈ Finset.range (D + 1),
          ((delta r) ^ s / (s ! : ℝ)) * charlierPoly (lam r) s (x r)) =
        ∑ j : Fin K → Fin (M + 1),
          coeff j * ∏ r : Fin K, ((x r).descFactorial (j r).val : ℝ)) ∧
      (∑ j : Fin K → Fin (M + 1),
        coeff j * ∏ r : Fin K, (lam r * (1 + delta r)) ^ (j r).val) =
        ∏ r : Fin K, ∑ s ∈ Finset.range (D + 1),
          ((lam r * (delta r) ^ 2) ^ s / (s ! : ℝ)) := by
  refine ⟨D, fun j ↦ ∏ r : Fin K,
      ((delta r) ^ (j r).val / ((j r).val ! : ℝ)) *
        (∑ t ∈ Finset.range (D + 1 - (j r).val),
          ((-lam r * delta r) ^ t / (t ! : ℝ))), ?_, ?_⟩
  · intro x
    simp_rw [sum_charlierPoly_mul_pow_div_factorial]
    symm
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun r (u : Fin (D + 1)) ↦
      ((delta r) ^ u.val / (u.val ! : ℝ)) *
        (∑ t ∈ Finset.range (D + 1 - u.val), ((-lam r * delta r) ^ t / (t ! : ℝ))) *
        ((x r).descFactorial u.val : ℝ))]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [Finset.mem_range.mp hu, ↓reduceDIte]
    ring
  · have hprod :
        (∑ j : Fin K → Fin (D + 1),
          (∏ r : Fin K,
            ((delta r) ^ (j r).val / ((j r).val ! : ℝ)) *
              (∑ t ∈ Finset.range (D + 1 - (j r).val),
                ((-lam r * delta r) ^ t / (t ! : ℝ)))) *
            ∏ r : Fin K, (lam r * (1 + delta r)) ^ (j r).val) =
        ∏ r : Fin K, ∑ u ∈ Finset.range (D + 1),
          ((delta r) ^ u / (u ! : ℝ)) *
            (∑ t ∈ Finset.range (D + 1 - u), ((-lam r * delta r) ^ t / (t ! : ℝ))) *
            (lam r * (1 + delta r)) ^ u := by
      symm
      simp_rw [← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun r (u : Fin (D + 1)) ↦
        ((delta r) ^ u.val / (u.val ! : ℝ)) *
          (∑ t ∈ Finset.range (D + 1 - u.val), ((-lam r * delta r) ^ t / (t ! : ℝ))) *
          (lam r * (1 + delta r)) ^ u.val)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_fin_eq_sum_range]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [Finset.mem_range.mp hu, ↓reduceDIte]
    rw [hprod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hrew :
        (∑ u ∈ Finset.range (D + 1),
          ((delta r) ^ u / (u ! : ℝ)) *
            (∑ t ∈ Finset.range (D + 1 - u), ((-lam r * delta r) ^ t / (t ! : ℝ))) *
            (lam r * (1 + delta r)) ^ u) =
        ∑ s ∈ Finset.range (D + 1),
          ((delta r) ^ s / (s ! : ℝ)) *
            (∑ u ∈ Finset.range (s + 1),
              (s.choose u : ℝ) * (-lam r) ^ (s - u) * (lam r * (1 + delta r)) ^ u) := by
      have h1 := sum_charlierPoly_mul_pow_div_factorial (lam r) (delta r) D 0
      -- Use the exact same index bijection `(s, u) ↦ (u, s - u)` on `range (D + 1)`
      simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_sigma']
      symm
      refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · rintro ⟨s, u⟩ hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢
        dsimp only at hp ⊢
        exact ⟨by omega, by omega⟩
      · rintro ⟨s₁, u₁⟩ hp₁ ⟨s₂, u₂⟩ hp₂ heq
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
        dsimp only at hp₁ hp₂ heq
        rw [Sigma.mk.inj_iff] at heq
        rcases heq with ⟨rfl, ht⟩
        have ht' : s₁ - u₁ = s₂ - u₁ := eq_of_heq ht
        have hs : s₁ = s₂ := by omega
        subst hs
        rfl
      · rintro ⟨u, t⟩ hq
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq
        dsimp only at hq
        refine ⟨⟨u + t, u⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
          dsimp only
          exact ⟨by omega, by omega⟩
        · dsimp only
          simp
      · rintro ⟨s, u⟩ hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
        dsimp only at hp
        have hu_le : u ≤ s := Nat.le_of_lt_succ hp.2
        have hfac : ((s.choose u : ℝ) * (u ! : ℝ) * ((s - u)! : ℝ)) = (s ! : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hu_le
        have hpow : delta r ^ s * (-lam r) ^ (s - u) =
            delta r ^ u * (-lam r * delta r) ^ (s - u) := by
          calc delta r ^ s * (-lam r) ^ (s - u)
              = delta r ^ (u + (s - u)) * (-lam r) ^ (s - u) := by rw [Nat.add_sub_of_le hu_le]
            _ = delta r ^ u * (delta r ^ (s - u) * (-lam r) ^ (s - u)) := by rw [pow_add]; ring
            _ = delta r ^ u * (-lam r * delta r) ^ (s - u) := by
                rw [← mul_pow, mul_comm (delta r) (-lam r)]
        have hfac_u : (u ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
        have hfac_t : ((s - u)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (s - u))
        have hfac_s : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        have hch_ne : (s.choose u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hu_le).ne'
        rw [← hfac]
        field_simp [hfac_u, hfac_t, hfac_s, hch_ne]
        rw [← neg_mul]
        linear_combination (lam r * (1 + delta r)) ^ u * hpow
    rw [hrew]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sum_choose_mul_neg_pow_mul_tilted_pow]
    ring

/-! ### 3. Forward Differences and Squared Charlier Falling-Factorial Expansion -/

/-- Forward difference operator $(\Delta^u f)(x)$ on `ℕ → ℝ`. -/
private def fwdDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, x => f x
  | u + 1, f, x => fwdDiff u (fun y ↦ f (y + 1) - f y) x

private lemma fwdDiff_add_one (u : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    fwdDiff u f (x + 1) = fwdDiff u f x + fwdDiff (u + 1) f x := by
  induction u generalizing f x with
  | zero => simp [fwdDiff]
  | succ u ih =>
    simp only [fwdDiff]
    exact ih (fun y ↦ f (y + 1) - f y) x

private lemma fwdDiff_shift (u : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    fwdDiff u (fun y ↦ f (y + 1)) x = fwdDiff u f (x + 1) := by
  induction u generalizing f x with
  | zero => rfl
  | succ u ih =>
    simp only [fwdDiff]
    exact ih (fun y ↦ f (y + 1) - f y) x

private lemma fwdDiff_zero_fun (u x : ℕ) :
    fwdDiff u (fun _ ↦ (0 : ℝ)) x = 0 := by
  induction u generalizing x with
  | zero => rfl
  | succ u ih =>
    simp only [fwdDiff, sub_self]
    exact ih x

private lemma fwdDiff_add (u : ℕ) (f g : ℕ → ℝ) (x : ℕ) :
    fwdDiff u (fun y ↦ f y + g y) x = fwdDiff u f x + fwdDiff u g x := by
  induction u generalizing f g x with
  | zero => rfl
  | succ u ih =>
    simp only [fwdDiff]
    have hfn : (fun y ↦ f (y + 1) + g (y + 1) - (f y + g y)) =
        fun y ↦ (f (y + 1) - f y) + (g (y + 1) - g y) := by
      ext y; ring
    rw [hfn, ih]

private lemma fwdDiff_const_mul (u : ℕ) (c : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    fwdDiff u (fun y ↦ c * f y) x = c * fwdDiff u f x := by
  induction u generalizing f x with
  | zero => rfl
  | succ u ih =>
    simp only [fwdDiff]
    have hfn : (fun y ↦ c * f (y + 1) - c * f y) = fun y ↦ c * (f (y + 1) - f y) := by
      ext y; ring
    rw [hfn, ih]

private lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (u : ℕ) (f : ι → ℕ → ℝ) (x : ℕ) :
    fwdDiff u (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, fwdDiff u (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fwdDiff_zero_fun]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [fwdDiff_add, ih]

private lemma eq_sum_choose_mul_fwdDiff (f : ℕ → ℝ) (x : ℕ) :
    f x = ∑ u ∈ Finset.range (x + 1), (x.choose u : ℝ) * fwdDiff u f 0 := by
  induction x generalizing f with
  | zero => simp [fwdDiff]
  | succ x ih =>
    have h1 := ih (fun y ↦ f (y + 1))
    change f (x + 1) = _
    rw [h1]
    have hstep : ∀ u ∈ Finset.range (x + 1),
        (x.choose u : ℝ) * fwdDiff u (fun y ↦ f (y + 1)) 0 =
        (x.choose u : ℝ) * fwdDiff u f 0 + (x.choose u : ℝ) * fwdDiff (u + 1) f 0 := by
      intro u _
      rw [fwdDiff_shift u f 0, fwdDiff_add_one u f 0, mul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ' (n := x + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    have hrhs_split :
        (∑ k ∈ Finset.range (x + 1), ((x + 1).choose (k + 1) : ℝ) * fwdDiff (k + 1) f 0) =
        (∑ k ∈ Finset.range x, (x.choose (k + 1) : ℝ) * fwdDiff (k + 1) f 0) +
          ∑ k ∈ Finset.range (x + 1), (x.choose k : ℝ) * fwdDiff (k + 1) f 0 := by
      have hch_sum :
          (∑ k ∈ Finset.range (x + 1), ((x + 1).choose (k + 1) : ℝ) * fwdDiff (k + 1) f 0) =
          (∑ k ∈ Finset.range (x + 1), (x.choose (k + 1) : ℝ) * fwdDiff (k + 1) f 0) +
            ∑ k ∈ Finset.range (x + 1), (x.choose k : ℝ) * fwdDiff (k + 1) f 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hch : ((x + 1).choose (u + 1) : ℝ) = (x.choose (u + 1) : ℝ) + (x.choose u : ℝ) := by
          exact_mod_cast (Nat.choose_succ_succ x u).trans (Nat.add_comm _ _)
        rw [hch]
        ring
      rw [hch_sum, Finset.sum_range_succ (n := x), Nat.choose_succ_self, Nat.cast_zero, zero_mul,
        add_zero]
    rw [hrhs_split]
    conv_lhs => rw [Finset.sum_range_succ' (n := x)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    ring

private lemma fwdDiff_pow_eq_zero {d u : ℕ} (hu : d < u) (x : ℕ) :
    fwdDiff u (fun y : ℕ ↦ (y : ℝ) ^ d) x = 0 := by
  induction d using Nat.strong_induction_on generalizing u x with
  | ind d ih =>
    cases d with
    | zero =>
      cases u with
      | zero => omega
      | succ u =>
        simp only [fwdDiff, pow_zero, sub_self]
        exact fwdDiff_zero_fun u x
    | succ d =>
      cases u with
      | zero => omega
      | succ u =>
        simp only [fwdDiff]
        have hbin : ∀ y : ℕ, ((y + 1 : ℕ) : ℝ) ^ (d + 1) - (y : ℝ) ^ (d + 1) =
            ∑ k ∈ Finset.range (d + 1), ((d + 1).choose k : ℝ) * (y : ℝ) ^ k := by
          intro y
          push_cast
          rw [add_pow (y : ℝ) 1 (d + 1), Finset.sum_range_succ]
          simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hfn : (fun y : ℕ ↦ ((y + 1 : ℕ) : ℝ) ^ (d + 1) - (y : ℝ) ^ (d + 1)) =
            fun y : ℕ ↦ ∑ k ∈ Finset.range (d + 1), ((d + 1).choose k : ℝ) * (y : ℝ) ^ k :=
          funext hbin
        rw [hfn, fwdDiff_sum]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkd : k < d + 1 := Finset.mem_range.mp hk
        rw [fwdDiff_const_mul, ih k hkd (by omega : k < u) x, mul_zero]

private lemma descFactorial_eq_sum_pow (d : ℕ) :
    ∃ a : ℕ → ℝ, ∀ y : ℕ,
      (y.descFactorial d : ℝ) = ∑ k ∈ Finset.range (d + 1), a k * (y : ℝ) ^ k := by
  induction d with
  | zero =>
    refine ⟨fun _ ↦ 1, fun y ↦ by simp⟩
  | succ d ih =>
    rcases ih with ⟨a, ha⟩
    refine ⟨fun k ↦ (if 1 ≤ k ∧ k - 1 ∈ Finset.range (d + 1) then a (k - 1) else 0) +
        (if k ∈ Finset.range (d + 1) then -(d : ℝ) * a k else 0), fun y ↦ ?_⟩
    have hstep : (y.descFactorial (d + 1) : ℝ) =
        (y.descFactorial d : ℝ) * ((y : ℝ) - (d : ℝ)) := by
      by_cases hdy : d ≤ y
      · rw [Nat.descFactorial_succ, mul_comm, Nat.cast_mul, Nat.cast_sub hdy]
      · have hlt : y < d := by omega
        simp [Nat.descFactorial_of_lt hlt]
    rw [hstep, ha y, Finset.sum_mul]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ k ∈ Finset.range (d + 1 + 1),
        (if 1 ≤ k ∧ k - 1 ∈ Finset.range (d + 1) then a (k - 1) else 0) * (y : ℝ) ^ k) =
        ∑ k ∈ Finset.range (d + 1), a k * (y : ℝ) ^ (k + 1) := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; exact (Finset.mem_filter.mp hk).2.2
      · intro k₁ h1 k₂ h2 heq
        have hk1 := (Finset.mem_filter.mp h1).2.1
        have hk2 := (Finset.mem_filter.mp h2).2.1
        omega
      · intro k hk
        refine ⟨k + 1, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by have := Finset.mem_range.mp hk; omega, by omega, hk⟩
      · intro k hk
        have hk1 := (Finset.mem_filter.mp hk).2.1
        have hsub : k - 1 + 1 = k := by omega
        rw [hsub]
    have h2 : (∑ k ∈ Finset.range (d + 1 + 1),
        (if k ∈ Finset.range (d + 1) then -(d : ℝ) * a k else 0) * (y : ℝ) ^ k) =
        ∑ k ∈ Finset.range (d + 1), -(d : ℝ) * a k * (y : ℝ) ^ k := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring

private lemma exists_1d_sq_charlier_descFactorial {lam delta : ℝ} (hlam : 0 < lam) (D : ℕ) :
    ∃ c₁ : Fin (2 * D + 1) → ℝ,
      (∀ x : ℕ,
        (∑ s ∈ Finset.range (D + 1), (delta ^ s / (s ! : ℝ)) * charlierPoly lam s x) ^ 2 =
        ∑ u : Fin (2 * D + 1), c₁ u * (x.descFactorial u.val : ℝ)) ∧
      (∑ u : Fin (2 * D + 1), c₁ u * lam ^ u.val) =
        ∑ s ∈ Finset.range (D + 1), ((lam * delta ^ 2) ^ s / (s ! : ℝ)) := by
  let P (x : ℕ) : ℝ :=
    (∑ s ∈ Finset.range (D + 1), (delta ^ s / (s ! : ℝ)) * charlierPoly lam s x) ^ 2
  have hfwd_zero : ∀ u : ℕ, 2 * D < u → fwdDiff u P 0 = 0 := by
    intro u hu
    choose a ha using descFactorial_eq_sum_pow
    let aEff (v : ℕ) : ℝ :=
      (delta ^ v / (v ! : ℝ)) *
        (∑ t ∈ Finset.range (D + 1 - v), ((-lam * delta) ^ t / (t ! : ℝ)))
    let idx := (Finset.range (D + 1) ×ˢ Finset.range (D + 1)) ×ˢ
      (Finset.range (D + 1) ×ˢ Finset.range (D + 1))
    let coeff4 (q : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
      if q.2.1 ≤ q.1.1 ∧ q.2.2 ≤ q.1.2 then
        aEff q.1.1 * aEff q.1.2 * a q.1.1 q.2.1 * a q.1.2 q.2.2
      else 0
    have hP_eq : P = fun y : ℕ ↦ ∑ q ∈ idx, coeff4 q * (y : ℝ) ^ (q.2.1 + q.2.2) := by
      ext y
      dsimp only [P]
      have h1d : (∑ s ∈ Finset.range (D + 1), (delta ^ s / (s ! : ℝ)) * charlierPoly lam s y) =
          ∑ v ∈ Finset.range (D + 1), aEff v * (y.descFactorial v : ℝ) := by
        rw [sum_charlierPoly_mul_pow_div_factorial]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [aEff]
        ring
      rw [sq, h1d, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hterm : ∀ uv ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
          (aEff uv.1 * (y.descFactorial uv.1 : ℝ)) * (aEff uv.2 * (y.descFactorial uv.2 : ℝ)) =
          ∑ kl ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
            coeff4 (uv, kl) * (y : ℝ) ^ (kl.1 + kl.2) := by
        intro uv huv
        rcases Finset.mem_product.mp huv with ⟨hu1, hu2⟩
        rw [Finset.mem_range] at hu1 hu2
        have hpull :
            (aEff uv.1 * (y.descFactorial uv.1 : ℝ)) * (aEff uv.2 * (y.descFactorial uv.2 : ℝ)) =
            (aEff uv.1 * aEff uv.2) *
              ((y.descFactorial uv.1 : ℝ) * (y.descFactorial uv.2 : ℝ)) := by ring
        rw [hpull, ha uv.1 y, ha uv.2 y, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        have hcongr_sub :
            (∑ kl ∈ Finset.range (uv.1 + 1) ×ˢ Finset.range (uv.2 + 1),
              (aEff uv.1 * aEff uv.2) *
                (a uv.1 kl.1 * (y : ℝ) ^ kl.1 * (a uv.2 kl.2 * (y : ℝ) ^ kl.2))) =
            ∑ kl ∈ Finset.range (uv.1 + 1) ×ˢ Finset.range (uv.2 + 1),
              coeff4 (uv, kl) * (y : ℝ) ^ (kl.1 + kl.2) := by
          refine Finset.sum_congr rfl fun kl hkl ↦ ?_
          rcases Finset.mem_product.mp hkl with ⟨hk1, hk2⟩
          rw [Finset.mem_range] at hk1 hk2
          dsimp only [coeff4]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h, pow_add]
          ring
        rw [hcongr_sub]
        have hsub_prod : Finset.range (uv.1 + 1) ×ˢ Finset.range (uv.2 + 1) ⊆
            Finset.range (D + 1) ×ˢ Finset.range (D + 1) :=
          Finset.product_subset_product
            (Finset.range_mono (by omega)) (Finset.range_mono (by omega))
        refine Finset.sum_subset hsub_prod fun kl _ hnot ↦ ?_
        have hnot_le : ¬(kl.1 ≤ uv.1 ∧ kl.2 ≤ uv.2) := by
          intro ⟨h1, h2⟩
          exact hnot (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩)
        dsimp only [coeff4]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_product']
    rw [hP_eq, fwdDiff_sum]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    rcases Finset.mem_product.mp hq with ⟨_, hkl⟩
    rcases Finset.mem_product.mp hkl with ⟨hk1, hk2⟩
    rw [Finset.mem_range] at hk1 hk2
    rw [fwdDiff_const_mul, fwdDiff_pow_eq_zero (by omega) 0, mul_zero]
  let c₁ (u : Fin (2 * D + 1)) : ℝ := fwdDiff u.val P 0 / (u.val ! : ℝ)
  have hc₁_x : ∀ x : ℕ, P x = ∑ u : Fin (2 * D + 1), c₁ u * (x.descFactorial u.val : ℝ) := by
    intro x
    rw [eq_sum_choose_mul_fwdDiff P x]
    have hterm : ∀ u : ℕ,
        (x.choose u : ℝ) * fwdDiff u P 0 =
        (fwdDiff u P 0 / (u ! : ℝ)) * (x.descFactorial u : ℝ) := by
      intro u
      have hdf : (x.descFactorial u : ℝ) = (u ! : ℝ) * (x.choose u : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose x u
      have hfac_u : (u ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
      rw [hdf]
      field_simp [hfac_u]
    simp_rw [hterm]
    rw [Finset.sum_fin_eq_sum_range]
    have hcut : (∑ u ∈ Finset.range (x + 1),
        (fwdDiff u P 0 / (u ! : ℝ)) * (x.descFactorial u : ℝ)) =
        ∑ u ∈ Finset.range (2 * D + 1),
          (fwdDiff u P 0 / (u ! : ℝ)) * (x.descFactorial u : ℝ) := by
      by_cases hxD : x ≤ 2 * D
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hnot ↦ ?_
        have hlt : x < u := by rw [Finset.mem_range] at hnot; omega
        simp [Nat.descFactorial_of_lt hlt]
      · symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun u _ hnot ↦ ?_
        have hgt : 2 * D < u := by rw [Finset.mem_range] at hnot; omega
        simp [hfwd_zero u hgt]
    rw [hcut]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [Finset.mem_range.mp hu, ↓reduceDIte]
    rfl
  refine ⟨c₁, hc₁_x, ?_⟩
  have hsum_rhs : HasSum
      (fun x : ℕ ↦ Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * P x)
      (∑ u : Fin (2 * D + 1), c₁ u * lam ^ u.val) := by
    have h1 : HasSum
        (fun x : ℕ ↦ ∑ u : Fin (2 * D + 1),
          c₁ u * (Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * (x.descFactorial u.val : ℝ)))
        (∑ u : Fin (2 * D + 1), c₁ u * lam ^ u.val) :=
      hasSum_sum fun u _ ↦ (hasSum_poisson_descFactorial lam u.val).mul_left (c₁ u)
    convert h1 using 1
    ext x
    rw [hc₁_x x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have hsum_lhs : HasSum
      (fun x : ℕ ↦ Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) * P x)
      (∑ s ∈ Finset.range (D + 1), ((lam * delta ^ 2) ^ s / (s ! : ℝ))) := by
    have hdbl : HasSum
        (fun x : ℕ ↦ ∑ s₁ ∈ Finset.range (D + 1), ∑ s₂ ∈ Finset.range (D + 1),
          (delta ^ s₁ / (s₁ ! : ℝ)) * (delta ^ s₂ / (s₂ ! : ℝ)) *
            (Real.exp (-lam) * (lam ^ x / (x ! : ℝ)) *
              charlierPoly lam s₁ x * charlierPoly lam s₂ x))
        (∑ s₁ ∈ Finset.range (D + 1), ∑ s₂ ∈ Finset.range (D + 1),
          (delta ^ s₁ / (s₁ ! : ℝ)) * (delta ^ s₂ / (s₂ ! : ℝ)) *
            (if s₁ = s₂ then (s₁ ! : ℝ) * lam ^ s₁ else 0)) :=
      hasSum_sum fun s₁ _ ↦ hasSum_sum fun s₂ _ ↦
        (hasSum_poisson_charlierPoly_mul hlam s₁ s₂).mul_left _
    have hdiag : (∑ s₁ ∈ Finset.range (D + 1), ∑ s₂ ∈ Finset.range (D + 1),
        (delta ^ s₁ / (s₁ ! : ℝ)) * (delta ^ s₂ / (s₂ ! : ℝ)) *
          (if s₁ = s₂ then (s₁ ! : ℝ) * lam ^ s₁ else 0)) =
        ∑ s ∈ Finset.range (D + 1), ((lam * delta ^ 2) ^ s / (s ! : ℝ)) := by
      refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
      rw [Finset.sum_eq_single s₁]
      · simp only [↓reduceIte]
        have hfac : (s₁ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s₁)
        rw [mul_pow, ← pow_mul, mul_comm 2 s₁, pow_mul, sq]
        field_simp [hfac]
      · intro s₂ _ hne; simp [hne.symm]
      · intro hnot; exact absurd hs₁ hnot
    rw [hdiag] at hdbl
    convert hdbl using 1
    ext x
    dsimp only [P]
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    ring
  exact hsum_rhs.unique hsum_lhs

/-- Squared truncated Charlier-product expansion in multivariate falling factorials:
`∏_{r < K} (∑_{s ≤ D} (δ_r^s / s!) C_s(λ_r; x_r))^2` expands as a finite linear combination of
`∏_{r < K} [x_r]_{j_r}` whose `λ`-moment equals `∏_{r < K} ∑_{s ≤ D} (λ_r δ_r^2)^s / s!`. -/
lemma exists_sq_charlier_descFactorial_expansion (K D : ℕ)
    (lam delta : Fin K → ℝ) (hlam : ∀ r, 0 < lam r) :
    ∃ (M : ℕ) (coeff : (Fin K → Fin (M + 1)) → ℝ),
      (∀ x : Fin K → ℕ,
        (∏ r : Fin K, ∑ s ∈ Finset.range (D + 1),
          ((delta r) ^ s / (s ! : ℝ)) * charlierPoly (lam r) s (x r)) ^ 2 =
        ∑ j : Fin K → Fin (M + 1),
          coeff j * ∏ r : Fin K, ((x r).descFactorial (j r).val : ℝ)) ∧
      (∑ j : Fin K → Fin (M + 1),
        coeff j * ∏ r : Fin K, (lam r) ^ (j r).val) =
        ∏ r : Fin K, ∑ s ∈ Finset.range (D + 1),
          ((lam r * (delta r) ^ 2) ^ s / (s ! : ℝ)) := by
  choose c₁ hc₁_x hc₁_lam using fun r : Fin K ↦ exists_1d_sq_charlier_descFactorial (hlam r) D
  refine ⟨2 * D, fun j ↦ ∏ r : Fin K, c₁ r (j r), fun x ↦ ?_, ?_⟩
  · have h1d : ∀ r : Fin K,
        (∑ s ∈ Finset.range (D + 1),
          ((delta r) ^ s / (s ! : ℝ)) * charlierPoly (lam r) s (x r)) ^ 2 =
        ∑ u : Fin (2 * D + 1), c₁ r u * ((x r).descFactorial u.val : ℝ) :=
      fun r ↦ hc₁_x r (x r)
    rw [← Finset.prod_pow]
    simp_rw [h1d]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
  · simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun r (u : Fin (2 * D + 1)) ↦ c₁ r u * (lam r) ^ u.val)]
    exact Finset.prod_congr rfl fun r _ ↦ hc₁_lam r


end Papers.arxiv_2210_12103
