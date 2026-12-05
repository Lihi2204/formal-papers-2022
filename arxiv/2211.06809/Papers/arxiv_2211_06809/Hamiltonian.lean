module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruno Hideki Fukushima-Kimura, Yoshinori Kamijima, Kazushi Kawamura, Akira Sakai,
"Stochastic optimization: Glauber dynamics versus stochastic cellular automata",
arXiv:2211.06809 (v1), https://arxiv.org/abs/2211.06809v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied. See
README.md. -/

public import PaperLib.Probability.StatisticalMechanics.IsingGlauber

/-!
# Ising Ground States, Zero-Temperature Gibbs Limit, and Cavity Fields

Ground-state configurations, minimum energy, the zero-temperature uniform Gibbs limit
$\pi^{\mathrm{G}}_\infty$, local cavity fields $\tilde h_x(\boldsymbol{\sigma})$, and
single-site spin-flip energy differences for finite Ising models on `V → Bool`, formalizing
Section 1 and Section 2 of Fukushima-Kimura, Kamijima,
Kawamura, and Sakai (`arXiv:2211.06809v1`).

## Main declarations

- **Ground states & zero-temperature Gibbs limit**: `isingMinEnergy`, `IsIsingGroundState`,
  `isingGroundStateFinset`, `isingGroundUniformVec`, `isProbDist_isingGroundUniformVec`,
  `tendsto_isingGibbsVec_atTop`, `tendsto_tvDistVec_isingGibbsVec_atTop`.
- **Cavity fields & flip increments**: `isingCavityField`, `isingCavityField_isingFlipSite_same`,
  `isingCavityField_eq_sum_erase_add`, `isingCavityField_isingFlipSite_of_ne`,
  `isingHamiltonian_isingFlipSite_sub`.

## Source correspondence

In `ISCIE.tex` (`\label{sec:intro}`, lines 145–166, and
`\label{sec:MT}`, lines 273–288):
- `\label{eq:Hamiltonian}` and $\pi^{\mathrm{G}}_\infty$: `isingMinEnergy`, `IsIsingGroundState`,
  `isingGroundStateFinset`, `isingGroundUniformVec`, `tendsto_isingGibbsVec_atTop`,
  `tendsto_tvDistVec_isingGibbsVec_atTop`.
- Cavity fields $\tilde h_x(\boldsymbol{\sigma})$ (line 163): `isingCavityField`,
  `isingCavityField_isingFlipSite_same`, `isingCavityField_eq_sum_erase_add`,
  `isingCavityField_isingFlipSite_of_ne`, `isingHamiltonian_isingFlipSite_sub`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2211_06809

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Ising ground states and zero-temperature Gibbs distribution -/

section GroundStatePred
variable {V : Type*} [Fintype V]

/-- A spin configuration $\sigma : V \to \mathrm{Bool}$ is a ground state of `isingHamiltonian J h`
if it globally minimizes the Hamiltonian across all configurations $\tau : V \to \mathrm{Bool}$. -/
def IsIsingGroundState (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) : Prop :=
  ∀ τ : V → Bool, isingHamiltonian J h σ ≤ isingHamiltonian J h τ
/-- Definitional unfolding of `IsIsingGroundState`. -/
theorem isIsingGroundState_def (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    IsIsingGroundState J h σ = ∀ τ : V → Bool, isingHamiltonian J h σ ≤ isingHamiltonian J h τ :=
  rfl
/-- Characterization of `IsIsingGroundState J h σ` as global optimality of $\sigma$. -/
@[simp, grind =] theorem isIsingGroundState_iff {J : Matrix V V ℝ} {h : V → ℝ} {σ : V → Bool} :
    IsIsingGroundState J h σ ↔ ∀ τ : V → Bool, isingHamiltonian J h σ ≤ isingHamiltonian J h τ :=
  Iff.rfl
end GroundStatePred

section GroundStates
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Minimum energy $\min_\sigma H_{J, h}(\sigma)$ of `isingHamiltonian J h` over `V → Bool`. -/
noncomputable def isingMinEnergy (J : Matrix V V ℝ) (h : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (isingHamiltonian J h)
/-- Definitional unfolding of `isingMinEnergy`. -/
theorem isingMinEnergy_def (J : Matrix V V ℝ) (h : V → ℝ) :
    isingMinEnergy J h = Finset.univ.inf' Finset.univ_nonempty (isingHamiltonian J h) := rfl
/-- `isingMinEnergy J h` bounds `isingHamiltonian J h σ` from below at every configuration. -/
theorem isingMinEnergy_le (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    isingMinEnergy J h ≤ isingHamiltonian J h σ :=
  Finset.inf'_le (isingHamiltonian J h) (Finset.mem_univ σ)
/-- Every finite-volume Ising Hamiltonian attains its minimum value `isingMinEnergy J h`. -/
theorem exists_isingHamiltonian_eq_isingMinEnergy (J : Matrix V V ℝ) (h : V → ℝ) :
    ∃ σ : V → Bool, isingHamiltonian J h σ = isingMinEnergy J h := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (isingHamiltonian J h)
  exact ⟨σ, hσ.symm⟩
/-- A spin configuration $\sigma$ is a ground state iff its energy equals `isingMinEnergy J h`. -/
theorem isIsingGroundState_iff_eq_isingMinEnergy {J : Matrix V V ℝ} {h : V → ℝ} {σ : V → Bool} :
    IsIsingGroundState J h σ ↔ isingHamiltonian J h σ = isingMinEnergy J h := by
  rw [isIsingGroundState_iff, isingMinEnergy_def]
  refine ⟨fun hle ↦ le_antisymm (Finset.le_inf' _ _ fun τ _ ↦ hle τ)
    (Finset.inf'_le _ (Finset.mem_univ σ)), fun heq τ ↦ heq ▸ Finset.inf'_le _ (Finset.mem_univ τ)⟩

/-- Finite set of all ground-state spin configurations achieving `isingMinEnergy J h`. -/
noncomputable def isingGroundStateFinset (J : Matrix V V ℝ) (h : V → ℝ) : Finset (V → Bool) :=
  Finset.univ.filter (fun σ ↦ isingHamiltonian J h σ = isingMinEnergy J h)
/-- Definitional unfolding of `isingGroundStateFinset`. -/
theorem isingGroundStateFinset_def (J : Matrix V V ℝ) (h : V → ℝ) :
    isingGroundStateFinset J h =
      Finset.univ.filter (fun σ ↦ isingHamiltonian J h σ = isingMinEnergy J h) := rfl
/-- Membership in `isingGroundStateFinset J h` is equivalent to `IsIsingGroundState J h σ`. -/
@[simp, grind =] theorem mem_isingGroundStateFinset_iff {J : Matrix V V ℝ} {h : V → ℝ}
    {σ : V → Bool} : σ ∈ isingGroundStateFinset J h ↔ IsIsingGroundState J h σ := by
  rw [isingGroundStateFinset_def, Finset.mem_filter,
    and_iff_right (Finset.mem_univ σ), isIsingGroundState_iff_eq_isingMinEnergy]
/-- The set of Ising ground states is nonempty for every finite vertex set `V`. -/
theorem isingGroundStateFinset_nonempty (J : Matrix V V ℝ) (h : V → ℝ) :
    (isingGroundStateFinset J h).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_isingHamiltonian_eq_isingMinEnergy J h
  exact ⟨σ, mem_isingGroundStateFinset_iff.mpr (isIsingGroundState_iff_eq_isingMinEnergy.mpr hσ)⟩
/-- The number of Ising ground states is strictly positive. -/
theorem card_isingGroundStateFinset_pos (J : Matrix V V ℝ) (h : V → ℝ) :
    0 < (isingGroundStateFinset J h).card :=
  Finset.card_pos.mpr (isingGroundStateFinset_nonempty J h)

/-- Zero-temperature Gibbs probability vector $\pi^{\mathrm{G}}_\infty$ on ground states. -/
noncomputable def isingGroundUniformVec (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) : ℝ :=
  if σ ∈ isingGroundStateFinset J h then 1 / ((isingGroundStateFinset J h).card : ℝ) else 0
/-- Definitional unfolding of `isingGroundUniformVec` as a function on `V → Bool`. -/
theorem isingGroundUniformVec_def (J : Matrix V V ℝ) (h : V → ℝ) :
    isingGroundUniformVec J h = fun σ ↦ if σ ∈ isingGroundStateFinset J h then
      1 / ((isingGroundStateFinset J h).card : ℝ) else 0 := rfl
/-- Pointwise evaluation of `isingGroundUniformVec`. -/
theorem isingGroundUniformVec_apply (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    isingGroundUniformVec J h σ = if σ ∈ isingGroundStateFinset J h then
      1 / ((isingGroundStateFinset J h).card : ℝ) else 0 := rfl
/-- Every coordinate of `isingGroundUniformVec J h` is nonnegative. -/
theorem isingGroundUniformVec_nonneg (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    0 ≤ isingGroundUniformVec J h σ := by
  rw [isingGroundUniformVec_apply]; split_ifs <;> [positivity; exact le_rfl]
/-- The coordinates of `isingGroundUniformVec J h` sum to $1$. -/
theorem sum_isingGroundUniformVec_eq_one (J : Matrix V V ℝ) (h : V → ℝ) :
    ∑ σ : V → Bool, isingGroundUniformVec J h σ = 1 := by
  simp only [isingGroundUniformVec_apply, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_pos.mpr (card_isingGroundStateFinset_pos J h)).ne'
/-- `isingGroundUniformVec J h` is a probability distribution on `V → Bool`. -/
theorem isProbDist_isingGroundUniformVec (J : Matrix V V ℝ) (h : V → ℝ) :
    IsProbDist (isingGroundUniformVec J h) :=
  isProbDist_iff.mpr ⟨isingGroundUniformVec_nonneg J h, sum_isingGroundUniformVec_eq_one J h⟩

private lemma tendsto_sum_univ {α : Type*} [Fintype α] {f : α → ℝ → ℝ} {g : α → ℝ}
    (hf : ∀ a, Tendsto (f a) atTop (nhds (g a))) :
    Tendsto (fun β ↦ ∑ a : α, f a β) atTop (nhds (∑ a : α, g a)) := by
  classical
  have h : ∀ s : Finset α, Tendsto (fun β ↦ ∑ a ∈ s, f a β) atTop (nhds (∑ a ∈ s, g a)) :=
    fun s ↦ Finset.induction_on s (by simp) fun a s has ih ↦ by
      simpa only [Finset.sum_insert has] using (hf a).add ih
  exact h Finset.univ

private lemma tendsto_exp_shifted_energy (J : Matrix V V ℝ) (h : V → ℝ) (τ : V → Bool) :
    Tendsto (fun β : ℝ ↦ Real.exp (-β * (isingHamiltonian J h τ - isingMinEnergy J h)))
      atTop (nhds (if τ ∈ isingGroundStateFinset J h then (1 : ℝ) else 0)) := by
  by_cases hτ : τ ∈ isingGroundStateFinset J h
  · simp [hτ, isIsingGroundState_iff_eq_isingMinEnergy.mp (mem_isingGroundStateFinset_iff.mp hτ)]
  · simp only [hτ, ↓reduceIte]
    have hne : isingHamiltonian J h τ ≠ isingMinEnergy J h := fun heq ↦
      hτ (mem_isingGroundStateFinset_iff.mpr (isIsingGroundState_iff_eq_isingMinEnergy.mpr heq))
    have hpos : 0 < isingHamiltonian J h τ - isingMinEnergy J h :=
      sub_pos.mpr ((isingMinEnergy_le J h τ).lt_of_ne' hne)
    have hatBot := tendsto_neg_atTop_atBot.comp (Filter.Tendsto.atTop_mul_const hpos tendsto_id)
    simpa only [Function.comp_def, id_eq, neg_mul] using Real.tendsto_exp_atBot.comp hatBot

/-- As the inverse temperature $\beta \to +\infty$, `isingGibbsVec β J h` converges pointwise to
`isingGroundUniformVec J h`. -/
theorem tendsto_isingGibbsVec_atTop (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) :
    Tendsto (fun β : ℝ ↦ isingGibbsVec β J h σ) atTop (nhds (isingGroundUniformVec J h σ)) := by
  let E₀ := isingMinEnergy J h
  have hterm (β : ℝ) (τ : V → Bool) : Real.exp (β * E₀) * isingBoltzmannWeight β J h τ =
      Real.exp (-β * (isingHamiltonian J h τ - E₀)) := by
    rw [isingBoltzmannWeight_def, ← Real.exp_add]; congr 1; ring
  have hrewrite (β : ℝ) : isingGibbsVec β J h σ = Real.exp (-β * (isingHamiltonian J h σ - E₀)) /
      ∑ τ : V → Bool, Real.exp (-β * (isingHamiltonian J h τ - E₀)) := by
    rw [isingGibbsVec_def, ← sum_isingBoltzmannWeight_eq_isingPartition,
      ← mul_div_mul_left _ _ (Real.exp_ne_zero (β * E₀)), hterm β σ, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun τ _ ↦ hterm β τ)
  simp_rw [hrewrite]
  have hden_lim : (∑ τ : V → Bool, if τ ∈ isingGroundStateFinset J h then (1 : ℝ) else 0) =
      ((isingGroundStateFinset J h).card : ℝ) := by
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hden : Tendsto (fun β : ℝ ↦ ∑ τ : V → Bool, Real.exp (-β * (isingHamiltonian J h τ - E₀)))
      atTop (nhds ((isingGroundStateFinset J h).card : ℝ)) :=
    hden_lim ▸ tendsto_sum_univ fun τ ↦ tendsto_exp_shifted_energy J h τ
  have hlim : (if σ ∈ isingGroundStateFinset J h then (1 : ℝ) else 0) /
      ((isingGroundStateFinset J h).card : ℝ) = isingGroundUniformVec J h σ := by
    rw [isingGroundUniformVec_apply]; split_ifs <;> simp
  exact hlim ▸ (tendsto_exp_shifted_energy J h σ).div hden
    (Nat.cast_pos.mpr (card_isingGroundStateFinset_pos J h)).ne'

/-- As $\beta \to +\infty$, the total-variation distance between `isingGibbsVec β J h` and
`isingGroundUniformVec J h` converges to $0$. -/
theorem tendsto_tvDistVec_isingGibbsVec_atTop (J : Matrix V V ℝ) (h : V → ℝ) :
    Tendsto (fun β : ℝ ↦ tvDistVec (isingGibbsVec β J h) (isingGroundUniformVec J h))
      atTop (nhds 0) := by
  simp_rw [tvDistVec_apply]
  have hsum : Tendsto (fun β : ℝ ↦
      ∑ σ : V → Bool, |isingGibbsVec β J h σ - isingGroundUniformVec J h σ|) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _σ : V → Bool, (0 : ℝ) by simp]
    refine tendsto_sum_univ fun σ ↦ ?_
    simpa only [sub_self, abs_zero] using ((tendsto_isingGibbsVec_atTop J h σ).sub
      (tendsto_const_nhds (x := isingGroundUniformVec J h σ))).abs
  simpa using hsum.const_mul (1 / 2 : ℝ)

end GroundStates

/-! ### 2. Cavity fields and single-site spin-flip energy differences -/

section CavityFieldBase
variable {V : Type*} [Fintype V]

/-- Local cavity field $\tilde h_x(\sigma) = \sum_{y \in V} J_{x, y} s(\sigma_y) + h_x$ felt at
vertex $x \in V$ in spin configuration $\sigma : V \to \mathrm{Bool}$. -/
def isingCavityField (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) : ℝ :=
  ∑ y : V, J x y * isingSpin (σ y) + h x
/-- Definitional unfolding of `isingCavityField`. -/
theorem isingCavityField_def (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool) (x : V) :
    isingCavityField J h σ x = ∑ y : V, J x y * isingSpin (σ y) + h x := rfl

end CavityFieldBase

section CavityFieldFlip
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When $J_{x, x} = 0$, flipping the spin at site $x$ leaves the cavity field at $x$ unchanged. -/
theorem isingCavityField_isingFlipSite_same {J : Matrix V V ℝ} (h : V → ℝ) (σ : V → Bool)
    {x : V} (hxx : J x x = 0) :
    isingCavityField J h (isingFlipSite σ x) x = isingCavityField J h σ x := by
  simp only [isingCavityField_def, add_left_inj]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hyx : y = x
  · subst hyx; simp [hxx]
  · simp [isingFlipSite_ne σ hyx]

/-- Decomposition of `isingCavityField J h σ y` isolating the contribution of spin $x \in V$. -/
theorem isingCavityField_eq_sum_erase_add (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool)
    (x y : V) :
    isingCavityField J h σ y =
      (∑ v ∈ Finset.univ.erase x, J y v * isingSpin (σ v) + h y) +
        J y x * isingSpin (σ x) := by
  rw [isingCavityField_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]; ring

/-- Evaluating `isingCavityField` at `isingFlipSite σ x` reverses the sign of the
$J_{y, x} s(\sigma_x)$ contribution relative to the `Finset.univ.erase x` remainder. -/
theorem isingCavityField_isingFlipSite_of_ne (J : Matrix V V ℝ) (h : V → ℝ) (σ : V → Bool)
    (x y : V) :
    isingCavityField J h (isingFlipSite σ x) y =
      (∑ v ∈ Finset.univ.erase x, J y v * isingSpin (σ v) + h y) -
        J y x * isingSpin (σ x) := by
  rw [isingCavityField_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    isingFlipSite_same, isingSpin_not]
  have hrest :
      ∑ v ∈ Finset.univ.erase x, J y v * isingSpin (isingFlipSite σ x v) =
        ∑ v ∈ Finset.univ.erase x, J y v * isingSpin (σ v) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [isingFlipSite_ne σ (Finset.ne_of_mem_erase hv)]
  rw [hrest]; ring

/-- For symmetric couplings $J$ with zero self-coupling $J_{x, x} = 0$, flipping the spin at site
$x$ changes `isingHamiltonian J h` by $2 \tilde h_x(\sigma) s(\sigma_x)$. -/
theorem isingHamiltonian_isingFlipSite_sub {J : Matrix V V ℝ} (h : V → ℝ) (σ : V → Bool)
    {x : V} (hJ : J.IsSymm) (hxx : J x x = 0) :
    isingHamiltonian J h (isingFlipSite σ x) - isingHamiltonian J h σ =
      2 * isingCavityField J h σ x * isingSpin (σ x) := by
  let σ' := isingFlipSite σ x
  have hlin : (∑ i : V, h i * isingSpin (σ i)) - (∑ i : V, h i * isingSpin (σ' i)) =
      2 * h x * isingSpin (σ x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    rw [Finset.sum_eq_zero fun i hi ↦ by simp [σ', isingFlipSite_ne σ (Finset.ne_of_mem_erase hi)],
      add_zero]
    simp only [σ', isingFlipSite_same, isingSpin_not]; ring
  have hrow (i : V) : (∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j)) -
      (∑ j : V, J i j * isingSpin (σ' i) * isingSpin (σ' j)) =
      if i = x then 2 * (∑ j ∈ Finset.univ.erase x, J x j * isingSpin (σ j)) * isingSpin (σ x)
      else 2 * J x i * isingSpin (σ i) * isingSpin (σ x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    by_cases hix : i = x
    · subst hix
      simp only [↓reduceIte, σ', isingFlipSite_same, isingSpin_not, hxx, zero_mul, sub_self,
        zero_add, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [isingFlipSite_ne σ (Finset.ne_of_mem_erase hj)]; ring
    · simp only [hix, ↓reduceIte]
      rw [Finset.sum_eq_zero fun j hj ↦ by
          simp [σ', isingFlipSite_ne σ hix, isingFlipSite_ne σ (Finset.ne_of_mem_erase hj)],
        add_zero, show σ' i = σ i from isingFlipSite_ne σ hix,
        show σ' x = !σ x from isingFlipSite_same σ x, isingSpin_not, hJ.apply i x]; ring
  have hquad : (∑ i : V, ∑ j : V, J i j * isingSpin (σ i) * isingSpin (σ j)) -
      (∑ i : V, ∑ j : V, J i j * isingSpin (σ' i) * isingSpin (σ' j)) =
      4 * (∑ y : V, J x y * isingSpin (σ y)) * isingSpin (σ x) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hrow i,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]; simp only [↓reduceIte]
    have hite : ∑ i ∈ Finset.univ.erase x,
        (if i = x then 2 * (∑ j ∈ Finset.univ.erase x, J x j * isingSpin (σ j)) * isingSpin (σ x)
          else 2 * J x i * isingSpin (σ i) * isingSpin (σ x)) =
        ∑ i ∈ Finset.univ.erase x, 2 * J x i * isingSpin (σ i) * isingSpin (σ x) :=
      Finset.sum_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun hix ↦ absurd hix (Finset.ne_of_mem_erase hi)
    have hoff : ∑ i ∈ Finset.univ.erase x, 2 * J x i * isingSpin (σ i) * isingSpin (σ x) =
        2 * (∑ j ∈ Finset.univ.erase x, J x j * isingSpin (σ j)) * isingSpin (σ x) := by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfull : ∑ y : V, J x y * isingSpin (σ y) =
        ∑ j ∈ Finset.univ.erase x, J x j * isingSpin (σ j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hxx, zero_mul, zero_add]
    rw [hite, hoff, hfull]; ring
  rw [isingHamiltonian_def, isingHamiltonian_def, isingCavityField_def]; linarith

end CavityFieldFlip

end Papers.arxiv_2211_06809
