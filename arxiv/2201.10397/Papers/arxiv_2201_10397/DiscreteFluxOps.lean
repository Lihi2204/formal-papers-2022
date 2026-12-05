module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.GridFlux
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian

/-!
# Conservative Periodic and Interval Flux-Difference Operators

Formalization of discrete spatial conservative flux-difference operators on `ZMod N` and
`Fin N`, bridges to `NumericalAnalysis.laxFriedrichsDivOp`, `Matrix.periodicDiffMatrix`, and
`Matrix.periodicLaplacian`, and periodic discrete Poisson/Ampere compatibility for Guo and Qiu
(`arXiv:2201.10397`).

## Main declarations

* **Periodic and interval flux-difference operators**: `periodicFluxDiff`, `periodicFluxDiffLM`,
  `IsPeriodicFluxDiffOp`, `sum_periodicFluxDiff_eq_zero`, `sum_div_periodicFluxDiff_eq_zero`,
  `periodicDiffMatrix_div_eq_periodicFluxDiff`, `isPeriodicFluxDiffOp_periodicDiffMatrix`,
  `periodicLaplacian_div_eq_periodicFluxDiff`, `isPeriodicFluxDiffOp_periodicLaplacian`,
  `laxFriedrichs1DNumFlux`, `isPeriodicFluxDiffOp_laxFriedrichs1D`,
  `laxFriedrichsDivOp_one_eq_periodicFluxDiff`, `intervalFluxDiff`, `intervalFluxDiffLM`,
  `sum_intervalFluxDiff_eq_boundary`, `dotProduct_intervalFluxDiff_one`.
* **Periodic discrete Poisson/Ampere compatibility and witnesses**:
  `sum_eq_card_mul_of_periodicLaplacian`, `sum_eq_card_mul_of_div_periodicLaplacian`,
  `periodicFluxDiff_neg_periodicDiffMatrix`, `sum_neg_periodicDiffMatrix_mulVec_eq_zero`,
  `eq_mean_of_periodicFluxDiff_id_eq_zero`, `discrete_ampere_compatibility`,
  `periodicFluxDiff_zmod4_witness`, `not_isPeriodicFluxDiffOp_const_one_zmod4`.

## Source correspondence

* `algorithm.tex`:
  * Proposition (`\label{prop: cons}`, lines 296–317): `IsPeriodicFluxDiffOp`,
    `sum_periodicFluxDiff_eq_zero`, `sum_intervalFluxDiff_eq_boundary`.
  * Poisson equation (`\label{poisson}`, line 11) and macroscopic compatibility
    (`\label{eq:mass}`, `\label{eq:ener}`, lines 41–44): `sum_eq_card_mul_of_periodicLaplacian`,
    `discrete_ampere_compatibility`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2201_10397

/-! ### 1. Periodic Conservative Flux-Difference Operators (`ZMod N`) -/

section PeriodicFluxDiff

/-- Periodic conservative flux-difference operator on `ZMod N`:
`periodicFluxDiff h F u i = (F u i - F u (i - 1)) / h`. -/
noncomputable def periodicFluxDiff {N : ℕ} (h : ℝ) (F : (ZMod N → ℝ) → ZMod N → ℝ)
    (u : ZMod N → ℝ) (i : ZMod N) : ℝ := (F u i - F u (i - 1)) / h

theorem periodicFluxDiff_def {N : ℕ} (h : ℝ) (F : (ZMod N → ℝ) → ZMod N → ℝ) :
    periodicFluxDiff h F = fun u i ↦ (F u i - F u (i - 1)) / h := rfl

@[simp, grind =] theorem periodicFluxDiff_apply {N : ℕ} (h : ℝ)
    (F : (ZMod N → ℝ) → ZMod N → ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    periodicFluxDiff h F u i = (F u i - F u (i - 1)) / h := rfl

/-- Linear-map wrapper for `periodicFluxDiff` when the numerical flux `F` is linear in `u`. -/
noncomputable def periodicFluxDiffLM {N : ℕ} (h : ℝ) (F : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) where
  toFun := periodicFluxDiff h F
  map_add' u v := by ext i; simp only [periodicFluxDiff_apply, map_add, Pi.add_apply]; ring
  map_smul' c u := by
    ext i
    simp only [periodicFluxDiff_apply, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem periodicFluxDiffLM_def {N : ℕ} (h : ℝ) (F : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) :
    (periodicFluxDiffLM h F : (ZMod N → ℝ) → ZMod N → ℝ) = periodicFluxDiff h F := rfl

@[simp, grind =] theorem periodicFluxDiffLM_apply {N : ℕ} (h : ℝ)
    (F : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (u : ZMod N → ℝ) (i : ZMod N) :
    periodicFluxDiffLM h F u i = (F u i - F u (i - 1)) / h := rfl

/-- Predicate stating that a discrete spatial operator `D` on `ZMod N → ℝ` is in conservative
periodic flux-difference form with mesh spacing `h`. -/
def IsPeriodicFluxDiffOp {N : ℕ} (D : (ZMod N → ℝ) → ZMod N → ℝ) (h : ℝ) : Prop :=
  ∃ F : (ZMod N → ℝ) → ZMod N → ℝ, D = periodicFluxDiff h F

theorem isPeriodicFluxDiffOp_def {N : ℕ} (D : (ZMod N → ℝ) → ZMod N → ℝ) (h : ℝ) :
    IsPeriodicFluxDiffOp D h = (∃ F : (ZMod N → ℝ) → ZMod N → ℝ, D = periodicFluxDiff h F) := rfl

@[simp, grind =] theorem isPeriodicFluxDiffOp_iff {N : ℕ} {D : (ZMod N → ℝ) → ZMod N → ℝ} {h : ℝ} :
    IsPeriodicFluxDiffOp D h ↔ ∃ F : (ZMod N → ℝ) → ZMod N → ℝ, D = periodicFluxDiff h F := Iff.rfl

/-- Every `periodicFluxDiff h F` satisfies `IsPeriodicFluxDiffOp`. -/
theorem isPeriodicFluxDiffOp_periodicFluxDiff {N : ℕ} (h : ℝ) (F : (ZMod N → ℝ) → ZMod N → ℝ) :
    IsPeriodicFluxDiffOp (periodicFluxDiff h F) h := ⟨F, rfl⟩

/-- `IsPeriodicFluxDiffOp` is closed under pointwise addition. -/
theorem isPeriodicFluxDiffOp_add {N : ℕ} {D₁ D₂ : (ZMod N → ℝ) → ZMod N → ℝ} {h : ℝ}
    (h₁ : IsPeriodicFluxDiffOp D₁ h) (h₂ : IsPeriodicFluxDiffOp D₂ h) :
    IsPeriodicFluxDiffOp (fun u i ↦ D₁ u i + D₂ u i) h := by
  obtain ⟨F₁, rfl⟩ := h₁; obtain ⟨F₂, rfl⟩ := h₂
  exact ⟨fun u i ↦ F₁ u i + F₂ u i, funext fun u ↦ funext fun i ↦ by
    simp only [periodicFluxDiff_apply]; ring⟩

/-- `IsPeriodicFluxDiffOp` is closed under scalar multiplication. -/
theorem isPeriodicFluxDiffOp_smul {N : ℕ} {D : (ZMod N → ℝ) → ZMod N → ℝ} {h : ℝ} (c : ℝ)
    (hD : IsPeriodicFluxDiffOp D h) : IsPeriodicFluxDiffOp (fun u i ↦ c * D u i) h := by
  obtain ⟨F, rfl⟩ := hD
  exact ⟨fun u i ↦ c * F u i, funext fun u ↦ funext fun i ↦ by
    simp only [periodicFluxDiff_apply]; ring⟩

/-- `IsPeriodicFluxDiffOp` is closed under finite linear combinations. -/
theorem isPeriodicFluxDiffOp_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {D : ι → (ZMod N → ℝ) → ZMod N → ℝ} {h : ℝ} (hD : ∀ j ∈ s, IsPeriodicFluxDiffOp (D j) h) :
    IsPeriodicFluxDiffOp (fun u i ↦ ∑ j ∈ s, c j * D j u i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ ↦ 0, funext fun u ↦ funext fun i ↦ by simp [periodicFluxDiff_apply]⟩
  | @insert a s ha ih =>
    have heq : (fun u i ↦ ∑ j ∈ insert a s, c j * D j u i) =
        fun u i ↦ c a * D a u i + ∑ j ∈ s, c j * D j u i := by
      ext u i; exact Finset.sum_insert ha
    rw [heq]
    exact isPeriodicFluxDiffOp_add
      (isPeriodicFluxDiffOp_smul (c a) (hD a (Finset.mem_insert_self a s)))
      (ih fun j hj ↦ hD j (Finset.mem_insert_of_mem hj))

/-- **Periodic discrete conservation**: for any `IsPeriodicFluxDiffOp D h` on `ZMod N`
(`[NeZero N]`) with `h ≠ 0`, `∑ i : ZMod N, h * D u i = 0`. -/
theorem sum_periodicFluxDiff_eq_zero {N : ℕ} [NeZero N]
    {D : (ZMod N → ℝ) → ZMod N → ℝ} {h : ℝ}
    (hD : IsPeriodicFluxDiffOp D h) (hh : h ≠ 0) (u : ZMod N → ℝ) :
    ∑ i : ZMod N, h * D u i = 0 := by
  obtain ⟨F, rfl⟩ := hD
  have hterm : ∀ i : ZMod N, h * periodicFluxDiff h F u i = F u i - F u (i - 1) :=
    fun i ↦ by rw [periodicFluxDiff_apply, mul_div_cancel₀ _ hh]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N, F u (i - 1) = ∑ i : ZMod N, F u i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (F u)
  rw [hshift, sub_self]

/-- Unweighted periodic sum `∑ i : ZMod N, D u i = 0` for any `IsPeriodicFluxDiffOp D h`. -/
theorem sum_div_periodicFluxDiff_eq_zero {N : ℕ} [NeZero N]
    {D : (ZMod N → ℝ) → ZMod N → ℝ} {h : ℝ} (hD : IsPeriodicFluxDiffOp D h) (u : ZMod N → ℝ) :
    ∑ i : ZMod N, D u i = 0 := by
  by_cases hh : h = 0
  · obtain ⟨F, rfl⟩ := hD; simp [hh, periodicFluxDiff_apply]
  · have hsum := sum_periodicFluxDiff_eq_zero hD hh u
    rw [← Finset.mul_sum] at hsum; exact (mul_eq_zero.mp hsum).resolve_left hh

/-- Exact identification of `Matrix.periodicDiffMatrix N` divided by `h` as a periodic
flux-difference operator with forward interface flux `w ↦ fun k ↦ w (k + 1)`. -/
theorem periodicDiffMatrix_div_eq_periodicFluxDiff {N : ℕ} [NeZero N] (h : ℝ)
    (u : ZMod N → ℝ) (i : ZMod N) :
    (Matrix.periodicDiffMatrix N *ᵥ u) i / h = periodicFluxDiff h (fun w k ↦ w (k + 1)) u i := by
  rw [Matrix.periodicDiffMatrix_mulVec, periodicFluxDiff_apply, sub_add_cancel]

/-- `Matrix.periodicDiffMatrix N` scaled by `1 / h` satisfies `IsPeriodicFluxDiffOp`. -/
theorem isPeriodicFluxDiffOp_periodicDiffMatrix (N : ℕ) [NeZero N] (h : ℝ) :
    IsPeriodicFluxDiffOp (fun u i ↦ (Matrix.periodicDiffMatrix N *ᵥ u) i / h) h :=
  ⟨fun w k ↦ w (k + 1), funext fun u ↦ funext fun i ↦
    periodicDiffMatrix_div_eq_periodicFluxDiff h u i⟩

/-- Exact identification of `Matrix.periodicLaplacian N` divided by `h` as a periodic
flux-difference operator with flux `w ↦ fun k ↦ w k - w (k + 1)`. -/
theorem periodicLaplacian_div_eq_periodicFluxDiff {N : ℕ} [NeZero N] (h : ℝ)
    (u : ZMod N → ℝ) (i : ZMod N) :
    (Matrix.periodicLaplacian N *ᵥ u) i / h =
      periodicFluxDiff h (fun w k ↦ w k - w (k + 1)) u i := by
  rw [Matrix.periodicLaplacian_mulVec, periodicFluxDiff_apply, sub_add_cancel]; ring_nf

/-- `Matrix.periodicLaplacian N` scaled by `1 / h` satisfies `IsPeriodicFluxDiffOp`. -/
theorem isPeriodicFluxDiffOp_periodicLaplacian (N : ℕ) [NeZero N] (h : ℝ) :
    IsPeriodicFluxDiffOp (fun u i ↦ (Matrix.periodicLaplacian N *ᵥ u) i / h) h :=
  ⟨fun w k ↦ w k - w (k + 1), funext fun u ↦ funext fun i ↦
    periodicLaplacian_div_eq_periodicFluxDiff h u i⟩

/-- One-dimensional Lax–Friedrichs numerical interface flux built from
`NumericalAnalysis.laxFriedrichsNumFlux`. -/
noncomputable def laxFriedrichs1DNumFlux (f : ℝ → ℝ) (α uL uR : ℝ) : ℝ :=
  NumericalAnalysis.laxFriedrichsNumFlux
    (fun _ w ↦ EuclideanSpace.single (0 : Fin 1) (f w)) α (0 : Fin 1) 0 0 uL uR

theorem laxFriedrichs1DNumFlux_def (f : ℝ → ℝ) (α uL uR : ℝ) :
    laxFriedrichs1DNumFlux f α uL uR =
      NumericalAnalysis.laxFriedrichsNumFlux
        (fun _ w ↦ EuclideanSpace.single (0 : Fin 1) (f w)) α (0 : Fin 1) 0 0 uL uR := rfl

@[simp, grind =] theorem laxFriedrichs1DNumFlux_apply (f : ℝ → ℝ) (α uL uR : ℝ) :
    laxFriedrichs1DNumFlux f α uL uR = (1 / 2 : ℝ) * (f uL + f uR - α * (uR - uL)) := by
  rw [laxFriedrichs1DNumFlux_def, NumericalAnalysis.laxFriedrichsNumFlux_apply]; simp

/-- The 1D periodic Lax–Friedrichs divergence on `ZMod N` satisfies `IsPeriodicFluxDiffOp`. -/
theorem isPeriodicFluxDiffOp_laxFriedrichs1D {N : ℕ} (f : ℝ → ℝ) (α dx : ℝ) :
    IsPeriodicFluxDiffOp (periodicFluxDiff dx
      (fun (w : ZMod N → ℝ) (k : ZMod N) ↦ laxFriedrichs1DNumFlux f α (w k) (w (k + 1)))) dx :=
  isPeriodicFluxDiffOp_periodicFluxDiff dx _

private lemma gridShift_succ_periodic {N : ℕ} [NeZero N] {α : Type*} (dx : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) {g : EuclideanSpace ℝ (Fin 1) → α}
    (hg : ∀ y, g (NumericalAnalysis.gridShift dx 0 (N : ℤ) y) = g y) (i : ZMod N) :
    g (NumericalAnalysis.gridShift dx 0 1 (NumericalAnalysis.gridShift dx 0 (i.val : ℤ) x₀)) =
      g (NumericalAnalysis.gridShift dx 0 ((i + 1).val : ℤ) x₀) := by
  have hi : i.val < N := ZMod.val_lt i
  rw [NumericalAnalysis.gridShift_add]
  by_cases htop : i.val + 1 = N
  · have hi1 : i + 1 = 0 := by
      rw [← ZMod.natCast_zmod_val i, ← Nat.cast_one, ← Nat.cast_add, htop, ZMod.natCast_self]
    have hzero : NumericalAnalysis.gridShift dx 0 (N : ℤ)
        (NumericalAnalysis.gridShift dx 0 ((i + 1).val : ℤ) x₀) =
        NumericalAnalysis.gridShift dx 0 (N : ℤ) x₀ := by
      rw [hi1, ZMod.val_zero, Nat.cast_zero, NumericalAnalysis.gridShift_zero]
    have hN : (1 : ℤ) + (i.val : ℤ) = (N : ℤ) := by omega
    rw [hN, ← hzero, hg]
  · have hlt : i.val + 1 < N := by omega
    have hval : (i + 1).val = i.val + 1 := by
      have hnat : i + 1 = (((i.val + 1 : ℕ) : ZMod N)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hnat, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval]; push_cast; rw [add_comm]

private lemma gridShift_pred_periodic {N : ℕ} [NeZero N] {α : Type*} (dx : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) {g : EuclideanSpace ℝ (Fin 1) → α}
    (hg : ∀ y, g (NumericalAnalysis.gridShift dx 0 (N : ℤ) y) = g y) (i : ZMod N) :
    g (NumericalAnalysis.gridShift dx 0 (-1) (NumericalAnalysis.gridShift dx 0 (i.val : ℤ) x₀)) =
      g (NumericalAnalysis.gridShift dx 0 ((i - 1).val : ℤ) x₀) := by
  have h1 := gridShift_succ_periodic dx x₀
    (g := fun y ↦ g (NumericalAnalysis.gridShift dx 0 (-1) y))
    (fun y ↦ by
      rw [NumericalAnalysis.gridShift_add, add_comm (-1 : ℤ) (N : ℤ),
        ← NumericalAnalysis.gridShift_add, hg]) (i - 1)
  rw [sub_add_cancel, NumericalAnalysis.gridShift_add, neg_add_cancel,
    NumericalAnalysis.gridShift_zero] at h1
  exact h1.symm

/-- **Bridge to 1D `NumericalAnalysis.laxFriedrichsDivOp`**: for any `(N * dx)`-periodic flux `F`
and state `u` on `EuclideanSpace ℝ (Fin 1)`, evaluating `laxFriedrichsDivOp F α dx u` along the
periodic 1D grid `i ↦ gridShift dx 0 (i.val : ℤ) x₀` coincides identically with
`periodicFluxDiff dx`. -/
theorem laxFriedrichsDivOp_one_eq_periodicFluxDiff {N : ℕ} [NeZero N]
    {F : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1)}
    {α dx : ℝ} {u : EuclideanSpace ℝ (Fin 1) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hu : ∀ y, u (NumericalAnalysis.gridShift dx 0 (N : ℤ) y) = u y)
    (hF : ∀ y w, F (NumericalAnalysis.gridShift dx 0 (N : ℤ) y) w = F y w) (i : ZMod N) :
    NumericalAnalysis.laxFriedrichsDivOp F α dx u
        (NumericalAnalysis.gridShift dx 0 (i.val : ℤ) x₀) =
      periodicFluxDiff dx
        (fun w k ↦ NumericalAnalysis.laxFriedrichsNumFlux F α 0
          (NumericalAnalysis.gridShift dx 0 (k.val : ℤ) x₀)
          (NumericalAnalysis.gridShift dx 0 ((k + 1).val : ℤ) x₀) (w k) (w (k + 1)))
        (fun k ↦ u (NumericalAnalysis.gridShift dx 0 (k.val : ℤ) x₀)) i := by
  let pt : ZMod N → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ NumericalAnalysis.gridShift dx 0 (k.val : ℤ) x₀
  have hF_ext : ∀ y, F (NumericalAnalysis.gridShift dx 0 (N : ℤ) y) = F y := fun y ↦ funext (hF y)
  have hsu := gridShift_succ_periodic dx x₀ hu i
  have hsF := gridShift_succ_periodic dx x₀ hF_ext i
  have hpu := gridShift_pred_periodic dx x₀ hu i
  have hpF := gridShift_pred_periodic dx x₀ hF_ext i
  have hfr : NumericalAnalysis.laxFriedrichsNumFlux F α 0 (pt i)
        (NumericalAnalysis.gridShift dx 0 1 (pt i)) (u (pt i))
        (u (NumericalAnalysis.gridShift dx 0 1 (pt i))) =
      NumericalAnalysis.laxFriedrichsNumFlux F α 0 (pt i) (pt (i + 1))
        (u (pt i)) (u (pt (i + 1))) := by
    simp_rw [NumericalAnalysis.laxFriedrichsNumFlux_apply]
    dsimp only [pt]
    rw [hsu, hsF]
  have hfl : NumericalAnalysis.laxFriedrichsNumFlux F α 0
        (NumericalAnalysis.gridShift dx 0 (-1) (pt i)) (pt i)
        (u (NumericalAnalysis.gridShift dx 0 (-1) (pt i))) (u (pt i)) =
      NumericalAnalysis.laxFriedrichsNumFlux F α 0 (pt (i - 1)) (pt ((i - 1) + 1))
        (u (pt (i - 1))) (u (pt ((i - 1) + 1))) := by
    simp_rw [NumericalAnalysis.laxFriedrichsNumFlux_apply]
    dsimp only [pt]
    rw [hpu, hpF, sub_add_cancel]
  rw [NumericalAnalysis.laxFriedrichsDivOp_apply, Fin.sum_univ_one]
  change (NumericalAnalysis.laxFriedrichsNumFlux F α 0 (pt i)
      (NumericalAnalysis.gridShift dx 0 1 (pt i)) (u (pt i))
      (u (NumericalAnalysis.gridShift dx 0 1 (pt i))) -
    NumericalAnalysis.laxFriedrichsNumFlux F α 0
      (NumericalAnalysis.gridShift dx 0 (-1) (pt i)) (pt i)
      (u (NumericalAnalysis.gridShift dx 0 (-1) (pt i))) (u (pt i))) / dx = _
  rw [hfr, hfl, periodicFluxDiff_apply]

end PeriodicFluxDiff

/-! ### 2. Finite-Interval Conservative Flux-Difference Operators (`Fin N`) -/

section IntervalFluxDiff

/-- Conservative flux-difference operator on a finite interval `Fin N`:
`intervalFluxDiff h F u j = (F u j.succ - F u j.castSucc) / h`. -/
noncomputable def intervalFluxDiff {N : ℕ} (h : ℝ) (F : (Fin N → ℝ) → Fin (N + 1) → ℝ)
    (u : Fin N → ℝ) (j : Fin N) : ℝ := (F u j.succ - F u j.castSucc) / h

theorem intervalFluxDiff_def {N : ℕ} (h : ℝ) (F : (Fin N → ℝ) → Fin (N + 1) → ℝ) :
    intervalFluxDiff h F = fun u j ↦ (F u j.succ - F u j.castSucc) / h := rfl

@[simp, grind =] theorem intervalFluxDiff_apply {N : ℕ} (h : ℝ)
    (F : (Fin N → ℝ) → Fin (N + 1) → ℝ) (u : Fin N → ℝ) (j : Fin N) :
    intervalFluxDiff h F u j = (F u j.succ - F u j.castSucc) / h := rfl

/-- Linear-map wrapper for `intervalFluxDiff` when `F` is linear in `u`. -/
noncomputable def intervalFluxDiffLM {N : ℕ} (h : ℝ) (F : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := intervalFluxDiff h F
  map_add' u v := by ext j; simp only [intervalFluxDiff_apply, map_add, Pi.add_apply]; ring
  map_smul' c u := by
    ext j
    simp only [intervalFluxDiff_apply, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem intervalFluxDiffLM_def {N : ℕ} (h : ℝ) (F : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) :
    (intervalFluxDiffLM h F : (Fin N → ℝ) → Fin N → ℝ) = intervalFluxDiff h F := rfl

@[simp, grind =] theorem intervalFluxDiffLM_apply {N : ℕ} (h : ℝ)
    (F : (Fin N → ℝ) →ₗ[ℝ] (Fin (N + 1) → ℝ)) (u : Fin N → ℝ) (j : Fin N) :
    intervalFluxDiffLM h F u j = (F u j.succ - F u j.castSucc) / h := rfl

/-- **Finite-interval flux telescoping**: for `h ≠ 0` and any
`F : (Fin N → ℝ) → Fin (N + 1) → ℝ`,
`∑ j : Fin N, h * intervalFluxDiff h F u j = F u (Fin.last N) - F u 0`. -/
theorem sum_intervalFluxDiff_eq_boundary {N : ℕ} {h : ℝ} (hh : h ≠ 0)
    (F : (Fin N → ℝ) → Fin (N + 1) → ℝ) (u : Fin N → ℝ) :
    ∑ j : Fin N, h * intervalFluxDiff h F u j = F u (Fin.last N) - F u 0 := by
  let g : ℕ → ℝ := fun m ↦ if hm : m < N + 1 then F u ⟨m, hm⟩ else 0
  have hsum_eq : (∑ j : Fin N, h * intervalFluxDiff h F u j) =
      ∑ j : Fin N, (g (j.1 + 1) - g j.1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalFluxDiff_apply, mul_div_cancel₀ _ hh]
    simp only [g, Nat.lt_succ_of_lt j.isLt, Nat.succ_lt_succ j.isLt, ↓reduceDIte]
    rfl
  rw [hsum_eq, Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1) - g m) N, Finset.sum_range_sub g N]
  simp only [g, Nat.lt_succ_self, Nat.succ_pos, ↓reduceDIte]; rfl

/-- `dotProduct` form of finite-interval flux telescoping. -/
theorem dotProduct_intervalFluxDiff_one {N : ℕ} {h : ℝ} (hh : h ≠ 0)
    (F : (Fin N → ℝ) → Fin (N + 1) → ℝ) (u : Fin N → ℝ) :
    h * dotProduct (intervalFluxDiff h F u) 1 = F u (Fin.last N) - F u 0 := by
  simp only [dotProduct, Pi.one_apply, mul_one, Finset.mul_sum]
  exact sum_intervalFluxDiff_eq_boundary hh F u

end IntervalFluxDiff

/-! ### 3. Periodic Discrete Poisson Compatibility and Concrete Witnesses -/

section PeriodicPoissonAndWitnesses

/-- **Periodic discrete Poisson compatibility**: if `Matrix.periodicLaplacian N *ᵥ phi = rho - ρ₀`,
then `∑ i : ZMod N, rho i = Fintype.card (ZMod N) * rho₀`. -/
theorem sum_eq_card_mul_of_periodicLaplacian {N : ℕ} [NeZero N]
    {phi rho : ZMod N → ℝ} {rho₀ : ℝ}
    (hpois : Matrix.periodicLaplacian N *ᵥ phi = rho - fun _ ↦ rho₀) :
    ∑ i : ZMod N, rho i = (Fintype.card (ZMod N) : ℝ) * rho₀ := by
  have hsum := Matrix.sum_periodicLaplacian_mulVec N phi
  rw [hpois] at hsum
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  linarith

/-- Grid-scaled periodic discrete Poisson compatibility: if
`∀ i : ZMod N, (Matrix.periodicLaplacian N *ᵥ phi) i / hx ^ 2 = rho i - rho₀`, then
`∑ i : ZMod N, rho i = Fintype.card (ZMod N) * rho₀`. -/
theorem sum_eq_card_mul_of_div_periodicLaplacian {N : ℕ} [NeZero N]
    {phi rho : ZMod N → ℝ} {rho₀ hx : ℝ}
    (hpois : ∀ i : ZMod N, (Matrix.periodicLaplacian N *ᵥ phi) i / hx ^ 2 = rho i - rho₀) :
    ∑ i : ZMod N, rho i = (Fintype.card (ZMod N) : ℝ) * rho₀ := by
  have hunscaled : Matrix.periodicLaplacian N *ᵥ ((hx ^ 2)⁻¹ • phi) = rho - fun _ ↦ rho₀ := by
    ext i
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, hpois i, Pi.sub_apply]
  exact sum_eq_card_mul_of_periodicLaplacian hunscaled

/-- Exact compatibility between the backward divergence `periodicFluxDiff hx (fun w k ↦ w k)`
of the discrete electric field `E = -(hx⁻¹) • (Matrix.periodicDiffMatrix N *ᵥ phi)` and the
scaled periodic Laplacian `(Matrix.periodicLaplacian N *ᵥ phi) / hx ^ 2`. -/
theorem periodicFluxDiff_neg_periodicDiffMatrix {N : ℕ} [NeZero N] (hx : ℝ)
    (phi : ZMod N → ℝ) (i : ZMod N) :
    periodicFluxDiff hx (fun w k ↦ w k)
        (-(hx⁻¹) • (Matrix.periodicDiffMatrix N *ᵥ phi)) i =
      (Matrix.periodicLaplacian N *ᵥ phi) i / hx ^ 2 := by
  rw [periodicFluxDiff_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.periodicDiffMatrix_mulVec, Matrix.periodicDiffMatrix_mulVec,
    Matrix.periodicLaplacian_mulVec, sub_add_cancel]
  by_cases hhx : hx = 0
  · simp [hhx]
  · field_simp [hhx]; ring

/-- The discrete periodic electric field `E = -(hx⁻¹) • (Matrix.periodicDiffMatrix N *ᵥ phi)`
always has zero spatial sum on `ZMod N`. -/
theorem sum_neg_periodicDiffMatrix_mulVec_eq_zero {N : ℕ} [NeZero N] (hx : ℝ)
    (phi : ZMod N → ℝ) :
    ∑ i : ZMod N, (-(hx⁻¹) • (Matrix.periodicDiffMatrix N *ᵥ phi)) i = 0 := by
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Matrix.periodicDiffMatrix_mulVec,
    Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N, phi (i + 1) = ∑ i : ZMod N, phi i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) phi
  rw [hshift, sub_self, mul_zero]

/-- Any periodic grid function `r : ZMod N → ℝ` annihilated by `periodicFluxDiff hx (fun w k ↦ w k)`
(`hx ≠ 0`) is spatially constant, equal everywhere to its spatial average `(∑ k, r k) / N`. -/
theorem eq_mean_of_periodicFluxDiff_id_eq_zero {N : ℕ} [NeZero N] {hx : ℝ} (hhx : hx ≠ 0)
    {r : ZMod N → ℝ} (hr : periodicFluxDiff hx (fun w k ↦ w k) r = 0) (i : ZMod N) :
    r i = (∑ k : ZMod N, r k) / (Fintype.card (ZMod N) : ℝ) := by
  have hstep : ∀ k : ZMod N, r (k + 1) = r k := fun k ↦ by
    have hk := congrFun hr (k + 1)
    rw [periodicFluxDiff_apply, Pi.zero_apply, div_eq_zero_iff] at hk
    have hsub := hk.resolve_right hhx
    rw [add_sub_cancel_right] at hsub; exact sub_eq_zero.mp hsub
  have hnat : ∀ n : ℕ, r (i + (n : ZMod N)) = r i := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, hstep, ih]
  have hconst : ∀ k : ZMod N, r k = r i := fun k ↦ by
    have hk : i + ((k - i).val : ZMod N) = k := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
    rw [← hk, hnat]
  have hN : (Fintype.card (ZMod N) : ℝ) ≠ 0 := by
    rw [ZMod.card]; exact Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc r i = ((Fintype.card (ZMod N) : ℝ) * r i) / (Fintype.card (ZMod N) : ℝ) :=
      (mul_div_cancel_left₀ (r i) hN).symm
    _ = (∑ _k : ZMod N, r i) / (Fintype.card (ZMod N) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (∑ k : ZMod N, r k) / (Fintype.card (ZMod N) : ℝ) := by
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hconst k).symm

/-- **Discrete Ampere compatibility** on `ZMod N`: if `phi_n, phi_next` solve the scaled periodic
Poisson equation with `rho_n, rho_next` and discrete charge continuity holds with the backward
flux difference `periodicFluxDiff hx (fun w k ↦ w k)`, then the discrete Ampere residual
`dt⁻¹ • (E_next - E_n) + J` is divergence-free, spatially constant equal to the mean current, and
orthogonal to both `E_n` and `E_next`. -/
theorem discrete_ampere_compatibility {N : ℕ} [NeZero N] {hx dt rho₀ : ℝ}
    (hhx : hx ≠ 0) (hdt : dt ≠ 0) {phi_n phi_next rho_n rho_next J : ZMod N → ℝ}
    (hpois_n : ∀ i : ZMod N, (Matrix.periodicLaplacian N *ᵥ phi_n) i / hx ^ 2 = rho_n i - rho₀)
    (hpois_next : ∀ i : ZMod N,
      (Matrix.periodicLaplacian N *ᵥ phi_next) i / hx ^ 2 = rho_next i - rho₀)
    (hcont : ∀ i : ZMod N,
      (rho_next i - rho_n i) / dt + periodicFluxDiff hx (fun w k ↦ w k) J i = 0) :
    let E_n : ZMod N → ℝ := -(hx⁻¹) • (Matrix.periodicDiffMatrix N *ᵥ phi_n)
    let E_next : ZMod N → ℝ := -(hx⁻¹) • (Matrix.periodicDiffMatrix N *ᵥ phi_next)
    let amp : ZMod N → ℝ := dt⁻¹ • (E_next - E_n) + J
    periodicFluxDiff hx (fun w k ↦ w k) amp = 0 ∧
      (∀ i : ZMod N, amp i = (∑ k : ZMod N, J k) / (Fintype.card (ZMod N) : ℝ)) ∧
      dotProduct E_n amp = 0 ∧ dotProduct E_next amp = 0 := by
  intro E_n E_next amp
  have hEn : ∑ i : ZMod N, E_n i = 0 := sum_neg_periodicDiffMatrix_mulVec_eq_zero hx phi_n
  have hEnext : ∑ i : ZMod N, E_next i = 0 := sum_neg_periodicDiffMatrix_mulVec_eq_zero hx phi_next
  have hdiv_amp : periodicFluxDiff hx (fun w k ↦ w k) amp = 0 := by
    ext i
    have hsplit : periodicFluxDiff hx (fun w k ↦ w k) amp i =
        (periodicFluxDiff hx (fun w k ↦ w k) E_next i -
          periodicFluxDiff hx (fun w k ↦ w k) E_n i) / dt +
        periodicFluxDiff hx (fun w k ↦ w k) J i := by
      simp only [amp, periodicFluxDiff_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      field_simp [hhx, hdt]; ring
    rw [hsplit, Pi.zero_apply, periodicFluxDiff_neg_periodicDiffMatrix hx phi_next i,
      periodicFluxDiff_neg_periodicDiffMatrix hx phi_n i, hpois_next i, hpois_n i]
    have hsub : (rho_next i - rho₀ - (rho_n i - rho₀)) / dt = (rho_next i - rho_n i) / dt := by
      ring
    rw [hsub, hcont i]
  have hconst : ∀ i : ZMod N, amp i = (∑ k : ZMod N, J k) / (Fintype.card (ZMod N) : ℝ) := by
    have hsum_amp : ∑ k : ZMod N, amp k = ∑ k : ZMod N, J k := by
      simp only [amp, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hEn, hEnext, sub_self,
        mul_zero, zero_add]
    intro i; rw [eq_mean_of_periodicFluxDiff_id_eq_zero hhx hdiv_amp i, hsum_amp]
  exact ⟨hdiv_amp, hconst,
    by simp only [dotProduct, hconst, ← Finset.sum_mul, hEn, zero_mul],
    by simp only [dotProduct, hconst, ← Finset.sum_mul, hEnext, zero_mul]⟩

/-- Positive `ZMod 4` witness: `periodicFluxDiff 1 F` satisfies `IsPeriodicFluxDiffOp` and sums to
`0` on the concrete vector `(1, 2, 0, -1)`. -/
theorem periodicFluxDiff_zmod4_witness :
    let F : (ZMod 4 → ℝ) → ZMod 4 → ℝ := fun w i ↦ w i ^ 2 + w (i + 1)
    let u : ZMod 4 → ℝ := fun i ↦ (![1, 2, 0, -1] : Fin 4 → ℝ) ⟨i.val, ZMod.val_lt i⟩
    IsPeriodicFluxDiffOp (periodicFluxDiff 1 F) 1 ∧
      ∑ i : ZMod 4, 1 * periodicFluxDiff 1 F u i = 0 :=
  ⟨isPeriodicFluxDiffOp_periodicFluxDiff 1 _,
    sum_periodicFluxDiff_eq_zero (isPeriodicFluxDiffOp_periodicFluxDiff 1 _) one_ne_zero _⟩

/-- Negative `ZMod 4` witness: the constant nonzero operator `fun _ _ ↦ 1` is not a periodic
flux-difference operator (`∑ i : ZMod 4, 1 = 4 ≠ 0`). -/
theorem not_isPeriodicFluxDiffOp_const_one_zmod4 :
    ¬ IsPeriodicFluxDiffOp (fun (_ : ZMod 4 → ℝ) (_ : ZMod 4) ↦ (1 : ℝ)) 1 := by
  intro hD
  have hsum := sum_periodicFluxDiff_eq_zero hD one_ne_zero 0
  simp only [mul_one, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  norm_num at hsum

end PeriodicPoissonAndWitnesses

end Papers.arxiv_2201_10397
