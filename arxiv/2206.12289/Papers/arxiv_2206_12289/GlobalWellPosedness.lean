module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Zagour, "Mathematical modeling of
   multilane vehicular traffic by discrete kinetic theory approach", arXiv:2206.12289 (v1),
   https://arxiv.org/abs/2206.12289, DOI: https://doi.org/10.1142/S0218202523500252. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12289.LocalWellPosedness

/-!
# Global Well-Posedness of the Spatially Homogeneous Cauchy Problem

This module proves global-in-time existence, uniqueness, non-negativity, and mass conservation on
`ℝ⁺ = [0, ∞)` for the spatially homogeneous discrete kinetic Cauchy problem (`sn-article.tex`,
Section 4.1, Theorem 2, lines 682–691), together with a concrete instantiation on the three-lane,
six-velocity traffic model of Section 4.2 (`sn-article.tex`, lines 695–729).

## Main declarations

- `IsGlobalHomogSolution`: continuously differentiable global solution predicate on `[0, ∞)` for
  the density-clamped spatially homogeneous Cauchy problem `\label{SptialP}`.
- `IsGlobalHomogSolution.toLocal`: restriction of a global solution to any compact horizon `[0, T]`.
- `IsRawGlobalHomogSolution`: exact unclamped continuously differentiable global solution
  predicate on `[0, ∞)` using `rawHomogCollision` (`sn-article.tex`, Eq. `\label{SptialP}`,
  line 589).
- `IsRawGlobalHomogSolution.toLocal`: restriction of an exact unclamped global solution to any
  compact horizon `[0, T]`.
- `isRawGlobalHomogSolution_iff_isGlobalHomogSolution`: equivalence between
  `IsRawGlobalHomogSolution` and `IsGlobalHomogSolution` along trajectories whose lane densities
  remain in `[0, 1]^L`.
- `global_solution_unique`: global uniqueness on `[0, ∞)` deduced from local uniqueness.
- `existsUnique_global_solution`, `existsUnique_global_raw_solution`: Theorem 2
  (`sn-article.tex`, line 682), constructed by inductive gluing of local solutions across uniform
  intervals `[k T*, (k + 1) T*]`, in both clamped and exact unclamped `rawHomogCollision` forms.
- `section4_exampleKernel`, `section4_exampleInit`, `section4_example_global_solution`,
  `section4_example_global_raw_solution`: concrete three-lane, six-velocity instantiation
  (`L = 3`, `n = 6`, `ρ_0 = 0.6`) confirming joint non-vacuity of the hypotheses of Theorems 1
  and 2.

## Source correspondence

- `sn-article.tex`, Section 4.1 (Theorem 2, lines 681–691)
- `sn-article.tex`, Section 4.2 (Three-lane, six-velocity parameters and initial density profile
  `ρ_1(0) = 0.3, ρ_2(0) = 0.15, ρ_3(0) = 0.15`, lines 695–729)
-/

@[expose] public section

namespace Papers.arxiv_2206_12289

open Filter Topology

/-- Global continuously differentiable solution predicate on `[0, ∞)` for the spatially
homogeneous discrete kinetic Cauchy problem (`sn-article.tex`, Theorem 2, line 683). -/
def IsGlobalHomogSolution {L n : ℕ} (K : HomogeneousKernel L n)
    (f₀ : StateSpace L n) (f : ℝ → StateSpace L n) : Prop :=
  f 0 = f₀ ∧
  ContinuousOn f (Set.Ici 0) ∧
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (homogCollision K (f t)) (Set.Ici 0) t

/-- Restricting a global solution on `[0, ∞)` to any bounded interval `[0, T]` yields a local
solution on `[0, T]`. -/
lemma IsGlobalHomogSolution.toLocal {L n : ℕ} {K : HomogeneousKernel L n}
    {f₀ : StateSpace L n} {f : ℝ → StateSpace L n} (hf : IsGlobalHomogSolution K f₀ f)
    (T : ℝ) : IsLocalHomogSolution K T f₀ f :=
  ⟨hf.1, hf.2.1.mono Set.Icc_subset_Ici_self,
    fun t ht ↦ (hf.2.2 t ht.1).mono Set.Icc_subset_Ici_self⟩

/-- Exact unclamped global continuously differentiable solution predicate on `[0, ∞)` for the
spatially homogeneous Cauchy problem (`sn-article.tex`, Eq. `\label{SptialP}`, line 589). -/
def IsRawGlobalHomogSolution {L n : ℕ} (K : HomogeneousKernel L n)
    (f₀ : StateSpace L n) (f : ℝ → StateSpace L n) : Prop :=
  f 0 = f₀ ∧
  ContinuousOn f (Set.Ici 0) ∧
  ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rawHomogCollision K (f t)) (Set.Ici 0) t

/-- Restricting an exact unclamped global solution on `[0, ∞)` to any bounded interval `[0, T]`
yields an exact unclamped local solution on `[0, T]`. -/
lemma IsRawGlobalHomogSolution.toLocal {L n : ℕ} {K : HomogeneousKernel L n}
    {f₀ : StateSpace L n} {f : ℝ → StateSpace L n} (hf : IsRawGlobalHomogSolution K f₀ f)
    (T : ℝ) : IsRawLocalHomogSolution K T f₀ f :=
  ⟨hf.1, hf.2.1.mono Set.Icc_subset_Ici_self,
    fun t ht ↦ (hf.2.2 t ht.1).mono Set.Icc_subset_Ici_self⟩

/-- On trajectories whose lane densities remain in `[0, 1]^L` throughout `[0, ∞)`, exact unclamped
global solutions (`IsRawGlobalHomogSolution`) coincide with clamped global solutions
(`IsGlobalHomogSolution`). -/
theorem isRawGlobalHomogSolution_iff_isGlobalHomogSolution {L n : ℕ} (K : HomogeneousKernel L n)
    {f₀ : StateSpace L n} {f : ℝ → StateSpace L n}
    (hphys : ∀ t ∈ Set.Ici (0 : ℝ), ∀ q : Fin L, 0 ≤ laneDensity (f t) q ∧
      laneDensity (f t) q ≤ 1) :
    IsRawGlobalHomogSolution K f₀ f ↔ IsGlobalHomogSolution K f₀ f := by
  simp only [IsRawGlobalHomogSolution, IsGlobalHomogSolution]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [homogCollision_eq_rawHomogCollision K (hphys t ht)]

/-- Global uniqueness on `[0, ∞)` for the spatially homogeneous Cauchy problem. -/
theorem global_solution_unique {L n : ℕ} (K : HomogeneousKernel L n)
    (f₀ : StateSpace L n) {f₁ f₂ : ℝ → StateSpace L n}
    (hf₁ : IsGlobalHomogSolution K f₀ f₁) (hf₂ : IsGlobalHomogSolution K f₀ f₂) :
    ∀ t ∈ Set.Ici (0 : ℝ), f₁ t = f₂ t := by
  intro t ht
  exact local_solution_unique K f₀ (hf₁.toLocal t) (hf₂.toLocal t) t ⟨ht, le_rfl⟩

section GlobalConstruction

private noncomputable def stepChoice {L n : ℕ} (K : HomogeneousKernel L n)
    (ρ₀ : ℝ) (hρ₀ : ρ₀ ∈ Set.Icc (0 : ℝ) 1) (g₀ : StateSpace L n) : ℝ → StateSpace L n := by
  classical
  exact if h : IsNonneg g₀ ∧ globalDensity g₀ = ρ₀ then
    Classical.choose (existsUnique_local_solution K h.1 (h.2.symm ▸ hρ₀)).2
  else
    fun _ ↦ g₀

private lemma stepChoice_spec {L n : ℕ} (K : HomogeneousKernel L n)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Icc (0 : ℝ) 1) {g₀ : StateSpace L n}
    (hg₀ : IsNonneg g₀ ∧ globalDensity g₀ = ρ₀) :
    IsLocalHomogSolution K (localTimeHorizon K ρ₀) g₀ (stepChoice K ρ₀ hρ₀ g₀) ∧
    (∀ s ∈ Set.Icc 0 (localTimeHorizon K ρ₀),
      IsNonneg (stepChoice K ρ₀ hρ₀ g₀ s) ∧
      ‖stepChoice K ρ₀ hρ₀ g₀ s‖ = ρ₀ ∧
      ∀ ℓ : Fin L, laneDensity (stepChoice K ρ₀ hρ₀ g₀ s) ℓ ≤ 1) := by
  have hspec := Classical.choose_spec (existsUnique_local_solution K hg₀.1 (hg₀.2.symm ▸ hρ₀)).2
  have heq : stepChoice K ρ₀ hρ₀ g₀ =
      Classical.choose (existsUnique_local_solution K hg₀.1 (hg₀.2.symm ▸ hρ₀)).2 :=
    dite_eq_left hg₀
  rw [← heq, hg₀.2] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

private noncomputable def iterState {L n : ℕ} (K : HomogeneousKernel L n)
    (f₀ : StateSpace L n) (hρ₀ : globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1) : ℕ → StateSpace L n
  | 0 => f₀
  | k + 1 =>
    stepChoice K (globalDensity f₀) hρ₀ (iterState K f₀ hρ₀ k)
      (localTimeHorizon K (globalDensity f₀))

private lemma iterState_props {L n : ℕ} (K : HomogeneousKernel L n)
    {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀) (hρ₀ : globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ k : ℕ, IsNonneg (iterState K f₀ hρ₀ k) ∧
      globalDensity (iterState K f₀ hρ₀ k) = globalDensity f₀
  | 0 => ⟨hf₀, rfl⟩
  | k + 1 => by
    have ih := iterState_props K hf₀ hρ₀ k
    have hstep := stepChoice_spec K hρ₀ ih
    have hT : 0 ≤ localTimeHorizon K (globalDensity f₀) :=
      (localTimeHorizon_pos K (globalDensity f₀)).le
    have hmem := hstep.2 _ (Set.right_mem_Icc.mpr hT)
    dsimp only [iterState]
    refine ⟨hmem.1, ?_⟩
    rw [globalDensity_eq_norm_of_nonneg hmem.1, hmem.2.1]

private noncomputable def stitchedSol {L n : ℕ} (K : HomogeneousKernel L n)
    (f₀ : StateSpace L n) (hρ₀ : globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) : StateSpace L n :=
  let T := localTimeHorizon K (globalDensity f₀)
  let k := Nat.floor (t / T)
  stepChoice K (globalDensity f₀) hρ₀ (iterState K f₀ hρ₀ k) (t - (k : ℝ) * T)

private lemma stitchedSol_eq_on_Icc {L n : ℕ} (K : HomogeneousKernel L n)
    {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀) (hρ₀ : globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc ((k : ℝ) * localTimeHorizon K (globalDensity f₀))
      (((k + 1 : ℕ) : ℝ) * localTimeHorizon K (globalDensity f₀))) :
    stitchedSol K f₀ hρ₀ t =
      stepChoice K (globalDensity f₀) hρ₀ (iterState K f₀ hρ₀ k)
        (t - (k : ℝ) * localTimeHorizon K (globalDensity f₀)) := by
  let T := localTimeHorizon K (globalDensity f₀)
  have hT_pos : 0 < T := localTimeHorizon_pos K (globalDensity f₀)
  rcases eq_or_lt_of_le ht.2 with hright | hlt
  · have hdiv : t / T = ((k + 1 : ℕ) : ℝ) := by
      rw [hright, mul_div_cancel_right₀ _ hT_pos.ne']
    have hfl : Nat.floor (t / T) = k + 1 := by
      rw [hdiv, Nat.floor_natCast]
    have hsub : t - ((k + 1 : ℕ) : ℝ) * T = 0 := by
      rw [hright, sub_self]
    have hstep0 : stepChoice K (globalDensity f₀) hρ₀ (iterState K f₀ hρ₀ (k + 1)) 0 =
        iterState K f₀ hρ₀ (k + 1) :=
      (stepChoice_spec K hρ₀ (iterState_props K hf₀ hρ₀ (k + 1))).1.1
    have hsubk : t - (k : ℝ) * T = T := by
      rw [hright]
      push_cast
      ring
    dsimp only [stitchedSol]
    rw [hfl, hsub, hstep0, hsubk]
    rfl
  · have hfl : Nat.floor (t / T) = k := by
      rw [Nat.floor_eq_iff (div_nonneg (mul_nonneg (Nat.cast_nonneg k) hT_pos.le |>.trans ht.1)
        hT_pos.le)]
      refine ⟨(le_div_iff₀ hT_pos).mpr ht.1, (div_lt_iff₀ hT_pos).mpr ?_⟩
      simpa [Nat.cast_add, Nat.cast_one] using hlt
    dsimp only [stitchedSol]
    rw [hfl]

private lemma stitchedSol_block_props {L n : ℕ} (K : HomogeneousKernel L n)
    {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀) (hρ₀ : globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    let T := localTimeHorizon K (globalDensity f₀)
    let I := Set.Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)
    (∀ t ∈ I, HasDerivWithinAt (stitchedSol K f₀ hρ₀)
      (homogCollision K (stitchedSol K f₀ hρ₀ t)) I t) ∧
    (∀ t ∈ I, IsNonneg (stitchedSol K f₀ hρ₀ t) ∧
      ‖stitchedSol K f₀ hρ₀ t‖ = globalDensity f₀ ∧
      ∀ ℓ : Fin L, laneDensity (stitchedSol K f₀ hρ₀ t) ℓ ≤ 1) := by
  dsimp only
  let T := localTimeHorizon K (globalDensity f₀)
  let I := Set.Icc ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)
  have hstep := stepChoice_spec K hρ₀ (iterState_props K hf₀ hρ₀ k)
  have hmap : Set.MapsTo (fun t : ℝ ↦ t - (k : ℝ) * T) I (Set.Icc 0 T) := by
    intro t ht
    refine ⟨sub_nonneg.mpr ht.1, ?_⟩
    have h1 := ht.2
    push_cast at h1
    linarith
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hshift0 : HasDerivAt (fun u : ℝ ↦ u - (k : ℝ) * T) 1 t :=
      (hasDerivAt_id t).sub_const ((k : ℝ) * T)
    have hd_sub := (hstep.1.2.2 (t - (k : ℝ) * T) (hmap ht)).scomp t hshift0.hasDerivWithinAt hmap
    rw [one_smul, ← stitchedSol_eq_on_Icc K hf₀ hρ₀ k ht] at hd_sub
    exact hd_sub.congr (fun u hu ↦ stitchedSol_eq_on_Icc K hf₀ hρ₀ k hu)
      (stitchedSol_eq_on_Icc K hf₀ hρ₀ k ht)
  · rw [stitchedSol_eq_on_Icc K hf₀ hρ₀ k ht]
    exact hstep.2 (t - (k : ℝ) * T) (hmap ht)

end GlobalConstruction

/-- Theorem 2 (`sn-article.tex`, line 682): Under `(H1)` and `(H2)`, for any non-negative initial
distribution `f_0` with total density `ρ_0 ∈ [0, 1]`, the spatially homogeneous Cauchy problem
`\label{SptialP}` admits a unique non-negative global continuous solution `f` on `[0, ∞)` satisfying
the mass conservation law `‖f(t)‖_1 = ρ_0` and per-lane density bound
`ρ_ℓ(t) ≤ 1` for all `t ≥ 0`. -/
theorem existsUnique_global_solution {L n : ℕ} (K : HomogeneousKernel L n)
    {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀)
    (hρ₀ : globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ f : ℝ → StateSpace L n,
      IsGlobalHomogSolution K f₀ f ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsNonneg (f t) ∧ ‖f t‖ = globalDensity f₀ ∧
        ∀ ℓ : Fin L, laneDensity (f t) ℓ ≤ 1) ∧
      (∀ g : ℝ → StateSpace L n, IsGlobalHomogSolution K f₀ g →
        ∀ t ∈ Set.Ici (0 : ℝ), g t = f t) := by
  let ρ₀ := globalDensity f₀
  let T := localTimeHorizon K ρ₀
  have hT_pos : 0 < T := localTimeHorizon_pos K ρ₀
  have hT : 0 ≤ T := hT_pos.le
  let f := stitchedSol K f₀ hρ₀
  have hf0 : f 0 = f₀ := by
    have h0mem : (0 : ℝ) ∈ Set.Icc ((0 : ℕ) * T) (((0 + 1 : ℕ) : ℝ) * T) := by
      simp [hT]
    rw [show f 0 = stitchedSol K f₀ hρ₀ 0 from rfl, stitchedSol_eq_on_Icc K hf₀ hρ₀ 0 h0mem]
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact (stepChoice_spec K hρ₀ (iterState_props K hf₀ hρ₀ 0)).1.1
  have hadj : ∀ t ∈ Set.Ici (0 : ℝ), ∃ j : ℕ,
      let I₁ := Set.Icc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T)
      let I₂ := Set.Icc (((j + 1 : ℕ) : ℝ) * T) (((j + 2 : ℕ) : ℝ) * T)
      t ∈ I₁ ∪ I₂ ∧ I₁ ∪ I₂ ∈ 𝓝[Set.Ici (0 : ℝ)] t := by
    intro t ht
    let k := Nat.floor (t / T)
    have hkt_le : (k : ℝ) * T ≤ t := (le_div_iff₀ hT_pos).mp (Nat.floor_le (div_nonneg ht hT))
    have ht_lt : t < ((k + 1 : ℕ) : ℝ) * T := by
      have h1 : t / T < (Nat.floor (t / T) : ℝ) + 1 := Nat.lt_floor_add_one (t / T)
      simpa [k, Nat.cast_add, Nat.cast_one] using (div_lt_iff₀ hT_pos).mp h1
    rcases eq_or_ne k 0 with hk0 | hkne
    · refine ⟨0, Or.inl ⟨by simpa [hk0] using hkt_le, by simpa [hk0] using ht_lt.le⟩, ?_⟩
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio (((0 + 2 : ℕ) : ℝ) * T), isOpen_Iio, ?_, fun x hx ↦ ?_⟩
      · have h1 : ((0 + 1 : ℕ) : ℝ) * T < ((0 + 2 : ℕ) : ℝ) * T := by push_cast; linarith
        have ht1 : t < ((0 + 1 : ℕ) : ℝ) * T := by simpa [hk0] using ht_lt
        exact ht1.trans h1
      · rcases le_total x (((0 + 1 : ℕ) : ℝ) * T) with hx1 | hx2
        · refine Or.inl ⟨?_, hx1⟩
          have hx0 : (0 : ℝ) ≤ x := hx.2
          simpa using hx0
        · exact Or.inr ⟨hx2, hx.1.le⟩
    · obtain ⟨j, hkj⟩ := Nat.exists_eq_succ_of_ne_zero hkne
      have hkt_le' : ((j + 1 : ℕ) : ℝ) * T ≤ t := by
        rw [hkj] at hkt_le
        exact hkt_le
      have ht_lt' : t < ((j + 2 : ℕ) : ℝ) * T := by
        rw [hkj] at ht_lt
        push_cast at ht_lt ⊢
        linarith
      refine ⟨j, Or.inr ⟨hkt_le', ht_lt'.le⟩, ?_⟩
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioo ((j : ℝ) * T) (((j + 2 : ℕ) : ℝ) * T),
        isOpen_Ioo, ⟨?_, ht_lt'⟩, fun x hx ↦ ?_⟩
      · have h1 : (j : ℝ) * T < ((j + 1 : ℕ) : ℝ) * T := by push_cast; linarith
        exact h1.trans_le hkt_le'
      · rcases le_total x (((j + 1 : ℕ) : ℝ) * T) with hx1 | hx2
        · exact Or.inl ⟨hx.1.1.le, hx1⟩
        · exact Or.inr ⟨hx2, hx.1.2.le⟩
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt f (homogCollision K (f t)) (Set.Ici 0) t := by
    intro t ht
    obtain ⟨j, ht_mem, hnhds⟩ := hadj t ht
    let I₁ := Set.Icc ((j : ℝ) * T) (((j + 1 : ℕ) : ℝ) * T)
    let I₂ := Set.Icc (((j + 1 : ℕ) : ℝ) * T) (((j + 2 : ℕ) : ℝ) * T)
    have hd₁ := (stitchedSol_block_props K hf₀ hρ₀ j).1
    have hd₂ := (stitchedSol_block_props K hf₀ hρ₀ (j + 1)).1
    have hunion : HasDerivWithinAt f (homogCollision K (f t)) (I₁ ∪ I₂) t := by
      rcases ht_mem with ht1 | ht2
      · by_cases ht2 : t ∈ I₂
        · exact (hd₁ t ht1).union (hd₂ t ht2)
        · have hlt : t < ((j + 1 : ℕ) : ℝ) * T := by
            by_contra hge
            push Not at hge
            exact ht2 ⟨hge, by
              have h1 : ((j + 1 : ℕ) : ℝ) * T ≤ ((j + 2 : ℕ) : ℝ) * T := by push_cast; linarith
              exact ht1.2.trans h1⟩
          have hsub : I₁ ∈ 𝓝[I₁ ∪ I₂] t := by
            rw [mem_nhdsWithin]
            refine ⟨Set.Iio (((j + 1 : ℕ) : ℝ) * T), isOpen_Iio, hlt, fun x hx ↦ ?_⟩
            rcases hx.2 with hx1 | hx2
            · exact hx1
            · exfalso
              have hx_lt : x < ((j + 1 : ℕ) : ℝ) * T := hx.1
              have hx2_1 : ((j + 1 : ℕ) : ℝ) * T ≤ x := hx2.1
              linarith
          exact (hd₁ t ht1).mono_of_mem_nhdsWithin hsub
      · by_cases ht1 : t ∈ I₁
        · exact (hd₁ t ht1).union (hd₂ t ht2)
        · have hgt : ((j + 1 : ℕ) : ℝ) * T < t := by
            by_contra hle
            push Not at hle
            exact ht1 ⟨by
              have h1 : (j : ℝ) * T ≤ ((j + 1 : ℕ) : ℝ) * T := by push_cast; linarith
              exact h1.trans ht2.1, hle⟩
          have hsub : I₂ ∈ 𝓝[I₁ ∪ I₂] t := by
            rw [mem_nhdsWithin]
            refine ⟨Set.Ioi (((j + 1 : ℕ) : ℝ) * T), isOpen_Ioi, hgt, fun x hx ↦ ?_⟩
            rcases hx.2 with hx1 | hx2
            · exfalso
              have hx_gt : ((j + 1 : ℕ) : ℝ) * T < x := hx.1
              have hx1_2 : x ≤ ((j + 1 : ℕ) : ℝ) * T := hx1.2
              linarith
            · exact hx2
          exact (hd₂ t ht2).mono_of_mem_nhdsWithin hsub
    exact hunion.mono_of_mem_nhdsWithin hnhds
  have hcont : ContinuousOn f (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).continuousWithinAt
  have hsol : IsGlobalHomogSolution K f₀ f := ⟨hf0, hcont, hderiv⟩
  refine ⟨f, hsol, fun t ht ↦ ?_, fun g hg t ht ↦ global_solution_unique K f₀ hg hsol t ht⟩
  obtain ⟨j, ht_mem, _⟩ := hadj t ht
  rcases ht_mem with ht1 | ht2
  · exact (stitchedSol_block_props K hf₀ hρ₀ j).2 t ht1
  · exact (stitchedSol_block_props K hf₀ hρ₀ (j + 1)).2 t ht2

/-- Exact unclamped Theorem 2 (`sn-article.tex`, line 682): under `(H1)` and `(H2)`, for any
non-negative initial distribution `f_0` with total density `ρ_0 ∈ [0, 1]`, the exact unclamped
spatially homogeneous Cauchy problem `\label{SptialP}` admits a unique non-negative global
continuous solution `f` on `[0, ∞)` remaining inside `[0, 1]^L` and satisfying the mass
conservation law `‖f(t)‖_1 = ρ_0` for all `t ≥ 0`. -/
theorem existsUnique_global_raw_solution {L n : ℕ} (K : HomogeneousKernel L n)
    {f₀ : StateSpace L n} (hf₀ : IsNonneg f₀)
    (hρ₀ : globalDensity f₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ f : ℝ → StateSpace L n,
      IsRawGlobalHomogSolution K f₀ f ∧
      (∀ t ∈ Set.Ici (0 : ℝ), IsNonneg (f t) ∧ ‖f t‖ = globalDensity f₀ ∧
        ∀ ℓ : Fin L, laneDensity (f t) ℓ ≤ 1) ∧
      (∀ g : ℝ → StateSpace L n, IsRawGlobalHomogSolution K f₀ g →
        (∀ t ∈ Set.Ici (0 : ℝ), IsNonneg (g t) ∧ ∀ ℓ : Fin L, laneDensity (g t) ℓ ≤ 1) →
        ∀ t ∈ Set.Ici (0 : ℝ), g t = f t) := by
  obtain ⟨f, hsol, hbounds, huniq⟩ := existsUnique_global_solution K hf₀ hρ₀
  have hf_phys : ∀ t ∈ Set.Ici (0 : ℝ),
      ∀ q : Fin L, 0 ≤ laneDensity (f t) q ∧ laneDensity (f t) q ≤ 1 :=
    fun t ht q ↦ ⟨laneDensity_nonneg (hbounds t ht).1 q, (hbounds t ht).2.2 q⟩
  refine ⟨f, (isRawGlobalHomogSolution_iff_isGlobalHomogSolution K hf_phys).mpr hsol,
    hbounds, fun g hg_raw hg_phys ↦ ?_⟩
  have hg_phys' : ∀ t ∈ Set.Ici (0 : ℝ),
      ∀ q : Fin L, 0 ≤ laneDensity (g t) q ∧ laneDensity (g t) q ≤ 1 :=
    fun t ht q ↦ ⟨laneDensity_nonneg (hg_phys t ht).1 q, (hg_phys t ht).2 q⟩
  exact huniq g ((isRawGlobalHomogSolution_iff_isGlobalHomogSolution K hg_phys').mp hg_raw)

/-! ### Concrete three-lane, six-velocity instantiation (`sn-article.tex`, Section 4.2) -/

/-- Concrete three-lane, six-velocity collision kernel (`L = 3`, `n = 6`) with constant encounter
rate `η^ℓ(ρ_ℓ) = 1` and uniform discrete transition probabilities `𝒜_{hp,r}^{i,ℓ} = 1 / 18`,
realizing the three-lane, six-velocity setup of `sn-article.tex`, Section 4.2 (line 695). -/
noncomputable def section4_exampleKernel : HomogeneousKernel 3 6 where
  table _ _ _ _ _ _ := (1 : ℝ) / 18
  encounter _ _ := 1
  encounter_bound := 1
  encounter_lip := 0
  table_lip := 0
  table_nonneg _ _ _ _ _ _ := by norm_num
  table_sum_one _ _ _ _ _ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  encounter_bound_pos := zero_lt_one
  encounter_pos _ _ _ _ := zero_lt_one
  encounter_le _ _ _ _ := le_rfl
  encounter_lip_nonneg := le_rfl
  encounter_lipschitz _ _ _ _ _ _ _ := by simp
  table_lip_nonneg := le_rfl
  table_lipschitz _ _ _ _ _ _ _ _ _ := by simp

lemma section4_exampleKernel_encounter (ℓ : Fin 3) (x : ℝ) :
    section4_exampleKernel.encounter ℓ x = 1 :=
  rfl

lemma section4_exampleKernel_table (r : Fin 3) (h q : Fin 6) (ℓ : Fin 3) (i : Fin 6)
    (ρ : Fin 3 → ℝ) :
    section4_exampleKernel.table r h q ℓ i ρ = (1 : ℝ) / 18 :=
  rfl

/-- Initial distribution `f_0` on `L = 3` lanes and `n = 6` velocity classes with lane densities
`ρ_1(0) = 0.3`, `ρ_2(0) = 0.15`, `ρ_3(0) = 0.15` and global density `ρ_0 = 0.6 ∈ [0, 1]`
(`sn-article.tex`, Section 4.2, Eq. (727)). -/
noncomputable def section4_exampleInit : StateSpace 3 6 :=
  WithLp.toLp 1 fun p : Fin 3 × Fin 6 ↦
    if p.1 = 0 then (0.3 : ℝ) / 6 else (0.15 : ℝ) / 6

lemma section4_exampleInit_apply (ℓ : Fin 3) (i : Fin 6) :
    section4_exampleInit (ℓ, i) = if ℓ = 0 then (0.3 : ℝ) / 6 else (0.15 : ℝ) / 6 :=
  rfl

lemma section4_exampleInit_nonneg : IsNonneg section4_exampleInit := by
  intro ℓ i
  rw [section4_exampleInit_apply]
  split_ifs <;> norm_num

lemma section4_exampleInit_globalDensity : globalDensity section4_exampleInit = 0.6 := by
  simp only [globalDensity_def, laneDensity_def, section4_exampleInit_apply, Fin.sum_univ_three]
  simp
  norm_num

/-- Non-vacuity witness: `existsUnique_global_solution` applies to `section4_exampleKernel` and
`section4_exampleInit`, producing a genuine global non-negative mass-conserving solution on `[0, ∞)`
with `‖f(t)‖_1 = 0.6` for all `t ≥ 0`. -/
theorem section4_example_global_solution :
    ∃ f : ℝ → StateSpace 3 6,
      IsGlobalHomogSolution section4_exampleKernel section4_exampleInit f ∧
      ∀ t ∈ Set.Ici (0 : ℝ), IsNonneg (f t) ∧ ‖f t‖ = 0.6 := by
  have hρ₀ : globalDensity section4_exampleInit ∈ Set.Icc (0 : ℝ) 1 := by
    rw [section4_exampleInit_globalDensity]
    constructor <;> norm_num
  obtain ⟨f, hf, hprops, _⟩ :=
    existsUnique_global_solution section4_exampleKernel section4_exampleInit_nonneg hρ₀
  refine ⟨f, hf, fun t ht ↦ ⟨(hprops t ht).1, ?_⟩⟩
  rw [(hprops t ht).2.1, section4_exampleInit_globalDensity]

/-- Non-vacuity witness: `existsUnique_global_raw_solution` applies to `section4_exampleKernel`
and `section4_exampleInit`, producing a genuine exact unclamped global non-negative
mass-conserving solution on `[0, ∞)` with `‖f(t)‖_1 = 0.6` for all `t ≥ 0`. -/
theorem section4_example_global_raw_solution :
    ∃ f : ℝ → StateSpace 3 6,
      IsRawGlobalHomogSolution section4_exampleKernel section4_exampleInit f ∧
      ∀ t ∈ Set.Ici (0 : ℝ), IsNonneg (f t) ∧ ‖f t‖ = 0.6 := by
  have hρ₀ : globalDensity section4_exampleInit ∈ Set.Icc (0 : ℝ) 1 := by
    rw [section4_exampleInit_globalDensity]
    constructor <;> norm_num
  obtain ⟨f, hf, hprops, _⟩ :=
    existsUnique_global_raw_solution section4_exampleKernel section4_exampleInit_nonneg hρ₀
  refine ⟨f, hf, fun t ht ↦ ⟨(hprops t ht).1, ?_⟩⟩
  rw [(hprops t ht).2.1, section4_exampleInit_globalDensity]

end Papers.arxiv_2206_12289
