module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bonis, Frédéric Chazal, Bertrand
   Michel, Wojciech Reise, "Topological phase estimation method for reparameterized periodic
   functions", arXiv:2205.14390 (v1), https://arxiv.org/abs/2205.14390. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.CircleDiagram
public import PaperLib.Probability.KacRiceOneDim.SupremumBound
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2205_14390.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Noisy Multiplicity Stability, Gaussian Bound, and Clustering (`arXiv:2205.14390v1`)

This module formalizes Section 4 and Section 6.1 of *Topological phase estimation method for
reparameterized periodic functions* by Thomas Bonis, Frédéric Chazal, Bertrand Michel, and
Wojciech Reise (`arXiv:2205.14390v1`), proved under standard Lean axioms:

- **Boundary-effect bridging for reparametrized periodic signals**: on `[0, 1]`, if `f` is
  continuous, `1`-periodic, and satisfies `∀ x, f x ≤ f 0` (so endpoints are global maxima),
  then `sublevelDiagram 0 1 (f ∘ γ) = N • circleSublevelDiagram f` for any reparametrization
  `IsReparametrization γ N` (`sublevelDiagram_comp_reparam`). We also prove finite, nonempty
  support and strictly positive separation for `circleSublevelDiagram f` when `f` has finitely
  many local extrema on `[0, 1]`.
- **Closed-ball multiplicity stability (Lemma 6, `prop:balls_equality`) and noisy
  multiplicity-GCD stability (Proposition 5, `prop:N_stability`)**: both in the general `[0, 1]`
  interval setting for `D₀ = sublevelDiagram 0 1 (f ∘ γ)`
  (`ballMult_sublevelDiagram_noisySignal_eq`, `noisyDiagramGcd_sublevelDiagram_noisySignal_eq`) and
  in the periodic non-degenerate setting assuming `∀ x, f x ≤ f 0`
  (`ballMult_sublevelDiagram_noisySignal_eq_of_periodic`,
  `noisyDiagramGcd_sublevelDiagram_noisySignal_eq_nat`).
- **Gaussian process correctness bound (Proposition 7, `thm:gaussian_correctness`, repaired)**: for
  the Gaussian covariance kernel `gaussianCovKernel σ l t = σ ^ 2 * exp (-(t ^ 2) / (2 * l ^ 2))`
  and its standardized kernel `stdGaussianKernel`, we prove `ContDiff ℝ 2`, the exact mixed partial
  formula `r11 (stdGaussianKernel l) s t = (1 / l ^ 2 - (s - t) ^ 2 / l ^ 4) * stdGaussianKernel
  l s t` with diagonal value `1 / l ^ 2`, and derive the repaired Rice supremum bound with factor
  `1 / (l * Real.pi)` (correcting `1 / (l ^ 2 * Real.pi)` and the mixed partial expression in
  the source preprint) via `prob_exists_abs_gt_Icc_le_rice`.
- **Single-linkage clustering estimator (Section 6.1)**: bottleneck stability of
  `clusteringDiagramGcd`, high-scale vanishing for `(sSup - sInf) / 2 ≤ τ` (and `sSup - sInf ≤ τ`),
  scale-coarsening divisibility `clusteringDiagramGcd D τ₀ ∣ clusteringDiagramGcd D τ` for `τ₀ ≤ τ`
  when diagonal-free clusters exist at `τ`, the longest-interval estimator
  `longestClusteringScaleEstimator`, and exact evaluation on two-point diagrams matching `f_r`.
-/

public section

namespace Papers.arxiv_2205_14390

open AlgebraicTopology MeasureTheory ProbabilityTheory

/-! ### Boundary-effect bridging and support finiteness for periodic signals -/

private lemma periodic_fract_eq_self {f : ℝ → ℝ} (hf : Function.Periodic f 1) (x : ℝ) :
    f (Int.fract x) = f x := by
  have h := (hf.int_mul ⌊x⌋) (Int.fract x)
  rw [mul_one, Int.fract_add_floor] at h
  exact h.symm

private lemma periodic_add_nat_eq {f : ℝ → ℝ} (hf : Function.Periodic f 1) (n : ℕ) (x : ℝ) :
    f (x + (n : ℝ)) = f x := by
  have h := (hf.nat_mul n) x
  rwa [mul_one] at h

/-- If `f` is continuous and `1`-periodic with `∀ x, f x ≤ f 0`, then on `[0, N]` for any `N : ℕ`,
`sublevelDiagram 0 (N : ℝ) f = N • circleSublevelDiagram f`. -/
theorem sublevelDiagram_zero_nat_of_periodic {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (h0 : ∀ x, f x ≤ f 0) :
    ∀ N : ℕ, sublevelDiagram 0 (N : ℝ) f = N • circleSublevelDiagram f
  | 0 => by simp
  | n + 1 => by
    have hfn : f (n : ℝ) = f 0 := by simpa using periodic_add_nat_eq hf_per n 0
    have hconcat := sublevelDiagram_concat_at_max (a := 0) (b := (n : ℝ)) (c := (n : ℝ) + 1)
      (M := f 0) (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one)
      hf_cont.continuousOn hfn (fun x _ ↦ h0 x)
    have hshift : sublevelDiagram (n : ℝ) ((n : ℝ) + 1) f = sublevelDiagram 0 1 f := by
      have hcomp := sublevelDiagram_comp_monotoneOn (a := 0) (b := 1) (c := (n : ℝ))
        (d := (n : ℝ) + 1) (γ := fun t ↦ t + (n : ℝ)) zero_le_one
        (le_add_of_nonneg_right zero_le_one) hf_cont.continuousOn
        (continuous_id.add continuous_const).continuousOn
        (fun _ _ _ _ h ↦ by dsimp; linarith) (zero_add _) (add_comm 1 (n : ℝ))
      have hfun : (fun t ↦ f (t + (n : ℝ))) = f :=
        funext fun t ↦ periodic_add_nat_eq hf_per n t
      rw [← hcomp, show f ∘ (fun t ↦ t + (n : ℝ)) = f from hfun]
    have hcircle : sublevelDiagram 0 1 f = circleSublevelDiagram f :=
      (circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont fun x _ ↦ h0 x).symm
    rw [Nat.cast_succ, hconcat, sublevelDiagram_zero_nat_of_periodic hf_per hf_cont h0 n,
      hshift, hcircle, succ_nsmul]

/-- **Boundary-effect bridging**: if `f` is continuous and `1`-periodic with `∀ x, f x ≤ f 0` and
`IsReparametrization γ N`, then `sublevelDiagram 0 1 (f ∘ γ) = N • circleSublevelDiagram f`. -/
theorem sublevelDiagram_comp_reparam {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (h0 : ∀ x, f x ≤ f 0)
    (hγ : IsReparametrization γ N) :
    sublevelDiagram 0 1 (f ∘ γ) = N • circleSublevelDiagram f := by
  have hcomp := sublevelDiagram_comp_monotoneOn (a := 0) (b := 1) (c := 0) (d := (N : ℝ))
    zero_le_one (Nat.cast_nonneg N) hf_cont.continuousOn hγ.continuousOn
    hγ.strictMonoOn.monotoneOn hγ.map_zero hγ.map_one
  exact hcomp.trans (sublevelDiagram_zero_nat_of_periodic hf_per hf_cont h0 N)

private lemma exists_globalMax_Icc_of_periodic {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ x, f x ≤ f x₀ := by
  obtain ⟨x₀, hx₀_mem, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hf_cont.continuousOn
  exact ⟨x₀, hx₀_mem, fun x ↦ periodic_fract_eq_self hf_per x ▸
    hx₀ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩⟩

private lemma finite_localExtrema_Icc_shift_of_periodic {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1)
    (hfin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 1) :
    {y ∈ Set.Icc x₀ (x₀ + 1) |
      IsLocalMinOn f (Set.Icc x₀ (x₀ + 1)) y ∨
        IsLocalMaxOn f (Set.Icc x₀ (x₀ + 1)) y}.Finite := by
  let S₀ : Set ℝ :=
    {x ∈ Set.Icc 0 1 | IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}
  have hsub : {y ∈ Set.Icc x₀ (x₀ + 1) |
      IsLocalMinOn f (Set.Icc x₀ (x₀ + 1)) y ∨ IsLocalMaxOn f (Set.Icc x₀ (x₀ + 1)) y} ⊆
      ({x₀, 1, x₀ + 1} : Set ℝ) ∪ S₀ ∪ ((fun x ↦ x + 1) '' S₀) := by
    intro y ⟨hyI, hyextr⟩
    by_cases hbd : y = x₀ ∨ y = 1 ∨ y = x₀ + 1
    · rcases hbd with rfl | rfl | rfl
      · exact Or.inl (Or.inl (Set.mem_insert _ _))
      · exact Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      · exact Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
    · push Not at hbd
      rcases lt_or_gt_of_ne hbd.2.1 with hlt1 | hgt1
      · have hyL : x₀ < y := lt_of_le_of_ne hyI.1 (Ne.symm hbd.1)
        have hnhds₁ : nhdsWithin y (Set.Icc x₀ (x₀ + 1)) = nhds y :=
          nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hyL (hlt1.trans_le (by linarith [hx₀.1])))
        have hnhds₂ : nhdsWithin y (Set.Icc 0 1) = nhds y :=
          nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (hx₀.1.trans_lt hyL) hlt1)
        refine Or.inl (Or.inr ⟨⟨hx₀.1.trans hyI.1, hlt1.le⟩, ?_⟩)
        rcases hyextr with hmin | hmax
        · left; simpa only [IsLocalMinOn, IsMinFilter, hnhds₂, hnhds₁] using hmin
        · right; simpa only [IsLocalMaxOn, IsMaxFilter, hnhds₂, hnhds₁] using hmax
      · have hyR : y < x₀ + 1 := lt_of_le_of_ne hyI.2 hbd.2.2
        have hnhds₁ : nhdsWithin y (Set.Icc x₀ (x₀ + 1)) = nhds y :=
          nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (hx₀.2.trans_lt hgt1) hyR)
        have hnhds₂ : nhdsWithin (y - 1) (Set.Icc (0 : ℝ) 1) = nhds (y - 1) :=
          nhdsWithin_eq_nhds.mpr
            (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by linarith) (by linarith [hx₀.2]))
        have hy1_mem : y - 1 ∈ S₀ := by
          refine ⟨⟨by linarith, by linarith [hx₀.2]⟩, ?_⟩
          have htend : Filter.Tendsto (fun z : ℝ ↦ z + 1) (nhds (y - 1)) (nhds y) := by
            have hcont : Continuous (fun z : ℝ ↦ z + 1) := by fun_prop
            simpa [sub_add_cancel] using (hcont.continuousAt (x := y - 1)).tendsto
          rcases hyextr with hmin | hmax
          · left
            have hmin' : ∀ᶠ w in nhds y, f y ≤ f w := by
              simpa [IsLocalMinOn, IsMinFilter, hnhds₁] using hmin
            have hmin_sub : ∀ᶠ z in nhds (y - 1), f (y - 1) ≤ f z := by
              refine (htend.eventually hmin').mono fun z hz ↦ ?_
              rwa [← hf_per (y - 1), sub_add_cancel, ← hf_per z]
            simpa [IsLocalMinOn, IsMinFilter, hnhds₂] using hmin_sub
          · right
            have hmax' : ∀ᶠ w in nhds y, f w ≤ f y := by
              simpa [IsLocalMaxOn, IsMaxFilter, hnhds₁] using hmax
            have hmax_sub : ∀ᶠ z in nhds (y - 1), f z ≤ f (y - 1) := by
              refine (htend.eventually hmax').mono fun z hz ↦ ?_
              rwa [← hf_per (y - 1), sub_add_cancel, ← hf_per z]
            simpa [IsLocalMaxOn, IsMaxFilter, hnhds₂] using hmax_sub
        exact Or.inr ⟨y - 1, hy1_mem, sub_add_cancel y 1⟩
  have hfin_bd : ({x₀, 1, x₀ + 1} : Set ℝ).Finite :=
    (Set.finite_singleton (x₀ + 1)).insert 1 |>.insert x₀
  exact ((hfin_bd.union hfin).union (hfin.image _)).subset hsub

private lemma finite_supp_circleSublevelDiagram_aux {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f)
    (hfin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite) :
    (circleSublevelDiagram f).supp.Finite := by
  obtain ⟨x₀, hx₀_mem, hx₀⟩ := exists_globalMax_Icc_of_periodic hf_per hf_cont
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hx₀]
  have hfin_shift := finite_localExtrema_Icc_shift_of_periodic hf_per hfin hx₀_mem
  obtain ⟨e, _⟩ := exists_bijection_localMin_slots (by linarith : x₀ < x₀ + 1)
    hf_cont.continuousOn hfin_shift
  have hfin_min : (LocalMinSet x₀ (x₀ + 1) f).Finite :=
    hfin_shift.subset fun x hx ↦
      ⟨(mem_localMinSet_iff.mp hx).1, Or.inl (mem_localMinSet_iff.mp hx).2⟩
  have _ : Finite (LocalMinSet x₀ (x₀ + 1) f) := hfin_min.to_subtype
  have hslot_fin : Finite (sublevelDiagram x₀ (x₀ + 1) f).Slot := Finite.of_equiv _ e
  refine (Set.finite_range (sublevelDiagram x₀ (x₀ + 1) f).point).subset fun p hp ↦ ?_
  exact ⟨⟨p, ⟨0, hp⟩⟩, rfl⟩

private lemma nonempty_supp_circleSublevelDiagram_aux {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f)
    (hfin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite) :
    (circleSublevelDiagram f).supp.Nonempty := by
  have hnot := not_const_Icc_of_finite_localExtrema hfin le_rfl zero_lt_one le_rfl
  push Not at hnot
  obtain ⟨y, _, hy⟩ := hnot
  have hrange_eq : Set.range f = f '' Set.Icc 0 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
        periodic_fract_eq_self hf_per x⟩
    · exact Set.image_subset_range f _
  have hbdd_below : BddBelow (Set.range f) :=
    hrange_eq ▸ isCompact_Icc.bddBelow_image hf_cont.continuousOn
  have hbdd_above : BddAbove (Set.range f) :=
    hrange_eq ▸ isCompact_Icc.bddAbove_image hf_cont.continuousOn
  have hlt : sInf (Set.range f) < sSup (Set.range f) := by
    rcases lt_or_gt_of_ne hy with h | h
    · exact (csInf_le hbdd_below ⟨y, rfl⟩).trans_lt (h.trans_le (le_csSup hbdd_above ⟨0, rfl⟩))
    · exact (csInf_le hbdd_below ⟨0, rfl⟩).trans_lt (h.trans_le (le_csSup hbdd_above ⟨y, rfl⟩))
  exact ⟨(sInf (Set.range f), sSup (Set.range f)),
    min_max_mem_supp_circleSublevelDiagram hf_per hf_cont hlt⟩

/-- If `f` is continuous, `1`-periodic, and has finitely many local extrema on `[0, 1]`, then
`0 < diagramSeparation (circleSublevelDiagram f)`. -/
theorem diagramSeparation_circleSublevelDiagram_pos {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f)
    (hfin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite) :
    0 < diagramSeparation (circleSublevelDiagram f) :=
  diagramSeparation_pos_of_finite_nonempty
    (finite_supp_circleSublevelDiagram_aux hf_per hf_cont hfin)
    (nonempty_supp_circleSublevelDiagram_aux hf_per hf_cont hfin)

/-- Under `∀ x, f x ≤ f 0` and `IsReparametrization γ N`, the separation of
`sublevelDiagram 0 1 (f ∘ γ)` equals `diagramSeparation (circleSublevelDiagram f)`. -/
theorem diagramSeparation_sublevelDiagram_comp_reparam {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (h0 : ∀ x, f x ≤ f 0)
    (hγ : IsReparametrization γ N) :
    diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) =
      diagramSeparation (circleSublevelDiagram f) := by
  rw [sublevelDiagram_comp_reparam hf_per hf_cont h0 hγ, diagramSeparation_smul_nat hγ.pos]

/-- Under `∀ x, f x ≤ f 0` and `IsReparametrization γ N` (with finite local extrema of `f` on
`[0, 1]`), `diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = N * diagramGcd (circleSublevelDiagram f)`. -/
theorem diagramGcd_sublevelDiagram_comp_reparam {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f)
    (hfin : {x ∈ Set.Icc 0 1 |
      IsLocalMinOn f (Set.Icc 0 1) x ∨ IsLocalMaxOn f (Set.Icc 0 1) x}.Finite)
    (h0 : ∀ x, f x ≤ f 0) (hγ : IsReparametrization γ N) :
    diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = N * diagramGcd (circleSublevelDiagram f) := by
  rw [sublevelDiagram_comp_reparam hf_per hf_cont h0 hγ]
  exact diagramGcd_smul_nat hγ.pos (nonempty_supp_circleSublevelDiagram_aux hf_per hf_cont hfin)
    (finite_supp_circleSublevelDiagram_aux hf_per hf_cont hfin)

/-! ### Lemma 6 (`prop:balls_equality`) and Proposition 5 (`prop:N_stability`):
Ball multiplicity and noisy GCD stability -/

/-- Bottleneck `ε`-matching between `sublevelDiagram 0 1 (f ∘ γ)` and
`sublevelDiagram 0 1 (noisySignal f γ W)` when `|W t| ≤ ε` on `[0, 1]`. -/
theorem isBottleneckMatched_sublevelDiagram_noisySignal {f γ W : ℝ → ℝ} {ε : ℝ}
    (hfγ_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1)) (hW_cont : ContinuousOn W (Set.Icc 0 1))
    (hε : 0 ≤ ε) (hW : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε) :
    IsBottleneckMatched (sublevelDiagram 0 1 (f ∘ γ))
      (sublevelDiagram 0 1 (noisySignal f γ W)) ε := by
  refine isBottleneckMatched_sublevelDiagram zero_le_one hfγ_cont ?_ hε ?_
  · have heq : noisySignal f γ W = fun t ↦ (f ∘ γ) t + W t := by
      ext t
      simp
    rw [heq]
    exact hfγ_cont.add hW_cont
  · intro t ht
    rw [show (f ∘ γ) t - noisySignal f γ W t = -(W t) by simp, abs_neg]
    exact hW t ht

/-- **Closed-ball multiplicity stability (general `[0, 1]` interval form)**: if
`D₀ = sublevelDiagram 0 1 (f ∘ γ)`, `δ ≤ diagramSeparation D₀`, `0 < τ`, `0 ≤ ε`, `2 * ε ≤ τ`,
`τ ≤ δ / 3`, and `|W t| ≤ ε` on `[0, 1]`, then for any `p ∈ D₀.supp` and `q` with
`dist q p ≤ ε`, `ballMult (sublevelDiagram 0 1 (noisySignal f γ W)) q τ = ballMult D₀ p τ`
(and equals `D₀.mult p`). -/
theorem ballMult_sublevelDiagram_noisySignal_eq {f γ W : ℝ → ℝ} {δ ε τ : ℝ}
    (hfγ_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1)) (hW_cont : ContinuousOn W (Set.Icc 0 1))
    (hε : 0 ≤ ε) (hW : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)))
    (hτ_pos : 0 < τ) (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3)
    {p q : ℝ × ℝ} (hp : p ∈ (sublevelDiagram 0 1 (f ∘ γ)).supp) (hqp : dist q p ≤ ε) :
    ballMult (sublevelDiagram 0 1 (noisySignal f γ W)) q τ =
        ballMult (sublevelDiagram 0 1 (f ∘ γ)) p τ ∧
      ballMult (sublevelDiagram 0 1 (f ∘ γ)) p τ = (sublevelDiagram 0 1 (f ∘ γ)).mult p := by
  have hm := isBottleneckMatched_sublevelDiagram_noisySignal hfγ_cont hW_cont hε hW
  obtain ⟨h1, h2⟩ := ballMult_eq_of_isBottleneckMatched hδ_le hτ_pos hετ hτδ hm hp hqp
  exact ⟨h2, h1⟩

/-- **Closed-ball multiplicity stability (periodic boundary-aligned form)**: under
`∀ x, f x ≤ f 0` and `IsReparametrization γ N`, the same closed-ball multiplicity equality holds
relative to `δ ≤ diagramSeparation (circleSublevelDiagram f)` and
`D₀ = N • circleSublevelDiagram f`. -/
theorem ballMult_sublevelDiagram_noisySignal_eq_of_periodic {f γ W : ℝ → ℝ} {N : ℕ}
    {δ ε τ : ℝ} (hf_per : Function.Periodic f 1) (hf_cont : Continuous f)
    (h0 : ∀ x, f x ≤ f 0) (hγ : IsReparametrization γ N) (hW_cont : ContinuousOn W (Set.Icc 0 1))
    (hε : 0 ≤ ε) (hW : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (circleSublevelDiagram f))
    (hτ_pos : 0 < τ) (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3)
    {p q : ℝ × ℝ} (hp : p ∈ (circleSublevelDiagram f).supp) (hqp : dist q p ≤ ε) :
    ballMult (sublevelDiagram 0 1 (noisySignal f γ W)) q τ =
        N * (circleSublevelDiagram f).mult p := by
  have hfγ_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1) :=
    hf_cont.comp_continuousOn hγ.continuousOn
  have hD₀ := sublevelDiagram_comp_reparam hf_per hf_cont h0 hγ
  have hδ' : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) := by
    rwa [diagramSeparation_sublevelDiagram_comp_reparam hf_per hf_cont h0 hγ]
  have hp' : p ∈ (sublevelDiagram 0 1 (f ∘ γ)).supp := by
    rwa [hD₀, LocallyFiniteDiagram.supp_smul_nat hγ.pos.ne']
  obtain ⟨h1, h2⟩ := ballMult_sublevelDiagram_noisySignal_eq hfγ_cont hW_cont hε hW hδ'
    hτ_pos hετ hτδ hp' hqp
  rw [h1, h2, hD₀, LocallyFiniteDiagram.smul_nat_mult]

/-- **Noisy multiplicity-GCD stability (general `[0, 1]` interval form)**: under
`δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ))`, `0 < τ`, `0 ≤ ε`, `2 * ε ≤ τ`,
`τ ≤ δ / 3`, and `|W t| ≤ ε` on `[0, 1]`,
`noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ W)) τ` equals
`diagramGcd (sublevelDiagram 0 1 (f ∘ γ))`. -/
theorem noisyDiagramGcd_sublevelDiagram_noisySignal_eq {f γ W : ℝ → ℝ} {δ ε τ : ℝ}
    (hfγ_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1)) (hW_cont : ContinuousOn W (Set.Icc 0 1))
    (hε : 0 ≤ ε) (hW : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)))
    (hτ_pos : 0 < τ) (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3) :
    noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ W)) τ =
      diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) :=
  noisyDiagramGcd_eq_diagramGcd_of_isBottleneckMatched hδ_le hτ_pos hετ hτδ
    (isBottleneckMatched_sublevelDiagram_noisySignal hfγ_cont hW_cont hε hW)

/-- **Noisy multiplicity-GCD stability (periodic non-degenerate form)**: if `f` is continuous,
`1`-periodic, non-degenerate (`diagramGcd (circleSublevelDiagram f) = 1`), and satisfies
`∀ x, f x ≤ f 0`, `IsReparametrization γ N`, `δ ≤ diagramSeparation (circleSublevelDiagram f)`,
`0 < τ`, `0 ≤ ε`, `2 * ε ≤ τ`, `τ ≤ δ / 3`, and `|W t| ≤ ε` on `[0, 1]`, then
`noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ W)) τ = N`. -/
theorem noisyDiagramGcd_sublevelDiagram_noisySignal_eq_nat {f γ W : ℝ → ℝ} {N : ℕ} {δ ε τ : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (h0 : ∀ x, f x ≤ f 0)
    (hnondeg : diagramGcd (circleSublevelDiagram f) = 1) (hγ : IsReparametrization γ N)
    (hW_cont : ContinuousOn W (Set.Icc 0 1)) (hε : 0 ≤ ε) (hW : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (circleSublevelDiagram f))
    (hτ_pos : 0 < τ) (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3) :
    noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ W)) τ = N := by
  have hsep_pos : 0 < diagramSeparation (circleSublevelDiagram f) := by linarith
  have hne : (circleSublevelDiagram f).supp.Nonempty :=
    supp_nonempty_of_diagramSeparation_pos hsep_pos
  have hfin : (circleSublevelDiagram f).supp.Finite :=
    supp_finite_of_diagramSeparation_pos hsep_pos
  have hfγ_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1) :=
    hf_cont.comp_continuousOn hγ.continuousOn
  have hδ' : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) := by
    rwa [diagramSeparation_sublevelDiagram_comp_reparam hf_per hf_cont h0 hγ]
  rw [noisyDiagramGcd_sublevelDiagram_noisySignal_eq hfγ_cont hW_cont hε hW hδ' hτ_pos hετ hτδ,
    sublevelDiagram_comp_reparam hf_per hf_cont h0 hγ, diagramGcd_smul_nat hγ.pos hne hfin,
    hnondeg, mul_one]

/-! ### Proposition 7 (`thm:gaussian_correctness`): Repaired Gaussian Rice bound -/

/-- Stationary Gaussian covariance kernel $\Gamma(t) = \sigma^2 \exp(-t^2 / (2 l^2))$. -/
@[nolint defsWithUnderscore]
noncomputable def gaussianCovKernel (σ l t : ℝ) : ℝ :=
  σ ^ 2 * Real.exp (-(t ^ 2) / (2 * l ^ 2))

/-- Pointwise evaluation of `gaussianCovKernel`. -/
@[simp, grind =]
lemma gaussianCovKernel_apply (σ l t : ℝ) :
    gaussianCovKernel σ l t = σ ^ 2 * Real.exp (-(t ^ 2) / (2 * l ^ 2)) := by
  rfl

/-- Unapplied definitional formula for `gaussianCovKernel`. -/
lemma gaussianCovKernel_def (σ l : ℝ) :
    gaussianCovKernel σ l = fun t ↦ σ ^ 2 * Real.exp (-(t ^ 2) / (2 * l ^ 2)) := by
  rfl

/-- Standardized unit-variance Gaussian covariance kernel
$r(s, t) = \exp(-(s - t)^2 / (2 l^2))$. -/
@[nolint defsWithUnderscore]
noncomputable def stdGaussianKernel (l s t : ℝ) : ℝ :=
  Real.exp (-((s - t) ^ 2) / (2 * l ^ 2))

/-- Pointwise evaluation of `stdGaussianKernel`. -/
@[simp, grind =]
lemma stdGaussianKernel_apply (l s t : ℝ) :
    stdGaussianKernel l s t = Real.exp (-((s - t) ^ 2) / (2 * l ^ 2)) := by
  rfl

/-- Unapplied definitional formula for `stdGaussianKernel`. -/
lemma stdGaussianKernel_def (l : ℝ) :
    stdGaussianKernel l = fun s t ↦ Real.exp (-((s - t) ^ 2) / (2 * l ^ 2)) := by
  rfl

/-- Unit variance along the diagonal: `stdGaussianKernel l t t = 1`. -/
lemma stdGaussianKernel_self (l t : ℝ) : stdGaussianKernel l t t = 1 := by
  simp [stdGaussianKernel_apply]

/-- Symmetry of `stdGaussianKernel`. -/
lemma stdGaussianKernel_symm (l s t : ℝ) :
    stdGaussianKernel l s t = stdGaussianKernel l t s := by
  simp only [stdGaussianKernel_apply]
  congr 2
  ring

/-- Factorization `gaussianCovKernel σ l (s - t) = σ ^ 2 * stdGaussianKernel l s t`. -/
lemma gaussianCovKernel_sub_eq (σ l s t : ℝ) :
    gaussianCovKernel σ l (s - t) = σ ^ 2 * stdGaussianKernel l s t := by
  rfl

/-- `C²` joint smoothness of the standardized Gaussian covariance kernel `stdGaussianKernel l`. -/
theorem contDiff_stdGaussianKernel (l : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (stdGaussianKernel l)) := by
  have heq : Function.uncurry (stdGaussianKernel l) =
      fun p : ℝ × ℝ ↦ Real.exp (-((p.1 - p.2) ^ 2) / (2 * l ^ 2)) := by
    ext ⟨s, t⟩
    exact stdGaussianKernel_apply l s t
  rw [heq]
  exact (((((contDiff_fst.sub contDiff_snd).pow 2).neg).div_const (2 * l ^ 2)).exp)

/-- Exact mixed second partial derivative of `stdGaussianKernel l` for `l ≠ 0`:
`r11 (stdGaussianKernel l) s t = (1 / l ^ 2 - (s - t) ^ 2 / l ^ 4) * stdGaussianKernel l s t`. -/
theorem r11_stdGaussianKernel {l : ℝ} (hl : l ≠ 0) (s t : ℝ) :
    r11 (stdGaussianKernel l) s t =
      (1 / l ^ 2 - (s - t) ^ 2 / l ^ 4) * Real.exp (-((s - t) ^ 2) / (2 * l ^ 2)) := by
  have h2l : 2 * l ^ 2 ≠ 0 := by positivity
  have hd_inner : ∀ u : ℝ,
      deriv (fun v ↦ stdGaussianKernel l u v) t =
        ((u - t) / l ^ 2) * Real.exp (-((u - t) ^ 2) / (2 * l ^ 2)) := fun u ↦ by
    have hsub : HasDerivAt (fun v : ℝ ↦ v - u) 1 t := (hasDerivAt_id' t).sub_const u
    have hsq : HasDerivAt (fun v ↦ -((v - u) ^ 2) / (2 * l ^ 2)) ((u - t) / l ^ 2) t := by
      have hp := ((hsub.pow 2).neg).div_const (2 * l ^ 2)
      convert hp using 1
      simp only [Nat.add_one_sub_one, pow_one]
      field_simp [h2l, hl]
      ring
    have hexp := hsq.exp
    have hfun : (fun v ↦ stdGaussianKernel l u v) =
        fun v ↦ Real.exp (-((v - u) ^ 2) / (2 * l ^ 2)) := by
      ext v
      rw [stdGaussianKernel_apply]
      congr 2
      ring
    rw [hfun]
    convert hexp.deriv using 1
    ring_nf
  rw [r11_def]
  have heq_u : (fun u ↦ deriv (fun v ↦ stdGaussianKernel l u v) t) =
      fun u ↦ ((u - t) / l ^ 2) * Real.exp (-((u - t) ^ 2) / (2 * l ^ 2)) :=
    funext hd_inner
  rw [heq_u]
  have hlin : HasDerivAt (fun u ↦ (u - t) / l ^ 2) (1 / l ^ 2) s := by
    convert ((hasDerivAt_id' s).sub_const t).div_const (l ^ 2) using 1
  have harg : HasDerivAt (fun u ↦ -((u - t) ^ 2) / (2 * l ^ 2)) (-((s - t) / l ^ 2)) s := by
    have hp := ((((hasDerivAt_id' s).sub_const t).pow 2).neg).div_const (2 * l ^ 2)
    convert hp using 1
    simp only [Nat.add_one_sub_one, pow_one]
    field_simp [h2l, hl]
    ring
  have hprod := hlin.mul harg.exp
  convert hprod.deriv using 1
  ring

/-- Exact diagonal mixed partial derivative `r11 (stdGaussianKernel l) t t = 1 / l ^ 2` for
`l ≠ 0`. -/
@[simp]
lemma r11_stdGaussianKernel_diag {l : ℝ} (hl : l ≠ 0) (t : ℝ) :
    r11 (stdGaussianKernel l) t t = 1 / l ^ 2 := by
  simp [r11_stdGaussianKernel hl]

/-- **Two-sided Gaussian supremum bound for `gaussianCovKernel`**: if `W` is a centered,
sample-path continuous Gaussian process on `[0, 1]` with covariance
`∫ ω, W s ω * W t ω ∂P = σ ^ 2 * exp (-((s - t) ^ 2) / (2 * l ^ 2))` (`0 < σ`, `0 < l`),
then for any `τ : ℝ` (writing `κ = τ / (2 * σ)`),
`1 - (exp (-(κ ^ 2) / 2) / (l * π) + 2 * cdf (gaussianReal 0 1) (-κ))` bounds
`P.real {ω | ∀ t ∈ [0, 1], |W t ω| ≤ τ / 2}` from below. -/
theorem prob_sup_abs_le_of_gaussianCov {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ → Ω → ℝ} {σ l : ℝ} (hσ : 0 < σ) (hl : 0 < l)
    (hW : IsGaussianProcess W P) (hmean : ∀ t, ∫ ω, W t ω ∂P = 0)
    (hcov : ∀ s t, ∫ ω, W s ω * W t ω ∂P = σ ^ 2 * Real.exp (-((s - t) ^ 2) / (2 * l ^ 2)))
    (hcont : ∀ ω, ContinuousOn (W · ω) (Set.Icc 0 1)) (τ : ℝ) :
    1 - (Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * Real.pi) +
        2 * cdf (gaussianReal 0 1) (-(τ / (2 * σ)))) ≤
      P.real {ω | ∀ t ∈ Set.Icc 0 1, |W t ω| ≤ τ / 2} := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let Z : ℝ → Ω → ℝ := fun t ω ↦ σ⁻¹ * W t ω
  have hZ : IsGaussianProcess Z P := ⟨fun I ↦ by
    let smulLin : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun x u := σ⁻¹ * x u
        map_add' _ _ := by ext u; simp [mul_add]
        map_smul' c x := by ext u; simp; ring }
    exact (hW.hasGaussianLaw I).map smulLin.toContinuousLinearMap⟩
  have hZ_mean : ∀ t, ∫ ω, Z t ω ∂P = 0 := fun t ↦ by
    simp [Z, integral_const_mul, hmean t]
  have hr : ∀ s t, stdGaussianKernel l s t = ∫ ω, Z s ω * Z t ω ∂P := fun s t ↦ by
    have hmul : (fun ω ↦ Z s ω * Z t ω) = fun ω ↦ (σ ^ 2)⁻¹ * (W s ω * W t ω) := by
      ext ω
      dsimp [Z]
      ring
    rw [hmul, integral_const_mul, hcov s t, stdGaussianKernel_apply]
    field_simp [hσ.ne']
  have hcov_reg :
      ContDiffOn ℝ 2 (Function.uncurry (stdGaussianKernel l)) (Set.univ ×ˢ Set.univ) :=
    (contDiff_stdGaussianKernel l).contDiffOn
  have hvar : ∀ t ∈ Set.Icc (0 : ℝ) 1, stdGaussianKernel l t t = 1 := fun t _ ↦
    stdGaussianKernel_self l t
  have hr11_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < r11 (stdGaussianKernel l) t t := fun t _ ↦ by
    rw [r11_stdGaussianKernel_diag hl.ne' t]
    exact div_pos one_pos (sq_pos_of_pos hl)
  have hZ_cont : ∀ ω, ContinuousOn (Z · ω) (Set.Icc 0 1) := fun ω ↦
    continuousOn_const.mul (hcont ω)
  have hrice := prob_exists_abs_gt_Icc_le_rice zero_le_one hZ hZ_mean hr isOpen_univ
    (Set.subset_univ _) hcov_reg hvar hr11_pos hZ_cont (τ / (2 * σ))
  have hint_eq : (∫ t in (0 : ℝ)..1, √(r11 (stdGaussianKernel l) t t)) = 1 / l := by
    have hsqrt : ∀ t, √(r11 (stdGaussianKernel l) t t) = 1 / l := fun t ↦ by
      rw [r11_stdGaussianKernel_diag hl.ne' t, one_div, Real.sqrt_inv, Real.sqrt_sq hl.le, one_div]
    simp_rw [hsqrt]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hrice' : P.real {ω | ∃ t ∈ Set.Icc 0 1, τ / (2 * σ) < |Z t ω|} ≤
      Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * Real.pi) +
        2 * cdf (gaussianReal 0 1) (-(τ / (2 * σ))) := by
    refine hrice.trans_eq ?_
    rw [hint_eq]
    ring
  have hcover : Set.univ ⊆ {ω | ∀ t ∈ Set.Icc 0 1, |W t ω| ≤ τ / 2} ∪
      {ω | ∃ t ∈ Set.Icc 0 1, τ / (2 * σ) < |Z t ω|} := by
    intro ω _
    by_cases hle : ∀ t ∈ Set.Icc 0 1, |W t ω| ≤ τ / 2
    · exact Or.inl hle
    · push Not at hle
      obtain ⟨t, ht, hgt⟩ := hle
      refine Or.inr ⟨t, ht, ?_⟩
      dsimp [Z]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hσ), inv_mul_eq_div, lt_div_iff₀ hσ]
      have hmul : τ / (2 * σ) * σ = τ / 2 := by field_simp [hσ.ne']
      linarith
  have hprob_univ :
      1 ≤ P.real {ω | ∀ t ∈ Set.Icc 0 1, |W t ω| ≤ τ / 2} +
        P.real {ω | ∃ t ∈ Set.Icc 0 1, τ / (2 * σ) < |Z t ω|} := by
    calc
      (1 : ℝ) = P.real Set.univ := by simp
      _ ≤ P.real ({ω | ∀ t ∈ Set.Icc 0 1, |W t ω| ≤ τ / 2} ∪
            {ω | ∃ t ∈ Set.Icc 0 1, τ / (2 * σ) < |Z t ω|}) := measureReal_mono hcover
      _ ≤ P.real {ω | ∀ t ∈ Set.Icc 0 1, |W t ω| ≤ τ / 2} +
            P.real {ω | ∃ t ∈ Set.Icc 0 1, τ / (2 * σ) < |Z t ω|} := measureReal_union_le _ _
  linarith

/-- **Gaussian noisy multiplicity-GCD recovery bound (general `[0, 1]` interval form)**:
for a centered, sample-path continuous Gaussian noise process `W` with covariance
`σ ^ 2 * exp (-((s - t) ^ 2) / (2 * l ^ 2))` (`0 < σ`, `0 < l`) and `0 < τ ≤ δ / 3` where
`δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ))`,
`1 - (exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * π) + 2 * cdf (gaussianReal 0 1) (-(τ / (2 * σ))))`
lower-bounds the probability that
`noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ W t ω))) τ` equals
`diagramGcd (sublevelDiagram 0 1 (f ∘ γ))`. -/
theorem prob_noisyDiagramGcd_eq_diagramGcd_of_gaussianCov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f γ : ℝ → ℝ} {W : ℝ → Ω → ℝ} {δ σ l τ : ℝ}
    (hfγ_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1))
    (hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)))
    (hσ : 0 < σ) (hl : 0 < l) (hτ_pos : 0 < τ) (hτδ : τ ≤ δ / 3)
    (hW : IsGaussianProcess W P) (hmean : ∀ t, ∫ ω, W t ω ∂P = 0)
    (hcov : ∀ s t, ∫ ω, W s ω * W t ω ∂P = σ ^ 2 * Real.exp (-((s - t) ^ 2) / (2 * l ^ 2)))
    (hcont : ∀ ω, ContinuousOn (W · ω) (Set.Icc 0 1)) :
    1 - (Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * Real.pi) +
        2 * cdf (gaussianReal 0 1) (-(τ / (2 * σ)))) ≤
      P.real {ω | noisyDiagramGcd
        (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ W t ω))) τ =
          diagramGcd (sublevelDiagram 0 1 (f ∘ γ))} := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hsub : {ω | ∀ t ∈ Set.Icc 0 1, |W t ω| ≤ τ / 2} ⊆
      {ω | noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ W t ω))) τ =
        diagramGcd (sublevelDiagram 0 1 (f ∘ γ))} := fun ω hω ↦
    noisyDiagramGcd_sublevelDiagram_noisySignal_eq hfγ_cont (hcont ω)
      (by linarith) hω hδ_le hτ_pos (by linarith) hτδ
  exact (prob_sup_abs_le_of_gaussianCov hσ hl hW hmean hcov hcont τ).trans
    (measureReal_mono hsub)

/-- **Gaussian noisy multiplicity-GCD recovery bound (periodic non-degenerate form)**:
under `∀ x, f x ≤ f 0`, `diagramGcd (circleSublevelDiagram f) = 1`, `IsReparametrization γ N`,
`δ ≤ diagramSeparation (circleSublevelDiagram f)`, and `0 < τ ≤ δ / 3`,
`1 - (exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * π) + 2 * cdf (gaussianReal 0 1) (-(τ / (2 * σ))))`
lower-bounds `P.real {ω | noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ ...)) τ = N}`. -/
theorem prob_noisyDiagramGcd_eq_nat_of_gaussianCov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f γ : ℝ → ℝ} {N : ℕ} {W : ℝ → Ω → ℝ} {δ σ l τ : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (h0 : ∀ x, f x ≤ f 0)
    (hnondeg : diagramGcd (circleSublevelDiagram f) = 1) (hγ : IsReparametrization γ N)
    (hδ_le : δ ≤ diagramSeparation (circleSublevelDiagram f))
    (hσ : 0 < σ) (hl : 0 < l) (hτ_pos : 0 < τ) (hτδ : τ ≤ δ / 3)
    (hW : IsGaussianProcess W P) (hmean : ∀ t, ∫ ω, W t ω ∂P = 0)
    (hcov : ∀ s t, ∫ ω, W s ω * W t ω ∂P = σ ^ 2 * Real.exp (-((s - t) ^ 2) / (2 * l ^ 2)))
    (hcont : ∀ ω, ContinuousOn (W · ω) (Set.Icc 0 1)) :
    1 - (Real.exp (-((τ / (2 * σ)) ^ 2) / 2) / (l * Real.pi) +
        2 * cdf (gaussianReal 0 1) (-(τ / (2 * σ)))) ≤
      P.real {ω | noisyDiagramGcd
        (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ W t ω))) τ = N} := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hsub : {ω | ∀ t ∈ Set.Icc 0 1, |W t ω| ≤ τ / 2} ⊆
      {ω | noisyDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ (fun t ↦ W t ω))) τ = N} :=
    fun ω hω ↦
      noisyDiagramGcd_sublevelDiagram_noisySignal_eq_nat hf_per hf_cont h0 hnondeg hγ
        (hcont ω) (by linarith) hω hδ_le hτ_pos (by linarith) hτδ
  exact (prob_sup_abs_le_of_gaussianCov hσ hl hW hmean hcov hcont τ).trans
    (measureReal_mono hsub)

/-! ### Section 6.1: Single-linkage clustering stability, vanishing, divisibility, and `N̂_c^T` -/

/-- **Single-linkage clustering stability (general `[0, 1]` interval form)**: under
`δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ))`, `0 < τ`, `0 ≤ ε`, `2 * ε ≤ τ`,
`τ ≤ δ / 3`, and `|W t| ≤ ε` on `[0, 1]`,
`clusteringDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ W)) τ` equals
`diagramGcd (sublevelDiagram 0 1 (f ∘ γ))`. -/
theorem clusteringDiagramGcd_sublevelDiagram_noisySignal_eq {f γ W : ℝ → ℝ} {δ ε τ : ℝ}
    (hfγ_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1)) (hW_cont : ContinuousOn W (Set.Icc 0 1))
    (hε : 0 ≤ ε) (hW : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)))
    (hτ_pos : 0 < τ) (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3) :
    clusteringDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ W)) τ =
      diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) :=
  clusteringDiagramGcd_eq_diagramGcd_of_isBottleneckMatched hδ_le hτ_pos hετ hτδ
    (isBottleneckMatched_sublevelDiagram_noisySignal hfγ_cont hW_cont hε hW)

/-- **Single-linkage clustering stability (periodic non-degenerate form)**: under `∀ x, f x ≤ f 0`,
`diagramGcd (circleSublevelDiagram f) = 1`, `IsReparametrization γ N`,
`δ ≤ diagramSeparation (circleSublevelDiagram f)`, `0 < τ`, `0 ≤ ε`, `2 * ε ≤ τ`, `τ ≤ δ / 3`,
and `|W t| ≤ ε` on `[0, 1]`,
`clusteringDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ W)) τ = N`. -/
theorem clusteringDiagramGcd_sublevelDiagram_noisySignal_eq_nat {f γ W : ℝ → ℝ} {N : ℕ}
    {δ ε τ : ℝ} (hf_per : Function.Periodic f 1) (hf_cont : Continuous f)
    (h0 : ∀ x, f x ≤ f 0) (hnondeg : diagramGcd (circleSublevelDiagram f) = 1)
    (hγ : IsReparametrization γ N) (hW_cont : ContinuousOn W (Set.Icc 0 1)) (hε : 0 ≤ ε)
    (hW : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (circleSublevelDiagram f))
    (hτ_pos : 0 < τ) (hετ : 2 * ε ≤ τ) (hτδ : τ ≤ δ / 3) :
    clusteringDiagramGcd (sublevelDiagram 0 1 (noisySignal f γ W)) τ = N := by
  have hsep_pos : 0 < diagramSeparation (circleSublevelDiagram f) := by linarith
  have hne : (circleSublevelDiagram f).supp.Nonempty :=
    supp_nonempty_of_diagramSeparation_pos hsep_pos
  have hfin : (circleSublevelDiagram f).supp.Finite :=
    supp_finite_of_diagramSeparation_pos hsep_pos
  have hfγ_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1) :=
    hf_cont.comp_continuousOn hγ.continuousOn
  have hδ' : δ ≤ diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) := by
    rwa [diagramSeparation_sublevelDiagram_comp_reparam hf_per hf_cont h0 hγ]
  rw [clusteringDiagramGcd_sublevelDiagram_noisySignal_eq hfγ_cont hW_cont hε hW hδ' hτ_pos hετ hτδ,
    sublevelDiagram_comp_reparam hf_per hf_cont h0 hγ, diagramGcd_smul_nat hγ.pos hne hfin,
    hnondeg, mul_one]

/-- **High-scale vanishing (`clusteringDiagramGcd`)**: for any continuous function `S` on `[a, b]`
(`a ≤ b`), whenever `(sSup (S '' Set.Icc a b) - sInf (S '' Set.Icc a b)) / 2 ≤ τ`, every support
point of `sublevelDiagram a b S` lies in `Δ_τ`, hence
`clusteringDiagramGcd (sublevelDiagram a b S) τ = 1`. -/
theorem clusteringDiagramGcd_sublevelDiagram_eq_one_of_le {a b : ℝ} {S : ℝ → ℝ}
    (hab : a ≤ b) (hS : ContinuousOn S (Set.Icc a b)) {τ : ℝ}
    (hτ : (sSup (S '' Set.Icc a b) - sInf (S '' Set.Icc a b)) / 2 ≤ τ) :
    clusteringDiagramGcd (sublevelDiagram a b S) τ = 1 := by
  refine clusteringDiagramGcd_eq_one_of_forall_inThickenedDiag fun p hp ↦ ?_
  obtain ⟨hinf, hsup⟩ := supp_sublevelDiagram_subset_Icc hab hS hp
  rw [inThickenedDiag_iff]
  linarith

/-- Corollary of high-scale vanishing when
`sSup (S '' Set.Icc a b) - sInf (S '' Set.Icc a b) ≤ τ`. -/
theorem clusteringDiagramGcd_sublevelDiagram_eq_one_of_osc_le {a b : ℝ} {S : ℝ → ℝ}
    (hab : a ≤ b) (hS : ContinuousOn S (Set.Icc a b)) {τ : ℝ}
    (hτ : sSup (S '' Set.Icc a b) - sInf (S '' Set.Icc a b) ≤ τ) :
    clusteringDiagramGcd (sublevelDiagram a b S) τ = 1 := by
  refine clusteringDiagramGcd_sublevelDiagram_eq_one_of_le hab hS ?_
  have hle : sInf (S '' Set.Icc a b) ≤ sSup (S '' Set.Icc a b) :=
    (csInf_le (isCompact_Icc.bddBelow_image hS) ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩).trans
      (le_csSup (isCompact_Icc.bddAbove_image hS) ⟨a, Set.left_mem_Icc.mpr hab, rfl⟩)
  linarith

/-- High-scale vanishing for `noisyDiagramGcd` when `(sSup - sInf) / 2 ≤ τ`. -/
theorem noisyDiagramGcd_sublevelDiagram_eq_one_of_le {a b : ℝ} {S : ℝ → ℝ}
    (hab : a ≤ b) (hS : ContinuousOn S (Set.Icc a b)) {τ : ℝ}
    (hτ : (sSup (S '' Set.Icc a b) - sInf (S '' Set.Icc a b)) / 2 ≤ τ) :
    noisyDiagramGcd (sublevelDiagram a b S) τ = 1 := by
  refine noisyDiagramGcd_eq_one_of_forall_inThickenedDiag fun p hp ↦ ?_
  obtain ⟨hinf, hsup⟩ := supp_sublevelDiagram_subset_Icc hab hS hp
  rw [inThickenedDiag_iff]
  linarith

/-- High-scale vanishing for `circleSublevelDiagram f` when
`(sSup (Set.range f) - sInf (Set.range f)) / 2 ≤ τ`. -/
theorem clusteringDiagramGcd_circleSublevelDiagram_eq_one_of_le {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) {τ : ℝ}
    (hτ : (sSup (Set.range f) - sInf (Set.range f)) / 2 ≤ τ) :
    clusteringDiagramGcd (circleSublevelDiagram f) τ = 1 := by
  refine clusteringDiagramGcd_eq_one_of_forall_inThickenedDiag fun p hp ↦ ?_
  obtain ⟨hinf, hsup⟩ := supp_circleSublevelDiagram_subset_Icc hf_per hf_cont hp
  rw [inThickenedDiag_iff]
  linarith

private lemma singleLinkageRel_mono_of_le {D : LocallyFiniteDiagram} {τ₀ τ : ℝ} (hτ : τ₀ ≤ τ)
    {p q : ℝ × ℝ} (hpq : SingleLinkageRel D τ₀ p q) :
    SingleLinkageRel D τ p q := by
  rw [singleLinkageRel_iff] at hpq ⊢
  refine ⟨hpq.1, hpq.2.1, ?_⟩
  have hmono : ∀ {a b : ℝ × ℝ}, Relation.ReflTransGen (SingleLinkageStep D τ₀) a b →
      Relation.ReflTransGen (SingleLinkageStep D τ) a b := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail _ _ _ hstep ih =>
      refine ih.tail ?_
      rw [singleLinkageStep_iff] at hstep ⊢
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.trans hτ⟩
  exact hmono hpq.2.2

/-- Monotonicity of diagonal-free cluster points under scale coarsening: if `τ₀ ≤ τ` and `p`
generates a diagonal-free cluster at scale `τ`, then every `q ∈ singleLinkageCluster D τ p`
generates a diagonal-free cluster at scale `τ₀`. -/
theorem IsDiagFreeClusterPoint.mono_of_le {D : LocallyFiniteDiagram} {τ₀ τ : ℝ} (hτ : τ₀ ≤ τ)
    {p q : ℝ × ℝ} (hp : IsDiagFreeClusterPoint D τ p) (hq : q ∈ singleLinkageCluster D τ p) :
    IsDiagFreeClusterPoint D τ₀ q := by
  rw [isDiagFreeClusterPoint_iff] at hp ⊢
  refine ⟨(singleLinkageCluster_subset_supp D τ p) hq, fun r hr ↦ ?_⟩
  rw [mem_singleLinkageCluster_iff] at hq hr
  have hpr : r ∈ singleLinkageCluster D τ p := by
    rw [mem_singleLinkageCluster_iff]
    exact hq.trans (singleLinkageRel_mono_of_le hτ hr)
  have hnot := hp.2 r hpr
  rw [not_inThickenedDiag_iff] at hnot ⊢
  linarith

/-- For every non-positive scale `τ ≤ 0`, `clusteringDiagramGcd D τ = diagramGcd D`. -/
theorem clusteringDiagramGcd_of_nonpos (D : LocallyFiniteDiagram) {τ : ℝ} (hτ : τ ≤ 0) :
    clusteringDiagramGcd D τ = diagramGcd D := by
  have hcl : ∀ p ∈ D.supp, singleLinkageCluster D τ p = {p} := by
    intro p hp
    ext q
    simp only [mem_singleLinkageCluster_iff, singleLinkageRel_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hpath⟩ ↦ ?_, ?_⟩
    · have heq : ∀ {a b : ℝ × ℝ}, Relation.ReflTransGen (SingleLinkageStep D τ) a b → a = b := by
        intro a b hab
        induction hab with
        | refl => rfl
        | @tail _ _ _ hstep ih =>
          subst ih
          rw [singleLinkageStep_iff] at hstep
          exact dist_le_zero.mp (hstep.2.2.trans hτ)
      exact (heq hpath).symm
    · rintro rfl
      exact ⟨hp, hp, Relation.ReflTransGen.refl⟩
  have hset : {p | IsDiagFreeClusterPoint D τ p} = D.supp := by
    ext p
    simp only [Set.mem_ofPred_eq, isDiagFreeClusterPoint_iff]
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun q hq ↦ ?_⟩⟩
    rw [hcl p hp, Set.mem_singleton_iff] at hq
    subst hq
    rw [not_inThickenedDiag_iff]
    linarith [D.lt_of_mem_supp hp]
  have hmult : ∀ p ∈ D.supp, clusterMult D τ p = D.mult p := by
    intro p hp
    have hfin : (singleLinkageCluster D τ p).Finite := by
      rw [hcl p hp]
      exact Set.finite_singleton p
    rw [clusterMult_eq_sum_of_finite hfin]
    have hfin_eq : hfin.toFinset = {p} := by
      ext q
      simp [hcl p hp]
    rw [hfin_eq, Finset.sum_singleton]
  rw [clusteringDiagramGcd_def, hset, diagramGcd_def]
  congr 1
  ext m
  simp only [Set.mem_image]
  exact ⟨fun ⟨p, hp, hm⟩ ↦ ⟨p, hp, (hmult p hp).symm.trans hm⟩,
    fun ⟨p, hp, hm⟩ ↦ ⟨p, hp, (hmult p hp).trans hm⟩⟩

/-- **Scale-coarsening divisibility**: if `τ₀ ≤ τ` and diagonal-free clusters exist at scale `τ`,
then `clusteringDiagramGcd D τ₀ ∣ clusteringDiagramGcd D τ`. -/
theorem clusteringDiagramGcd_dvd_of_le {D : LocallyFiniteDiagram} {τ₀ τ : ℝ} (hτ : τ₀ ≤ τ)
    (hne : {p | IsDiagFreeClusterPoint D τ p}.Nonempty) :
    clusteringDiagramGcd D τ₀ ∣ clusteringDiagramGcd D τ := by
  classical
  rcases le_or_gt τ 0 with hτ_le | hτ_pos
  · rw [clusteringDiagramGcd_of_nonpos D (hτ.trans hτ_le), clusteringDiagramGcd_of_nonpos D hτ_le]
  have hdvd_pt : ∀ p, IsDiagFreeClusterPoint D τ p →
      clusteringDiagramGcd D τ₀ ∣ clusterMult D τ p := by
    intro p hp
    have hfin_p := finite_singleLinkageCluster_of_isDiagFreeClusterPoint hp
    let C : Finset (ℝ × ℝ) := hfin_p.toFinset
    have hC_mem : ∀ q, q ∈ C ↔ q ∈ singleLinkageCluster D τ p := fun q ↦ hfin_p.mem_toFinset
    let partOf : (ℝ × ℝ) → Finset (ℝ × ℝ) := fun q ↦ C.filter (fun r ↦ SingleLinkageRel D τ₀ q r)
    let clusters : Finset (Finset (ℝ × ℝ)) := C.image partOf
    have hbi : C = clusters.biUnion id := by
      ext r
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, clusters, partOf]
      refine ⟨fun hr ↦ ?_, ?_⟩
      · refine ⟨C.filter (fun x ↦ SingleLinkageRel D τ₀ r x), ⟨r, hr, rfl⟩,
          Finset.mem_filter.mpr ⟨hr, SingleLinkageRel.refl_of_mem_supp
            (singleLinkageCluster_subset_supp D τ p ((hC_mem r).mp hr))⟩⟩
      · rintro ⟨A, ⟨q, _, rfl⟩, hrA⟩
        exact (Finset.mem_filter.mp hrA).1
    have hdisj : Set.PairwiseDisjoint (clusters : Set (Finset (ℝ × ℝ))) id := by
      intro A hA B hB hAB
      rw [Finset.mem_coe] at hA hB
      rcases Finset.mem_image.mp hA with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨q₂, _, rfl⟩
      rw [Function.onFun, id_eq, Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, hq₁x⟩ := Finset.mem_filter.mp hx₁
      obtain ⟨_, hq₂x⟩ := Finset.mem_filter.mp hx₂
      have hrel : SingleLinkageRel D τ₀ q₁ q₂ := hq₁x.trans hq₂x.symm
      apply hAB
      ext r
      simp only [partOf, Finset.mem_filter]
      exact ⟨fun ⟨hrC, hr₁⟩ ↦ ⟨hrC, hrel.symm.trans hr₁⟩,
        fun ⟨hrC, hr₂⟩ ↦ ⟨hrC, hrel.trans hr₂⟩⟩
    have hsum_eq : ∑ q ∈ C, D.mult q = ∑ A ∈ clusters, ∑ r ∈ A, D.mult r := by
      nth_rw 1 [hbi]
      exact Finset.sum_biUnion hdisj
    rw [clusterMult_eq_sum_of_finite hfin_p, show hfin_p.toFinset = C from rfl, hsum_eq]
    refine Finset.dvd_sum fun A hA ↦ ?_
    rcases Finset.mem_image.mp hA with ⟨q, hq, rfl⟩
    have hq_cl : q ∈ singleLinkageCluster D τ p := (hC_mem q).mp hq
    have hq_diag := hp.mono_of_le hτ hq_cl
    have hfin_q := finite_singleLinkageCluster_of_isDiagFreeClusterPoint hq_diag
    have hA_eq : partOf q = hfin_q.toFinset := by
      ext r
      simp only [partOf, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨fun h ↦ (mem_singleLinkageCluster_iff _ _ _ _).mpr h.2, fun h ↦ ?_⟩
      rw [mem_singleLinkageCluster_iff] at hq_cl h
      exact ⟨(hC_mem r).mpr ((mem_singleLinkageCluster_iff _ _ _ _).mpr
        (hq_cl.trans (singleLinkageRel_mono_of_le hτ h))), h⟩
    rw [hA_eq, ← clusterMult_eq_sum_of_finite hfin_q, clusteringDiagramGcd_def]
    exact natSetGcd_dvd ⟨q, hq_diag, rfl⟩
  have hfin_set : {p | IsDiagFreeClusterPoint D τ p}.Finite :=
    (D.finite_supp_pers_gt (2 * τ) (by linarith)).subset fun p hp ↦ by
      change IsDiagFreeClusterPoint D τ p at hp
      rw [isDiagFreeClusterPoint_iff] at hp
      exact ⟨hp.1, (not_inThickenedDiag_iff τ p).mp (hp.2 p (self_mem_singleLinkageCluster hp.1))⟩
  nth_rw 2 [clusteringDiagramGcd_def]
  refine dvd_natSetGcd (hne.image _) (hfin_set.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hdvd_pt p hp

/-- Divisibility under scale coarsening when `clusteringDiagramGcd D τ₀ = N`. -/
theorem dvd_clusteringDiagramGcd_of_eq {D : LocallyFiniteDiagram} {τ₀ τ : ℝ} {N : ℕ}
    (hτ : τ₀ ≤ τ) (hN : clusteringDiagramGcd D τ₀ = N)
    (hne : {p | IsDiagFreeClusterPoint D τ p}.Nonempty) :
    N ∣ clusteringDiagramGcd D τ :=
  hN ▸ clusteringDiagramGcd_dvd_of_le hτ hne

/-! ### Longest-interval scale estimator `N̂_c^T` and exact two-point behavior -/

/-- Supremum length of open intervals `(a, b) ⊆ {τ > 0 | clusteringDiagramGcd D τ = n}` (with
`0` if no such nonempty open interval exists). -/
@[nolint defsWithUnderscore]
noncomputable def maxLevelIntervalLength (D : LocallyFiniteDiagram) (n : ℕ) : ℝ :=
  sSup {L : ℝ | L = 0 ∨ ∃ a b : ℝ, a < b ∧ L = b - a ∧
    ∀ τ ∈ Set.Ioo a b, 0 < τ ∧ clusteringDiagramGcd D τ = n}

/-- Definitional formula for `maxLevelIntervalLength`. -/
lemma maxLevelIntervalLength_def (D : LocallyFiniteDiagram) (n : ℕ) :
    maxLevelIntervalLength D n =
      sSup {L : ℝ | L = 0 ∨ ∃ a b : ℝ, a < b ∧ L = b - a ∧
        ∀ τ ∈ Set.Ioo a b, 0 < τ ∧ clusteringDiagramGcd D τ = n} := by
  rfl

/-- Maximum interval length realized over all integer levels `n > 1` for
`τ ↦ clusteringDiagramGcd D τ` on `(0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def maxClusteringLength (D : LocallyFiniteDiagram) : ℝ :=
  sSup (Set.range fun n : {n : ℕ // 1 < n} ↦ maxLevelIntervalLength D n.1)

/-- Definitional formula for `maxClusteringLength`. -/
lemma maxClusteringLength_def (D : LocallyFiniteDiagram) :
    maxClusteringLength D =
      sSup (Set.range fun n : {n : ℕ // 1 < n} ↦ maxLevelIntervalLength D n.1) := by
  rfl

/-- Data-driven longest-interval clustering estimator $\hat{N}_c^T(D)$, returning the level
$n > 1$ maximizing `maxLevelIntervalLength D n` when `0 < maxClusteringLength D`, and `1`
otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def longestClusteringScaleEstimator (D : LocallyFiniteDiagram) : ℕ := by
  classical
  let Lmax := maxClusteringLength D
  exact if h : 0 < Lmax ∧ ∃ n : ℕ, 1 < n ∧ maxLevelIntervalLength D n = Lmax then
    Nat.find h.2
  else 1

/-- Every persistence diagram `D` admits a positive threshold `T > 0` above which
`clusteringDiagramGcd D τ = 1` for all `τ ≥ T`. -/
theorem exists_scale_forall_clusteringDiagramGcd_eq_one (D : LocallyFiniteDiagram) :
    ∃ T : ℝ, 0 < T ∧ ∀ τ, T ≤ τ → clusteringDiagramGcd D τ = 1 := by
  classical
  have hfin := D.finite_supp_pers_gt 1 one_pos
  let T : ℝ := max 1 (∑ p ∈ hfin.toFinset, (p.2 - p.1) / 2)
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨T, hT_pos, fun τ hτ ↦ clusteringDiagramGcd_eq_one_of_forall_inThickenedDiag fun p hp ↦ ?_⟩
  rw [inThickenedDiag_iff]
  by_cases h1 : 1 < p.2 - p.1
  · have hp_mem : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hp, h1⟩
    have hle : (p.2 - p.1) / 2 ≤ ∑ q ∈ hfin.toFinset, (q.2 - q.1) / 2 :=
      Finset.single_le_sum (f := fun q : ℝ × ℝ ↦ (q.2 - q.1) / 2)
        (fun q hq ↦ by linarith [D.lt_of_mem_supp (hfin.mem_toFinset.mp hq).1]) hp_mem
    have hT_ge : (p.2 - p.1) / 2 ≤ T := hle.trans (le_max_right _ _)
    linarith
  · push Not at h1
    have hT_ge : (1 : ℝ) ≤ T := le_max_left _ _
    linarith

private lemma maxLevelIntervalLength_set_nonempty (D : LocallyFiniteDiagram) (n : ℕ) :
    {L : ℝ | L = 0 ∨ ∃ a b : ℝ, a < b ∧ L = b - a ∧
      ∀ τ ∈ Set.Ioo a b, 0 < τ ∧ clusteringDiagramGcd D τ = n}.Nonempty :=
  ⟨0, Or.inl rfl⟩

private lemma bddAbove_maxLevelIntervalLength_set_of_bound (D : LocallyFiniteDiagram) {n : ℕ}
    (hn : 1 < n) {T : ℝ} (hT_pos : 0 < T) (hT : ∀ τ, T ≤ τ → clusteringDiagramGcd D τ = 1) :
    ∀ L ∈ {L : ℝ | L = 0 ∨ ∃ a b : ℝ, a < b ∧ L = b - a ∧
        ∀ τ ∈ Set.Ioo a b, 0 < τ ∧ clusteringDiagramGcd D τ = n}, L ≤ T := by
  rintro L (rfl | ⟨a, b, hab, rfl, hIoo⟩)
  · exact hT_pos.le
  · have ha : 0 ≤ a := by
      by_contra ha_lt
      push Not at ha_lt
      rcases le_or_gt b 0 with hb | hb
      · linarith [(hIoo ((a + b) / 2) ⟨by linarith, by linarith⟩).1]
      · linarith [(hIoo 0 ⟨ha_lt, hb⟩).1]
    have hb : b ≤ T := by
      by_contra hb_gt
      push Not at hb_gt
      have hmax_lt : max a T < b := max_lt hab hb_gt
      have hτ₁_mem : (max a T + b) / 2 ∈ Set.Ioo a b :=
        ⟨(le_max_left a T).trans_lt (by linarith), by linarith⟩
      have hτ₁_ge : T ≤ (max a T + b) / 2 := (le_max_right a T).trans (by linarith)
      have heq1 := hT _ hτ₁_ge
      have heq2 := (hIoo _ hτ₁_mem).2
      omega
    linarith

private lemma maxLevelIntervalLength_set_bddAbove (D : LocallyFiniteDiagram) {n : ℕ} (hn : 1 < n) :
    BddAbove {L : ℝ | L = 0 ∨ ∃ a b : ℝ, a < b ∧ L = b - a ∧
      ∀ τ ∈ Set.Ioo a b, 0 < τ ∧ clusteringDiagramGcd D τ = n} := by
  obtain ⟨T, hT_pos, hT⟩ := exists_scale_forall_clusteringDiagramGcd_eq_one D
  exact ⟨T, bddAbove_maxLevelIntervalLength_set_of_bound D hn hT_pos hT⟩

private lemma bddAbove_maxClusteringLength (D : LocallyFiniteDiagram) :
    BddAbove (Set.range fun n : {n : ℕ // 1 < n} ↦ maxLevelIntervalLength D n.1) := by
  obtain ⟨T, hT_pos, hT⟩ := exists_scale_forall_clusteringDiagramGcd_eq_one D
  refine ⟨T, ?_⟩
  rintro _ ⟨⟨m, hm⟩, rfl⟩
  exact csSup_le (maxLevelIntervalLength_set_nonempty D m)
    (bddAbove_maxLevelIntervalLength_set_of_bound D hm hT_pos hT)

/-- Nonnegativity of `maxLevelIntervalLength D n`. -/
lemma maxLevelIntervalLength_nonneg (D : LocallyFiniteDiagram) (n : ℕ) :
    0 ≤ maxLevelIntervalLength D n := by
  by_cases hbdd : BddAbove {L : ℝ | L = 0 ∨ ∃ a b : ℝ, a < b ∧ L = b - a ∧
      ∀ τ ∈ Set.Ioo a b, 0 < τ ∧ clusteringDiagramGcd D τ = n}
  · exact le_csSup hbdd (Or.inl rfl)
  · rw [maxLevelIntervalLength_def, Real.sSup_of_not_bddAbove hbdd]

/-- For `1 < n`, `maxLevelIntervalLength D n` is at least `b - a` whenever `(a, b)` is a
subinterval of `(0, ∞)` on which `clusteringDiagramGcd D τ = n`. -/
lemma sub_le_maxLevelIntervalLength {D : LocallyFiniteDiagram} {n : ℕ} (hn : 1 < n) {a b : ℝ}
    (hab : a < b) (hIoo : ∀ τ ∈ Set.Ioo a b, 0 < τ ∧ clusteringDiagramGcd D τ = n) :
    b - a ≤ maxLevelIntervalLength D n :=
  le_csSup (maxLevelIntervalLength_set_bddAbove D hn) (Or.inr ⟨a, b, hab, rfl, hIoo⟩)

private lemma finite_levels_ge_of_pos (D : LocallyFiniteDiagram) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    {n : ℕ | 1 < n ∧ L₀ ≤ maxLevelIntervalLength D n}.Finite := by
  have hfin_supp := D.finite_supp_pers_gt (L₀ / 2) (by linarith)
  let M₀ : ℕ := ∑ p ∈ hfin_supp.toFinset, D.mult p
  refine (Set.finite_Icc 0 M₀).subset fun n ⟨hn_gt, hn_len⟩ ↦ ?_
  have hlt : L₀ / 2 < maxLevelIntervalLength D n := by linarith
  obtain ⟨L, hL_mem, hL_gt⟩ :=
    exists_lt_of_lt_csSup (maxLevelIntervalLength_set_nonempty D n) hlt
  rcases hL_mem with rfl | ⟨a, b, hab, rfl, hIoo⟩
  · linarith
  have ha_nn : 0 ≤ a := by
    by_contra ha_lt
    push Not at ha_lt
    rcases le_or_gt b 0 with hb | hb
    · linarith [(hIoo ((a + b) / 2) ⟨by linarith, by linarith⟩).1]
    · linarith [(hIoo 0 ⟨ha_lt, hb⟩).1]
  let τ := (a + b) / 2
  have hτ_mem : τ ∈ Set.Ioo a b := ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
  have hτ_gt : L₀ / 4 < τ := by dsimp [τ]; linarith
  have hτ_gcd := (hIoo τ hτ_mem).2
  by_cases hne : {p | IsDiagFreeClusterPoint D τ p}.Nonempty
  · rcases hne with ⟨p, hp⟩
    change IsDiagFreeClusterPoint D τ p at hp
    have hp' := (isDiagFreeClusterPoint_iff D τ p).mp hp
    have hdvd : n ∣ clusterMult D τ p := by
      rw [← hτ_gcd, clusteringDiagramGcd_def]
      exact natSetGcd_dvd ⟨p, hp, rfl⟩
    have hfin_p := finite_singleLinkageCluster_of_isDiagFreeClusterPoint hp
    have hsub_supp : hfin_p.toFinset ⊆ hfin_supp.toFinset := by
      intro q hq
      have hq' := hfin_p.mem_toFinset.mp hq
      have hnot := hp'.2 q hq'
      rw [not_inThickenedDiag_iff] at hnot
      exact hfin_supp.mem_toFinset.mpr ⟨(singleLinkageCluster_subset_supp D τ p) hq', by linarith⟩
    have hmult_pos : 0 < clusterMult D τ p := by
      rw [clusterMult_eq_sum_of_finite hfin_p]
      exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨p, hfin_p.mem_toFinset.mpr (self_mem_singleLinkageCluster hp'.1), hp'.1⟩
    have hmult_le : clusterMult D τ p ≤ M₀ := by
      rw [clusterMult_eq_sum_of_finite hfin_p]
      exact Finset.sum_le_sum_of_subset hsub_supp
    exact ⟨Nat.zero_le n, (Nat.le_of_dvd hmult_pos hdvd).trans hmult_le⟩
  · have heq1 : clusteringDiagramGcd D τ = 1 := by
      rw [clusteringDiagramGcd_def, Set.not_nonempty_iff_eq_empty.mp hne]
      simp
    omega

/-- Whenever `0 < maxClusteringLength D`, the supremum interval length is attained by some
integer `n > 1`. -/
theorem exists_maxLevelIntervalLength_eq (D : LocallyFiniteDiagram)
    (hpos : 0 < maxClusteringLength D) :
    ∃ n : ℕ, 1 < n ∧ maxLevelIntervalLength D n = maxClusteringLength D := by
  let L₀ := maxClusteringLength D / 2
  have hL₀ : 0 < L₀ := half_pos hpos
  have hL₀_lt : L₀ < maxClusteringLength D := half_lt_self hpos
  have hfin := finite_levels_ge_of_pos D hL₀
  have hne : {n : ℕ | 1 < n ∧ L₀ ≤ maxLevelIntervalLength D n}.Nonempty := by
    obtain ⟨_, ⟨n, rfl⟩, hn_gt⟩ :=
      exists_lt_of_lt_csSup (Set.range_nonempty _) hL₀_lt
    exact ⟨n.1, n.2, hn_gt.le⟩
  obtain ⟨n₀, hn₀_mem, hn₀_max⟩ :=
    hfin.toFinset.exists_max_image (fun n ↦ maxLevelIntervalLength D n)
      ((Set.Finite.toFinset_nonempty hfin).mpr hne)
  have hn₀' := hfin.mem_toFinset.mp hn₀_mem
  refine ⟨n₀, hn₀'.1, le_antisymm
    (le_csSup (bddAbove_maxClusteringLength D) ⟨⟨n₀, hn₀'.1⟩, rfl⟩) ?_⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨m, hm⟩, rfl⟩
  by_cases hmL : L₀ ≤ maxLevelIntervalLength D m
  · exact hn₀_max m (hfin.mem_toFinset.mpr ⟨hm, hmL⟩)
  · linarith [hn₀'.2]

/-- Specification of `longestClusteringScaleEstimator` when `0 < maxClusteringLength D`: it returns
an integer `n > 1` attaining `maxLevelIntervalLength D n = maxClusteringLength D`. -/
theorem longestClusteringScaleEstimator_spec (D : LocallyFiniteDiagram)
    (hpos : 0 < maxClusteringLength D) :
    1 < longestClusteringScaleEstimator D ∧
      maxLevelIntervalLength D (longestClusteringScaleEstimator D) = maxClusteringLength D := by
  classical
  have hex := exists_maxLevelIntervalLength_eq D hpos
  have hcond : 0 < maxClusteringLength D ∧
      ∃ n : ℕ, 1 < n ∧ maxLevelIntervalLength D n = maxClusteringLength D := ⟨hpos, hex⟩
  have heq : longestClusteringScaleEstimator D = Nat.find hcond.2 := by
    change (if h : 0 < maxClusteringLength D ∧
        ∃ n : ℕ, 1 < n ∧ maxLevelIntervalLength D n = maxClusteringLength D then
      Nat.find h.2 else 1) = Nat.find hcond.2
    split_ifs
    rfl
  rw [heq]
  exact Nat.find_spec hcond.2

/-- If `clusteringDiagramGcd D τ = 1` for all `τ > 0`, then
`longestClusteringScaleEstimator D = 1`. -/
theorem longestClusteringScaleEstimator_eq_one_of_forall_eq_one {D : LocallyFiniteDiagram}
    (h : ∀ τ, 0 < τ → clusteringDiagramGcd D τ = 1) :
    longestClusteringScaleEstimator D = 1 := by
  classical
  have hzero : ∀ n : ℕ, 1 < n → maxLevelIntervalLength D n = 0 := by
    intro n hn
    refine le_antisymm (csSup_le (maxLevelIntervalLength_set_nonempty D n) ?_)
      (maxLevelIntervalLength_nonneg D n)
    rintro L (rfl | ⟨a, b, _, rfl, hIoo⟩)
    · exact le_rfl
    · exfalso
      have hmid := hIoo ((a + b) / 2) ⟨by linarith, by linarith⟩
      have h1 := h ((a + b) / 2) hmid.1
      omega
  have hLmax : maxClusteringLength D = 0 := by
    rw [maxClusteringLength_def]
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨⟨n, hn⟩, rfl⟩
      dsimp only
      rw [hzero n hn]
    · refine le_csSup ⟨0, ?_⟩ ⟨⟨2, by omega⟩, by dsimp only; exact hzero 2 (by omega)⟩
      rintro _ ⟨⟨n, hn⟩, rfl⟩
      dsimp only
      rw [hzero n hn]
  change (if h' : 0 < maxClusteringLength D ∧
      ∃ n : ℕ, 1 < n ∧ maxLevelIntervalLength D n = maxClusteringLength D then
    Nat.find h'.2 else 1) = 1
  exact dite_eq_right_iff.mpr fun hc ↦ absurd hc.1 (by rw [hLmax]; exact lt_irrefl 0)

/-- If `1 < N` and `0 < maxLevelIntervalLength D N`, then
`1 < longestClusteringScaleEstimator D` and
`maxLevelIntervalLength D N ≤ maxLevelIntervalLength D (longestClusteringScaleEstimator D)`. -/
theorem maxLevelIntervalLength_le_longestClusteringScaleEstimator {D : LocallyFiniteDiagram}
    {N : ℕ} (hN : 1 < N) (hpos : 0 < maxLevelIntervalLength D N) :
    1 < longestClusteringScaleEstimator D ∧
      maxLevelIntervalLength D N ≤
        maxLevelIntervalLength D (longestClusteringScaleEstimator D) := by
  have hN_le : maxLevelIntervalLength D N ≤ maxClusteringLength D :=
    le_csSup (bddAbove_maxClusteringLength D) ⟨⟨N, hN⟩, rfl⟩
  have hspec := longestClusteringScaleEstimator_spec D (hpos.trans_le hN_le)
  exact ⟨hspec.1, hN_le.trans_eq hspec.2.symm⟩

/-- If `N > 1` has strictly largest positive interval length among all `n > 1`, then
`longestClusteringScaleEstimator D = N`. -/
theorem longestClusteringScaleEstimator_eq_of_strictMax {D : LocallyFiniteDiagram} {N : ℕ}
    (hN : 1 < N) (hpos : 0 < maxLevelIntervalLength D N)
    (hstrict : ∀ n, 1 < n → n ≠ N → maxLevelIntervalLength D n < maxLevelIntervalLength D N) :
    longestClusteringScaleEstimator D = N := by
  have hmax : maxClusteringLength D = maxLevelIntervalLength D N := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_csSup (bddAbove_maxClusteringLength D) ⟨⟨N, hN⟩, rfl⟩)
    rintro _ ⟨⟨n, hn⟩, rfl⟩
    dsimp only
    by_cases heq : n = N
    · subst heq; exact le_rfl
    · exact (hstrict n hn heq).le
  have hspec := longestClusteringScaleEstimator_spec D (hmax ▸ hpos)
  by_contra hne
  exact absurd (hspec.2.trans hmax) (hstrict (longestClusteringScaleEstimator D) hspec.1 hne).ne

/-- **Stability interval guarantee for `maxLevelIntervalLength`**: under the periodic
non-degenerate conditions (`∀ x, f x ≤ f 0`, `2 * ε < δ / 3`, `0 ≤ ε`, `|W t| ≤ ε` on `[0, 1]`,
`1 < N`), `δ / 3 - 2 * ε ≤ maxLevelIntervalLength (sublevelDiagram 0 1 (noisySignal f γ W)) N`. -/
theorem maxLevelIntervalLength_noisySignal_ge {f γ W : ℝ → ℝ} {N : ℕ} {δ ε : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (h0 : ∀ x, f x ≤ f 0)
    (hnondeg : diagramGcd (circleSublevelDiagram f) = 1) (hN : 1 < N)
    (hγ : IsReparametrization γ N) (hW_cont : ContinuousOn W (Set.Icc 0 1)) (hε : 0 ≤ ε)
    (hW : ∀ t ∈ Set.Icc 0 1, |W t| ≤ ε)
    (hδ_le : δ ≤ diagramSeparation (circleSublevelDiagram f)) (hεδ : 2 * ε < δ / 3) :
    δ / 3 - 2 * ε ≤ maxLevelIntervalLength (sublevelDiagram 0 1 (noisySignal f γ W)) N :=
  sub_le_maxLevelIntervalLength hN hεδ fun _ hτ ↦ ⟨by linarith [hτ.1],
    clusteringDiagramGcd_sublevelDiagram_noisySignal_eq_nat hf_per hf_cont h0 hnondeg hγ
      hW_cont hε hW hδ_le (by linarith [hτ.1]) hτ.1.le hτ.2.le⟩

/-! ### Exact Section 6.1 clustering behavior on two-point diagrams matching `f_r` -/

/-- Canonical two-point persistence diagram `single (-1 - r, 1 + r) + single (-1, 1)` matching
`circleSublevelDiagram (familyFr r)` for `0 ≤ r`. -/
@[nolint defsWithUnderscore]
noncomputable def twoPeakDiagram (r : ℝ) (hr : 0 ≤ r) : LocallyFiniteDiagram :=
  LocallyFiniteDiagram.single (-1 - r, 1 + r) (by linarith) +
    LocallyFiniteDiagram.single (-1, 1) (by linarith)

private lemma twoPeakDiagram_supp {r : ℝ} (hr : 0 ≤ r) :
    (twoPeakDiagram r hr).supp = {(-1 - r, 1 + r), (-1, 1)} := by
  ext p
  simp only [twoPeakDiagram, LocallyFiniteDiagram.supp_add, LocallyFiniteDiagram.supp_single,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]

private lemma dist_twoPeakPoints {r : ℝ} (hr : 0 ≤ r) :
    dist (-1 - r, 1 + r) (-1, 1) = r := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have h1 : |-1 - r - (-1)| = r := by
    rw [show (-1 - r - (-1) : ℝ) = -r by ring, abs_neg, abs_of_nonneg hr]
  have h2 : |1 + r - 1| = r := by
    rw [show (1 + r - 1 : ℝ) = r by ring, abs_of_nonneg hr]
  rw [h1, h2, max_self]

private lemma singleLinkageCluster_twoPeakDiagram_eq_singleton {r τ : ℝ} (hr : 0 ≤ r)
    (hτr : τ < r) {p : ℝ × ℝ} (hp : p ∈ (twoPeakDiagram r hr).supp) :
    singleLinkageCluster (twoPeakDiagram r hr) τ p = {p} := by
  have hdist := dist_twoPeakPoints hr
  ext q
  simp only [mem_singleLinkageCluster_iff, singleLinkageRel_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, hpath⟩ ↦ ?_, ?_⟩
  · have heq : ∀ {a b : ℝ × ℝ},
        Relation.ReflTransGen (SingleLinkageStep (twoPeakDiagram r hr) τ) a b → a = b := by
      intro a b hab
      induction hab with
      | refl => rfl
      | @tail d c _ hstep ih =>
        subst ih
        rw [singleLinkageStep_iff] at hstep
        have ha_mem := hstep.1
        have hc_mem := hstep.2.1
        rw [twoPeakDiagram_supp hr] at ha_mem hc_mem
        rcases ha_mem with rfl | rfl <;> rcases hc_mem with rfl | rfl
        · rfl
        · exfalso; linarith [hstep.2.2, hdist]
        · exfalso; rw [dist_comm] at hdist; linarith [hstep.2.2, hdist]
        · rfl
    exact (heq hpath).symm
  · rintro rfl
    exact ⟨hp, hp, Relation.ReflTransGen.refl⟩

/-- For `0 ≤ τ < min r 1`, the two peaks of `twoPeakDiagram r hr` remain isolated and outside
`Δ_τ`, so `clusteringDiagramGcd (twoPeakDiagram r hr) τ = 1`. -/
theorem clusteringDiagramGcd_twoPeakDiagram_lt_min {r τ : ℝ} (hr : 0 ≤ r)
    (hτ₀ : 0 ≤ τ) (hτ : τ < min r 1) :
    clusteringDiagramGcd (twoPeakDiagram r hr) τ = 1 := by
  have hτr : τ < r := hτ.trans_le (min_le_left r 1)
  have hτ1 : τ < 1 := hτ.trans_le (min_le_right r 1)
  have hne : (-1 - r, 1 + r) ≠ (-1, 1) := by
    intro heq
    have h1 := congrArg Prod.fst heq
    linarith
  have hp₂_mem : (-1, 1) ∈ (twoPeakDiagram r hr).supp := by
    rw [twoPeakDiagram_supp hr]
    exact Or.inr rfl
  have hcl₂ := singleLinkageCluster_twoPeakDiagram_eq_singleton hr hτr hp₂_mem
  have hp₂_diag : IsDiagFreeClusterPoint (twoPeakDiagram r hr) τ (-1, 1) := by
    rw [isDiagFreeClusterPoint_iff]
    refine ⟨hp₂_mem, fun q hq ↦ ?_⟩
    rw [hcl₂, Set.mem_singleton_iff] at hq
    subst hq
    rw [inThickenedDiag_iff]
    linarith
  have hp₂_mult : clusterMult (twoPeakDiagram r hr) τ (-1, 1) = 1 := by
    have hfin := finite_singleLinkageCluster_of_isDiagFreeClusterPoint hp₂_diag
    rw [clusterMult_eq_sum_of_finite hfin]
    have hfin_eq : hfin.toFinset = {(-1, 1)} := by
      ext q
      simp [hcl₂]
    rw [hfin_eq, Finset.sum_singleton]
    simp [twoPeakDiagram, LocallyFiniteDiagram.add_mult, LocallyFiniteDiagram.single_mult, hne.symm]
  have hdvd : clusteringDiagramGcd (twoPeakDiagram r hr) τ ∣ 1 := by
    rw [clusteringDiagramGcd_def, ← hp₂_mult]
    exact natSetGcd_dvd ⟨(-1, 1), hp₂_diag, rfl⟩
  exact Nat.dvd_one.mp hdvd

/-- For `r ≤ τ < 1`, the two peaks of `twoPeakDiagram r hr` merge into a single diagonal-free
cluster of multiplicity `2`, so `clusteringDiagramGcd (twoPeakDiagram r hr) τ = 2`. -/
theorem clusteringDiagramGcd_twoPeakDiagram_Ico {r τ : ℝ} (hr : 0 ≤ r)
    (hτr : r ≤ τ) (hτ1 : τ < 1) :
    clusteringDiagramGcd (twoPeakDiagram r hr) τ = 2 := by
  have hp₁_mem : (-1 - r, 1 + r) ∈ (twoPeakDiagram r hr).supp := by
    rw [twoPeakDiagram_supp hr]
    exact Or.inl rfl
  have hp₂_mem : (-1, 1) ∈ (twoPeakDiagram r hr).supp := by
    rw [twoPeakDiagram_supp hr]
    exact Or.inr rfl
  have hrel₁₂ : SingleLinkageRel (twoPeakDiagram r hr) τ (-1 - r, 1 + r) (-1, 1) := by
    rw [singleLinkageRel_iff]
    refine ⟨hp₁_mem, hp₂_mem, Relation.ReflTransGen.single ?_⟩
    rw [singleLinkageStep_iff]
    exact ⟨hp₁_mem, hp₂_mem, (dist_twoPeakPoints hr).symm ▸ hτr⟩
  have hcl_eq : ∀ p ∈ (twoPeakDiagram r hr).supp,
      singleLinkageCluster (twoPeakDiagram r hr) τ p = (twoPeakDiagram r hr).supp := by
    intro p hp
    apply Set.Subset.antisymm (singleLinkageCluster_subset_supp _ _ _)
    intro q hq
    rw [twoPeakDiagram_supp hr] at hp hq
    rw [mem_singleLinkageCluster_iff]
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact SingleLinkageRel.refl_of_mem_supp hp₁_mem
    · exact hrel₁₂
    · exact hrel₁₂.symm
    · exact SingleLinkageRel.refl_of_mem_supp hp₂_mem
  have hnot_diag : ∀ q ∈ (twoPeakDiagram r hr).supp, ¬ inThickenedDiag τ q := by
    intro q hq
    rw [twoPeakDiagram_supp hr] at hq
    rw [not_inThickenedDiag_iff]
    rcases hq with rfl | rfl <;> linarith
  have hdiag_pts : {p | IsDiagFreeClusterPoint (twoPeakDiagram r hr) τ p} =
      (twoPeakDiagram r hr).supp := by
    ext p
    simp only [Set.mem_ofPred_eq, isDiagFreeClusterPoint_iff]
    refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, fun q hq ↦ ?_⟩⟩
    rw [hcl_eq p hp] at hq
    exact hnot_diag q hq
  have hmult_eq : ∀ p ∈ (twoPeakDiagram r hr).supp,
      clusterMult (twoPeakDiagram r hr) τ p = 2 := by
    intro p hp
    have hfin : (singleLinkageCluster (twoPeakDiagram r hr) τ p).Finite := by
      rw [hcl_eq p hp, twoPeakDiagram_supp hr]
      exact (Set.finite_singleton _).insert _
    rw [clusterMult_eq_sum_of_finite hfin]
    by_cases hne : (-1 - r, 1 + r) = (-1, 1)
    · have hfin_eq : hfin.toFinset = {(-1, 1)} := by
        ext q
        simp [hcl_eq p hp, twoPeakDiagram_supp hr, hne]
      rw [hfin_eq, Finset.sum_singleton]
      simp [twoPeakDiagram, LocallyFiniteDiagram.add_mult, LocallyFiniteDiagram.single_mult, hne]
    · have hfin_eq : hfin.toFinset = {(-1 - r, 1 + r), (-1, 1)} := by
        ext q
        simp [hcl_eq p hp, twoPeakDiagram_supp hr]
      rw [hfin_eq, Finset.sum_pair hne]
      simp [twoPeakDiagram, LocallyFiniteDiagram.add_mult, LocallyFiniteDiagram.single_mult, hne,
        Ne.symm hne]
  have himg : (fun p ↦ clusterMult (twoPeakDiagram r hr) τ p) ''
      {p | IsDiagFreeClusterPoint (twoPeakDiagram r hr) τ p} = {2} := by
    rw [hdiag_pts]
    ext m
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨p, hp, hm⟩ ↦ ?_, fun hm ↦ ⟨(-1, 1), hp₂_mem, ?_⟩⟩
    · rw [← hm, hmult_eq p hp]
    · subst hm; exact hmult_eq _ hp₂_mem
  rw [clusteringDiagramGcd_def, himg, natSetGcd_singleton]

/-- For `1 ≤ τ`, either `(-1, 1)` merges with `(-1 - r, 1 + r)` into the diagonal (when `r ≤ τ`)
or `(-1 - r, 1 + r)` remains an isolated multiplicity-`1` cluster (when `τ < r`); in both cases
`clusteringDiagramGcd (twoPeakDiagram r hr) τ = 1`. -/
theorem clusteringDiagramGcd_twoPeakDiagram_ge_one {r τ : ℝ} (hr : 0 ≤ r) (hτ : 1 ≤ τ) :
    clusteringDiagramGcd (twoPeakDiagram r hr) τ = 1 := by
  have hp₁_mem : (-1 - r, 1 + r) ∈ (twoPeakDiagram r hr).supp := by
    rw [twoPeakDiagram_supp hr]
    exact Or.inl rfl
  have hp₂_mem : (-1, 1) ∈ (twoPeakDiagram r hr).supp := by
    rw [twoPeakDiagram_supp hr]
    exact Or.inr rfl
  have hp₂_in_diag : inThickenedDiag τ (-1, 1) := by
    rw [inThickenedDiag_iff]
    linarith
  rcases le_or_gt r τ with hrτ | hτr
  · have hrel₁₂ : SingleLinkageRel (twoPeakDiagram r hr) τ (-1 - r, 1 + r) (-1, 1) := by
      rw [singleLinkageRel_iff]
      refine ⟨hp₁_mem, hp₂_mem, Relation.ReflTransGen.single ?_⟩
      rw [singleLinkageStep_iff]
      exact ⟨hp₁_mem, hp₂_mem, (dist_twoPeakPoints hr).symm ▸ hrτ⟩
    have hempty : {p | IsDiagFreeClusterPoint (twoPeakDiagram r hr) τ p} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hp
      rw [isDiagFreeClusterPoint_iff] at hp
      have hp_supp := hp.1
      rw [twoPeakDiagram_supp hr] at hp_supp
      rcases hp_supp with rfl | rfl
      · exact hp.2 (-1, 1) ((mem_singleLinkageCluster_iff _ _ _ _).mpr hrel₁₂) hp₂_in_diag
      · exact hp.2 (-1, 1) (self_mem_singleLinkageCluster hp₂_mem) hp₂_in_diag
    rw [clusteringDiagramGcd_def, hempty]
    simp
  · have hne : (-1 - r, 1 + r) ≠ (-1, 1) := by
      intro heq
      have h1 := congrArg Prod.fst heq
      linarith
    have hcl₁ := singleLinkageCluster_twoPeakDiagram_eq_singleton hr hτr hp₁_mem
    have hp₁_diag : IsDiagFreeClusterPoint (twoPeakDiagram r hr) τ (-1 - r, 1 + r) := by
      rw [isDiagFreeClusterPoint_iff]
      refine ⟨hp₁_mem, fun q hq ↦ ?_⟩
      rw [hcl₁, Set.mem_singleton_iff] at hq
      subst hq
      rw [not_inThickenedDiag_iff]
      linarith
    have hp₁_mult : clusterMult (twoPeakDiagram r hr) τ (-1 - r, 1 + r) = 1 := by
      have hfin := finite_singleLinkageCluster_of_isDiagFreeClusterPoint hp₁_diag
      rw [clusterMult_eq_sum_of_finite hfin]
      have hfin_eq : hfin.toFinset = {(-1 - r, 1 + r)} := by
        ext q
        simp [hcl₁]
      rw [hfin_eq, Finset.sum_singleton]
      simp [twoPeakDiagram, LocallyFiniteDiagram.add_mult, LocallyFiniteDiagram.single_mult, hne]
    have hdvd : clusteringDiagramGcd (twoPeakDiagram r hr) τ ∣ 1 := by
      rw [clusteringDiagramGcd_def, ← hp₁_mult]
      exact natSetGcd_dvd ⟨(-1 - r, 1 + r), hp₁_diag, rfl⟩
    exact Nat.dvd_one.mp hdvd

/-- Exact value of the longest-interval clustering estimator `longestClusteringScaleEstimator` on
`twoPeakDiagram r hr` (`0 ≤ r`): `2` when `r < 1`, and `1` when `1 ≤ r`. -/
theorem longestClusteringScaleEstimator_twoPeakDiagram {r : ℝ} (hr : 0 ≤ r) :
    longestClusteringScaleEstimator (twoPeakDiagram r hr) = if r < 1 then 2 else 1 := by
  by_cases hr1 : r < 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr1 h]
    refine longestClusteringScaleEstimator_eq_of_strictMax (by omega) ?_ ?_
    · refine lt_of_lt_of_le (by linarith) (sub_le_maxLevelIntervalLength (by omega) hr1 ?_)
      intro τ hτ
      exact ⟨hr.trans_lt hτ.1, clusteringDiagramGcd_twoPeakDiagram_Ico hr hτ.1.le hτ.2⟩
    · intro n hn hne
      have hn_zero : maxLevelIntervalLength (twoPeakDiagram r hr) n = 0 := by
        refine le_antisymm (csSup_le (maxLevelIntervalLength_set_nonempty _ n) ?_)
          (maxLevelIntervalLength_nonneg _ n)
        rintro L (rfl | ⟨a, b, hab, rfl, hIoo⟩)
        · exact le_rfl
        · exfalso
          let τ := (a + b) / 2
          have hτ := hIoo τ ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
          have hlt1 : ¬ 1 ≤ τ := fun h1 ↦ by
            have heq := clusteringDiagramGcd_twoPeakDiagram_ge_one hr h1
            omega
          push Not at hlt1
          have hle_r : ¬ τ < min r 1 := fun hmin ↦ by
            have heq := clusteringDiagramGcd_twoPeakDiagram_lt_min hr hτ.1.le hmin
            omega
          push Not at hle_r
          rw [min_eq_left hr1.le] at hle_r
          have heq := clusteringDiagramGcd_twoPeakDiagram_Ico hr hle_r hlt1
          omega
      rw [hn_zero]
      exact lt_of_lt_of_le (by linarith) (sub_le_maxLevelIntervalLength (by omega) hr1 fun τ hτ ↦
        ⟨hr.trans_lt hτ.1, clusteringDiagramGcd_twoPeakDiagram_Ico hr hτ.1.le hτ.2⟩)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr1]
    push Not at hr1
    refine longestClusteringScaleEstimator_eq_one_of_forall_eq_one fun τ hτ ↦ ?_
    rcases lt_or_ge τ 1 with h1 | h1
    · exact clusteringDiagramGcd_twoPeakDiagram_lt_min hr hτ.le (lt_min (h1.trans_le hr1) h1)
    · exact clusteringDiagramGcd_twoPeakDiagram_ge_one hr h1

end Papers.arxiv_2205_14390
