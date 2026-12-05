module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Topology.ContinuousMap.Lattice
public import Papers.arxiv_2206_14102.BernsteinChoquet1D

/-!
# 2D Bernstein–Kantorovich–Choquet Operators `K_{n, ν}^{(2)}`

Formalization of the two-dimensional iterated Bernstein–Kantorovich–Choquet polynomial operators
`K_{n, ν}^{(2)}` from Section 6 of Sorin G. Gal and Constantin P. Niculescu,
*Korovkin type theorems for weakly nonlinear and monotone operators* (`arXiv:2206.14102v1`),
including weak nonlinearity, monotonicity, and unitality on `C([0, 1]^2)` (for general submodular
capacities `ν`) and on `ℛ([0, 1]^2)` (for the 1D concave-distortion capacity `√ℒ`), uniform error
bounds on `{1, ±pr_1, ±pr_2, pr_1^2 + pr_2^2}`, and pointwise/a.e. convergence at continuity
points (`Remark \label{convBKC}`).

## Main declarations

- `bernsteinKantorovichChoquet2D`: the 2D iterated operator `K_{n, ν}^{(2)}`.
- `isWeaklyNonlinear_bernsteinKantorovichChoquet2D_continuous`,
  `isWeaklyNonlinear_bernsteinKantorovichChoquet2D_sqrtVolume`: weak nonlinearity, monotonicity,
  and unitality of `K_{n, ν}^{(2)}` on `C([0, 1]^2)` and of `K_{n, √ℒ}^{(2)}` on `ℛ([0, 1]^2)`.
- `bernsteinKantorovichChoquet2D_sqrtVolume_test_bounds`,
  `tendsto_bernsteinKantorovichChoquet2D_sqrtVolume_of_continuousAt`,
  `tendsto_ae_bernsteinKantorovichChoquet2D_sqrtVolume`: uniform convergence on the 2D Euclidean
  Korovkin test set and convergence of `K_{n, √ℒ}^{(2)}(f)(x₁, x₂) → f(x₁, x₂)` at every point
  of continuity of `f ∈ ℛ([0, 1]^2)` (`Remark \label{convBKC}`).

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 6 (lines 1077–1105):
  definition of `K_{n, \mu}^{(2)}` and Remark `\label{convBKC}`.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal NNReal BoxIntegral

namespace Papers.arxiv_2206_14102

/-- Every continuous function on `unitInterval × unitInterval` belongs to
`boundedAEContinuousSublattice (unitInterval × unitInterval)
  (volume.comap (Prod.map Subtype.val Subtype.val))`. -/
theorem continuous_mem_unitSquareAC {f : unitInterval × unitInterval → ℝ} (hf : Continuous f) :
    f ∈ boundedAEContinuousSublattice (unitInterval × unitInterval)
      (volume.comap (Prod.map Subtype.val Subtype.val)) := by
  obtain ⟨M, hM⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨⟨M, fun p ↦ hM ⟨p, rfl⟩⟩, Eventually.of_forall fun _ ↦ hf.continuousAt⟩

private lemma bernsteinSum2_props {F : Type*} [AddCommMonoid F] [Module ℝ F] [Preorder F]
    (n : ℕ) (u : F) (Ψ : ℕ → ℕ → F → ℝ)
    (hadd : ∀ f g, ∀ k₁ ≤ n, ∀ k₂ ≤ n, Ψ k₁ k₂ (f + g) ≤ Ψ k₁ k₂ f + Ψ k₁ k₂ g)
    (hsmul : ∀ c, 0 ≤ c → ∀ f, ∀ k₁ ≤ n, ∀ k₂ ≤ n, Ψ k₁ k₂ (c • f) = c * Ψ k₁ k₂ f)
    (htrans : ∀ f α, 0 ≤ α → ∀ k₁ ≤ n, ∀ k₂ ≤ n, Ψ k₁ k₂ (f + α • u) = Ψ k₁ k₂ f + α * Ψ k₁ k₂ u)
    (hmono : ∀ ⦃f g : F⦄, f ≤ g → ∀ k₁ ≤ n, ∀ k₂ ≤ n, Ψ k₁ k₂ f ≤ Ψ k₁ k₂ g) :
    IsWeaklyNonlinear u (fun f (x : unitInterval × unitInterval) ↦
        ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1),
          bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 * Ψ k₁ k₂ f) ∧
      Monotone (fun f (x : unitInterval × unitInterval) ↦
        ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1),
          bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 * Ψ k₁ k₂ f) := by
  refine ⟨⟨⟨fun f g x ↦ ?_, fun c hc f ↦ funext fun x ↦ ?_⟩,
      fun f α hα ↦ funext fun x ↦ ?_⟩, fun f g hfg x ↦ ?_⟩
  · simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k₁ hk₁ ↦ Finset.sum_le_sum fun k₂ hk₂ ↦ by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hadd f g k₁
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)) k₂
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)))
        (mul_nonneg (bernsteinWeight_nonneg x.1.2.1 x.1.2.2)
          (bernsteinWeight_nonneg x.2.2.1 x.2.2.2))
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ by
      rw [hsmul c hc f k₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)) k₂
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦ by
      rw [htrans f α hα k₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)) k₂
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))]; ring
  · exact Finset.sum_le_sum fun k₁ hk₁ ↦ Finset.sum_le_sum fun k₂ hk₂ ↦ mul_le_mul_of_nonneg_left
      (hmono hfg k₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)) k₂
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)))
      (mul_nonneg (bernsteinWeight_nonneg x.1.2.1 x.1.2.2) (bernsteinWeight_nonneg x.2.2.1 x.2.2.2))

/-- The two-dimensional **Bernstein–Kantorovich–Choquet polynomial operator** `K_{n, ν}^{(2)}`. -/
noncomputable def bernsteinKantorovichChoquet2D (ν : Set ℝ → ℝ) (n : ℕ)
    (f : unitInterval × unitInterval → ℝ) (x : unitInterval × unitInterval) : ℝ :=
  ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1),
    bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 *
      (choquetSetIntegral ν (unitSubIcc n k₁)
        (fun t₁ ↦ choquetSetIntegral ν (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare f (t₁, t₂))) /
        (ν (unitSubIcc n k₁) * ν (unitSubIcc n k₂)))

/-- Definitional unfolding of `bernsteinKantorovichChoquet2D`. -/
theorem bernsteinKantorovichChoquet2D_def (ν : Set ℝ → ℝ) (n : ℕ)
    (f : unitInterval × unitInterval → ℝ) (x : unitInterval × unitInterval) :
    bernsteinKantorovichChoquet2D ν n f x =
      ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1),
        bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 *
          (choquetSetIntegral ν (unitSubIcc n k₁)
            (fun t₁ ↦ choquetSetIntegral ν (unitSubIcc n k₂)
              (fun t₂ ↦ extendUnitSquare f (t₁, t₂))) /
            (ν (unitSubIcc n k₁) * ν (unitSubIcc n k₂))) := rfl

/-- `bernsteinKantorovichChoquet2D ν n f` is continuous on `unitInterval × unitInterval`. -/
theorem continuous_bernsteinKantorovichChoquet2D (ν : Set ℝ → ℝ) (n : ℕ)
    (f : unitInterval × unitInterval → ℝ) : Continuous (bernsteinKantorovichChoquet2D ν n f) := by
  rw [show bernsteinKantorovichChoquet2D ν n f = fun x : unitInterval × unitInterval ↦
      ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1),
        bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 *
          (choquetSetIntegral ν (unitSubIcc n k₁)
            (fun t₁ ↦ choquetSetIntegral ν (unitSubIcc n k₂)
              (fun t₂ ↦ extendUnitSquare f (t₁, t₂))) /
            (ν (unitSubIcc n k₁) * ν (unitSubIcc n k₂))) from
    funext fun x ↦ bernsteinKantorovichChoquet2D_def ν n f x]
  exact continuous_finsetSum _ fun k₁ _ ↦ continuous_finsetSum _ fun k₂ _ ↦
    (((continuous_bernsteinWeight n k₁).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_bernsteinWeight n k₂).comp (continuous_subtype_val.comp continuous_snd))).mul
      continuous_const

private lemma bernsteinChoquet2D_one_of_const {ν : Set ℝ → ℝ} (n : ℕ)
    (hpos : ∀ k ≤ n, ν (unitSubIcc n k) ≠ 0)
    (hc : ∀ k ≤ n, ∀ c : ℝ,
      choquetSetIntegral ν (unitSubIcc n k) (fun _ ↦ c) = c * ν (unitSubIcc n k))
    (x : unitInterval × unitInterval) : bernsteinKantorovichChoquet2D ν n 1 x = 1 := by
  rw [bernsteinKantorovichChoquet2D_def]
  have hsum2 : ∀ k₁ ∈ Finset.range (n + 1),
      ∑ k₂ ∈ Finset.range (n + 1), bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 *
        (choquetSetIntegral ν (unitSubIcc n k₁) (fun t₁ ↦ choquetSetIntegral ν (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare 1 (t₁, t₂))) / (ν (unitSubIcc n k₁) * ν (unitSubIcc n k₂))) =
      bernsteinWeight n k₁ x.1 := fun k₁ hk₁ ↦ by
    have hk₁' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    have hterm : ∀ k₂ ∈ Finset.range (n + 1), bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 *
        (choquetSetIntegral ν (unitSubIcc n k₁) (fun t₁ ↦ choquetSetIntegral ν (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare 1 (t₁, t₂))) / (ν (unitSubIcc n k₁) * ν (unitSubIcc n k₂))) =
        bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 := fun k₂ hk₂ ↦ by
      have hk₂' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
      simp_rw [show ∀ t₁ t₂ : ℝ, extendUnitSquare (1 : unitInterval × unitInterval → ℝ)
          (t₁, t₂) = 1 from fun _ _ ↦ rfl, hc k₂ hk₂' 1, one_mul, hc k₁ hk₁' (ν (unitSubIcc n k₂))]
      field_simp [hpos k₁ hk₁', hpos k₂ hk₂']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernsteinWeight, mul_one]
  rw [Finset.sum_congr rfl hsum2, sum_bernsteinWeight]

private lemma continuous_inner_choquetSetIntegral {ν : Set ℝ → ℝ} (hν : IsMonotoneCapacity ν)
    {S : Set ℝ} (hS : MeasurableSet S) {f : unitInterval × unitInterval → ℝ} (hf : Continuous f) :
    Continuous (fun t₁ : ℝ ↦ choquetSetIntegral ν S (fun t₂ ↦ extendUnitSquare f (t₁, t₂))) := by
  obtain ⟨M, hM⟩ := (isCompact_range hf.abs).bddAbove
  have hcomp : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  rw [continuous_iff_continuousAt]; intro t₁₀
  refine continuousAt_choquetSetIntegral_of_uniform hν hS (fun t₁ ↦ ?_)
    (fun _ ↦ ⟨M, fun _ _ ↦ hM ⟨_, rfl⟩⟩) fun ε hε ↦ ?_
  · have hfeq : (fun t₂ : ℝ ↦ extendUnitSquare f (t₁, t₂)) =
        f ∘ fun t₂ : ℝ ↦ (Set.projIcc 0 1 zero_le_one t₁, Set.projIcc 0 1 zero_le_one t₂) := rfl
    rw [hfeq]
    exact (hf.comp (Continuous.prodMk continuous_const continuous_projIcc)).measurable
  · obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.mp hcomp ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (continuous_projIcc.continuousAt (x := t₁₀))) δ hδ0]
      with t₁ ht₁ t₂ _
    exact (hδ (by simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using ht₁)).le

/-- Weak nonlinearity, monotonicity, and unitality of `bernsteinKantorovichChoquet2D ν n` on
`C(unitInterval × unitInterval, ℝ)` for any submodular capacity `ν` positive on `unitSubIcc n k`.
-/
theorem isWeaklyNonlinear_bernsteinKantorovichChoquet2D_continuous {ν : Set ℝ → ℝ}
    (hν : IsSubmodularCapacity ν) (n : ℕ) (hpos : ∀ k ≤ n, ν (unitSubIcc n k) ≠ 0) :
    IsWeaklyNonlinear (1 : C(unitInterval × unitInterval, ℝ))
        (fun f : C(unitInterval × unitInterval, ℝ) ↦
          (⟨bernsteinKantorovichChoquet2D ν n f,
            continuous_bernsteinKantorovichChoquet2D ν n f⟩ :
            C(unitInterval × unitInterval, ℝ))) ∧
      Monotone (fun f : C(unitInterval × unitInterval, ℝ) ↦
        (⟨bernsteinKantorovichChoquet2D ν n f,
          continuous_bernsteinKantorovichChoquet2D ν n f⟩ :
          C(unitInterval × unitInterval, ℝ))) ∧
      IsUnitalOperator (1 : C(unitInterval × unitInterval, ℝ)) 1
        (fun f : C(unitInterval × unitInterval, ℝ) ↦
          (⟨bernsteinKantorovichChoquet2D ν n f,
            continuous_bernsteinKantorovichChoquet2D ν n f⟩ :
            C(unitInterval × unitInterval, ℝ))) := by
  have hνm := hν.isMonotoneCapacity
  have hbdd : ∀ f : C(unitInterval × unitInterval, ℝ),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t₁ t₂ : ℝ, |extendUnitSquare f (t₁, t₂)| ≤ M := fun f ↦ by
    obtain ⟨M, hM⟩ := (isCompact_range f.continuous.abs).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun _ _ ↦ (hM ⟨_, rfl⟩).trans (le_max_left _ _)⟩
  have hm_in : ∀ (f : C(unitInterval × unitInterval, ℝ)) (t₁ : ℝ),
      Measurable (fun t₂ : ℝ ↦ extendUnitSquare f (t₁, t₂)) := fun f t₁ ↦ by
    have hfeq : (fun t₂ : ℝ ↦ extendUnitSquare f (t₁, t₂)) =
        f ∘ fun t₂ : ℝ ↦ (Set.projIcc 0 1 zero_le_one t₁, Set.projIcc 0 1 zero_le_one t₂) := rfl
    rw [hfeq]
    exact (f.continuous.comp (Continuous.prodMk continuous_const continuous_projIcc)).measurable
  have hc_out : ∀ (f : C(unitInterval × unitInterval, ℝ)) (k₂ : ℕ),
      Continuous (fun t₁ : ℝ ↦
        choquetSetIntegral ν (unitSubIcc n k₂) (fun t₂ ↦ extendUnitSquare f (t₁, t₂))) :=
    fun f _ ↦ continuous_inner_choquetSetIntegral hνm measurableSet_Icc f.continuous
  have hbo : ∀ (k₂ : ℕ) (f : C(unitInterval × unitInterval, ℝ)) {M : ℝ}, 0 ≤ M →
      (∀ t₁ t₂, |extendUnitSquare f (t₁, t₂)| ≤ M) →
      ∀ t₁, |choquetSetIntegral ν (unitSubIcc n k₂) (fun t₂ ↦ extendUnitSquare f (t₁, t₂))| ≤
        M * ν (unitSubIcc n k₂) := fun k₂ f M hM0 hM t₁ ↦ abs_le.mpr
    ⟨by
        have h := le_choquetSetIntegral_of_le hνm
          (measurableSet_Icc : MeasurableSet (unitSubIcc n k₂))
          (hm_in f t₁) ⟨M, fun t₂ _ ↦ hM t₁ t₂⟩ (m := -M) fun t₂ _ ↦ (abs_le.mp (hM t₁ t₂)).1
        rw [unitSubIcc_def]
        linarith,
      choquetSetIntegral_le_of_le hνm (measurableSet_Icc : MeasurableSet (unitSubIcc n k₂))
        (hm_in f t₁) ⟨M, fun t₂ _ ↦ hM t₁ t₂⟩ (M := M) fun t₂ _ ↦ (abs_le.mp (hM t₁ t₂)).2⟩
  have hsum := bernsteinSum2_props n (1 : C(unitInterval × unitInterval, ℝ))
    (fun k₁ k₂ (f : C(unitInterval × unitInterval, ℝ)) ↦
      choquetSetIntegral ν (unitSubIcc n k₁) (fun t₁ ↦ choquetSetIntegral ν (unitSubIcc n k₂)
        (fun t₂ ↦ extendUnitSquare f (t₁, t₂))) / (ν (unitSubIcc n k₁) * ν (unitSubIcc n k₂)))
    (fun f g k₁ _ k₂ _ ↦ by
      obtain ⟨Mf, hMf0, hMf⟩ := hbdd f; obtain ⟨Mg, hMg0, hMg⟩ := hbdd g
      have hM1 := hbo k₂ f hMf0 hMf; have hM2 := hbo k₂ g hMg0 hMg
      have hM12 := hbo k₂ (f + g) (add_nonneg hMf0 hMg0)
        (fun t₁ t₂ ↦ (abs_add_le _ _).trans (add_le_add (hMf t₁ t₂) (hMg t₁ t₂)))
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_
        (mul_nonneg (hνm.nonneg measurableSet_Icc) (hνm.nonneg measurableSet_Icc))
      refine (choquetSetIntegral_mono hνm measurableSet_Icc (hc_out (f + g) k₂).measurable
        ((hc_out f k₂).add (hc_out g k₂)).measurable ⟨_, hM12⟩
        ⟨_, fun t₁ ↦ (abs_add_le _ _).trans (add_le_add (hM1 t₁) (hM2 t₁))⟩ fun t₁ ↦ ?_).trans
        (choquetSetIntegral_add_le hν measurableSet_Icc (hc_out f k₂).measurable
          (hc_out g k₂).measurable ⟨_, hM1⟩ ⟨_, hM2⟩)
      rw [show (fun t₂ ↦ extendUnitSquare ⇑(f + g) (t₁, t₂)) =
          (fun t₂ ↦ extendUnitSquare f (t₁, t₂)) + fun t₂ ↦ extendUnitSquare g (t₁, t₂) from
        funext fun t₂ ↦ by simp [extendUnitSquare_def]]
      exact choquetSetIntegral_add_le hν measurableSet_Icc (hm_in f t₁)
        (hm_in g t₁) ⟨Mf, fun t₂ ↦ hMf t₁ t₂⟩ ⟨Mg, fun t₂ ↦ hMg t₁ t₂⟩)
    (fun c hc f k₁ _ k₂ _ ↦ by
      obtain ⟨M, hM0, hM⟩ := hbdd f; have hM' := hbo k₂ f hM0 hM
      simp_rw [show ∀ t₁, choquetSetIntegral ν (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare ⇑(c • f) (t₁, t₂)) =
          c * choquetSetIntegral ν (unitSubIcc n k₂) (fun t₂ ↦ extendUnitSquare f (t₁, t₂)) from
        fun t₁ ↦ choquetSetIntegral_smul_of_nonneg hνm measurableSet_Icc
          (hm_in f t₁) ⟨M, fun t₂ ↦ hM t₁ t₂⟩ hc]
      rw [unitSubIcc_def,
        choquetSetIntegral_smul_of_nonneg (f := fun t₁ ↦ choquetSetIntegral ν (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare f (t₁, t₂))) hνm
          measurableSet_Icc (hc_out f k₂).measurable ⟨_, hM'⟩ hc, mul_div_assoc])
    (fun f α _ k₁ hk₁ k₂ hk₂ ↦ by
      obtain ⟨M, hM0, hM⟩ := hbdd f; have hM' := hbo k₂ f hM0 hM
      have hmS₁ : MeasurableSet (unitSubIcc n k₁) := measurableSet_Icc
      have hmS₂ : MeasurableSet (unitSubIcc n k₂) := measurableSet_Icc
      simp_rw [show ∀ t₁, choquetSetIntegral ν (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare ⇑(f + α • (1 : C(unitInterval × unitInterval, ℝ))) (t₁, t₂)) =
          choquetSetIntegral ν (unitSubIcc n k₂) (fun t₂ ↦ extendUnitSquare f (t₁, t₂)) +
            α * ν (unitSubIcc n k₂) from fun t₁ ↦ by
        rw [show (fun t₂ ↦ extendUnitSquare ⇑(f + α • (1 : C(unitInterval × unitInterval, ℝ)))
            (t₁, t₂)) = fun t₂ ↦ extendUnitSquare f (t₁, t₂) + α from
          funext fun t₂ ↦ by simp [extendUnitSquare_def]]
        exact choquetSetIntegral_add_const hνm hmS₂ (hm_in f t₁) ⟨M, fun t₂ ↦ hM t₁ t₂⟩ α,
        show ∀ t₁ t₂ : ℝ, extendUnitSquare ⇑(1 : C(unitInterval × unitInterval, ℝ))
          (t₁, t₂) = 1 from fun _ _ ↦ rfl]
      rw [choquetSetIntegral_add_const (f := fun t₁ ↦ choquetSetIntegral ν (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare f (t₁, t₂))) hνm hmS₁ (hc_out f k₂).measurable ⟨_, hM'⟩ _,
        choquetSetIntegral_const hνm hmS₂ 1, one_mul,
        choquetSetIntegral_const hνm hmS₁ (ν (unitSubIcc n k₂))]
      field_simp [hpos k₁ hk₁, hpos k₂ hk₂])
    (fun f g hfg _ _ k₂ _ ↦ by
      obtain ⟨Mf, hMf0, hMf⟩ := hbdd f; obtain ⟨Mg, hMg0, hMg⟩ := hbdd g
      exact div_le_div_of_nonneg_right (choquetSetIntegral_mono hνm measurableSet_Icc
        (hc_out f k₂).measurable (hc_out g k₂).measurable ⟨_, hbo k₂ f hMf0 hMf⟩
        ⟨_, hbo k₂ g hMg0 hMg⟩ fun t₁ ↦ choquetSetIntegral_mono hνm measurableSet_Icc
          (hm_in f t₁) (hm_in g t₁) ⟨Mf, fun t₂ ↦ hMf t₁ t₂⟩ ⟨Mg, fun t₂ ↦ hMg t₁ t₂⟩
          fun t₂ ↦ hfg _)
        (mul_nonneg (hνm.nonneg measurableSet_Icc) (hνm.nonneg measurableSet_Icc)))
  refine ⟨⟨⟨fun f g ↦ hsum.1.1.1 f g,
      fun c hc f ↦ ContinuousMap.ext (congrFun (hsum.1.1.2 c hc f))⟩,
    fun f α hα ↦ ContinuousMap.ext (congrFun (hsum.1.2 f α hα))⟩, hsum.2,
    ContinuousMap.ext (bernsteinChoquet2D_one_of_const n hpos
      fun _ _ c ↦ choquetSetIntegral_const hνm measurableSet_Icc c)⟩

private lemma unitSquare_measurable_bdd_ae_eq {f : unitInterval × unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice (unitInterval × unitInterval)
      (volume.comap (Prod.map Subtype.val Subtype.val))) :
    ∃ (M : ℝ) (f' : ℝ × ℝ → ℝ), (∀ p, |f p| ≤ M) ∧ Measurable f' ∧ (∀ q, |f' q| ≤ M) ∧
      extendUnitSquare f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)] f' := by
  rw [mem_boundedAEContinuousSublattice_iff, Function.isBoundedAEContinuous_iff] at hf
  rcases hf with ⟨⟨C, hC⟩, hcont_ae⟩
  let e : unitInterval × unitInterval → ℝ × ℝ := Prod.map Subtype.val Subtype.val
  have he : Topology.IsClosedEmbedding e :=
    isClosed_Icc.isClosedEmbedding_subtypeVal.prodMap isClosed_Icc.isClosedEmbedding_subtypeVal
  have hrange : Set.range e = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext ⟨a, b⟩
    simp only [Set.mem_range, Prod.exists, e, Prod.map_apply, Prod.mk.injEq,
      Subtype.exists, Set.mem_Icc, exists_and_right, exists_eq_right, Set.mem_prod]
    exact ⟨fun ⟨a₁, ha₁, hb, haeq⟩ ↦ ⟨haeq ▸ ha₁, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨a, ha, hb, rfl⟩⟩
  have hcw : ∀ᵐ q ∂(volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)),
      ContinuousWithinAt (extendUnitSquare f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) q := by
    rw [← hrange, ← he.measurableEmbedding.map_comap volume, he.measurableEmbedding.ae_map_iff]
    filter_upwards [hcont_ae] with p hp
    have hnhds : Filter.map e (𝓝 p) = 𝓝[Set.range e] (e p) := by
      simpa only [nhdsWithin_univ, Set.image_univ] using he.isInducing.map_nhdsWithin_eq Set.univ p
    rw [ContinuousWithinAt, ← hnhds, Filter.tendsto_map'_iff, extendUnitSquare_of_mem p.1.2 p.2.2]
    rw [ContinuousAt] at hp
    exact hp.congr fun q ↦ (extendUnitSquare_of_mem (p := e q) q.1.2 q.2.2).symm
  obtain ⟨f', hf'm, hf'b, hf'ae⟩ := exists_measurable_bdd_ae_eq
    (measurableSet_Icc.prod measurableSet_Icc) (le_max_right C 0)
    (fun ⟨t₁, t₂⟩ ⟨ht₁, ht₂⟩ ↦ by
      rw [extendUnitSquare_of_mem ht₁ ht₂]; exact (hC _).trans (le_max_left C 0))
    hcw
  exact ⟨max C 0, f', fun p ↦ (hC p).trans (le_max_left C 0), hf'm, hf'b, hf'ae⟩

private lemma sqrtVolume_unitSubIcc_integral_abs_le (n k₂ : ℕ) {h : ℝ → ℝ → ℝ} {M : ℝ}
    (hhM : ∀ t₁ t₂, |h t₁ t₂| ≤ M) (t₁ : ℝ) :
    |choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂) (h t₁)| ≤
      M * sqrtMeasureCapacity volume (unitSubIcc n k₂) := by
  have hs := unitSubIcc_sandwich n k₂ ⟨M, fun t₂ _ ↦ hhM t₁ t₂⟩
    (fun t₂ _ ↦ (abs_le.mp (hhM t₁ t₂)).1) (fun t₂ _ ↦ (abs_le.mp (hhM t₁ t₂)).2)
  exact abs_le.mpr ⟨by linarith [hs.1], hs.2⟩

private lemma choquetSetIntegral_sqrtVolume_iterated_add_le (n k₁ k₂ : ℕ)
    {f' g' : ℝ × ℝ → ℝ} (hf'm : Measurable f') (hg'm : Measurable g')
    {Mf Mg : ℝ} (hMf0 : 0 ≤ Mf) (hMg0 : 0 ≤ Mg)
    (hf'b : ∀ p, |f' p| ≤ Mf) (hg'b : ∀ p, |g' p| ≤ Mg) :
    choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₁)
        (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
          (fun t₂ ↦ (f' + g') (t₁, t₂))) ≤
      choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₁)
        (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
          (fun t₂ ↦ f' (t₁, t₂))) +
      choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₁)
        (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
          (fun t₂ ↦ g' (t₁, t₂))) := by
  have hmS₁ : MeasurableSet (unitSubIcc n k₁) := measurableSet_Icc
  have hmS₂ : MeasurableSet (unitSubIcc n k₂) := measurableSet_Icc
  have hν₁ :=
    isSubmodularCapacity_sqrtMeasureCapacity_restrict volume (volume_unitSubIcc_ne_top n k₁)
  have hν₂ :=
    isSubmodularCapacity_sqrtMeasureCapacity_restrict volume (volume_unitSubIcc_ne_top n k₂)
  have hm_f := measurable_choquetSetIntegral_sqrtVolume_prod hmS₂
    (volume_unitSubIcc_ne_top n k₂) hf'm hf'b
  have hm_g := measurable_choquetSetIntegral_sqrtVolume_prod hmS₂
    (volume_unitSubIcc_ne_top n k₂) hg'm hg'b
  have hm_fg := measurable_choquetSetIntegral_sqrtVolume_prod hmS₂
    (volume_unitSubIcc_ne_top n k₂) (hf'm.add hg'm)
    (fun p ↦ (abs_add_le _ _).trans (add_le_add (hf'b p) (hg'b p)))
  have hb_f := sqrtVolume_unitSubIcc_integral_abs_le n k₂ (fun t₁ t₂ ↦ hf'b (t₁, t₂))
  have hb_g := sqrtVolume_unitSubIcc_integral_abs_le n k₂ (fun t₁ t₂ ↦ hg'b (t₁, t₂))
  have hb_fg := sqrtVolume_unitSubIcc_integral_abs_le n k₂
    (fun t₁ t₂ ↦ (abs_add_le (f' (t₁, t₂)) (g' (t₁, t₂))).trans
      (add_le_add (hf'b (t₁, t₂)) (hg'b (t₁, t₂))))
  have hM1 : 0 ≤ Mf * sqrtMeasureCapacity volume (unitSubIcc n k₂) :=
    mul_nonneg hMf0 (sqrtVolume_unitSubIcc_pos n k₂).le
  have hM2 : 0 ≤ Mg * sqrtMeasureCapacity volume (unitSubIcc n k₂) :=
    mul_nonneg hMg0 (sqrtVolume_unitSubIcc_pos n k₂).le
  rw [sqrtVolume_cap_restrict_eq hmS₁, sqrtVolume_cap_restrict_eq hmS₁,
    sqrtVolume_cap_restrict_eq hmS₁]
  refine (choquetSetIntegral_mono hν₁.isMonotoneCapacity hmS₁ hm_fg (hm_f.add hm_g)
    ⟨(Mf + Mg) * sqrtMeasureCapacity volume (unitSubIcc n k₂), hb_fg⟩
    ⟨Mf * sqrtMeasureCapacity volume (unitSubIcc n k₂) +
      Mg * sqrtMeasureCapacity volume (unitSubIcc n k₂),
      fun t₁ ↦ (abs_add_le _ _).trans (add_le_add (hb_f t₁) (hb_g t₁))⟩
    fun t₁ ↦ ?_).trans
    (choquetSetIntegral_add_le hν₁ hmS₁ hm_f hm_g
      ⟨Mf * sqrtMeasureCapacity volume (unitSubIcc n k₂), hb_f⟩
      ⟨Mg * sqrtMeasureCapacity volume (unitSubIcc n k₂), hb_g⟩)
  dsimp only [Pi.add_apply]
  rw [sqrtVolume_cap_restrict_eq hmS₂, sqrtVolume_cap_restrict_eq hmS₂,
    sqrtVolume_cap_restrict_eq hmS₂]
  exact choquetSetIntegral_add_le hν₂ hmS₂
    (hf'm.comp (measurable_const.prodMk measurable_id))
    (hg'm.comp (measurable_const.prodMk measurable_id))
    ⟨Mf, fun t₂ ↦ hf'b (t₁, t₂)⟩ ⟨Mg, fun t₂ ↦ hg'b (t₁, t₂)⟩

/-- Weak nonlinearity, monotonicity, and unitality of
`bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n` on `ℛ([0, 1]^2)`. -/
theorem isWeaklyNonlinear_bernsteinKantorovichChoquet2D_sqrtVolume (n : ℕ) :
    IsWeaklyNonlinear (⟨1, continuous_mem_unitSquareAC continuous_const⟩ :
          boundedAEContinuousSublattice (unitInterval × unitInterval)
            (volume.comap (Prod.map Subtype.val Subtype.val)))
        (fun f : boundedAEContinuousSublattice (unitInterval × unitInterval)
            (volume.comap (Prod.map Subtype.val Subtype.val)) ↦
          (⟨bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n f,
            continuous_mem_unitSquareAC (continuous_bernsteinKantorovichChoquet2D _ n f)⟩ :
            boundedAEContinuousSublattice (unitInterval × unitInterval)
              (volume.comap (Prod.map Subtype.val Subtype.val)))) ∧
      Monotone (fun f : boundedAEContinuousSublattice (unitInterval × unitInterval)
          (volume.comap (Prod.map Subtype.val Subtype.val)) ↦
        (⟨bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n f,
          continuous_mem_unitSquareAC (continuous_bernsteinKantorovichChoquet2D _ n f)⟩ :
          boundedAEContinuousSublattice (unitInterval × unitInterval)
            (volume.comap (Prod.map Subtype.val Subtype.val)))) ∧
      IsUnitalOperator (⟨1, continuous_mem_unitSquareAC continuous_const⟩ :
          boundedAEContinuousSublattice (unitInterval × unitInterval)
            (volume.comap (Prod.map Subtype.val Subtype.val)))
        ⟨1, continuous_mem_unitSquareAC continuous_const⟩
        (fun f : boundedAEContinuousSublattice (unitInterval × unitInterval)
            (volume.comap (Prod.map Subtype.val Subtype.val)) ↦
          (⟨bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n f,
            continuous_mem_unitSquareAC (continuous_bernsteinKantorovichChoquet2D _ n f)⟩ :
            boundedAEContinuousSublattice (unitInterval × unitInterval)
              (volume.comap (Prod.map Subtype.val Subtype.val)))) := by
  let μsq : Measure (unitInterval × unitInterval) := volume.comap (Prod.map Subtype.val Subtype.val)
  let u : boundedAEContinuousSublattice (unitInterval × unitInterval) μsq :=
    ⟨1, continuous_mem_unitSquareAC continuous_const⟩
  have hbdd_ext : ∀ f : boundedAEContinuousSublattice (unitInterval × unitInterval) μsq,
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t₁ t₂ : ℝ, |extendUnitSquare f.1 (t₁, t₂)| ≤ M := fun f ↦ by
    obtain ⟨⟨M, hM⟩, _⟩ := (mem_boundedAEContinuousSublattice_iff.mp f.2)
    exact ⟨max M 0, le_max_right _ _, fun _ _ ↦ (hM _).trans (le_max_left _ _)⟩
  have hsum := bernsteinSum2_props n u
    (fun k₁ k₂ (f : boundedAEContinuousSublattice (unitInterval × unitInterval) μsq) ↦
      choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₁)
        (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare f.1 (t₁, t₂))) /
        (sqrtMeasureCapacity volume (unitSubIcc n k₁) *
          sqrtMeasureCapacity volume (unitSubIcc n k₂)))
    (fun f g k₁ hk₁ k₂ hk₂ ↦ by
      obtain ⟨Mf, f', hMf, hf'm, hf'b, hf'ae⟩ := unitSquare_measurable_bdd_ae_eq f.2
      obtain ⟨Mg, g', hMg, hg'm, hg'b, hg'ae⟩ := unitSquare_measurable_bdd_ae_eq g.2
      have hsub : unitSubIcc n k₁ ×ˢ unitSubIcc n k₂ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
        Set.prod_mono (unitSubIcc_subset hk₁) (unitSubIcc_subset hk₂)
      have hmS₁ : MeasurableSet (unitSubIcc n k₁) := measurableSet_Icc
      have hmS₂ : MeasurableSet (unitSubIcc n k₂) := measurableSet_Icc
      have hfg_ae :
          extendUnitSquare (f + g).1 =ᵐ[volume.restrict (unitSubIcc n k₁ ×ˢ unitSubIcc n k₂)]
            (f' + g') := ae_restrict_of_ae_restrict_of_subset hsub (hf'ae.add hg'ae)
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (mul_pos (sqrtVolume_unitSubIcc_pos n k₁)
        (sqrtVolume_unitSubIcc_pos n k₂)).le
      rw [choquetSetIntegral_sqrtVolume_iterated_congr_ae hmS₁ hmS₂ hfg_ae,
        choquetSetIntegral_sqrtVolume_iterated_congr_ae hmS₁ hmS₂
          (ae_restrict_of_ae_restrict_of_subset hsub hf'ae),
        choquetSetIntegral_sqrtVolume_iterated_congr_ae hmS₁ hmS₂
          (ae_restrict_of_ae_restrict_of_subset hsub hg'ae)]
      exact choquetSetIntegral_sqrtVolume_iterated_add_le n k₁ k₂ hf'm hg'm
        ((abs_nonneg _).trans (hMf (0, 0))) ((abs_nonneg _).trans (hMg (0, 0))) hf'b hg'b)
    (fun c hc f k₁ _ k₂ _ ↦ by
      obtain ⟨M, _, hM⟩ := hbdd_ext f
      simp_rw [show ∀ t₁, choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare (c • f).1 (t₁, t₂)) =
          c * choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
            (fun t₂ ↦ extendUnitSquare f.1 (t₁, t₂)) from fun t₁ ↦
        choquetSetIntegral_sqrtVolume_smul_of_nonneg_on (volume_unitSubIcc_ne_top n k₂)
          ⟨M, fun t₂ _ ↦ hM t₁ t₂⟩ hc]
      rw [choquetSetIntegral_sqrtVolume_smul_of_nonneg_on (volume_unitSubIcc_ne_top n k₁)
        ⟨_, fun t₁ _ ↦ sqrtVolume_unitSubIcc_integral_abs_le n k₂ hM t₁⟩ hc, mul_div_assoc])
    (fun f α _ k₁ _ k₂ _ ↦ by
      obtain ⟨M, _, hM⟩ := hbdd_ext f
      simp_rw [show ∀ t₁, choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare (f + α • u).1 (t₁, t₂)) =
          choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
            (fun t₂ ↦ extendUnitSquare f.1 (t₁, t₂)) +
            α * sqrtMeasureCapacity volume (unitSubIcc n k₂) from fun t₁ ↦ by
        rw [show (fun t₂ ↦ extendUnitSquare (f + α • u).1 (t₁, t₂)) =
            fun t₂ ↦ extendUnitSquare f.1 (t₁, t₂) + α from
          funext fun t₂ ↦ by simp [u, extendUnitSquare_def]]
        exact choquetSetIntegral_sqrtVolume_add_const_on (volume_unitSubIcc_ne_top n k₂)
          ⟨M, fun t₂ _ ↦ hM t₁ t₂⟩ α,
        show ∀ t₁ t₂ : ℝ, extendUnitSquare u.1 (t₁, t₂) = 1 from fun _ _ ↦ rfl]
      rw [choquetSetIntegral_sqrtVolume_add_const_on (volume_unitSubIcc_ne_top n k₁)
          ⟨_, fun t₁ _ ↦ sqrtVolume_unitSubIcc_integral_abs_le n k₂ hM t₁⟩ _,
        unitSubIcc_const_sqrt n k₂ 1, one_mul, unitSubIcc_const_sqrt n k₁ _]
      field_simp [(sqrtVolume_unitSubIcc_pos n k₁).ne', (sqrtVolume_unitSubIcc_pos n k₂).ne'])
    (fun f g hfg k₁ _ k₂ _ ↦ by
      obtain ⟨Mf, _, hMf⟩ := hbdd_ext f; obtain ⟨Mg, _, hMg⟩ := hbdd_ext g
      exact div_le_div_of_nonneg_right (choquetSetIntegral_sqrtVolume_mono_on
        (volume_unitSubIcc_ne_top n k₁)
        ⟨_, fun t₁ _ ↦ sqrtVolume_unitSubIcc_integral_abs_le n k₂ hMf t₁⟩
        ⟨_, fun t₁ _ ↦ sqrtVolume_unitSubIcc_integral_abs_le n k₂ hMg t₁⟩ fun t₁ _ ↦
          choquetSetIntegral_sqrtVolume_mono_on (volume_unitSubIcc_ne_top n k₂)
            ⟨Mf, fun t₂ _ ↦ hMf t₁ t₂⟩ ⟨Mg, fun t₂ _ ↦ hMg t₁ t₂⟩ fun _ _ ↦ hfg _)
        (mul_pos (sqrtVolume_unitSubIcc_pos n k₁) (sqrtVolume_unitSubIcc_pos n k₂)).le)
  refine ⟨⟨⟨fun f g ↦ hsum.1.1.1 f g, fun c hc f ↦ Subtype.ext (hsum.1.1.2 c hc f)⟩,
    fun f α hα ↦ Subtype.ext (hsum.1.2 f α hα)⟩, fun _ _ hfg x ↦ hsum.2 hfg x, ?_⟩
  rw [isUnitalOperator_iff]
  ext x
  exact bernsteinChoquet2D_one_of_const n (fun k _ ↦ (sqrtVolume_unitSubIcc_pos n k).ne')
    (fun k _ c ↦ unitSubIcc_const_sqrt n k c) x

private lemma choquet2D_sqrtVolume_reduce_fst (n : ℕ) (x : unitInterval × unitInterval)
    (g : unitInterval → ℝ) (hg_bdd : ∀ t : unitInterval, |g t| ≤ 1) :
    bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n (fun p ↦ g p.1) x =
      bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n g x.1 := by
  have hs_pos := sqrtVolume_unitSubIcc_pos n
  rw [bernsteinKantorovichChoquet2D_def, bernsteinKantorovichChoquet1D_def]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  have hterm : ∀ k₂ ∈ Finset.range (n + 1), bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 *
      (choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₁)
        (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare (fun p ↦ g p.1) (t₁, t₂))) /
        (sqrtMeasureCapacity volume (unitSubIcc n k₁) *
          sqrtMeasureCapacity volume (unitSubIcc n k₂))) =
      bernsteinWeight n k₂ x.2 * (bernsteinWeight n k₁ x.1 *
        (choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₁) (extendUnitInterval g) /
          sqrtMeasureCapacity volume (unitSubIcc n k₁))) := fun k₂ _ ↦ by
    simp_rw [show ∀ t₁, choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
        (fun t₂ ↦ extendUnitSquare (fun p ↦ g p.1) (t₁, t₂)) =
        sqrtMeasureCapacity volume (unitSubIcc n k₂) * extendUnitInterval g t₁ from fun t₁ ↦ by
      rw [show (fun t₂ ↦ extendUnitSquare (fun p ↦ g p.1) (t₁, t₂)) =
          fun _ ↦ extendUnitInterval g t₁ from rfl, unitSubIcc_const_sqrt, mul_comm]]
    rw [choquetSetIntegral_sqrtVolume_smul_of_nonneg_on (f := extendUnitInterval g)
        (volume_unitSubIcc_ne_top n k₁) ⟨1, fun _ _ ↦ hg_bdd _⟩ (hs_pos k₂).le,
      mul_comm (sqrtMeasureCapacity volume (unitSubIcc n k₂)) _,
      mul_div_mul_right _ _ (hs_pos k₂).ne']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_bernsteinWeight, one_mul]

private lemma choquet2D_sqrtVolume_reduce_snd (n : ℕ) (x : unitInterval × unitInterval)
    (g : unitInterval → ℝ) :
    bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n (fun p ↦ g p.2) x =
      bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n g x.2 := by
  have hs_pos := sqrtVolume_unitSubIcc_pos n
  rw [bernsteinKantorovichChoquet2D_def, bernsteinKantorovichChoquet1D_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  have hterm : ∀ k₁ ∈ Finset.range (n + 1), bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 *
      (choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₁)
        (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
          (fun t₂ ↦ extendUnitSquare (fun p ↦ g p.2) (t₁, t₂))) /
        (sqrtMeasureCapacity volume (unitSubIcc n k₁) *
          sqrtMeasureCapacity volume (unitSubIcc n k₂))) =
      bernsteinWeight n k₁ x.1 * (bernsteinWeight n k₂ x.2 *
        (choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂) (extendUnitInterval g) /
          sqrtMeasureCapacity volume (unitSubIcc n k₂))) := fun k₁ _ ↦ by
    simp_rw [show ∀ t₁ : ℝ, (fun t₂ ↦ extendUnitSquare (fun p ↦ g p.2) (t₁, t₂)) =
        extendUnitInterval g from fun _ ↦ rfl, unitSubIcc_const_sqrt]
    rw [mul_comm (sqrtMeasureCapacity volume (unitSubIcc n k₁)) _,
      mul_div_mul_right _ _ (hs_pos k₁).ne']; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_bernsteinWeight, one_mul]

/-- Uniform convergence bounds of `bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n`
on `{1, ±pr_1, ±pr_2, pr_1^2 + pr_2^2}`. -/
theorem bernsteinKantorovichChoquet2D_sqrtVolume_test_bounds (n : ℕ)
    (x : unitInterval × unitInterval) :
    bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n 1 x = 1 ∧
      |bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n (fun p ↦ (p.1 : ℝ)) x -
          (x.1 : ℝ)| ≤ 1 / ((n : ℝ) + 1) ∧
      |bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n (fun p ↦ -(p.1 : ℝ)) x -
          (-(x.1 : ℝ))| ≤ 1 / ((n : ℝ) + 1) ∧
      |bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n (fun p ↦ (p.2 : ℝ)) x -
          (x.2 : ℝ)| ≤ 1 / ((n : ℝ) + 1) ∧
      |bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n (fun p ↦ -(p.2 : ℝ)) x -
          (-(x.2 : ℝ))| ≤ 1 / ((n : ℝ) + 1) ∧
      |bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n
          (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) x - ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)| ≤
        2 * (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 := by
  have hs_pos := sqrtVolume_unitSubIcc_pos n
  have h1 : bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n 1 x = 1 :=
    congrFun (congrArg Subtype.val
      (isWeaklyNonlinear_bernsteinKantorovichChoquet2D_sqrtVolume n).2.2) x
  have hpr1 := choquet2D_sqrtVolume_reduce_fst n x (fun t ↦ (t : ℝ))
    (fun t ↦ abs_le.mpr ⟨by linarith [t.2.1], t.2.2⟩)
  have hnpr1 := choquet2D_sqrtVolume_reduce_fst n x (fun t ↦ -(t : ℝ))
    (fun t ↦ abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩)
  have hpr2 := choquet2D_sqrtVolume_reduce_snd n x (fun t ↦ (t : ℝ))
  have hnpr2 := choquet2D_sqrtVolume_reduce_snd n x (fun t ↦ -(t : ℝ))
  have hsq : |bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n
      (fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) x - ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)| ≤
      2 * (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 := by
    let g : unitInterval × unitInterval → ℝ := fun p ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2
    have hgb : ∀ t₁ t₂ : ℝ, |extendUnitSquare g (t₁, t₂)| ≤ 2 := fun t₁ t₂ ↦ by
      let p₁ := Set.projIcc (0 : ℝ) 1 zero_le_one t₁
      let p₂ := Set.projIcc (0 : ℝ) 1 zero_le_one t₂
      change |(p₁ : ℝ) ^ 2 + (p₂ : ℝ) ^ 2| ≤ 2; rw [abs_of_nonneg (by positivity)]
      linarith [pow_le_one₀ (n := 2) p₁.2.1 p₁.2.2, pow_le_one₀ (n := 2) p₂.2.1 p₂.2.2]
    have hbd_cell : ∀ k₁ ≤ n, ∀ k₂ ≤ n,
        ((k₁ : ℝ) / ((n : ℝ) + 1)) ^ 2 + ((k₂ : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤
          choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₁)
            (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
              (fun t₂ ↦ extendUnitSquare g (t₁, t₂))) /
            (sqrtMeasureCapacity volume (unitSubIcc n k₁) *
              sqrtMeasureCapacity volume (unitSubIcc n k₂)) ∧
        choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₁)
            (fun t₁ ↦ choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k₂)
              (fun t₂ ↦ extendUnitSquare g (t₁, t₂))) /
            (sqrtMeasureCapacity volume (unitSubIcc n k₁) *
              sqrtMeasureCapacity volume (unitSubIcc n k₂)) ≤
          (((k₁ : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 + (((k₂ : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 := by
      intro k₁ hk₁ k₂ hk₂
      let s₁ := sqrtMeasureCapacity volume (unitSubIcc n k₁)
      let s₂ := sqrtMeasureCapacity volume (unitSubIcc n k₂)
      let lo := ((k₁ : ℝ) / ((n : ℝ) + 1)) ^ 2 + ((k₂ : ℝ) / ((n : ℝ) + 1)) ^ 2
      let hi := (((k₁ : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 + (((k₂ : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2
      have hin := fun t₁ ↦ unitSubIcc_sandwich n k₂ ⟨2, fun t₂ _ ↦ hgb t₁ t₂⟩
        (fun t₂ _ ↦ (abs_le.mp (hgb t₁ t₂)).1) (fun t₂ _ ↦ (abs_le.mp (hgb t₁ t₂)).2)
      have hcell : ∀ t₁ ∈ unitSubIcc n k₁, ∀ t₂ ∈ unitSubIcc n k₂,
          lo ≤ extendUnitSquare g (t₁, t₂) ∧ extendUnitSquare g (t₁, t₂) ≤ hi :=
        fun t₁ ht₁ t₂ ht₂ ↦ by
          rw [extendUnitSquare_of_mem (unitSubIcc_subset hk₁ ht₁) (unitSubIcc_subset hk₂ ht₂)]
          exact ⟨add_le_add (pow_le_pow_left₀ (by positivity) ht₁.1 2)
              (pow_le_pow_left₀ (by positivity) ht₂.1 2),
            add_le_add (pow_le_pow_left₀ (unitSubIcc_subset hk₁ ht₁).1 ht₁.2 2)
              (pow_le_pow_left₀ (unitSubIcc_subset hk₂ ht₂).1 ht₂.2 2)⟩
      have hout := unitSubIcc_sandwich n k₁
        ⟨2 * s₂, fun t₁ _ ↦ abs_le.mpr ⟨by linarith [(hin t₁).1], (hin t₁).2⟩⟩
        (fun t₁ ht₁ ↦ (unitSubIcc_sandwich n k₂ ⟨2, fun t₂ _ ↦ hgb t₁ t₂⟩
          (fun t₂ ht₂ ↦ (hcell t₁ ht₁ t₂ ht₂).1) (fun t₂ ht₂ ↦ (hcell t₁ ht₁ t₂ ht₂).2)).1)
        (fun t₁ ht₁ ↦ (unitSubIcc_sandwich n k₂ ⟨2, fun t₂ _ ↦ hgb t₁ t₂⟩
          (fun t₂ ht₂ ↦ (hcell t₁ ht₁ t₂ ht₂).1) (fun t₂ ht₂ ↦ (hcell t₁ ht₁ t₂ ht₂).2)).2)
      have hs12 : 0 < s₁ * s₂ := mul_pos (hs_pos k₁) (hs_pos k₂)
      exact ⟨(le_div_iff₀ hs12).mpr
          (by linarith [hout.1, show lo * s₂ * s₁ = lo * (s₁ * s₂) by ring]),
        (div_le_iff₀ hs12).mpr
          (by linarith [hout.2, show hi * s₂ * s₁ = hi * (s₁ * s₂) by ring])⟩
    have hsplit_sum : ∀ φ ψ : ℕ → ℝ,
        ∑ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1),
          bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 * (φ k₁ + ψ k₂) =
        (∑ k₁ ∈ Finset.range (n + 1), bernsteinWeight n k₁ x.1 * φ k₁) +
          ∑ k₂ ∈ Finset.range (n + 1), bernsteinWeight n k₂ x.2 * ψ k₂ := fun φ ψ ↦ by
      have h1_eq : ∀ k₁ ∈ Finset.range (n + 1), ∑ k₂ ∈ Finset.range (n + 1),
          bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 * (φ k₁ + ψ k₂) =
          bernsteinWeight n k₁ x.1 * φ k₁ + bernsteinWeight n k₁ x.1 *
            ∑ k₂ ∈ Finset.range (n + 1), bernsteinWeight n k₂ x.2 * ψ k₂ := fun k₁ _ ↦ by
          simp_rw [show ∀ k₂, bernsteinWeight n k₁ x.1 * bernsteinWeight n k₂ x.2 * (φ k₁ + ψ k₂) =
              (bernsteinWeight n k₁ x.1 * φ k₁) * bernsteinWeight n k₂ x.2 +
                bernsteinWeight n k₁ x.1 * (bernsteinWeight n k₂ x.2 * ψ k₂) from fun _ ↦ by ring,
            Finset.sum_add_distrib, ← Finset.mul_sum, sum_bernsteinWeight, mul_one]
      rw [Finset.sum_congr rfl h1_eq, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_bernsteinWeight, one_mul]
    have hlo_le : (∑ k₁ ∈ Finset.range (n + 1), bernsteinWeight n k₁ x.1 *
          ((k₁ : ℝ) / ((n : ℝ) + 1)) ^ 2) +
        (∑ k₂ ∈ Finset.range (n + 1), bernsteinWeight n k₂ x.2 *
          ((k₂ : ℝ) / ((n : ℝ) + 1)) ^ 2) ≤ bernsteinKantorovichChoquet2D
          (sqrtMeasureCapacity volume) n g x := by
      rw [← hsplit_sum, bernsteinKantorovichChoquet2D_def]
      exact Finset.sum_le_sum fun k₁ hk₁ ↦ Finset.sum_le_sum fun k₂ hk₂ ↦
        mul_le_mul_of_nonneg_left (hbd_cell k₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁))
          k₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))).1
          (mul_nonneg (bernsteinWeight_nonneg x.1.2.1 x.1.2.2)
            (bernsteinWeight_nonneg x.2.2.1 x.2.2.2))
    have hhi_le : bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n g x ≤
        (∑ k₁ ∈ Finset.range (n + 1), bernsteinWeight n k₁ x.1 *
          (((k₁ : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2) +
        (∑ k₂ ∈ Finset.range (n + 1), bernsteinWeight n k₂ x.2 *
          (((k₂ : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2) := by
      rw [← hsplit_sum, bernsteinKantorovichChoquet2D_def]
      exact Finset.sum_le_sum fun k₁ hk₁ ↦ Finset.sum_le_sum fun k₂ hk₂ ↦
        mul_le_mul_of_nonneg_left (hbd_cell k₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁))
          k₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))).2
          (mul_nonneg (bernsteinWeight_nonneg x.1.2.1 x.1.2.2)
            (bernsteinWeight_nonneg x.2.2.1 x.2.2.2))
    rw [show 2 * (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 =
        (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 + (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 by ring]
    exact abs_le.mpr ⟨by linarith [(bernstein_subIcc_sq_sum_bounds n x.1).1,
        (bernstein_subIcc_sq_sum_bounds n x.2).1],
      by linarith [(bernstein_subIcc_sq_sum_bounds n x.1).2,
        (bernstein_subIcc_sq_sum_bounds n x.2).2]⟩
  exact ⟨h1, hpr1 ▸ (bernsteinKantorovichChoquet1D_sqrtVolume_test_bounds n x.1).2.2.1,
    hnpr1 ▸ (bernsteinKantorovichChoquet1D_sqrtVolume_test_bounds n x.1).2.2.2.2.1,
    hpr2 ▸ (bernsteinKantorovichChoquet1D_sqrtVolume_test_bounds n x.2).2.2.1,
    hnpr2 ▸ (bernsteinKantorovichChoquet1D_sqrtVolume_test_bounds n x.2).2.2.2.2.1, hsq⟩

private abbrev unitBox2Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  BoxIntegral.euclidBoxSet (BoxIntegral.unitBox 2)

private lemma measurableSet_unitBox2Set : MeasurableSet unitBox2Set :=
  (BoxIntegral.unitBox 2).measurableSet_Icc.preimage (PiLp.continuous_ofLp 2 _).measurable

private noncomputable def unitBox2Sublattice : VectorSublattice (unitBox2Set → ℝ) :=
  BoxIntegral.euclidRiemannSublattice (BoxIntegral.unitBox 2)

private def euclid2EquivUnitSquare : unitInterval × unitInterval ≃ₜ unitBox2Set where
  toFun p := ⟨WithLp.toLp 2 ![((p.1 : ℝ)), ((p.2 : ℝ))], by
    rw [BoxIntegral.mem_euclidBoxSet_iff, BoxIntegral.mem_Icc_unitBox]
    intro i; fin_cases i <;> simp [p.1.2, p.2.2]⟩
  invFun y :=
    (⟨y.1.ofLp 0, (BoxIntegral.mem_Icc_unitBox.mp (BoxIntegral.mem_euclidBoxSet_iff.mp y.2)) 0⟩,
     ⟨y.1.ofLp 1, (BoxIntegral.mem_Icc_unitBox.mp (BoxIntegral.mem_euclidBoxSet_iff.mp y.2)) 1⟩)
  left_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv y := Subtype.ext (WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i <;> rfl))
  continuous_toFun := ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_subtype_val.comp continuous_fst
    · exact continuous_subtype_val.comp continuous_snd)).subtype_mk fun p ↦ by
      rw [BoxIntegral.mem_euclidBoxSet_iff, BoxIntegral.mem_Icc_unitBox]
      intro i; fin_cases i <;> simp [p.1.2, p.2.2]
  continuous_invFun := Continuous.prodMk
    (((continuous_apply 0).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).subtype_mk _)
    (((continuous_apply 1).comp
      ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).subtype_mk _)

private lemma comap_withLp_ofLp_volume :
    Measure.comap (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) volume = volume := by
  have hemb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) :=
    ⟨WithLp.ofLp_injective 2, (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable,
      fun s hs ↦ by
        have himg : (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) '' s =
            (WithLp.toLp 2) ⁻¹' s := by
          ext v; exact ⟨fun ⟨x, hx, hxv⟩ ↦ by subst hxv; exact hx,
            fun hv ↦ ⟨WithLp.toLp 2 v, hv, rfl⟩⟩
        rw [himg]; exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable hs⟩
  ext s hs
  rw [hemb.comap_apply, ← (PiLp.volume_preserving_ofLp (Fin 2)).map_eq,
    Measure.map_apply (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
      (hemb.measurableSet_image.mpr hs),
    Set.preimage_image_eq _ (WithLp.ofLp_injective 2)]

private lemma comap_withLp_toLp_volume :
    Measure.comap (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) volume = volume := by
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    ⟨WithLp.toLp_injective 2, (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable,
      fun s hs ↦ by
        have himg : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) '' s =
            WithLp.ofLp ⁻¹' s := by
          ext x; exact ⟨fun ⟨v, hv, hvx⟩ ↦ by subst hvx; exact hv,
            fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
        rw [himg]; exact (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable hs⟩
  ext s hs
  rw [hemb.comap_apply, ← (PiLp.volume_preserving_toLp (Fin 2)).map_eq,
    Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
      (hemb.measurableSet_image.mpr hs),
    Set.preimage_image_eq _ (WithLp.toLp_injective 2)]

private lemma comap_finTwoArrow_volume :
    Measure.comap (MeasurableEquiv.finTwoArrow (α := ℝ)) volume = volume := by
  ext s hs
  rw [(MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding.comap_apply,
    ← (volume_preserving_finTwoArrow ℝ).map_eq,
    Measure.map_apply (MeasurableEquiv.finTwoArrow (α := ℝ)).measurable
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding.measurableSet_image.mpr hs),
    Set.preimage_image_eq _ (MeasurableEquiv.finTwoArrow (α := ℝ)).injective]

private lemma comap_finTwoArrow_symm_volume :
    Measure.comap (MeasurableEquiv.finTwoArrow (α := ℝ)).symm volume = volume := by
  ext s hs
  rw [(MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding.comap_apply,
    ← (volume_preserving_finTwoArrow ℝ).symm.map_eq,
    Measure.map_apply (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable
      ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding.measurableSet_image.mpr hs),
    Set.preimage_image_eq _ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.injective]

private lemma map_euclid2EquivUnitSquare_volume :
    Measure.map euclid2EquivUnitSquare
      (volume.comap (Prod.map (Subtype.val : unitInterval → ℝ) (Subtype.val : unitInterval → ℝ))) =
      volume.comap (Subtype.val : unitBox2Set → EuclideanSpace ℝ (Fin 2)) := by
  have hprod_meas : MeasurableEmbedding
      (Prod.map (Subtype.val : unitInterval → ℝ) (Subtype.val : unitInterval → ℝ)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  have htoLp_emb : MeasurableEmbedding (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    ⟨WithLp.toLp_injective 2, (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable,
      fun s hs ↦ by
        have himg : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) '' s =
            WithLp.ofLp ⁻¹' s := by
          ext x; exact ⟨fun ⟨v, hv, hvx⟩ ↦ by subst hvx; exact hv,
            fun hx ↦ ⟨x.ofLp, hx, rfl⟩⟩
        rw [himg]; exact (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable hs⟩
  have hcomap : Measure.comap
      (Subtype.val ∘ euclid2EquivUnitSquare :
        unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2)) volume =
      volume.comap
        (Prod.map (Subtype.val : unitInterval → ℝ) (Subtype.val : unitInterval → ℝ)) := by
    have hcomp_eq :
        (Subtype.val ∘ euclid2EquivUnitSquare :
          unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2)) =
        ((WithLp.toLp 2) ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) ∘
          Prod.map (Subtype.val : unitInterval → ℝ) (Subtype.val : unitInterval → ℝ) := by
      ext p i; fin_cases i <;> simp [euclid2EquivUnitSquare, MeasurableEquiv.finTwoArrow]
    rw [hcomp_eq,
      ← Measure.comap_comap (fun _ hs ↦ hprod_meas.measurableSet_image.mpr hs)
        ((WithLp.toLp_injective 2).comp
          (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.injective)
        (fun _ hs ↦ by
          rw [Set.image_comp]
          exact htoLp_emb.measurableSet_image.mpr
            ((MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding.measurableSet_image.mpr
              hs)),
      ← Measure.comap_comap
        (fun _ hs ↦
          (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurableEmbedding.measurableSet_image.mpr
            hs)
        (WithLp.toLp_injective 2)
        (fun _ hs ↦ htoLp_emb.measurableSet_image.mpr hs),
      comap_withLp_toLp_volume, comap_finTwoArrow_symm_volume]
  rw [← hcomap, ← Measure.comap_comap
    (fun _ hs ↦ euclid2EquivUnitSquare.measurableEmbedding.measurableSet_image.mpr hs)
    Subtype.val_injective
    (fun _ hs ↦
      (MeasurableEmbedding.subtype_coe measurableSet_unitBox2Set).measurableSet_image.mpr hs),
    euclid2EquivUnitSquare.measurableEmbedding.map_comap,
    Set.range_eq_univ.mpr euclid2EquivUnitSquare.surjective, Measure.restrict_univ]

private lemma map_euclid2EquivUnitSquare_symm_volume :
    Measure.map euclid2EquivUnitSquare.symm
      (volume.comap (Subtype.val : unitBox2Set → EuclideanSpace ℝ (Fin 2))) =
      volume.comap
        (Prod.map (Subtype.val : unitInterval → ℝ) (Subtype.val : unitInterval → ℝ)) := by
  have hprod_meas : MeasurableEmbedding
      (Prod.map (Subtype.val : unitInterval → ℝ) (Subtype.val : unitInterval → ℝ)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  have hofLp_emb : MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) :=
    ⟨WithLp.ofLp_injective 2, (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable,
      fun s hs ↦ by
        have himg : (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) '' s =
            (WithLp.toLp 2) ⁻¹' s := by
          ext v; exact ⟨fun ⟨x, hx, hxv⟩ ↦ by subst hxv; exact hx,
            fun hv ↦ ⟨WithLp.toLp 2 v, hv, rfl⟩⟩
        rw [himg]; exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable hs⟩
  have hcomap : Measure.comap
      (Prod.map Subtype.val Subtype.val ∘ euclid2EquivUnitSquare.symm :
        unitBox2Set → ℝ × ℝ) volume =
      volume.comap (Subtype.val : unitBox2Set → EuclideanSpace ℝ (Fin 2)) := by
    have hcomp_eq :
        (Prod.map Subtype.val Subtype.val ∘ euclid2EquivUnitSquare.symm : unitBox2Set → ℝ × ℝ) =
        ((MeasurableEquiv.finTwoArrow (α := ℝ)) ∘ WithLp.ofLp) ∘
          (Subtype.val : unitBox2Set → EuclideanSpace ℝ (Fin 2)) := by
      ext y <;> simp [euclid2EquivUnitSquare, MeasurableEquiv.finTwoArrow]
    rw [hcomp_eq,
      ← Measure.comap_comap
        (fun _ hs ↦
          (MeasurableEmbedding.subtype_coe measurableSet_unitBox2Set).measurableSet_image.mpr hs)
        ((MeasurableEquiv.finTwoArrow (α := ℝ)).injective.comp (WithLp.ofLp_injective 2))
        (fun _ hs ↦ by
          rw [Set.image_comp]
          exact (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding.measurableSet_image.mpr
            (hofLp_emb.measurableSet_image.mpr hs)),
      ← Measure.comap_comap (fun _ hs ↦ hofLp_emb.measurableSet_image.mpr hs)
        (MeasurableEquiv.finTwoArrow (α := ℝ)).injective
        (fun _ hs ↦
          (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding.measurableSet_image.mpr hs),
      comap_finTwoArrow_volume, comap_withLp_ofLp_volume]
  rw [← hcomap, ← Measure.comap_comap
    (fun _ hs ↦ euclid2EquivUnitSquare.symm.measurableEmbedding.measurableSet_image.mpr hs)
    hprod_meas.injective
    (fun _ hs ↦ hprod_meas.measurableSet_image.mpr hs),
    euclid2EquivUnitSquare.symm.measurableEmbedding.map_comap,
    Set.range_eq_univ.mpr euclid2EquivUnitSquare.symm.surjective, Measure.restrict_univ]

private lemma mem_unitSquareAC_of_euclidRiemann (g : unitBox2Sublattice) :
    (fun p : unitInterval × unitInterval ↦ g.1 (euclid2EquivUnitSquare p)) ∈
      boundedAEContinuousSublattice (unitInterval × unitInterval)
        (volume.comap (Prod.map Subtype.val Subtype.val)) := by
  obtain ⟨⟨B, hB⟩, hgae⟩ :=
    BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous.mp g.2
  change ∀ᵐ y ∂(volume.comap (Subtype.val : unitBox2Set → EuclideanSpace ℝ (Fin 2))),
    ContinuousAt g.1 y at hgae
  refine ⟨⟨B, fun p ↦ hB _⟩, ?_⟩
  rw [← map_euclid2EquivUnitSquare_volume,
    euclid2EquivUnitSquare.isClosedEmbedding.measurableEmbedding.ae_map_iff] at hgae
  filter_upwards [hgae] with p hp; exact hp.comp euclid2EquivUnitSquare.continuous.continuousAt

private lemma mem_euclidRiemann_of_unitSquareAC {h : unitInterval × unitInterval → ℝ}
    (hh : h ∈ boundedAEContinuousSublattice (unitInterval × unitInterval)
      (volume.comap (Prod.map Subtype.val Subtype.val))) :
    (fun y : unitBox2Set ↦ h (euclid2EquivUnitSquare.symm y)) ∈ unitBox2Sublattice := by
  dsimp only [unitBox2Sublattice]
  rw [BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous]
  obtain ⟨⟨B, hB⟩, hhae⟩ := mem_boundedAEContinuousSublattice_iff.mp hh
  change ∀ᵐ p ∂(volume.comap
    (Prod.map (Subtype.val : unitInterval → ℝ) (Subtype.val : unitInterval → ℝ))),
    ContinuousAt h p at hhae
  refine ⟨⟨B, fun y ↦ hB _⟩, ?_⟩
  rw [← map_euclid2EquivUnitSquare_symm_volume,
    euclid2EquivUnitSquare.symm.isClosedEmbedding.measurableEmbedding.ae_map_iff] at hhae
  filter_upwards [hhae] with y hy; exact hy.comp euclid2EquivUnitSquare.symm.continuous.continuousAt

private noncomputable def pullBackUnitSquareOp
    (S : (unitInterval × unitInterval → ℝ) → (unitInterval × unitInterval → ℝ))
    (hS : ∀ {f : unitInterval × unitInterval → ℝ},
      f ∈ boundedAEContinuousSublattice (unitInterval × unitInterval)
        (volume.comap (Prod.map Subtype.val Subtype.val)) →
      S f ∈ boundedAEContinuousSublattice (unitInterval × unitInterval)
        (volume.comap (Prod.map Subtype.val Subtype.val)))
    (g : unitBox2Sublattice) : unitBox2Sublattice :=
  ⟨fun y ↦ S (fun p ↦ g.1 (euclid2EquivUnitSquare p)) (euclid2EquivUnitSquare.symm y),
    mem_euclidRiemann_of_unitSquareAC (hS (mem_unitSquareAC_of_euclidRiemann g))⟩

private noncomputable def pulledBernsteinChoquet2D (n : ℕ) :
    unitBox2Sublattice → unitBox2Sublattice :=
  pullBackUnitSquareOp (bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n)
    (fun {_} _ ↦ continuous_mem_unitSquareAC (continuous_bernsteinKantorovichChoquet2D _ n _))

private lemma isWeaklyNonlinear_pulledBernsteinChoquet2D (n : ℕ) :
    IsWeaklyNonlinear (⟨1, one_mem_euclidRiemannSublattice _⟩ : unitBox2Sublattice)
      (pulledBernsteinChoquet2D n) := by
  have hwnl := isWeaklyNonlinear_bernsteinKantorovichChoquet2D_sqrtVolume n
  refine ⟨⟨fun g₁ g₂ y ↦
      hwnl.1.1.1 ⟨_, mem_unitSquareAC_of_euclidRiemann g₁⟩
        ⟨_, mem_unitSquareAC_of_euclidRiemann g₂⟩ _,
    fun c hc g ↦ Subtype.ext (funext fun y ↦
      congrFun (congrArg Subtype.val (hwnl.1.1.2 c hc
        ⟨_, mem_unitSquareAC_of_euclidRiemann g⟩)) _)⟩,
    fun g α hα ↦ Subtype.ext (funext fun y ↦
      congrFun (congrArg Subtype.val (hwnl.1.2
        ⟨_, mem_unitSquareAC_of_euclidRiemann g⟩ α hα)) _)⟩

private lemma monotone_pulledBernsteinChoquet2D (n : ℕ) :
    Monotone (pulledBernsteinChoquet2D n) := by
  have hmono := (isWeaklyNonlinear_bernsteinKantorovichChoquet2D_sqrtVolume n).2.1
  exact fun g₁ g₂ hle y ↦ hmono
    (a := ⟨_, mem_unitSquareAC_of_euclidRiemann g₁⟩)
    (b := ⟨_, mem_unitSquareAC_of_euclidRiemann g₂⟩)
    (fun p ↦ hle (euclid2EquivUnitSquare p)) _

private lemma tendsto_pulledBernsteinChoquet2D_testSet (x : unitInterval × unitInterval)
    (h : unitBox2Sublattice) (hh : EuclideanSpace.MemKorovkinTestSet unitBox2Set h.1) :
    Tendsto (fun n ↦ (pulledBernsteinChoquet2D n h).1 (euclid2EquivUnitSquare x))
      atTop (𝓝 (h.1 (euclid2EquivUnitSquare x))) := by
  let e := euclid2EquivUnitSquare
  have hbnd_all := bernsteinKantorovichChoquet2D_sqrtVolume_test_bounds
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    hinv.congr fun _ ↦ (one_div _).symm
  have hsq_lim : Tendsto (fun n : ℕ ↦ 2 * (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ, 2 * (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 =
        12 * ((n : ℝ) + 1)⁻¹ - 8 * (((n : ℝ) + 1)⁻¹) ^ 2 := fun n ↦ by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]; ring
    have h0 : (12 : ℝ) * 0 - 8 * 0 ^ 2 = 0 := by norm_num
    exact ((h0 ▸ (hinv.const_mul 12).sub ((hinv.pow 2).const_mul 8))).congr fun n ↦ (hrew n).symm
  rcases hh with hh | ⟨k, hh⟩ | ⟨k, hh⟩ | hh
  · have heq : (fun p ↦ h.1 (e p)) = (1 : unitInterval × unitInterval → ℝ) :=
      funext fun p ↦ by rw [hh]; rfl
    have hval : h.1 (e x) = 1 := by rw [hh]; rfl
    rw [hval]
    exact (tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ by
      dsimp only [pulledBernsteinChoquet2D, pullBackUnitSquareOp]
      rw [e.symm_apply_apply, heq, (hbnd_all n x).1]
  · fin_cases k
    · have heq : (fun p ↦ h.1 (e p)) = fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) :=
        funext fun p ↦ by rw [hh]; rfl
      have hval : h.1 (e x) = (x.1 : ℝ) := by rw [hh]; rfl
      rw [hval]
      exact (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hbnd_all n x).2.1) h1_lim)).congr fun n ↦ by
        dsimp only [pulledBernsteinChoquet2D, pullBackUnitSquareOp]; rw [e.symm_apply_apply, heq]
    · have heq : (fun p ↦ h.1 (e p)) = fun p : unitInterval × unitInterval ↦ (p.2 : ℝ) :=
        funext fun p ↦ by rw [hh]; rfl
      have hval : h.1 (e x) = (x.2 : ℝ) := by rw [hh]; rfl
      rw [hval]
      exact (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hbnd_all n x).2.2.2.1) h1_lim)).congr fun n ↦ by
        dsimp only [pulledBernsteinChoquet2D, pullBackUnitSquareOp]; rw [e.symm_apply_apply, heq]
  · fin_cases k
    · have heq : (fun p ↦ h.1 (e p)) = fun p : unitInterval × unitInterval ↦ -(p.1 : ℝ) :=
        funext fun p ↦ by rw [hh]; rfl
      have hval : h.1 (e x) = -(x.1 : ℝ) := by rw [hh]; rfl
      rw [hval]
      exact (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hbnd_all n x).2.2.1) h1_lim)).congr fun n ↦ by
        dsimp only [pulledBernsteinChoquet2D, pullBackUnitSquareOp]; rw [e.symm_apply_apply, heq]
    · have heq : (fun p ↦ h.1 (e p)) = fun p : unitInterval × unitInterval ↦ -(p.2 : ℝ) :=
        funext fun p ↦ by rw [hh]; rfl
      have hval : h.1 (e x) = -(x.2 : ℝ) := by rw [hh]; rfl
      rw [hval]
      exact (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hbnd_all n x).2.2.2.2.1) h1_lim)).congr fun n ↦ by
        dsimp only [pulledBernsteinChoquet2D, pullBackUnitSquareOp]; rw [e.symm_apply_apply, heq]
  · have heq : (fun p ↦ h.1 (e p)) =
        fun p : unitInterval × unitInterval ↦ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 :=
      funext fun p ↦ by
        rw [hh]; dsimp only [e]
        simp [EuclideanSpace.sumSqNorm_apply, euclid2EquivUnitSquare, Fin.sum_univ_two]
    have hval : h.1 (e x) = (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
      rw [hh]; dsimp only [e]
      simp [EuclideanSpace.sumSqNorm_apply, euclid2EquivUnitSquare, Fin.sum_univ_two]
    rw [hval]
    exact (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbnd_all n x).2.2.2.2.2) hsq_lim)).congr fun n ↦ by
      dsimp only [pulledBernsteinChoquet2D, pullBackUnitSquareOp]; rw [e.symm_apply_apply, heq]

/-- **Section 6 Remark `\label{convBKC}`**: for every `f ∈ ℛ([0, 1]^2)`,
`K_{n, √ℒ}^{(2)}(f)(x₁, x₂) → f(x₁, x₂)` at each point `(x₁, x₂)` of continuity of `f`. -/
theorem tendsto_bernsteinKantorovichChoquet2D_sqrtVolume_of_continuousAt
    {f : unitInterval × unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice (unitInterval × unitInterval)
      (volume.comap (Prod.map Subtype.val Subtype.val)))
    {x : unitInterval × unitInterval} (hcont : ContinuousAt f x) :
    Tendsto (fun n ↦ bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n f x)
      atTop (𝓝 (f x)) := by
  let e := euclid2EquivUnitSquare
  obtain ⟨⟨B, hB⟩, _⟩ := mem_boundedAEContinuousSublattice_iff.mp hf
  let fE2 : unitBox2Sublattice := ⟨fun y ↦ f (e.symm y), mem_euclidRiemann_of_unitSquareAC hf⟩
  have hcont' : ContinuousAt fE2.1 (e x) :=
    hcont.comp_of_eq e.symm.continuous.continuousAt (e.symm_apply_apply x)
  have hres := tendsto_apply_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    (one_mem_euclidRiemannSublattice _) (coordProj_mem_euclidRiemannSublattice _)
    (sumSqNorm_mem_euclidRiemannSublattice _)
    isWeaklyNonlinear_pulledBernsteinChoquet2D monotone_pulledBernsteinChoquet2D
    (tendsto_pulledBernsteinChoquet2D_testSet x) ⟨B, fun y ↦ hB _⟩ hcont'
  have hfx : fE2.1 (e x) = f x := congrArg f (e.symm_apply_apply x)
  rw [hfx] at hres
  exact hres.congr fun n ↦ by
    dsimp only [pulledBernsteinChoquet2D, pullBackUnitSquareOp, fE2]
    rw [e.symm_apply_apply]
    exact congrFun (congrArg (bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n)
      (funext fun p ↦ congrArg f (e.symm_apply_apply p))) x

/-- Almost-everywhere convergence of `K_{n, √ℒ}^{(2)}(f)` on `[0, 1]^2` for `f ∈ ℛ([0, 1]^2)`
(`Remark \label{convBKC}`). -/
theorem tendsto_ae_bernsteinKantorovichChoquet2D_sqrtVolume
    {f : unitInterval × unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice (unitInterval × unitInterval)
      (volume.comap (Prod.map Subtype.val Subtype.val))) :
    ∀ᵐ x ∂(volume.comap (Prod.map Subtype.val Subtype.val :
        unitInterval × unitInterval → ℝ × ℝ)),
      Tendsto (fun n ↦ bernsteinKantorovichChoquet2D (sqrtMeasureCapacity volume) n f x)
        atTop (𝓝 (f x)) := by
  filter_upwards [(mem_boundedAEContinuousSublattice_iff.mp hf).2] with x hx
  exact tendsto_bernsteinKantorovichChoquet2D_sqrtVolume_of_continuousAt hf hx

end arxiv_2206_14102

end Papers
