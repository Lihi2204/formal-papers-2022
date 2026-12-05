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
public import Papers.arxiv_2206_14102.BernsteinKantorovich

/-!
# 1D Bernstein–Kantorovich–Choquet Operators `K_{n, ν}^{(1)}`

Formalization of the one-dimensional Bernstein–Kantorovich–Choquet polynomial operators
`K_{n, ν}^{(1)}` from Section 6 of Sorin G. Gal and Constantin P. Niculescu,
*Korovkin type theorems for weakly nonlinear and monotone operators* (`arXiv:2206.14102v1`),
including reduction to `K_n^{(1)}` when `ν = ℒ`, weak nonlinearity/monotonicity/unitality for
submodular capacities `ν` (and specifically for `ν = √ℒ` on `ℛ([0, 1])`), explicit test-function
evaluations on `{1, id, -id, id^2}`, and pointwise convergence at continuity points of
`f ∈ ℛ([0, 1])`.

## Main declarations

- `bernsteinKantorovichChoquet1D`: the operator `K_{n, ν}^{(1)}` (`\eqref{BKC}`).
- `bernsteinKantorovichChoquet1D_volume`: reduction `K_{n, ℒ}^{(1)} = K_n^{(1)}`.
- `isWeaklyNonlinear_bernsteinKantorovichChoquet1D_continuous`,
  `isWeaklyNonlinear_bernsteinKantorovichChoquet1D_sqrtVolume`: weak nonlinearity, monotonicity,
  and unitality of `K_{n, ν}^{(1)}` on `C([0, 1])` and of `K_{n, √ℒ}^{(1)}` on `ℛ([0, 1])`.
- `bernsteinKantorovichChoquet1D_sqrtVolume_test_bounds`,
  `tendsto_bernsteinKantorovichChoquet1D_sqrtVolume_of_continuousAt`,
  `tendsto_ae_bernsteinKantorovichChoquet1D_sqrtVolume`: exact evaluations on `{1, ±id, id^2}` and
  convergence of `K_{n, √ℒ}^{(1)}(f)(x) → f(x)` at every point of continuity of `f ∈ ℛ([0, 1])`.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 6 (lines 1013–1075):
  Equation `\eqref{BKC}` and the Section 6 Remark for `K_{n, \sqrt{\mathcal{L}}}^{(1)}`.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal NNReal BoxIntegral

namespace Papers.arxiv_2206_14102

/-- The one-dimensional **Bernstein–Kantorovich–Choquet polynomial operator** `K_{n, ν}^{(1)}`. -/
noncomputable def bernsteinKantorovichChoquet1D (ν : Set ℝ → ℝ) (n : ℕ)
    (f : unitInterval → ℝ) (x : unitInterval) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
    (choquetSetIntegral ν (unitSubIcc n k) (extendUnitInterval f) / ν (unitSubIcc n k))

/-- Definitional unfolding of `bernsteinKantorovichChoquet1D`. -/
theorem bernsteinKantorovichChoquet1D_def (ν : Set ℝ → ℝ) (n : ℕ) (f : unitInterval → ℝ)
    (x : unitInterval) :
    bernsteinKantorovichChoquet1D ν n f x =
      ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
        (choquetSetIntegral ν (unitSubIcc n k) (extendUnitInterval f) /
          ν (unitSubIcc n k)) := rfl

/-- `bernsteinKantorovichChoquet1D ν n f` is continuous on `unitInterval`. -/
theorem continuous_bernsteinKantorovichChoquet1D (ν : Set ℝ → ℝ) (n : ℕ)
    (f : unitInterval → ℝ) : Continuous (bernsteinKantorovichChoquet1D ν n f) := by
  rw [show bernsteinKantorovichChoquet1D ν n f = fun x : unitInterval ↦
      ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
        (choquetSetIntegral ν (unitSubIcc n k) (extendUnitInterval f) /
          ν (unitSubIcc n k)) from funext fun x ↦ bernsteinKantorovichChoquet1D_def ν n f x]
  exact continuous_finsetSum _ fun k _ ↦
    ((continuous_bernsteinWeight n k).comp continuous_subtype_val).mul continuous_const

/-- `bernsteinKantorovichChoquet1D volume.real` coincides with `bernsteinKantorovich1D` on
bounded Borel measurable functions. -/
theorem bernsteinKantorovichChoquet1D_volume (n : ℕ) {f : unitInterval → ℝ}
    (hf : Measurable f) (hfb : ∃ M : ℝ, ∀ t : unitInterval, |f t| ≤ M) :
    bernsteinKantorovichChoquet1D volume.real n f = bernsteinKantorovich1D n f := by
  ext x; rw [bernsteinKantorovichChoquet1D_def, bernsteinKantorovich1D_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rcases hfb with ⟨M, hM⟩
  rw [unitSubIcc_def]
  have hint : ∫ (t : ℝ) in (k : ℝ) / ((n : ℝ) + 1)..((k : ℝ) + 1) / ((n : ℝ) + 1),
      (f ∘ Set.projIcc 0 1 zero_le_one) t =
      ∫ (t : ℝ) in Set.Icc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)),
      (f ∘ Set.projIcc 0 1 zero_le_one) t :=
    (intervalIntegral.integral_of_le (unitSubIcc_le n k)).trans integral_Icc_eq_integral_Ioc.symm
  rw [show extendUnitInterval f = f ∘ Set.projIcc 0 1 zero_le_one from rfl,
    choquetSetIntegral_eq_setIntegral_of_measure volume measurableSet_Icc
      (volume_unitSubIcc_ne_top n k) (hf.comp continuous_projIcc.measurable) ⟨M, fun _ ↦ hM _⟩,
    Real.volume_real_Icc_of_le (unitSubIcc_le n k),
    show ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) by ring, hint]
  field_simp

private lemma bernsteinSum_isWeaklyNonlinear_and_mono {F : Type*}
    [AddCommMonoid F] [Module ℝ F] [Preorder F] (n : ℕ) (u : F) (Φ : ℕ → F → ℝ)
    (hadd : ∀ f g, ∀ k ≤ n, Φ k (f + g) ≤ Φ k f + Φ k g)
    (hsmul : ∀ c, 0 ≤ c → ∀ f, ∀ k ≤ n, Φ k (c • f) = c * Φ k f)
    (htrans : ∀ f α, 0 ≤ α → ∀ k ≤ n, Φ k (f + α • u) = Φ k f + α * Φ k u)
    (hmono : ∀ ⦃f g : F⦄, f ≤ g → ∀ k ≤ n, Φ k f ≤ Φ k g) :
    IsWeaklyNonlinear u (fun f (x : unitInterval) ↦
        ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x * Φ k f) ∧
      Monotone (fun f (x : unitInterval) ↦
        ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x * Φ k f) := by
  refine ⟨⟨⟨fun f g x ↦ ?_, fun c hc f ↦ funext fun x ↦ ?_⟩,
      fun f α hα ↦ funext fun x ↦ ?_⟩, fun f g hfg x ↦ ?_⟩
  · simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k hk ↦ by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left
        (hadd f g k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        (bernsteinWeight_nonneg x.2.1 x.2.2)
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [hsmul c hc f k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [htrans f α hα k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring
  · exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
      (hmono hfg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (bernsteinWeight_nonneg x.2.1 x.2.2)

/-- Weak nonlinearity, monotonicity, and unitality of `bernsteinKantorovichChoquet1D ν n` on
`C(unitInterval, ℝ)` for any submodular capacity `ν` positive on `unitSubIcc n k`. -/
theorem isWeaklyNonlinear_bernsteinKantorovichChoquet1D_continuous {ν : Set ℝ → ℝ}
    (hν : IsSubmodularCapacity ν) (n : ℕ) (hpos : ∀ k ≤ n, ν (unitSubIcc n k) ≠ 0) :
    IsWeaklyNonlinear (1 : C(unitInterval, ℝ))
        (fun f : C(unitInterval, ℝ) ↦
          (⟨bernsteinKantorovichChoquet1D ν n f,
            continuous_bernsteinKantorovichChoquet1D ν n f⟩ : C(unitInterval, ℝ))) ∧
      Monotone (fun f : C(unitInterval, ℝ) ↦
        (⟨bernsteinKantorovichChoquet1D ν n f,
          continuous_bernsteinKantorovichChoquet1D ν n f⟩ : C(unitInterval, ℝ))) ∧
      IsUnitalOperator (1 : C(unitInterval, ℝ)) 1
        (fun f : C(unitInterval, ℝ) ↦
          (⟨bernsteinKantorovichChoquet1D ν n f,
            continuous_bernsteinKantorovichChoquet1D ν n f⟩ : C(unitInterval, ℝ))) := by
  have hνm := hν.isMonotoneCapacity
  have hbdd : ∀ f : C(unitInterval, ℝ), ∃ M : ℝ, ∀ t : ℝ, |extendUnitInterval f t| ≤ M := fun f ↦ by
    obtain ⟨M, hM⟩ := (isCompact_range f.continuous.abs).bddAbove; exact ⟨M, fun _ ↦ hM ⟨_, rfl⟩⟩
  have hmeas : ∀ f : C(unitInterval, ℝ), Measurable (extendUnitInterval f) := fun f ↦
    (f.continuous.comp continuous_projIcc).measurable
  have hsum := bernsteinSum_isWeaklyNonlinear_and_mono n (1 : C(unitInterval, ℝ))
    (fun k (f : C(unitInterval, ℝ)) ↦
      choquetSetIntegral ν (unitSubIcc n k) (extendUnitInterval f) / ν (unitSubIcc n k))
    (fun f g k _ ↦ by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (choquetSetIntegral_add_le hν measurableSet_Icc
        (hmeas f) (hmeas g) (hbdd f) (hbdd g)) (hνm.nonneg measurableSet_Icc))
    (fun c hc f k _ ↦ by
      rw [unitSubIcc_def,
        show extendUnitInterval ⇑(c • f) = fun t ↦ c * extendUnitInterval f t from rfl,
        choquetSetIntegral_smul_of_nonneg (f := extendUnitInterval f) hνm measurableSet_Icc
          (hmeas f) (hbdd f) hc, mul_div_assoc])
    (fun f α _ k hk ↦ by
      have heq : extendUnitInterval ⇑(f + α • (1 : C(unitInterval, ℝ))) =
          fun t ↦ extendUnitInterval f t + α := by ext t; simp [extendUnitInterval_def]
      rw [unitSubIcc_def, heq,
        show extendUnitInterval ⇑(1 : C(unitInterval, ℝ)) = fun _ ↦ (1 : ℝ) from rfl,
        choquetSetIntegral_add_const hνm measurableSet_Icc (hmeas f) (hbdd f) α,
        choquetSetIntegral_const hνm measurableSet_Icc 1, one_mul]; field_simp [hpos k hk])
    (fun f g hfg k _ ↦ div_le_div_of_nonneg_right (choquetSetIntegral_mono hνm measurableSet_Icc
      (hmeas f) (hmeas g) (hbdd f) (hbdd g) fun _ ↦ hfg _) (hνm.nonneg measurableSet_Icc))
  refine ⟨⟨⟨fun f g ↦ hsum.1.1.1 f g,
      fun c hc f ↦ ContinuousMap.ext (congrFun (hsum.1.1.2 c hc f))⟩,
    fun f α hα ↦ ContinuousMap.ext (congrFun (hsum.1.2 f α hα))⟩, hsum.2,
    ContinuousMap.ext fun x ↦ ?_⟩
  change bernsteinKantorovichChoquet1D ν n 1 x = 1; rw [bernsteinKantorovichChoquet1D_def]
  have hterm : ∀ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
      (choquetSetIntegral ν (unitSubIcc n k) (extendUnitInterval 1) / ν (unitSubIcc n k)) =
      bernsteinWeight n k x := fun k hk ↦ by
    have hk' := hpos k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [unitSubIcc_def] at hk' ⊢
    rw [show extendUnitInterval (1 : unitInterval → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
      choquetSetIntegral_const hνm measurableSet_Icc 1, one_mul, div_self hk', mul_one]
  rw [Finset.sum_congr rfl hterm, sum_bernsteinWeight]

/-- Weak nonlinearity, monotonicity, and unitality of
`bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n` on `ℛ([0, 1])`. -/
theorem isWeaklyNonlinear_bernsteinKantorovichChoquet1D_sqrtVolume (n : ℕ) :
    IsWeaklyNonlinear (⟨1, continuous_mem_unitIntervalAC continuous_const⟩ :
          boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
        (fun f : boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) ↦
          (⟨bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n f,
            continuous_mem_unitIntervalAC (continuous_bernsteinKantorovichChoquet1D _ n f)⟩ :
            boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))) ∧
      Monotone (fun f : boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) ↦
        (⟨bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n f,
          continuous_mem_unitIntervalAC (continuous_bernsteinKantorovichChoquet1D _ n f)⟩ :
          boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))) ∧
      IsUnitalOperator (⟨1, continuous_mem_unitIntervalAC continuous_const⟩ :
          boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
        ⟨1, continuous_mem_unitIntervalAC continuous_const⟩
        (fun f : boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) ↦
          (⟨bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n f,
            continuous_mem_unitIntervalAC (continuous_bernsteinKantorovichChoquet1D _ n f)⟩ :
            boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))) := by
  let u : boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val) :=
    ⟨1, continuous_mem_unitIntervalAC continuous_const⟩
  have hsum := bernsteinSum_isWeaklyNonlinear_and_mono n u
    (fun k (f : boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val)) ↦
      choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k) (extendUnitInterval f.1) /
        sqrtMeasureCapacity volume (unitSubIcc n k))
    (fun f g k hk ↦ by
      obtain ⟨⟨Mf, hMf⟩, hcf⟩ := unitInterval_ae_continuousWithinAt f.2
      obtain ⟨⟨Mg, hMg⟩, hcg⟩ := unitInterval_ae_continuousWithinAt g.2
      have hSsub := unitSubIcc_subset hk; rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (sqrtVolume_unitSubIcc_pos n k).le
      rw [show extendUnitInterval (f + g).1 = extendUnitInterval f.1 + extendUnitInterval g.1
        from rfl]
      exact choquetSetIntegral_sqrtVolume_add_le_of_ae_continuousWithinAt measurableSet_Icc
        (volume_unitSubIcc_ne_top n k)
        (fun t ht ↦ by rw [extendUnitInterval_of_mem (hSsub ht)]; exact hMf _)
        (fun t ht ↦ by rw [extendUnitInterval_of_mem (hSsub ht)]; exact hMg _)
        ((ae_restrict_of_ae_restrict_of_subset hSsub hcf).mono fun _ ht ↦ ht.mono hSsub)
        ((ae_restrict_of_ae_restrict_of_subset hSsub hcg).mono fun _ ht ↦ ht.mono hSsub))
    (fun c hc f k _ ↦ by
      obtain ⟨⟨M, hM⟩, _⟩ := unitInterval_ae_continuousWithinAt f.2
      rw [show extendUnitInterval (c • f).1 = fun t ↦ c * extendUnitInterval f.1 t from rfl,
        choquetSetIntegral_sqrtVolume_smul_of_nonneg_on (f := extendUnitInterval f.1)
          (volume_unitSubIcc_ne_top n k) ⟨M, fun _ _ ↦ hM _⟩ hc, mul_div_assoc])
    (fun f α _ k _ ↦ by
      obtain ⟨⟨M, hM⟩, _⟩ := unitInterval_ae_continuousWithinAt f.2
      have heq : extendUnitInterval (f + α • u).1 = fun t ↦ extendUnitInterval f.1 t + α := by
        ext t; simp [u, extendUnitInterval_def]
      rw [heq, show extendUnitInterval u.1 = fun _ ↦ (1 : ℝ) from rfl,
        choquetSetIntegral_sqrtVolume_add_const_on (f := extendUnitInterval f.1)
          (volume_unitSubIcc_ne_top n k) ⟨M, fun _ _ ↦ hM _⟩ α]
      have hconst :
          choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k) (fun _ ↦ (1 : ℝ)) =
          sqrtMeasureCapacity volume (unitSubIcc n k) := by
        rw [unitSubIcc_def, sqrtVolume_const_eq measurableSet_Icc (volume_unitSubIcc_ne_top n k) 1,
          one_mul]
      rw [hconst]
      field_simp [(sqrtVolume_unitSubIcc_pos n k).ne'])
    (fun f g hfg k _ ↦ by
      obtain ⟨⟨Mf, hMf⟩, _⟩ := unitInterval_ae_continuousWithinAt f.2
      obtain ⟨⟨Mg, hMg⟩, _⟩ := unitInterval_ae_continuousWithinAt g.2
      exact div_le_div_of_nonneg_right (choquetSetIntegral_sqrtVolume_mono_on
        (volume_unitSubIcc_ne_top n k) ⟨Mf, fun _ _ ↦ hMf _⟩ ⟨Mg, fun _ _ ↦ hMg _⟩
        fun _ _ ↦ hfg _) (sqrtVolume_unitSubIcc_pos n k).le)
  refine ⟨⟨⟨fun f g ↦ hsum.1.1.1 f g, fun c hc f ↦ Subtype.ext (hsum.1.1.2 c hc f)⟩,
    fun f α hα ↦ Subtype.ext (hsum.1.2 f α hα)⟩, fun _ _ hfg x ↦ hsum.2 hfg x, ?_⟩
  rw [isUnitalOperator_iff]
  ext x
  change bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n 1 x = 1
  rw [bernsteinKantorovichChoquet1D_def]
  have hterm : ∀ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
      (choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k) (extendUnitInterval 1) /
        sqrtMeasureCapacity volume (unitSubIcc n k)) = bernsteinWeight n k x := fun k _ ↦ by
    have hpos_k := (sqrtVolume_unitSubIcc_pos n k).ne'
    rw [unitSubIcc_def] at hpos_k ⊢
    rw [show extendUnitInterval (1 : unitInterval → ℝ) = fun _ ↦ (1 : ℝ) from rfl,
      sqrtVolume_const_eq measurableSet_Icc (volume_unitSubIcc_ne_top n k) 1, one_mul,
      div_self hpos_k, mul_one]
  rw [Finset.sum_congr rfl hterm, sum_bernsteinWeight]

/-- Exact formulas and uniform error bounds of
`bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n` on `{1, id, -id, id^2}`. -/
theorem bernsteinKantorovichChoquet1D_sqrtVolume_test_bounds (n : ℕ) (x : unitInterval) :
    bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n 1 x = 1 ∧
      bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ (t : ℝ)) x =
        ((n : ℝ) * (x : ℝ) + 2 / 3) / ((n : ℝ) + 1) ∧
      |bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ (t : ℝ)) x - (x : ℝ)| ≤
        1 / ((n : ℝ) + 1) ∧
      bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ -(t : ℝ)) x =
        -(((n : ℝ) * (x : ℝ) + 1 / 3) / ((n : ℝ) + 1)) ∧
      |bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ -(t : ℝ)) x -
          (-(x : ℝ))| ≤ 1 / ((n : ℝ) + 1) ∧
      |bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ (t : ℝ) ^ 2) x -
          (x : ℝ) ^ 2| ≤ (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 := by
  have h1 : bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n 1 x = 1 :=
    congrFun (congrArg Subtype.val
      (isWeaklyNonlinear_bernsteinKantorovichChoquet1D_sqrtVolume n).2.2) x
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs : 0 < Real.sqrt (1 / ((n : ℝ) + 1)) := by positivity
  have hid : bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ (t : ℝ)) x =
      ((n : ℝ) * (x : ℝ) + 2 / 3) / ((n : ℝ) + 1) := by
    rw [bernsteinKantorovichChoquet1D_def]
    have hterm : ∀ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
        (choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k)
          (extendUnitInterval (fun t ↦ (t : ℝ))) / sqrtMeasureCapacity volume (unitSubIcc n k)) =
        (0 * (k : ℝ) ^ 2 + (1 / ((n : ℝ) + 1)) * (k : ℝ) + (2 / 3) / ((n : ℝ) + 1)) *
          bernsteinWeight n k x := fun k hk ↦ by
      rw [choquetSetIntegral_congr (g := id)
          (fun _ ht ↦ extendUnitInterval_of_mem
            (unitSubIcc_subset (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht)),
        unitSubIcc_def, choquetSetIntegral_sqrtVolume_id (unitSubIcc_le n k),
        show ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) by ring,
        ← unitSubIcc_def, sqrtVolume_unitSubIcc_eq, add_div, mul_div_cancel_right₀ _ hs.ne',
        mul_div_assoc, rpow_three_halves_div_sqrt (by positivity), mul_comm (bernsteinWeight n k x)]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm, sum_quad_mul_bernsteinWeight]; field_simp [hn.ne']; ring
  have hid_bd : |bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ (t : ℝ)) x -
      (x : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
    rw [hid]
    exact abs_div_sub_sq_bound hn (by linarith [x.2.1, x.2.2]) (by linarith [x.2.1, x.2.2])
  have hneg : bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ -(t : ℝ)) x =
      -(((n : ℝ) * (x : ℝ) + 1 / 3) / ((n : ℝ) + 1)) := by
    rw [bernsteinKantorovichChoquet1D_def]
    have hterm : ∀ k ∈ Finset.range (n + 1), bernsteinWeight n k x *
        (choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k)
          (extendUnitInterval (fun t ↦ -(t : ℝ))) / sqrtMeasureCapacity volume (unitSubIcc n k)) =
        (0 * (k : ℝ) ^ 2 + (-(1 / ((n : ℝ) + 1))) * (k : ℝ) + (-(1 / 3) / ((n : ℝ) + 1))) *
          bernsteinWeight n k x := fun k hk ↦ by
      rw [choquetSetIntegral_congr (g := fun t ↦ -t)
          (fun _ ht ↦ extendUnitInterval_of_mem
            (unitSubIcc_subset (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht)),
        unitSubIcc_def, choquetSetIntegral_sqrtVolume_neg_id (unitSubIcc_le n k),
        show ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) by ring,
        ← unitSubIcc_def, sqrtVolume_unitSubIcc_eq, add_div, mul_div_cancel_right₀ _ hs.ne',
        mul_div_assoc, rpow_three_halves_div_sqrt (by positivity), mul_comm (bernsteinWeight n k x)]
      congr 1; ring
    rw [Finset.sum_congr rfl hterm, sum_quad_mul_bernsteinWeight]; field_simp [hn.ne']; ring
  have hneg_bd :
      |bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ -(t : ℝ)) x -
        (-(x : ℝ))| ≤ 1 / ((n : ℝ) + 1) := by
    rw [hneg, ← neg_div]
    exact abs_div_sub_sq_bound (a := -((n : ℝ) * (x : ℝ) + 1 / 3)) (b := 1) (d := (n : ℝ) + 1)
      (x := -(x : ℝ)) hn (by linarith [x.2.1, x.2.2]) (by linarith [x.2.1, x.2.2])
  have hsq_bd : |bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ (t : ℝ) ^ 2)
      x - (x : ℝ) ^ 2| ≤ (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 := by
    have hbd : ∀ k ≤ n, ((k : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤
        choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k)
          (extendUnitInterval (fun t ↦ (t : ℝ) ^ 2)) / sqrtMeasureCapacity volume (unitSubIcc n k) ∧
        choquetSetIntegral (sqrtMeasureCapacity volume) (unitSubIcc n k)
          (extendUnitInterval (fun t ↦ (t : ℝ) ^ 2)) / sqrtMeasureCapacity volume (unitSubIcc n k) ≤
          (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 := fun k hk ↦ by
      have hsq := choquetSetIntegral_sqrtVolume_sq_bounds
        (a := (k : ℝ) / ((n : ℝ) + 1)) (b := ((k : ℝ) + 1) / ((n : ℝ) + 1))
        (by positivity) (unitSubIcc_le n k)
      rw [show ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) =
        1 / ((n : ℝ) + 1) by ring] at hsq
      rw [choquetSetIntegral_congr (f := extendUnitInterval (fun t : unitInterval ↦ (t : ℝ) ^ 2))
          (g := fun t : ℝ ↦ t ^ 2) (fun _ ht ↦ extendUnitInterval_of_mem (unitSubIcc_subset hk ht)),
        sqrtVolume_unitSubIcc_eq, unitSubIcc_def]
      exact ⟨(le_div_iff₀ hs).mpr hsq.1, (div_le_iff₀ hs).mpr hsq.2⟩
    have hle1 : ∑ k ∈ Finset.range (n + 1), bernsteinWeight n k x * ((k : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤
        bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ (t : ℝ) ^ 2) x := by
      rw [bernsteinKantorovichChoquet1D_def]
      exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (hbd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).1 (bernsteinWeight_nonneg x.2.1 x.2.2)
    have hle2 :
        bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n (fun t ↦ (t : ℝ) ^ 2) x ≤
          ∑ k ∈ Finset.range (n + 1),
            bernsteinWeight n k x * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ 2 := by
      rw [bernsteinKantorovichChoquet1D_def]
      exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (hbd k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2 (bernsteinWeight_nonneg x.2.1 x.2.2)
    exact abs_le.mpr ⟨by linarith [(bernstein_subIcc_sq_sum_bounds n x).1],
      by linarith [(bernstein_subIcc_sq_sum_bounds n x).2]⟩
  exact ⟨h1, hid, hid_bd, hneg, hneg_bd, hsq_bd⟩

/-- **Section 6 Remark (lines 1069–1075)**: for every `f ∈ ℛ([0, 1])`,
`K_{n, √ℒ}^{(1)}(f)(x) → f(x)` at each point `x` of continuity of `f`. -/
theorem tendsto_bernsteinKantorovichChoquet1D_sqrtVolume_of_continuousAt
    {f : unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val))
    {x : unitInterval} (hcont : ContinuousAt f x) :
    Tendsto (fun n ↦ bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n f x)
      atTop (𝓝 (f x)) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    hinv.congr fun _ ↦ (one_div _).symm
  have hsq_lim : Tendsto (fun n : ℕ ↦ (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ, (6 * (n : ℝ) + 2) / ((n : ℝ) + 1) ^ 2 =
        6 * ((n : ℝ) + 1)⁻¹ - 4 * (((n : ℝ) + 1)⁻¹) ^ 2 := fun n ↦ by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]; ring
    simp_rw [hrew]
    simpa using (hinv.const_mul 6).sub ((hinv.pow 2).const_mul 4)
  have hwnl := isWeaklyNonlinear_bernsteinKantorovichChoquet1D_sqrtVolume
  have hbnd := bernsteinKantorovichChoquet1D_sqrtVolume_test_bounds
  exact tendsto_unitInterval_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    (T := bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume))
    (fun n {_} _ ↦ continuous_mem_unitIntervalAC (continuous_bernsteinKantorovichChoquet1D _ n _))
    (fun n ↦ (hwnl n).1)
    (fun n ↦ (hwnl n).2.1)
    (fun n y ↦ (hbnd n y).1)
    (fun y ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbnd n y).2.2.1) h1))
    (fun y ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbnd n y).2.2.2.2.1) h1))
    (fun y ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbnd n y).2.2.2.2.2) hsq_lim))
    hf hcont

/-- Almost-everywhere convergence of `K_{n, √ℒ}^{(1)}(f)` on `[0, 1]` for `f ∈ ℛ([0, 1])`. -/
theorem tendsto_ae_bernsteinKantorovichChoquet1D_sqrtVolume
    {f : unitInterval → ℝ}
    (hf : f ∈ boundedAEContinuousSublattice unitInterval (volume.comap Subtype.val)) :
    ∀ᵐ x ∂(volume.comap (Subtype.val : unitInterval → ℝ)),
      Tendsto (fun n ↦ bernsteinKantorovichChoquet1D (sqrtMeasureCapacity volume) n f x)
        atTop (𝓝 (f x)) := by
  filter_upwards [(mem_boundedAEContinuousSublattice_iff.mp hf).2] with x hx
  exact tendsto_bernsteinKantorovichChoquet1D_sqrtVolume_of_continuousAt hf hx

end arxiv_2206_14102

end Papers
