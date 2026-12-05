/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunhua Sun, Anjian Xu, "Characterizations
   of functions in wandering subspaces of the Bergman Shift via the Hardy space of the Bidisc",
   arXiv:2209.08981 (arXiv:2209.08981v1), https://arxiv.org/abs/2209.08981v1, DOI:
   https://doi.org/10.1007/s11425-022-2011-6. Original paper copyright (c) 2022 Shunhua Sun,
   Anjian Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08981.BidiskModel

/-!
# Intermediate Invariant Subspaces and Coefficient Criterion for Wandering Subspaces

Formalizes Theorem 2.6 (with a joint non-vacuity witness on $\mathcal{H}$) and Theorem 2.8
(together with formal counterexamples in $\mathcal{H}$ to both directions of the unweighted
Equation `(2)`) of Shunhua Sun and Anjian Xu, *Characterizations of functions in wandering
subspaces of the Bergman Shift via the Hardy space of the Bidisc* (`arXiv:2209.08981v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2209_08981`:

* `exists_strict_intermediate_invariant_bergmanCompression`,
  `exists_witness_strict_intermediate_bergmanCompression`:
  strict intermediate $B$-invariant subspaces across any finite-to-infinite jump in wandering
  dimension on $\mathcal{H}$, together with a concrete non-degenerate subspace pair witnessing all
  hypotheses simultaneously.
* `sliceZeroCoeff`, `hasSum_weighted_sliceZeroCoeff_mul`,
  `summable_weighted_sliceZeroCoeff_mul`,
  `hasSum_weighted_sliceZeroCoeff_shift_mul`,
  `exists_invariant_wanderingSubspace_eq_iff_weighted_sliceZeroCoeff`:
  slice Taylor coefficients $q(0, w) = \sum_{k=0}^\infty q_k w^k$, unconditional summability and
  inner-product evaluation against $B^k$, and the sharp weighted $(j + 1)$ coefficient criterion
  for closed wandering subspaces of $B$.
* `unweightedCoeffWitnessVec`, `unweightedCoeffWitnessSubspace`,
  `counterexample_sufficiency_unweighted_sliceZeroCoeff`:
  the polynomial $q(z, w) = 1 + z + w \in \mathcal{H}$ whose span satisfies the unweighted
  Equation `(2)` identically for all $k > 0$ yet is not the wandering subspace of any
  $B$-invariant subspace.
* `halfZeroBergmanSubspace`, `halfZeroWanderingVec`,
  `halfZeroWanderingVec_mem_wanderingSubspace`,
  `counterexample_necessity_unweighted_sliceZeroCoeff`:
  the genuine $B$-invariant subspace corresponding to $\{f \in A^2(\mathbb{D}) : f(1/2) = 0\}$ and
  its wandering vector corresponding to $1 - \frac{9}{16}(1 - z/2)^{-2}$, whose unweighted
  $k = 1$ series sums to $9 / 128 \neq 0$.

## Source correspondence

In `main.tex`:
* Theorem 2.6 (`lines 171–193`):
  `exists_strict_intermediate_invariant_bergmanCompression`,
  `exists_witness_strict_intermediate_bergmanCompression`.
* Theorem 2.8 (`lines 206–227`, repaired with the $(j + 1)$ weight factor from Remark 2.7):
  `sliceZeroCoeff`, `hasSum_weighted_sliceZeroCoeff_mul`,
  `hasSum_weighted_sliceZeroCoeff_shift_mul`,
  `exists_invariant_wanderingSubspace_eq_iff_weighted_sliceZeroCoeff`,
  `counterexample_sufficiency_unweighted_sliceZeroCoeff`,
  `counterexample_necessity_unweighted_sliceZeroCoeff`.

## Formalization Notes

In Theorem 2.8 (`main.tex`, Equation `(2)`, lines 208–211) and the last step of its proof
(`line 224`), the displayed coefficient sums $\sum_{j=0}^\infty j q_j \overline{q_{j+k}} = 0$ and
$\sum_{j=0}^\infty j q_{j+k} \overline{q_j} = 0$ contain a statement discrepancy relative to
Remark 2.7 (`line 201`), omitting the $+1$ weight factor in $(j + 1)$. Evaluating
$\langle q(0, w), T_w^{* k} q(0, w) \rangle_{\mathcal{D}}$ via Remark 2.7 produces the $(j + 1)$
weight factor; without it, sufficiency fails for $q(z, w) = 1 + z + w$
(`counterexample_sufficiency_unweighted_sliceZeroCoeff`) and necessity fails on the
wandering subspace of $\{f \in A^2(\mathbb{D}) : f(1/2) = 0\}$
(`counterexample_necessity_unweighted_sliceZeroCoeff`). Restoring the $(j + 1)$
weight factor yields the exact characterization
`exists_invariant_wanderingSubspace_eq_iff_weighted_sliceZeroCoeff`.
-/

public section

noncomputable section

open Filter MeasureTheory UnitAddTorus Metric Set Submodule TopologicalSpace Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2209_08981

/-! ### Section 1: Intermediate Invariant Subspaces and Non-Vacuity Witness -/

/-- For closed `bergmanCompression`-invariant subspaces `N < M` of `SymmetricBidiskSpace` such that
`bergmanCompression.wanderingSubmodule N` is finite-dimensional and
`bergmanCompression.wanderingSubmodule M` is infinite-dimensional, there exists a closed
`bergmanCompression`-invariant subspace `L` strictly between `N` and `M`. -/
theorem exists_strict_intermediate_invariant_bergmanCompression
    {M N : Submodule ℂ SymmetricBidiskSpace}
    (hM_closed : IsClosed (M : Set SymmetricBidiskSpace))
    (hN_closed : IsClosed (N : Set SymmetricBidiskSpace))
    (hM_inv : M.map bergmanCompression.toLinearMap ≤ M)
    (hN_inv : N.map bergmanCompression.toLinearMap ≤ N)
    (hNM : N < M)
    (hWN_fin : FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule N))
    (hWM_inf : ¬ FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule M)) :
    ∃ L : Submodule ℂ SymmetricBidiskSpace,
      IsClosed (L : Set SymmetricBidiskSpace) ∧
        L.map bergmanCompression.toLinearMap ≤ L ∧ N < L ∧ L < M :=
  bergmanCompression.exists_strict_intermediate_invariant_of_wandering
    (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
    one_div_sqrt_two_mul_norm_le_norm_bergmanCompression
    hN_closed hM_closed hN_inv hM_inv hNM hWN_fin hWM_inf

/-- Joint non-vacuity witness for `exists_strict_intermediate_invariant_bergmanCompression` on
`SymmetricBidiskSpace`: there exist closed `bergmanCompression`-invariant subspaces `N < M` with
`N ≠ ⊥`, `FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule N)`, and
`¬ FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule M)`. -/
theorem exists_witness_strict_intermediate_bergmanCompression :
    ∃ M N : Submodule ℂ SymmetricBidiskSpace,
      N ≠ ⊥ ∧
        IsClosed (M : Set SymmetricBidiskSpace) ∧
        IsClosed (N : Set SymmetricBidiskSpace) ∧
        M.map bergmanCompression.toLinearMap ≤ M ∧
        N.map bergmanCompression.toLinearMap ≤ N ∧
        N < M ∧
        FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule N) ∧
        ¬ FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule M) := by
  obtain ⟨Mc, hMc⟩ := exists_infinite_wandering_chain_bergmanCompression
  let M : Submodule ℂ SymmetricBidiskSpace := Mc 0
  rcases hMc 0 with ⟨hM_closed, hM_inv, _, hWM_inf⟩
  let WM : Submodule ℂ SymmetricBidiskSpace := bergmanCompression.wanderingSubmodule M
  let : CompleteSpace ↥WM :=
    (bergmanCompression.isClosed_wanderingSubmodule hM_closed).completeSpace_coe
  have hWM_nt : Nontrivial ↥WM := by
    by_contra hsub
    let : Subsingleton ↥WM := not_nontrivial_iff_subsingleton.mp hsub
    exact hWM_inf inferInstance
  obtain ⟨x₀, hx₀_ne⟩ := exists_ne (0 : ↥WM)
  let F : Submodule ℂ ↥WM := ℂ ∙ x₀
  let : CompleteSpace ↥F := F.isClosed_of_finiteDimensional.completeSpace_coe
  have hF_orth_inf : ¬ FiniteDimensional ℂ ↥(Fᗮ) := fun hfin ↦ by
    let : FiniteDimensional ℂ ↥(Fᗮ) := hfin
    have htop : (F ⊔ Fᗮ : Submodule ℂ ↥WM) = ⊤ :=
      Submodule.sup_orthogonal_of_hasOrthogonalProjection
    let : FiniteDimensional ℂ ↥(F ⊔ Fᗮ : Submodule ℂ ↥WM) := inferInstance
    rw [htop] at this
    exact hWM_inf (Module.Finite.equiv (Submodule.topEquiv (R := ℂ) (M := ↥WM)))
  have hF_orth_nt : Nontrivial ↥(Fᗮ) := by
    by_contra hsub
    let : Subsingleton ↥(Fᗮ) := not_nontrivial_iff_subsingleton.mp hsub
    exact hF_orth_inf inferInstance
  obtain ⟨u₁, hu₁_ne⟩ := exists_ne (0 : ↥(Fᗮ))
  let w₀ : SymmetricBidiskSpace := x₀.1
  let w₁ : SymmetricBidiskSpace := u₁.1.1
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hx₀_ne (Subtype.ext h0)
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ hu₁_ne (Subtype.ext (Subtype.ext h0))
  have hw₀₁_orth : ⟪w₀, w₁⟫_ℂ = 0 :=
    (F.mem_orthogonal u₁.1).mp u₁.2 x₀ (Submodule.mem_span_singleton_self x₀)
  let W₀ : Submodule ℂ SymmetricBidiskSpace := ℂ ∙ w₀
  let N : Submodule ℂ SymmetricBidiskSpace := bergmanCompression.generatedInvariantSubspace W₀
  have hW₀_closed : IsClosed (W₀ : Set SymmetricBidiskSpace) := W₀.isClosed_of_finiteDimensional
  have hN_closed : IsClosed (N : Set SymmetricBidiskSpace) :=
    bergmanCompression.isClosed_generatedInvariantSubspace W₀
  have hN_inv : N.map bergmanCompression.toLinearMap ≤ N :=
    bergmanCompression.map_generatedInvariantSubspace_le W₀
  have hw₀_mem_N : w₀ ∈ N :=
    bergmanCompression.le_generatedInvariantSubspace W₀ (Submodule.mem_span_singleton_self w₀)
  have hN_ne_bot : N ≠ ⊥ := fun hbot ↦ hw₀_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hw₀_mem_N))
  have hpow_mem_M : ∀ (j : ℕ) {v : SymmetricBidiskSpace}, v ∈ W₀ →
      (bergmanCompression ^ j) v ∈ M := by
    intro j
    induction j with
    | zero =>
      intro v hv
      simpa using Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x₀.2.1) hv
    | succ j ih =>
      intro v hv
      rw [pow_succ', mul_apply_eq_comp]
      exact hM_inv ⟨(bergmanCompression ^ j) v, ih hv, rfl⟩
  have hW₀_wand : ∀ v₁ ∈ W₀, ∀ v₂ ∈ W₀, ∀ k : ℕ, 1 ≤ k →
      ⟪(bergmanCompression ^ k) v₁, v₂⟫_ℂ = 0 := by
    intro v₁ hv₁ v₂ hv₂ k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_succ', mul_apply_eq_comp]
    have hv₂_WM : v₂ ∈ WM := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x₀.2) hv₂
    exact (bergmanCompression.mem_wanderingSubmodule_iff M).mp hv₂_WM |>.2 _ (hpow_mem_M m hv₁)
  have hWN_eq : bergmanCompression.wanderingSubmodule N = W₀ :=
    bergmanCompression.wanderingSubmodule_generatedInvariantSubspace_eq
      (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
      one_div_sqrt_two_mul_norm_le_norm_bergmanCompression hW₀_closed hW₀_wand
  have hWN_fin : FiniteDimensional ℂ ↥(bergmanCompression.wanderingSubmodule N) := by
    rw [hWN_eq]; infer_instance
  have hN_le_M : N ≤ M :=
    bergmanCompression.generatedInvariantSubspace_le_of_invariant hM_closed hM_inv
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x₀.2.1))
  have hN_perp_w₁ : N ≤ (ℂ ∙ w₁)ᗮ := by
    refine (⨆ j : ℕ, W₀.map ((bergmanCompression ^ j).toLinearMap)).topologicalClosure_minimal
      (iSup_le fun j ↦ ?_) (Submodule.isClosed_orthogonal _)
    rintro _ ⟨v, hv, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    cases j with
    | zero =>
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      simp [inner_smul_left, hw₀₁_orth]
    | succ m =>
      change ⟪(bergmanCompression ^ (m + 1)) v, w₁⟫_ℂ = 0
      rw [pow_succ', mul_apply_eq_comp]
      exact (bergmanCompression.mem_wanderingSubmodule_iff M).mp u₁.1.2 |>.2 _ (hpow_mem_M m hv)
  have hw₁_not_N : w₁ ∉ N := fun hw₁N ↦
    hw₁_ne (inner_self_eq_zero.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hN_perp_w₁ hw₁N)))
  have hNM : N < M :=
    lt_of_le_of_ne hN_le_M fun hEq ↦ hw₁_not_N (hEq.symm ▸ u₁.1.2.1)
  exact ⟨M, N, hN_ne_bot, hM_closed, hN_closed, hM_inv, hN_inv, hNM, hWN_fin, hWM_inf⟩

/-! ### Section 2: Repaired Weighted Coefficient Characterization of Wandering Subspaces -/

/-- The `k`-th Fourier/Taylor coefficient $q_k$ of the `z = 0` slice $q(0, w) = \sum_{k=0}^\infty
q_k w^k$ for `q : SymmetricBidiskSpace`. -/
def sliceZeroCoeff (q : SymmetricBidiskSpace) (k : ℕ) : ℂ :=
  TauCeti.hardyBasis.repr (bidiskSliceZero (q : PolydiskHardySpace (Fin 2))) k

/-- Definitional expansion of `sliceZeroCoeff`. -/
theorem sliceZeroCoeff_def (q : SymmetricBidiskSpace) (k : ℕ) :
    sliceZeroCoeff q k =
      TauCeti.hardyBasis.repr (bidiskSliceZero (q : PolydiskHardySpace (Fin 2))) k := by
  rfl

/-- `sliceZeroCoeff q k` agrees with the `![0, k]` coordinate of `q` in `hardyBasis (Fin 2)`. -/
theorem sliceZeroCoeff_eq_hardyBasis_repr (q : SymmetricBidiskSpace) (k : ℕ) :
    sliceZeroCoeff q k = (hardyBasis (Fin 2)).repr (q : PolydiskHardySpace (Fin 2)) ![0, k] := by
  rw [sliceZeroCoeff_def, hardyBasis_repr_bidiskSliceZero]

@[simp]
theorem sliceZeroCoeff_zero (k : ℕ) : sliceZeroCoeff 0 k = 0 := by
  simp [sliceZeroCoeff_def]

@[simp]
theorem sliceZeroCoeff_add (q₁ q₂ : SymmetricBidiskSpace) (k : ℕ) :
    sliceZeroCoeff (q₁ + q₂) k = sliceZeroCoeff q₁ k + sliceZeroCoeff q₂ k := by
  simp [sliceZeroCoeff_def, map_add]

@[simp]
theorem sliceZeroCoeff_smul (c : ℂ) (q : SymmetricBidiskSpace) (k : ℕ) :
    sliceZeroCoeff (c • q) k = c * sliceZeroCoeff q k := by
  simp [sliceZeroCoeff_def, map_smul]

/-- Coordinate formula relating `rudinBasis.repr` and `sliceZeroCoeff`:
`rudinBasis.repr q k = √(k + 1) * sliceZeroCoeff q k`. -/
theorem rudinBasis_repr_eq_sqrt_mul_sliceZeroCoeff (q : SymmetricBidiskSpace) (k : ℕ) :
    rudinBasis.repr q k = (Real.sqrt ((k : ℝ) + 1) : ℂ) * sliceZeroCoeff q k := by
  rw [sliceZeroCoeff_eq_hardyBasis_repr, rudinBasis_repr]

private lemma inner_pow_adjoint_bergmanCompression_left (k : ℕ)
    (q₁ q₂ : SymmetricBidiskSpace) :
    ⟪((ContinuousLinearMap.adjoint bergmanCompression) ^ k) q₂, q₁⟫_ℂ =
      ⟪q₂, (bergmanCompression ^ k) q₁⟫_ℂ := by
  induction k generalizing q₁ q₂ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_left, ih,
      pow_succ, mul_apply_eq_comp]

private lemma rudinBasis_repr_pow_adjoint_bergmanCompression (k j : ℕ)
    (q : SymmetricBidiskSpace) :
    rudinBasis.repr (((ContinuousLinearMap.adjoint bergmanCompression) ^ k) q) j =
      (Real.sqrt ((j : ℝ) + 1) : ℂ) * sliceZeroCoeff q (j + k) := by
  rw [rudinBasis_repr, coe_pow_adjoint_bergmanCompression_one,
    hardyBasis_repr_pow_adjoint_coordShift,
    show (![0, j] : Fin 2 → ℕ) + Pi.single 1 k = ![0, j + k] by ext i; fin_cases i <;> simp,
    ← sliceZeroCoeff_eq_hardyBasis_repr]

/-- Exact weighted coefficient expansion of `⟪q₂, (bergmanCompression ^ k) q₁⟫_ℂ`:
$\sum_{j=0}^\infty (j + 1) q_{1, j} \overline{q_{2, j+k}} = \langle q_2, B^k q_1 \rangle$. -/
theorem hasSum_weighted_sliceZeroCoeff_mul (q₁ q₂ : SymmetricBidiskSpace) (k : ℕ) :
    HasSum (fun j : ℕ ↦ ((j : ℂ) + 1) * sliceZeroCoeff q₁ j * star (sliceZeroCoeff q₂ (j + k)))
      ⟪q₂, (bergmanCompression ^ k) q₁⟫_ℂ := by
  rw [← inner_pow_adjoint_bergmanCompression_left]
  refine (rudinBasis.hasSum_inner_mul_inner
    (((ContinuousLinearMap.adjoint bergmanCompression) ^ k) q₂) q₁).congr_fun fun j ↦ ?_
  have h1 : ⟪rudinBasis j, q₁⟫_ℂ =
      (Real.sqrt ((j : ℝ) + 1) : ℂ) * sliceZeroCoeff q₁ j := by
    rw [← rudinBasis.repr_apply_apply, rudinBasis_repr_eq_sqrt_mul_sliceZeroCoeff]
  have h2 : ⟪((ContinuousLinearMap.adjoint bergmanCompression) ^ k) q₂, rudinBasis j⟫_ℂ =
      (Real.sqrt ((j : ℝ) + 1) : ℂ) * star (sliceZeroCoeff q₂ (j + k)) := by
    rw [← inner_conj_symm, ← rudinBasis.repr_apply_apply,
      rudinBasis_repr_pow_adjoint_bergmanCompression, map_mul, Complex.conj_ofReal,
      ← Complex.star_def]
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hsq : (Real.sqrt ((j : ℝ) + 1) : ℂ) * (Real.sqrt ((j : ℝ) + 1) : ℂ) = (j : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
  rw [h1, h2]
  symm
  calc
    ((Real.sqrt ((j : ℝ) + 1) : ℂ) * star (sliceZeroCoeff q₂ (j + k))) *
        ((Real.sqrt ((j : ℝ) + 1) : ℂ) * sliceZeroCoeff q₁ j)
        = ((Real.sqrt ((j : ℝ) + 1) : ℂ) * (Real.sqrt ((j : ℝ) + 1) : ℂ)) *
            sliceZeroCoeff q₁ j * star (sliceZeroCoeff q₂ (j + k)) := by ring
    _ = ((j : ℂ) + 1) * sliceZeroCoeff q₁ j * star (sliceZeroCoeff q₂ (j + k)) := by rw [hsq]

/-- Unconditional summability of the $(j + 1)$-weighted shifted slice-coefficient product for
every `q₁, q₂ : SymmetricBidiskSpace` and `k : ℕ`. -/
theorem summable_weighted_sliceZeroCoeff_mul (q₁ q₂ : SymmetricBidiskSpace) (k : ℕ) :
    Summable (fun j : ℕ ↦
      ((j : ℂ) + 1) * sliceZeroCoeff q₁ j * star (sliceZeroCoeff q₂ (j + k))) :=
  (hasSum_weighted_sliceZeroCoeff_mul q₁ q₂ k).summable

/-- Swapped/conjugate weighted coefficient expansion of `⟪(bergmanCompression ^ k) q₂, q₁⟫_ℂ`:
$\sum_{j=0}^\infty (j + 1) q_{1, j+k} \overline{q_{2, j}} = \langle B^k q_2, q_1 \rangle$. -/
theorem hasSum_weighted_sliceZeroCoeff_shift_mul (q₁ q₂ : SymmetricBidiskSpace) (k : ℕ) :
    HasSum (fun j : ℕ ↦ ((j : ℂ) + 1) * sliceZeroCoeff q₁ (j + k) * star (sliceZeroCoeff q₂ j))
      ⟪(bergmanCompression ^ k) q₂, q₁⟫_ℂ := by
  have hconj := (hasSum_weighted_sliceZeroCoeff_mul q₂ q₁ k).map (starRingEnd ℂ)
    Complex.continuous_conj
  rw [inner_conj_symm] at hconj
  refine hconj.congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, map_mul, map_add, Complex.conj_natCast, map_one,
    Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private lemma inner_eq_zero_of_quad_eq_zero {T : SymmetricBidiskSpace →L[ℂ] SymmetricBidiskSpace}
    {W : Submodule ℂ SymmetricBidiskSpace} (hquad : ∀ q ∈ W, ⟪T q, q⟫_ℂ = 0)
    {w₁ w₂ : SymmetricBidiskSpace} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) :
    ⟪T w₁, w₂⟫_ℂ = 0 := by
  have h1 := hquad (w₁ + w₂) (W.add_mem hw₁ hw₂)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hquad w₁ hw₁, hquad w₂ hw₂] at h1
  have h2 := hquad (w₁ + Complex.I • w₂) (W.add_mem hw₁ (W.smul_mem Complex.I hw₂))
  rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
    inner_smul_right, inner_smul_left, inner_smul_right, hquad w₁ hw₁, hquad w₂ hw₂,
    Complex.conj_I] at h2
  have h2_eq : Complex.I * (⟪T w₁, w₂⟫_ℂ - ⟪T w₂, w₁⟫_ℂ) = 0 := by
    linear_combination h2
  have hdiff : ⟪T w₁, w₂⟫_ℂ - ⟪T w₂, w₁⟫_ℂ = 0 :=
    (mul_eq_zero.mp h2_eq).resolve_left Complex.I_ne_zero
  have hsum_two : (2 : ℂ) * ⟪T w₁, w₂⟫_ℂ = 0 := by
    linear_combination h1 + hdiff
  exact (mul_eq_zero.mp hsum_two).resolve_left two_ne_zero

/-- **Weighted coefficient characterization of wandering subspaces of $B$**: a closed subspace
`W : Submodule ℂ SymmetricBidiskSpace` is the wandering subspace of a closed `bergmanCompression`-
invariant subspace `M` if and only if every `q ∈ W` and every `k > 0` satisfy both $(j + 1)$-
weighted orthogonality relations
$\sum_{j=0}^\infty (j + 1) q_j \overline{q_{j+k}} = 0$ and
$\sum_{j=0}^\infty (j + 1) q_{j+k} \overline{q_j} = 0$. -/
theorem exists_invariant_wanderingSubspace_eq_iff_weighted_sliceZeroCoeff
    {W : Submodule ℂ SymmetricBidiskSpace}
    (hW : IsClosed (W : Set SymmetricBidiskSpace)) :
    (∃ M : Submodule ℂ SymmetricBidiskSpace,
      IsClosed (M : Set SymmetricBidiskSpace) ∧
        M.map bergmanCompression.toLinearMap ≤ M ∧
        bergmanCompression.wanderingSubmodule M = W) ↔
      ∀ q ∈ W, ∀ k : ℕ, 0 < k →
        (∑' j : ℕ, ((j : ℂ) + 1) * sliceZeroCoeff q j * star (sliceZeroCoeff q (j + k)) = 0) ∧
          (∑' j : ℕ, ((j : ℂ) + 1) * sliceZeroCoeff q (j + k) * star (sliceZeroCoeff q j) = 0) :=
by
  refine ⟨?_, fun hcoeff ↦ ?_⟩
  · rintro ⟨M, _, hM_inv, rfl⟩ q hq k hk
    have hpow_mem : ∀ m : ℕ, (bergmanCompression ^ m) q ∈ M := fun m ↦ by
      induction m with
      | zero => simpa using hq.1
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hM_inv ⟨(bergmanCompression ^ m) q, ih, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have horth : ⟪(bergmanCompression ^ (m + 1)) q, q⟫_ℂ = 0 := by
      rw [pow_succ', mul_apply_eq_comp]
      exact (bergmanCompression.mem_wanderingSubmodule_iff M).mp hq |>.2 _ (hpow_mem m)
    have horth_symm : ⟪q, (bergmanCompression ^ (m + 1)) q⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp horth
    exact ⟨(hasSum_weighted_sliceZeroCoeff_mul q q (m + 1)).tsum_eq.trans horth_symm,
      (hasSum_weighted_sliceZeroCoeff_shift_mul q q (m + 1)).tsum_eq.trans horth⟩
  · have hortho : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ k : ℕ, 1 ≤ k →
        ⟪(bergmanCompression ^ k) w₁, w₂⟫_ℂ = 0 := fun w₁ hw₁ w₂ hw₂ k hk ↦ by
      refine inner_eq_zero_of_quad_eq_zero (fun q hq ↦ ?_) hw₁ hw₂
      rw [← (hasSum_weighted_sliceZeroCoeff_shift_mul q q k).tsum_eq]
      exact (hcoeff q hq k hk).2
    refine ⟨bergmanCompression.generatedInvariantSubspace W,
      bergmanCompression.isClosed_generatedInvariantSubspace W,
      bergmanCompression.map_generatedInvariantSubspace_le W,
      bergmanCompression.wanderingSubmodule_generatedInvariantSubspace_eq
        (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two))
        one_div_sqrt_two_mul_norm_le_norm_bergmanCompression hW hortho⟩

/-! ### Section 3: Counterexamples to the Unweighted Equation `(2)` on Genuine Carriers -/

/-- The polynomial $q(z, w) = 1 + z + w = p_0(z, w) + p_1(z, w)$ in `SymmetricBidiskSpace`. -/
def unweightedCoeffWitnessVec : SymmetricBidiskSpace :=
  ⟨rudinPoly 0 + rudinPoly 1,
    rudinSubspace.add_mem (rudinPoly_mem_rudinSubspace 0) (rudinPoly_mem_rudinSubspace 1)⟩

/-- Definitional expansion of `unweightedCoeffWitnessVec`. -/
theorem unweightedCoeffWitnessVec_def :
    unweightedCoeffWitnessVec =
      ⟨rudinPoly 0 + rudinPoly 1,
        rudinSubspace.add_mem (rudinPoly_mem_rudinSubspace 0) (rudinPoly_mem_rudinSubspace 1)⟩ := by
  rfl

@[simp, grind =]
theorem coe_unweightedCoeffWitnessVec :
    (unweightedCoeffWitnessVec : PolydiskHardySpace (Fin 2)) = rudinPoly 0 + rudinPoly 1 := by
  rfl

/-- The one-dimensional closed subspace $\mathbb{C} \cdot (1 + z + w)$ of `SymmetricBidiskSpace`. -/
def unweightedCoeffWitnessSubspace : Submodule ℂ SymmetricBidiskSpace :=
  Submodule.span ℂ {unweightedCoeffWitnessVec}

/-- Definitional expansion of `unweightedCoeffWitnessSubspace`. -/
theorem unweightedCoeffWitnessSubspace_def :
    unweightedCoeffWitnessSubspace = Submodule.span ℂ {unweightedCoeffWitnessVec} := by
  rfl

private lemma sliceZeroCoeff_unweightedCoeffWitnessVec (j : ℕ) :
    sliceZeroCoeff unweightedCoeffWitnessVec j = if j = 0 ∨ j = 1 then 1 else 0 := by
  rw [sliceZeroCoeff_eq_hardyBasis_repr, coe_unweightedCoeffWitnessVec, map_add, lp.coeFn_add,
    Pi.add_apply, hardyBasis_repr_rudinPoly, hardyBasis_repr_rudinPoly]
  rcases j with _ | _ | j <;> simp

/-- **Sufficiency counterexample to unweighted Equation `(2)`**: the 1-dimensional closed nonzero
subspace `unweightedCoeffWitnessSubspace` spanned by $q(z, w) = 1 + z + w$ satisfies both
unweighted series equations $\sum_{j=0}^\infty j q_j \overline{q_{j+k}} = 0$ and
$\sum_{j=0}^\infty j q_{j+k} \overline{q_j} = 0$ (with unconditionally summable summands) for every
`q` in the subspace and every `k > 0`, yet is not `bergmanCompression.wanderingSubmodule M` for any
`bergmanCompression`-invariant submodule `M`. -/
theorem counterexample_sufficiency_unweighted_sliceZeroCoeff :
    IsClosed (unweightedCoeffWitnessSubspace : Set SymmetricBidiskSpace) ∧
      unweightedCoeffWitnessSubspace ≠ ⊥ ∧
      (∀ q ∈ unweightedCoeffWitnessSubspace, ∀ k : ℕ, 0 < k →
        Summable (fun j : ℕ ↦ (j : ℂ) * sliceZeroCoeff q j * star (sliceZeroCoeff q (j + k))) ∧
          (∑' j : ℕ, (j : ℂ) * sliceZeroCoeff q j * star (sliceZeroCoeff q (j + k)) = 0) ∧
          Summable (fun j : ℕ ↦ (j : ℂ) * sliceZeroCoeff q (j + k) * star (sliceZeroCoeff q j)) ∧
          (∑' j : ℕ, (j : ℂ) * sliceZeroCoeff q (j + k) * star (sliceZeroCoeff q j) = 0)) ∧
      ¬ ∃ M : Submodule ℂ SymmetricBidiskSpace,
        M.map bergmanCompression.toLinearMap ≤ M ∧
          bergmanCompression.wanderingSubmodule M = unweightedCoeffWitnessSubspace := by
  have hclosed : IsClosed (unweightedCoeffWitnessSubspace : Set SymmetricBidiskSpace) := by
    rw [unweightedCoeffWitnessSubspace_def]
    exact (ℂ ∙ unweightedCoeffWitnessVec).isClosed_of_finiteDimensional
  have hv_ne : unweightedCoeffWitnessVec ≠ 0 := fun h0 ↦ by
    have hc0 := congrArg (fun u ↦ sliceZeroCoeff u 0) h0
    simp [sliceZeroCoeff_unweightedCoeffWitnessVec] at hc0
  have hne_bot : unweightedCoeffWitnessSubspace ≠ ⊥ := fun hbot ↦
    hv_ne ((Submodule.mem_bot ℂ).mp
      (hbot ▸ (by rw [unweightedCoeffWitnessSubspace_def]
                  exact Submodule.mem_span_singleton_self _)))
  have hzero_sums : ∀ q ∈ unweightedCoeffWitnessSubspace, ∀ k : ℕ, 0 < k →
      Summable (fun j : ℕ ↦ (j : ℂ) * sliceZeroCoeff q j * star (sliceZeroCoeff q (j + k))) ∧
        (∑' j : ℕ, (j : ℂ) * sliceZeroCoeff q j * star (sliceZeroCoeff q (j + k)) = 0) ∧
        Summable (fun j : ℕ ↦ (j : ℂ) * sliceZeroCoeff q (j + k) * star (sliceZeroCoeff q j)) ∧
        (∑' j : ℕ, (j : ℂ) * sliceZeroCoeff q (j + k) * star (sliceZeroCoeff q j) = 0) := by
    intro q hq k hk
    rw [unweightedCoeffWitnessSubspace_def, Submodule.mem_span_singleton] at hq
    rcases hq with ⟨c, rfl⟩
    have hf1 : (fun j : ℕ ↦
        (j : ℂ) * sliceZeroCoeff (c • unweightedCoeffWitnessVec) j *
          star (sliceZeroCoeff (c • unweightedCoeffWitnessVec) (j + k))) = 0 := by
      ext j
      cases j with
      | zero => simp
      | succ m =>
        have hge2 : ¬ (m + 1 + k = 0 ∨ m + 1 + k = 1) := by omega
        simp_rw [sliceZeroCoeff_smul]
        rw [sliceZeroCoeff_unweightedCoeffWitnessVec (m + 1 + k), ite_eq_right hge2]
        simp
    have hf2 : (fun j : ℕ ↦
        (j : ℂ) * sliceZeroCoeff (c • unweightedCoeffWitnessVec) (j + k) *
          star (sliceZeroCoeff (c • unweightedCoeffWitnessVec) j)) = 0 := by
      ext j
      cases j with
      | zero => simp
      | succ m =>
        have hge2 : ¬ (m + 1 + k = 0 ∨ m + 1 + k = 1) := by omega
        simp_rw [sliceZeroCoeff_smul]
        rw [sliceZeroCoeff_unweightedCoeffWitnessVec (m + 1 + k), ite_eq_right hge2]
        simp
    rw [hf1, hf2]
    exact ⟨summable_zero, tsum_zero, summable_zero, tsum_zero⟩
  have hinner_one : ⟪bergmanCompression unweightedCoeffWitnessVec,
      unweightedCoeffWitnessVec⟫_ℂ = 1 := by
    have hs := hasSum_weighted_sliceZeroCoeff_shift_mul
      unweightedCoeffWitnessVec unweightedCoeffWitnessVec 1
    rw [pow_one] at hs
    refine hs.unique ?_
    have hsingle : (fun j : ℕ ↦ ((j : ℂ) + 1) *
        sliceZeroCoeff unweightedCoeffWitnessVec (j + 1) *
          star (sliceZeroCoeff unweightedCoeffWitnessVec j)) =
        fun j : ℕ ↦ if j = 0 then 1 else 0 := by
      ext j
      cases j with
      | zero => simp [sliceZeroCoeff_unweightedCoeffWitnessVec]
      | succ m =>
        have hge2 : ¬ (m + 1 + 1 = 0 ∨ m + 1 + 1 = 1) := by omega
        rw [sliceZeroCoeff_unweightedCoeffWitnessVec (m + 1 + 1), ite_eq_right hge2]
        simp
    rw [hsingle]
    exact hasSum_ite_eq 0 1
  have hno_M : ¬ ∃ M : Submodule ℂ SymmetricBidiskSpace,
      M.map bergmanCompression.toLinearMap ≤ M ∧
        bergmanCompression.wanderingSubmodule M = unweightedCoeffWitnessSubspace := by
    rintro ⟨M, _, hWM⟩
    have hv_mem : unweightedCoeffWitnessVec ∈ bergmanCompression.wanderingSubmodule M := by
      rw [hWM, unweightedCoeffWitnessSubspace_def]
      exact Submodule.mem_span_singleton_self _
    have h0 := (bergmanCompression.mem_wanderingSubmodule_iff M).mp hv_mem |>.2
      unweightedCoeffWitnessVec hv_mem.1
    exact one_ne_zero (hinner_one.symm.trans h0)
  exact ⟨hclosed, hne_bot, hzero_sums, hno_M⟩

private lemma half_mem_ball : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]; norm_num

/-- The closed `bergmanCompression`-invariant subspace of `SymmetricBidiskSpace` corresponding
under `bergmanToRudinEquiv` to $\{f \in A^2(\mathbb{D}) : f(1/2) = 0\}$. -/
def halfZeroBergmanSubspace : Submodule ℂ SymmetricBidiskSpace :=
  (LinearMap.ker
    (Complex.DiskBergmanSpace.evalCLM 2 (1 / 2 : ℂ)
      (by rw [mem_ball_zero_iff]; norm_num)).toLinearMap).map
    (bergmanToRudinEquiv.toLinearEquiv :
      Complex.DiskBergmanSpace 2 →ₗ[ℂ] SymmetricBidiskSpace)

/-- Definitional expansion of `halfZeroBergmanSubspace`. -/
theorem halfZeroBergmanSubspace_def :
    halfZeroBergmanSubspace =
      (LinearMap.ker
        (Complex.DiskBergmanSpace.evalCLM 2 (1 / 2 : ℂ)
          (by rw [mem_ball_zero_iff]; norm_num)).toLinearMap).map
        (bergmanToRudinEquiv.toLinearEquiv :
          Complex.DiskBergmanSpace 2 →ₗ[ℂ] SymmetricBidiskSpace) := by
  rfl

/-- `halfZeroBergmanSubspace` is norm-closed in `SymmetricBidiskSpace`. -/
theorem isClosed_halfZeroBergmanSubspace :
    IsClosed (halfZeroBergmanSubspace : Set SymmetricBidiskSpace) := by
  rw [halfZeroBergmanSubspace_def, Submodule.map_coe]
  exact bergmanToRudinEquiv.toHomeomorph.isClosedMap _
    ((Complex.DiskBergmanSpace.evalCLM 2 (1 / 2 : ℂ) half_mem_ball).isClosed_ker)

/-- `halfZeroBergmanSubspace` is invariant under `bergmanCompression`. -/
theorem map_bergmanCompression_halfZeroBergmanSubspace_le :
    halfZeroBergmanSubspace.map bergmanCompression.toLinearMap ≤ halfZeroBergmanSubspace := by
  rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
  rw [halfZeroBergmanSubspace_def, Submodule.mem_map]
  refine ⟨Complex.DiskBergmanSpace.shift f, ?_, bergmanToRudinEquiv_shift f⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Complex.DiskBergmanSpace.evalCLM_apply] at hf ⊢
  rw [Complex.DiskBergmanSpace.shift_apply_of_mem f half_mem_ball, hf, mul_zero]

private lemma hasSum_nat_mul_pow {r : ℂ} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * r ^ n) (r / (1 - r) ^ 2) := by
  have hsumm : Summable (fun n : ℕ ↦ (n : ℂ) * r ^ n) := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_pow, Complex.norm_natCast] using
      summable_norm_pow_mul_geometric_of_norm_lt_one 1 hr
  let L : ℂ := ∑' n : ℕ, (n : ℂ) * r ^ n
  have hL : HasSum (fun n : ℕ ↦ (n : ℂ) * r ^ n) L := hsumm.hasSum
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℂ) * r ^ n) 1).mpr hL
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] at hshift
  have hrhs := (hL.mul_left r).add ((hasSum_geometric_of_norm_lt_one hr).mul_left r)
  have heq : L = r * L + r * (1 - r)⁻¹ :=
    hshift.unique (hrhs.congr_fun fun n ↦ by push_cast; rw [pow_succ']; ring)
  have h1r : (1 - r) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hr; exact lt_irrefl 1 hr
  have hL_val : L = r / (1 - r) ^ 2 := by
    have hmul : (1 - r) * L = r * (1 - r)⁻¹ := by linear_combination heq
    calc
      L = ((1 - r) * L) / (1 - r) := by field_simp [h1r]
      _ = (r * (1 - r)⁻¹) / (1 - r) := by rw [hmul]
      _ = r / (1 - r) ^ 2 := by field_simp [h1r]
  rwa [hL_val] at hL

private lemma hasSum_succ_mul_pow {r : ℂ} (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * r ^ n) (((1 - r) ^ 2)⁻¹) := by
  have h := (hasSum_nat_mul_pow hr).add (hasSum_geometric_of_norm_lt_one hr)
  have h1r : (1 - r) ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
    rw [← h0, norm_one] at hr; exact lt_irrefl 1 hr
  have h' : HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) * r ^ n) (r / (1 - r) ^ 2 + (1 - r)⁻¹) :=
    h.congr_fun fun n ↦ by ring
  rwa [show r / (1 - r) ^ 2 + (1 - r)⁻¹ = ((1 - r) ^ 2)⁻¹ by field_simp [h1r]; ring] at h'

private def halfZeroWanderingCoord (n : ℕ) : ℂ :=
  if n = 0 then 7 / 16
  else (Real.sqrt ((n : ℝ) + 1) : ℂ) * (-(9 / 16 : ℂ) * (1 / 2 : ℂ) ^ n)

private lemma memℓp_halfZeroWanderingCoord : Memℓp halfZeroWanderingCoord 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff 1]
  have hdom : Summable (fun k : ℕ ↦ ((k : ℝ) + 2) * (1 / 4 : ℝ) ^ (k + 1)) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * (1 / 4 : ℝ) ^ k) := by
      simpa [abs_of_pos] using
        summable_norm_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num)
    have h2 : Summable (fun k : ℕ ↦ (2 : ℝ) * (1 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    exact ((h1.add h2).mul_right (1 / 4 : ℝ)).congr fun k ↦ by rw [pow_succ]; ring
  refine (hdom.mul_left ((9 / 16 : ℝ) ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  dsimp only [halfZeroWanderingCoord]
  rw [ite_eq_right (Nat.succ_ne_zero k), norm_mul, norm_mul, norm_neg, norm_pow,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity)]
  have hn9 : ‖(9 / 16 : ℂ)‖ = 9 / 16 := by norm_num
  have hn2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hn9, hn2, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
  norm_num
  linarith [sq_nonneg ((1 / 2 : ℝ) ^ (k + 1))]

/-- The wandering vector in `SymmetricBidiskSpace` corresponding to
$g(z) = 1 - \frac{9}{16}(1 - z/2)^{-2} \in A^2(\mathbb{D})$, with slice coefficients $q_0 = 7/16$
and $q_n = -\frac{9}{16} 2^{-n}$ for $n \ge 1$. -/
def halfZeroWanderingVec : SymmetricBidiskSpace :=
  rudinBasis.repr.symm ⟨halfZeroWanderingCoord, memℓp_halfZeroWanderingCoord⟩

/-- The `0`-th slice coefficient of `halfZeroWanderingVec` is `7 / 16`. -/
theorem sliceZeroCoeff_halfZeroWanderingVec_zero :
    sliceZeroCoeff halfZeroWanderingVec 0 = 7 / 16 := by
  have h := rudinBasis_repr_eq_sqrt_mul_sliceZeroCoeff halfZeroWanderingVec 0
  change (rudinBasis.repr (rudinBasis.repr.symm _)) 0 = _ at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  change halfZeroWanderingCoord 0 = _ at h
  simp [halfZeroWanderingCoord] at h
  exact h.symm

/-- For every `n : ℕ`,
`sliceZeroCoeff halfZeroWanderingVec (n + 1) = -(9 / 16) * (1 / 2) ^ (n + 1)`. -/
theorem sliceZeroCoeff_halfZeroWanderingVec_succ (n : ℕ) :
    sliceZeroCoeff halfZeroWanderingVec (n + 1) =
      -(9 / 16 : ℂ) * (1 / 2 : ℂ) ^ (n + 1) := by
  have h := rudinBasis_repr_eq_sqrt_mul_sliceZeroCoeff halfZeroWanderingVec (n + 1)
  change (rudinBasis.repr (rudinBasis.repr.symm _)) (n + 1) = _ at h
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  change halfZeroWanderingCoord (n + 1) = _ at h
  dsimp only [halfZeroWanderingCoord] at h
  rw [ite_eq_right (Nat.succ_ne_zero n)] at h
  have hne : (Real.sqrt (((n + 1 : ℕ) : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_left_cancel₀ hne h.symm

private lemma taylorCoeff_symm_halfZeroWanderingVec (n : ℕ) :
    Complex.DiskBergmanSpace.taylorCoeffCLM 2 n (bergmanToRudinEquiv.symm halfZeroWanderingVec) =
      if n = 0 then 7 / 16 else -(9 / 16 : ℂ) * ((n : ℂ) + 1) * (1 / 2 : ℂ) ^ n := by
  have hrepr : Complex.DiskBergmanSpace.orthonormalBasis.repr
      (bergmanToRudinEquiv.symm halfZeroWanderingVec) n =
      rudinBasis.repr halfZeroWanderingVec n := by
    rw [bergmanToRudinEquiv_def]
    simp
  rw [Complex.DiskBergmanSpace.orthonormalBasis_repr_apply] at hrepr
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hne : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hsq : (Real.sqrt ((n : ℝ) + 1) : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) = (n : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
  rw [rudinBasis_repr_eq_sqrt_mul_sliceZeroCoeff] at hrepr
  have hmul := congrArg ((Real.sqrt ((n : ℝ) + 1) : ℂ) * ·) hrepr
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, ← mul_assoc, hsq] at hmul
  rw [hmul]
  cases n with
  | zero =>
    simp [sliceZeroCoeff_halfZeroWanderingVec_zero]
  | succ k =>
    rw [ite_eq_right (Nat.succ_ne_zero k), sliceZeroCoeff_halfZeroWanderingVec_succ]
    ring

/-- `halfZeroWanderingVec` belongs to the wandering subspace
`bergmanCompression.wanderingSubmodule halfZeroBergmanSubspace`. -/
theorem halfZeroWanderingVec_mem_wanderingSubspace :
    halfZeroWanderingVec ∈ bergmanCompression.wanderingSubmodule halfZeroBergmanSubspace := by
  let g : Complex.DiskBergmanSpace 2 := bergmanToRudinEquiv.symm halfZeroWanderingVec
  have hg_eval : g (1 / 2 : ℂ) = 0 := by
    have hts := g.hasSum_taylorCoeffCLM_mul_pow half_mem_ball
    have hquarter : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
    have hsucc := ((hasSum_nat_add_iff'
      (f := fun n : ℕ ↦ ((n : ℂ) + 1) * (1 / 4 : ℂ) ^ n) 1).mpr
      (hasSum_succ_mul_pow hquarter)).mul_left (-(9 / 16 : ℂ))
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_zero, mul_one] at hsucc
    have hval : (-(9 / 16 : ℂ)) * ((((1 - (1 / 4 : ℂ)) ^ 2)⁻¹) - 1) =
        (0 : ℂ) - 7 / 16 := by norm_num
    rw [hval] at hsucc
    refine hts.unique ((hasSum_nat_add_iff' (g := (0 : ℂ))
      (f := fun n : ℕ ↦ Complex.DiskBergmanSpace.taylorCoeffCLM 2 n g * (1 / 2 : ℂ) ^ n) 1).mp ?_)
    rw [Finset.sum_range_one, taylorCoeff_symm_halfZeroWanderingVec 0, ite_eq_left rfl,
      pow_zero, mul_one]
    refine hsucc.congr_fun fun k ↦ ?_
    rw [taylorCoeff_symm_halfZeroWanderingVec (k + 1), ite_eq_right (Nat.succ_ne_zero k)]
    have hpow : (1 / 2 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1) = (1 / 4 : ℂ) ^ (k + 1) := by
      rw [← mul_pow]; norm_num
    calc
      -(9 / 16 : ℂ) * (((k + 1 : ℕ) : ℂ) + 1) * (1 / 2 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1)
          = -(9 / 16 : ℂ) * (((k + 1 : ℕ) : ℂ) + 1) *
              ((1 / 2 : ℂ) ^ (k + 1) * (1 / 2 : ℂ) ^ (k + 1)) := by ring
      _ = -(9 / 16 : ℂ) * ((((k + 1 : ℕ) : ℂ) + 1) * (1 / 4 : ℂ) ^ (k + 1)) := by
            rw [hpow]; ring
  have hg_mem : halfZeroWanderingVec ∈ halfZeroBergmanSubspace := by
    rw [halfZeroBergmanSubspace_def, Submodule.mem_map]
    refine ⟨g, ?_, bergmanToRudinEquiv.apply_symm_apply _⟩
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      Complex.DiskBergmanSpace.evalCLM_apply]
    exact hg_eval
  rw [bergmanCompression.mem_wanderingSubmodule_iff]
  refine ⟨hg_mem, fun y hy ↦ ?_⟩
  rw [halfZeroBergmanSubspace_def, Submodule.mem_map] at hy
  rcases hy with ⟨f, hf, rfl⟩
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Complex.DiskBergmanSpace.evalCLM_apply] at hf
  change ⟪bergmanCompression (bergmanToRudinEquiv f), halfZeroWanderingVec⟫_ℂ = 0
  rw [← bergmanToRudinEquiv_shift, ← bergmanToRudinEquiv.apply_symm_apply halfZeroWanderingVec,
    bergmanToRudinEquiv.inner_map_map]
  change ⟪Complex.DiskBergmanSpace.shift f, g⟫_ℂ = 0
  rw [inner_eq_zero_symm]
  have hinner := Complex.DiskBergmanSpace.orthonormalBasis.hasSum_inner_mul_inner g
    (Complex.DiskBergmanSpace.shift f)
  have hf_sum := f.hasSum_taylorCoeffCLM_mul_pow half_mem_ball
  rw [hf] at hf_sum
  have hshift_sum : HasSum
      (fun n : ℕ ↦ ⟪g, Complex.DiskBergmanSpace.orthonormalBasis n⟫_ℂ *
        ⟪Complex.DiskBergmanSpace.orthonormalBasis n, Complex.DiskBergmanSpace.shift f⟫_ℂ) 0 := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : ⟪g, Complex.DiskBergmanSpace.orthonormalBasis 0⟫_ℂ *
        ⟪Complex.DiskBergmanSpace.orthonormalBasis 0, Complex.DiskBergmanSpace.shift f⟫_ℂ = 0 := by
      rw [← Complex.DiskBergmanSpace.orthonormalBasis.repr_apply_apply,
        Complex.DiskBergmanSpace.orthonormalBasis_repr_apply,
        Complex.DiskBergmanSpace.taylorCoeffCLM_shift_zero, mul_zero, mul_zero]
    simp only [Finset.sum_range_one, h0, sub_zero]
    simpa only [mul_zero] using (hf_sum.mul_left (-(9 / 32 : ℂ))).congr_fun fun k ↦ by
      have h1 : ⟪Complex.DiskBergmanSpace.orthonormalBasis (k + 1),
          Complex.DiskBergmanSpace.shift f⟫_ℂ =
          (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℂ)⁻¹ *
            Complex.DiskBergmanSpace.taylorCoeffCLM 2 k f := by
        rw [← Complex.DiskBergmanSpace.orthonormalBasis.repr_apply_apply,
          Complex.DiskBergmanSpace.orthonormalBasis_repr_apply,
          Complex.DiskBergmanSpace.taylorCoeffCLM_shift_succ]
      have h2 : ⟪g, Complex.DiskBergmanSpace.orthonormalBasis (k + 1)⟫_ℂ =
          (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℂ)⁻¹ *
            (-(9 / 16 : ℂ) * (((k + 1 : ℕ) : ℂ) + 1) * (1 / 2 : ℂ) ^ (k + 1)) := by
        rw [← inner_conj_symm, ← Complex.DiskBergmanSpace.orthonormalBasis.repr_apply_apply,
          Complex.DiskBergmanSpace.orthonormalBasis_repr_apply,
          taylorCoeff_symm_halfZeroWanderingVec (k + 1), ite_eq_right (Nat.succ_ne_zero k)]
        simp [Complex.conj_ofReal, map_ofNat]
      rw [h1, h2]
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      have hsq : (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℂ) *
          (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℂ) = ((k + 1 : ℕ) : ℂ) + 1 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]; push_cast; rfl
      have hne_c : (((k + 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast hpos.ne'
      symm
      calc
        -(9 / 32 : ℂ) * (Complex.DiskBergmanSpace.taylorCoeffCLM 2 k f * (1 / 2 : ℂ) ^ k)
            = (((Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℂ) *
                (Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℂ))⁻¹ * (((k + 1 : ℕ) : ℂ) + 1)) *
                (-(9 / 16 : ℂ) * ((1 / 2 : ℂ) ^ k * (1 / 2 : ℂ)) *
                  Complex.DiskBergmanSpace.taylorCoeffCLM 2 k f) := by
                    rw [hsq, inv_mul_cancel₀ hne_c, one_mul]; ring
        _ = ((Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℂ)⁻¹ *
              (-(9 / 16 : ℂ) * (((k + 1 : ℕ) : ℂ) + 1) * (1 / 2 : ℂ) ^ (k + 1))) *
              ((Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) : ℂ)⁻¹ *
                Complex.DiskBergmanSpace.taylorCoeffCLM 2 k f) := by
                  rw [mul_inv, pow_succ]; ring
  exact hinner.unique hshift_sum

/-- **Necessity counterexample to the unweighted slice-coefficient condition**:
`halfZeroBergmanSubspace` is a closed `bergmanCompression`-invariant subspace of
`SymmetricBidiskSpace` and `halfZeroWanderingVec` belongs to its wandering subspace, yet the
unweighted $k = 1$ series $\sum_{j=0}^\infty j q_j \overline{q_{j+1}}$ converges unconditionally to
$9 / 128 \neq 0$. -/
theorem counterexample_necessity_unweighted_sliceZeroCoeff :
    IsClosed (halfZeroBergmanSubspace : Set SymmetricBidiskSpace) ∧
      halfZeroBergmanSubspace.map bergmanCompression.toLinearMap ≤ halfZeroBergmanSubspace ∧
      halfZeroWanderingVec ∈ bergmanCompression.wanderingSubmodule halfZeroBergmanSubspace ∧
      Summable (fun j : ℕ ↦
        (j : ℂ) * sliceZeroCoeff halfZeroWanderingVec j *
          star (sliceZeroCoeff halfZeroWanderingVec (j + 1))) ∧
      (∑' j : ℕ,
        (j : ℂ) * sliceZeroCoeff halfZeroWanderingVec j *
          star (sliceZeroCoeff halfZeroWanderingVec (j + 1)) = (9 : ℂ) / 128) ∧
      (∑' j : ℕ,
        (j : ℂ) * sliceZeroCoeff halfZeroWanderingVec j *
          star (sliceZeroCoeff halfZeroWanderingVec (j + 1)) ≠ 0) := by
  have hquarter : ‖(1 / 4 : ℂ)‖ < 1 := by norm_num
  have hhas : HasSum (fun j : ℕ ↦
      (j : ℂ) * sliceZeroCoeff halfZeroWanderingVec j *
        star (sliceZeroCoeff halfZeroWanderingVec (j + 1))) ((9 : ℂ) / 128) := by
    have hbase := (hasSum_nat_mul_pow hquarter).mul_left ((81 : ℂ) / 512)
    have hval : ((81 : ℂ) / 512) * ((1 / 4 : ℂ) / (1 - (1 / 4 : ℂ)) ^ 2) = (9 : ℂ) / 128 := by
      norm_num
    rw [hval] at hbase
    refine hbase.congr_fun fun j ↦ ?_
    cases j with
    | zero => simp
    | succ m =>
      rw [sliceZeroCoeff_halfZeroWanderingVec_succ m,
        sliceZeroCoeff_halfZeroWanderingVec_succ (m + 1)]
      simp only [Complex.star_def, map_mul, map_neg, map_div₀, map_ofNat, map_pow, map_one]
      have hpow : (1 / 2 : ℂ) ^ (m + 1) * (1 / 2 : ℂ) ^ (m + 1) = (1 / 4 : ℂ) ^ (m + 1) := by
        rw [← mul_pow]; norm_num
      rw [pow_succ (1 / 2 : ℂ) (m + 1)]
      symm
      calc
        (81 / 512 : ℂ) * (((m + 1 : ℕ) : ℂ) * (1 / 4 : ℂ) ^ (m + 1))
            = (81 / 512 : ℂ) * ((m + 1 : ℕ) : ℂ) *
                ((1 / 2 : ℂ) ^ (m + 1) * (1 / 2 : ℂ) ^ (m + 1)) := by rw [hpow]; ring
        _ = ((m + 1 : ℕ) : ℂ) * (-(9 / 16 : ℂ) * (1 / 2 : ℂ) ^ (m + 1)) *
              (-(9 / 16 : ℂ) * ((1 / 2 : ℂ) ^ (m + 1) * (1 / 2 : ℂ))) := by ring
  exact ⟨isClosed_halfZeroBergmanSubspace, map_bergmanCompression_halfZeroBergmanSubspace_le,
    halfZeroWanderingVec_mem_wanderingSubspace, hhas.summable, hhas.tsum_eq,
    by rw [hhas.tsum_eq]; norm_num⟩

end Papers.arxiv_2209_08981
