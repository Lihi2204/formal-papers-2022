module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, Max Zeuner, "Pre-measure
   spaces and pre-integration spaces in predicative Bishop-Cheng measure theory",
   arXiv:2207.08684v1, https://arxiv.org/abs/2207.08684, DOI:
   https://doi.org/10.46298/lmcs-20(4:2)2024. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2207_08684.CanonicallyIntegrable
public import Papers.arxiv_2207_08684.DiracPreMeasure
public import Papers.arxiv_2207_08684.LocallyCompactMetric
public import Papers.arxiv_2207_08684.PreIntNorm

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The $L^1$-Completion Theorem (`thm: pre-2.16`) and Intended-Domain Witnesses

This module formalizes Theorem `thm: pre-2.16` from Section 10 of Petrakis and Zeuner,
*Pre-measure spaces and pre-integration spaces in predicative Bishop-Cheng measure theory*,
together with concrete intended-domain Banach-space witnesses verifying joint consistency and
non-degeneracy:
1. **(i) Norm preservation**: the canonical embedding `canonEmbed L : I → CanonRep L` preserves
   `l1NormRaw` and preserves/reflects `l1Rel`, inducing an isometric linear embedding
   `canonEmbedL1LI L : L1Quotient L →ₗᵢ[ℝ] L1Quotient (canonPreIntegrationSpace L)` that
   intertwines `l1IntegralCLM`.
2. **(ii) Density**: `(I, =_{∫}, ‖·‖₁)` is dense in `(I₁, =_{∫}, ‖·‖₁)` via `canonEmbed L`
   (`exists_canonEmbed_l1Norm_lt`, `denseRange_canonEmbedL1LI`,
   `topologicalClosure_range_canonEmbedL1LI`).
3. **(iii) Completeness**: `I₁` is complete with respect to `‖·‖₁`, both in the explicit
   constructive Cauchy-modulus form (`canon_complete_of_cauchy_modulus`) and as a canonical
   Mathlib `CompleteSpace (L1Quotient (canonPreIntegrationSpace L))` instance.
4. **Intended-domain witnesses**: the continuous Lebesgue pre-integration space
   `realLebesguePreIntegrationSpace` on `SuppFun realLCMS` and the end-to-end pre-measure to
   simple-function to `L¹`-completion pipeline over `diracTotalPreMeasure ℕ 0`, both yielding
   nontrivial real Banach spaces.

## Main declarations

- `Papers.arxiv_2207_08684.BishopMeasure.l1NormRaw_canonEmbed`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1Rel_canonEmbed_iff`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbedL1LI`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbedL1LI_apply_mk`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbedL1LI_norm`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbedL1LI_isometry`,
  `Papers.arxiv_2207_08684.BishopMeasure.canonEmbedL1LI_injective`,
  `Papers.arxiv_2207_08684.BishopMeasure.l1IntegralCLM_canonEmbedL1LI`
- `Papers.arxiv_2207_08684.BishopMeasure.exists_canonEmbed_l1Norm_lt`,
  `Papers.arxiv_2207_08684.BishopMeasure.denseRange_canonEmbedL1LI`,
  `Papers.arxiv_2207_08684.BishopMeasure.topologicalClosure_range_canonEmbedL1LI`
- `Papers.arxiv_2207_08684.BishopMeasure.canon_complete_of_cauchy_modulus`,
  `Papers.arxiv_2207_08684.BishopMeasure.instCompleteSpaceL1QuotientCanon`,
  `Papers.arxiv_2207_08684.BishopMeasure.instNontrivialL1QuotientCanon`
- `Papers.arxiv_2207_08684.BishopMeasure.suppFun_integrable`,
  `Papers.arxiv_2207_08684.BishopMeasure.realLebesguePreIntegrationSpace`,
  `Papers.arxiv_2207_08684.BishopMeasure.realLebesgue_cutoffBall_ne_zero`,
  `Papers.arxiv_2207_08684.BishopMeasure.realLebesgue_completion_nontrivial`,
  `Papers.arxiv_2207_08684.BishopMeasure.diracNatPreIntegrationSpace`,
  `Papers.arxiv_2207_08684.BishopMeasure.diracNat_unit_ne_zero`,
  `Papers.arxiv_2207_08684.BishopMeasure.diracNat_completion_nontrivial`

## Source correspondence

`main.tex` (Section 10, lines 4284–4296):
- `\label{thm: pre-2.16}`:
  - `(i)`: `l1NormRaw_canonEmbed`, `l1Rel_canonEmbed_iff`, `canonEmbedL1LI`,
    `canonEmbedL1LI_norm`, `canonEmbedL1LI_isometry`, `canonEmbedL1LI_injective`,
    `l1IntegralCLM_canonEmbedL1LI`
  - `(ii)`: `exists_canonEmbed_l1Norm_lt`, `denseRange_canonEmbedL1LI`,
    `topologicalClosure_range_canonEmbedL1LI`
  - `(iii)`: `canon_complete_of_cauchy_modulus`, `instCompleteSpaceL1QuotientCanon`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_08684.BishopMeasure

open scoped Papers.arxiv_2207_08684.BishopMeasure

universe uᵢ u v

section L1Completion
variable {X : Type u} {I : Type uᵢ} [Setoid X] [Inequality X] [Setoid I] [Nonempty X]

/-! ### 1. Norm Preservation of `canonEmbed` (`thm: pre-2.16 (i)`) -/

private lemma canonSub_canonEmbed_equiv (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    canonSub L (canonEmbed L i) (canonEmbed L j) ≈ canonEmbed L (L.subOp i j) := by
  rw [canonSub_def, PreIntegrationSpace.subOp_def]
  exact Setoid.symm (Setoid.trans (canonEmbed_addOp_equiv L i (L.smulOp (-1) j))
    (canonAdd_congr L (Setoid.refl _) (canonEmbed_smulOp_equiv L (-1) j)))

private lemma canonPreIntegrationSpace_subOp (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α β : CanonRep L) : (canonPreIntegrationSpace L).subOp α β = canonSub L α β := by
  rw [PreIntegrationSpace.subOp_def, canonPreIntegrationSpace_addOp,
    canonPreIntegrationSpace_smulOp, canonSub_def]

private lemma l1NormRaw_canonSub_eq_dist (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α β : CanonRep L) :
    l1NormRaw (canonPreIntegrationSpace L) (canonSub L α β) =
      dist (l1Mk (canonPreIntegrationSpace L) α) (l1Mk (canonPreIntegrationSpace L) β) := by
  rw [l1Quotient_dist_mk, canonPreIntegrationSpace_subOp, l1NormRaw_def]

/-- Norm preservation of `canonEmbed L` at the index level (`thm: pre-2.16 (i)`). -/
theorem l1NormRaw_canonEmbed (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    l1NormRaw (canonPreIntegrationSpace L) (canonEmbed L i) = l1NormRaw L i := by
  rw [l1NormRaw_def, l1NormRaw_def, canonPreIntegrationSpace_integral,
    canonPreIntegrationSpace_absOp,
    canonIntegral_congr L (Setoid.symm (canonEmbed_absOp_equiv L i)), canonIntegral_canonEmbed]

/-- `canonEmbed L` preserves and reflects `l1Rel` (`thm: pre-2.16 (i)`). -/
theorem l1Rel_canonEmbed_iff (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i j : I) :
    l1Rel (canonPreIntegrationSpace L) (canonEmbed L i) (canonEmbed L j) ↔ l1Rel L i j := by
  rw [← l1NormRaw_sub_eq_zero_iff, ← l1NormRaw_sub_eq_zero_iff, canonPreIntegrationSpace_subOp]
  have heqv : canonSub L (canonEmbed L i) (canonEmbed L j) ≈ canonEmbed L (L.subOp i j) :=
    canonSub_canonEmbed_equiv L i j
  rw [l1NormRaw_eq_of_l1Rel (canonPreIntegrationSpace L)
    (l1Rel_of_equiv (canonPreIntegrationSpace L) heqv), l1NormRaw_canonEmbed]

/-- The canonical isometric linear embedding
`L1Quotient L →ₗᵢ[ℝ] L1Quotient (canonPreIntegrationSpace L)` induced by `canonEmbed L`
(`thm: pre-2.16 (i)`). -/
noncomputable def canonEmbedL1LI (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    L1Quotient L →ₗᵢ[ℝ] L1Quotient (canonPreIntegrationSpace L) where
  toFun := Quotient.lift (fun i ↦ l1Mk (canonPreIntegrationSpace L) (canonEmbed L i))
    fun _ _ h ↦ l1Mk_sound ((l1Rel_canonEmbed_iff L _ _).mpr h)
  map_add' x y := l1Quotient_ind (fun i ↦ l1Quotient_ind (fun j ↦ by
    change l1Mk (canonPreIntegrationSpace L) (canonEmbed L (L.addOp i j)) =
      l1Mk (canonPreIntegrationSpace L) (canonEmbed L i) +
        l1Mk (canonPreIntegrationSpace L) (canonEmbed L j)
    rw [← l1Mk_addOp, canonPreIntegrationSpace_addOp, l1Mk_eq_iff]
    exact l1Rel_of_equiv (canonPreIntegrationSpace L) (canonEmbed_addOp_equiv L i j)) y) x
  map_smul' a x := l1Quotient_ind (fun i ↦ by
    change l1Mk (canonPreIntegrationSpace L) (canonEmbed L (L.smulOp a i)) =
      a • l1Mk (canonPreIntegrationSpace L) (canonEmbed L i)
    rw [← l1Mk_smulOp, canonPreIntegrationSpace_smulOp, l1Mk_eq_iff]
    exact l1Rel_of_equiv (canonPreIntegrationSpace L) (canonEmbed_smulOp_equiv L a i)) x
  norm_map' x := l1Quotient_ind (fun i ↦ by
    change ‖l1Mk (canonPreIntegrationSpace L) (canonEmbed L i)‖ = ‖l1Mk L i‖
    rw [l1Quotient_norm_mk, l1Quotient_norm_mk, ← l1NormRaw_def, ← l1NormRaw_def,
      l1NormRaw_canonEmbed]) x

/-- Evaluation of `canonEmbedL1LI` on `l1Mk L i`. -/
@[simp] lemma canonEmbedL1LI_apply_mk (L : PreIntegrationSpace.{uᵢ, u, v} X I) (i : I) :
    canonEmbedL1LI L (l1Mk L i) = l1Mk (canonPreIntegrationSpace L) (canonEmbed L i) := rfl

/-- Norm preservation of `canonEmbedL1LI` (`thm: pre-2.16 (i)`). -/
theorem canonEmbedL1LI_norm (L : PreIntegrationSpace.{uᵢ, u, v} X I) (x : L1Quotient L) :
    ‖canonEmbedL1LI L x‖ = ‖x‖ :=
  (canonEmbedL1LI L).norm_map x

/-- `canonEmbedL1LI` is an isometry (`thm: pre-2.16 (i)`). -/
theorem canonEmbedL1LI_isometry (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Isometry (canonEmbedL1LI L) :=
  (canonEmbedL1LI L).isometry

/-- `canonEmbedL1LI` is injective (`thm: pre-2.16 (i)`). -/
theorem canonEmbedL1LI_injective (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Function.Injective (canonEmbedL1LI L) :=
  (canonEmbedL1LI L).injective

/-- `canonEmbedL1LI` intertwines the continuous linear integral functionals. -/
theorem l1IntegralCLM_canonEmbedL1LI (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (x : L1Quotient L) :
    l1IntegralCLM (canonPreIntegrationSpace L) (canonEmbedL1LI L x) = l1IntegralCLM L x :=
  l1Quotient_ind (fun i ↦ by
    rw [canonEmbedL1LI_apply_mk, l1IntegralCLM_apply_mk, l1IntegralCLM_apply_mk,
      canonPreIntegrationSpace_integral, canonIntegral_canonEmbed]) x

/-! ### 2. Density of `I` in `I₁` (`thm: pre-2.16 (ii)`) -/

/-- Index-level density: every `α : CanonRep L` is arbitrarily `‖·‖₁`-close to `canonEmbed L i`
for some `i : I` (`thm: pre-2.16 (ii)`). -/
theorem exists_canonEmbed_l1Norm_lt (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (α : CanonRep L) {ε : ℝ} (hε : 0 < ε) :
    ∃ i : I, l1NormRaw (canonPreIntegrationSpace L) (canonSub L α (canonEmbed L i)) < ε := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((canon_finSum_approx_tendsto L α).eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨finSum L α N, ?_⟩
  have hb := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hb
  rw [l1NormRaw_def, canonPreIntegrationSpace_integral, canonPreIntegrationSpace_absOp]
  exact lt_of_le_of_lt (le_abs_self _) hb

/-- The canonical embedding `canonEmbedL1LI L` has dense range (`thm: pre-2.16 (ii)`). -/
theorem denseRange_canonEmbedL1LI (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    DenseRange (canonEmbedL1LI L) := by
  rw [Metric.denseRange_iff]
  intro y ε hε
  refine l1Quotient_ind (fun α ↦ ?_) y
  obtain ⟨i, hi⟩ := exists_canonEmbed_l1Norm_lt L α hε
  refine ⟨l1Mk L i, ?_⟩
  rw [canonEmbedL1LI_apply_mk, ← l1NormRaw_canonSub_eq_dist]
  exact hi

/-- The range of `canonEmbedL1LI L` has topological closure equal to `⊤` (`thm: pre-2.16 (ii)`). -/
theorem topologicalClosure_range_canonEmbedL1LI (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    (LinearMap.range (canonEmbedL1LI L).toLinearMap).topologicalClosure = ⊤ :=
  Submodule.dense_iff_topologicalClosure_eq_top.mp (denseRange_canonEmbedL1LI L)

/-! ### 3. Completeness of `I₁` (`thm: pre-2.16 (iii)`) -/

private lemma canonFinSum_telescope_l1Mk (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ → CanonRep L) (M : ℕ+ → ℕ) (K : ℕ+) :
    let Δ : ℕ+ → CanonRep L := fun k ↦
      if k = 1 then Γ (M 1) else canonSub L (Γ (M k)) (Γ (M (k - 1)))
    l1Mk (canonPreIntegrationSpace L) (canonFinSum L Δ K) =
      l1Mk (canonPreIntegrationSpace L) (Γ (M K)) := by
  intro Δ
  have hpnat_rec : ∀ {P : ℕ+ → Prop}, P 1 → (∀ k : ℕ+, P k → P (k + 1)) → ∀ K : ℕ+, P K := by
    intro P h1 hs K
    have h : ∀ n : ℕ, P (natEquivPNat n) := fun n ↦ by
      induction n with
      | zero => rw [natEquivPNat_zero]; exact h1
      | succ n ih =>
        have hn : natEquivPNat (n + 1) = natEquivPNat n + 1 :=
          PNat.coe_inj.mp (by rw [PNat.add_coe, PNat.one_coe, pnat_coe_natEquivPNat,
            pnat_coe_natEquivPNat])
        rw [hn]; exact hs (natEquivPNat n) ih
    have hKe : natEquivPNat ((K : ℕ) - 1) = K :=
      PNat.coe_inj.mp (by rw [pnat_coe_natEquivPNat]; exact Nat.sub_add_cancel K.pos)
    rw [← hKe]; exact h ((K : ℕ) - 1)
  refine hpnat_rec (P := fun K ↦
      l1Mk (canonPreIntegrationSpace L) (canonFinSum L Δ K) =
        l1Mk (canonPreIntegrationSpace L) (Γ (M K))) ?_ ?_ K
  · rw [canonFinSum_one]; simp [Δ]
  · intro k ih
    have hk : k + 1 ≠ 1 := pnat_add_one_ne_one k
    have hΔk : Δ (k + 1) = canonSub L (Γ (M (k + 1))) (Γ (M k)) := by
      simp [Δ, hk, PNat.add_sub]
    rw [canonFinSum_add_one, ← canonPreIntegrationSpace_addOp, l1Mk_addOp, ih, hΔk,
      ← canonPreIntegrationSpace_subOp, l1Mk_subOp, add_sub_cancel]

private lemma summable_two_neg_pnat' : Summable fun n : ℕ+ ↦ (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [← natEquivPNat.summable_iff]
  have hfun : (fun x : ℕ ↦ (2 : ℝ) ^ (-((natEquivPNat x : ℕ+) : ℤ))) =
      fun x : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ x := by
    funext x; rw [pnat_coe_natEquivPNat]; push_cast
    rw [neg_add, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, zpow_neg_one, one_div, inv_pow]
    ring
  change Summable fun x : ℕ ↦ (2 : ℝ) ^ (-((natEquivPNat x : ℕ+) : ℤ))
  rw [hfun]; exact summable_geometric_two.mul_left (1 / 2)

/-- Constructive completeness of `CanonRep L` with respect to `‖·‖₁` (`thm: pre-2.16 (iii)`):
every sequence `Γ : ℕ → CanonRep L` with strictly increasing Cauchy modulus `M : ℕ+ → ℕ`
converges in `l1NormRaw (canonPreIntegrationSpace L)` to some `α : CanonRep L`. -/
theorem canon_complete_of_cauchy_modulus (L : PreIntegrationSpace.{uᵢ, u, v} X I)
    (Γ : ℕ → CanonRep L) (M : ℕ+ → ℕ) (hM : StrictMono M)
    (hcauchy : ∀ (p : ℕ+) (n m : ℕ), M p ≤ n → M p ≤ m →
      l1NormRaw (canonPreIntegrationSpace L) (canonSub L (Γ n) (Γ m)) ≤ (2 : ℝ) ^ (-(p : ℤ))) :
    ∃ α : CanonRep L, Filter.Tendsto
      (fun n : ℕ ↦ l1NormRaw (canonPreIntegrationSpace L) (canonSub L α (Γ n)))
      Filter.atTop (nhds 0) := by
  let Δ : ℕ+ → CanonRep L := fun k ↦
    if k = 1 then Γ (M 1) else canonSub L (Γ (M k)) (Γ (M (k - 1)))
  have hΔ_tail : Summable fun k : ℕ+ ↦ canonIntegral L (canonAbs L (Δ (k + 1))) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ l1NormRaw_nonneg (canonPreIntegrationSpace L) (Δ (k + 1)))
      (fun k ↦ ?_) summable_two_neg_pnat'
    have hk : k + 1 ≠ 1 := pnat_add_one_ne_one k
    have hΔk : Δ (k + 1) = canonSub L (Γ (M (k + 1))) (Γ (M k)) := by
      simp [Δ, hk, PNat.add_sub]
    rw [← canonPreIntegrationSpace_absOp, ← canonPreIntegrationSpace_integral, ← l1NormRaw_def, hΔk]
    exact hcauchy k (M (k + 1)) (M k) (hM.monotone (Nat.le_succ _)) le_rfl
  have hΔ_sum : Summable fun k : ℕ+ ↦ canonIntegral L (canonAbs L (Δ k)) := by
    refine (pnat_summable_shift_iff 1 _).mp ?_
    exact hΔ_tail.congr fun k ↦ by
      have hs : pnatShift 1 k = k + 1 := PNat.coe_inj.mp (by
        rw [pnatShift_coe, PNat.add_coe, PNat.one_coe]; omega)
      rw [hs]
  obtain ⟨α, e, he⟩ := lebesgue_series_exists L Δ hΔ_sum
  have hsub_tend := lebesgue_series_tendsto L Δ hΔ_sum α e he
  have hsub_subseq : Filter.Tendsto
      (fun K : ℕ+ ↦ l1NormRaw (canonPreIntegrationSpace L) (canonSub L α (Γ (M K))))
      Filter.atTop (nhds 0) := by
    refine hsub_tend.congr fun K ↦ ?_
    rw [l1NormRaw_canonSub_eq_dist, ← canonFinSum_telescope_l1Mk L Γ M K,
      ← l1NormRaw_canonSub_eq_dist, l1NormRaw_def, canonPreIntegrationSpace_integral,
      canonPreIntegrationSpace_absOp]
  refine ⟨α, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨p, hp⟩ := exists_nat_one_div_lt (half_pos hε)
  let P : ℕ+ := ⟨p + 1, Nat.succ_pos p⟩
  have hP_lt : (2 : ℝ) ^ (-(P : ℤ)) < ε / 2 := by
    have hpow : (p + 1 : ℝ) ≤ (2 : ℝ) ^ (p + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
    have hinv : ((2 : ℝ) ^ (p + 1))⁻¹ ≤ (p + 1 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hpow
    have hP_eq : (2 : ℝ) ^ (-(P : ℤ)) = ((2 : ℝ) ^ (p + 1))⁻¹ := by
      rw [zpow_neg, zpow_natCast]; rfl
    rw [hP_eq]
    exact lt_of_le_of_lt hinv (by simpa [one_div] using hp)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (hsub_subseq.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  let K : ℕ+ := max P K₀
  have hK_lt : l1NormRaw (canonPreIntegrationSpace L) (canonSub L α (Γ (M K))) < ε / 2 := by
    have hb := hK₀ K (le_max_right P K₀)
    rw [Real.dist_eq, sub_zero] at hb
    exact lt_of_le_of_lt (le_abs_self _) hb
  refine ⟨M P, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1NormRaw_nonneg _ _), l1NormRaw_canonSub_eq_dist]
  have htri : dist (l1Mk (canonPreIntegrationSpace L) α) (l1Mk (canonPreIntegrationSpace L) (Γ n)) ≤
      dist (l1Mk (canonPreIntegrationSpace L) α) (l1Mk (canonPreIntegrationSpace L) (Γ (M K))) +
        dist (l1Mk (canonPreIntegrationSpace L) (Γ (M K)))
          (l1Mk (canonPreIntegrationSpace L) (Γ n)) :=
    dist_triangle _ _ _
  have hc_K : dist (l1Mk (canonPreIntegrationSpace L) (Γ (M K)))
      (l1Mk (canonPreIntegrationSpace L) (Γ n)) ≤ (2 : ℝ) ^ (-(P : ℤ)) := by
    rw [← l1NormRaw_canonSub_eq_dist]
    exact hcauchy P (M K) n (hM.monotone (le_max_left P K₀)) hn
  rw [l1NormRaw_canonSub_eq_dist] at hK_lt
  linarith

/-- Canonical Mathlib `CompleteSpace` (Banach space) instance on
`L1Quotient (canonPreIntegrationSpace L)` (`thm: pre-2.16 (iii)`). -/
noncomputable instance instCompleteSpaceL1QuotientCanon
    (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    CompleteSpace (L1Quotient (canonPreIntegrationSpace L)) := by
  let B : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
  refine Metric.complete_of_convergent_controlled_sequences B
    (fun n ↦ zpow_pos zero_lt_two _) fun u hu ↦ ?_
  let Γ : ℕ → CanonRep L := fun n ↦
    Classical.choose (l1Mk_surjective (canonPreIntegrationSpace L) (u n))
  have hΓ : ∀ n : ℕ, l1Mk (canonPreIntegrationSpace L) (Γ n) = u n :=
    fun n ↦ Classical.choose_spec (l1Mk_surjective (canonPreIntegrationSpace L) (u n))
  let M : ℕ+ → ℕ := fun p ↦ (p : ℕ) - 1
  have hM : StrictMono M := fun p q hpq ↦ by
    have hp := p.pos; have hlt : (p : ℕ) < (q : ℕ) := hpq
    change (p : ℕ) - 1 < (q : ℕ) - 1; omega
  have hcauchy : ∀ (p : ℕ+) (n m : ℕ), M p ≤ n → M p ≤ m →
      l1NormRaw (canonPreIntegrationSpace L) (canonSub L (Γ n) (Γ m)) ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
    intro p n m hn hm
    rw [l1NormRaw_canonSub_eq_dist, hΓ n, hΓ m]
    have hMp : (M p + 1 : ℕ) = (p : ℕ) := Nat.sub_add_cancel p.pos
    have hB : B (M p) = (2 : ℝ) ^ (-(p : ℤ)) := by
      dsimp only [B]; rw [hMp]
    exact le_of_lt (hB ▸ hu (M p) n m hn hm)
  obtain ⟨α, hα⟩ := canon_complete_of_cauchy_modulus L Γ M hM hcauchy
  refine ⟨l1Mk (canonPreIntegrationSpace L) α, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hα ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn' := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1NormRaw_nonneg _ _),
    l1NormRaw_canonSub_eq_dist, hΓ n, dist_comm] at hn'
  exact hn'

/-- For every pre-integration space `L`, the `L¹`-completion
`L1Quotient (canonPreIntegrationSpace L)` is nontrivial (witnessed by `L.pis6`). -/
instance instNontrivialL1QuotientCanon (L : PreIntegrationSpace.{uᵢ, u, v} X I) :
    Nontrivial (L1Quotient (canonPreIntegrationSpace L)) := by
  obtain ⟨p, hp⟩ := L.pis6
  refine nontrivial_of_ne (canonEmbedL1LI L (l1Mk L p)) 0 fun heq ↦ ?_
  have hval := congrArg (l1IntegralCLM (canonPreIntegrationSpace L)) heq
  rw [l1IntegralCLM_canonEmbedL1LI, l1IntegralCLM_apply_mk, hp, map_zero] at hval
  norm_num at hval

end L1Completion

/-! ### 4. Intended-Domain Benchmark Witnesses -/

section RealLebesgueWitness

/-- Local metric setoid on `ℝ` for `realLebesguePreIntegrationSpace`. -/
local instance instSetoidRealMetric : Setoid ℝ := metricSetoid ℝ

/-- Local metric inequality on `ℝ` for `realLebesguePreIntegrationSpace`. -/
local instance instInequalityRealMetric : Inequality ℝ := metricInequality ℝ

/-- Local equality setoid on `SuppFun realLCMS`. -/
local instance instSetoidSuppFunRealLCMS : Setoid (SuppFun realLCMS) :=
  eqSetoid (SuppFun realLCMS)

/-- Every `f : SuppFun realLCMS` is Lebesgue-integrable on `ℝ`. -/
theorem suppFun_integrable (f : SuppFun realLCMS) :
    MeasureTheory.Integrable f MeasureTheory.volume := by
  obtain ⟨m, hm⟩ := f.exists_support_notMem
  exact (f.continuous.continuousOn.integrableOn_compact
    (realLCMS.isCompact_cpt m)).integrable_of_forall_notMem_eq_zero hm

private lemma cutoffBall_lebesgue_ge_two :
    (2 : ℝ) ≤ ∫ x : ℝ, (cutoffBall realLCMS 1 : ℝ → ℝ) x := by
  let x₀ := realLCMS.base
  let s : Set ℝ := Set.Icc (x₀ - 1) (x₀ + 1)
  have hsub : s ⊆ { x : ℝ | dist x x₀ ≤ 1 } := fun x hx ↦ by
    change dist x x₀ ≤ 1
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcongr : ∫ x in s, (cutoffBall realLCMS 1 : ℝ → ℝ) x = ∫ _ in s, (1 : ℝ) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx ↦
      cutoffBall_eq_one realLCMS 1 (by simpa using hsub hx)
  have hvol : ∫ _ in s, (1 : ℝ) = 2 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, MeasureTheory.measureReal_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hle := MeasureTheory.setIntegral_le_integral (suppFun_integrable (cutoffBall realLCMS 1))
    (Filter.Eventually.of_forall (cutoffBall_nonneg realLCMS 1)) (s := s)
  linarith

/-- Continuous Lebesgue pre-integration space on `ℝ` over `SuppFun realLCMS` (`thm: intlcms`). -/
noncomputable def realLebesguePreIntegrationSpace :
    @PreIntegrationSpace.{0, 0, 0} ℝ (SuppFun realLCMS)
      (metricSetoid ℝ) (metricInequality ℝ) (eqSetoid (SuppFun realLCMS)) ⟨realLCMS.base⟩ :=
  lcmsPreIntegrationSpace realLCMS (fun f ↦ ∫ x : ℝ, f x)
    (fun f g ↦ MeasureTheory.integral_add (suppFun_integrable f) (suppFun_integrable g))
    (fun a f ↦ MeasureTheory.integral_smul a f)
    (fun _ hf ↦ MeasureTheory.integral_nonneg hf)
    ⟨cutoffBall realLCMS 1, by linarith [cutoffBall_lebesgue_ge_two]⟩

/-- Integral functional of `realLebesguePreIntegrationSpace`. -/
@[simp] lemma realLebesguePreIntegrationSpace_integral (f : SuppFun realLCMS) :
    @PreIntegrationSpace.integral ℝ (SuppFun realLCMS)
      (metricSetoid ℝ) (metricInequality ℝ) (eqSetoid (SuppFun realLCMS)) ⟨realLCMS.base⟩
      realLebesguePreIntegrationSpace f = ∫ x : ℝ, f x := rfl

/-- Explicit witness that the real Banach space
`L1Quotient (canonPreIntegrationSpace realLebesguePreIntegrationSpace)` is nontrivial: the
embedded unit cutoff `cutoffBall realLCMS 1` is nonzero because its Lebesgue integral is at least
`2`. -/
theorem realLebesgue_cutoffBall_ne_zero :
    @canonEmbedL1LI ℝ (SuppFun realLCMS) (metricSetoid ℝ) (metricInequality ℝ)
      (eqSetoid (SuppFun realLCMS)) ⟨realLCMS.base⟩ realLebesguePreIntegrationSpace
      (@l1Mk ℝ (SuppFun realLCMS) (metricSetoid ℝ) (metricInequality ℝ)
        (eqSetoid (SuppFun realLCMS)) ⟨realLCMS.base⟩ realLebesguePreIntegrationSpace
        (cutoffBall realLCMS 1)) ≠ 0 := by
  intro heq
  have hval := congrArg (@l1IntegralCLM ℝ (CanonRep realLebesguePreIntegrationSpace)
    (metricSetoid ℝ) (metricInequality ℝ)
    (canonSetoid realLebesguePreIntegrationSpace) ⟨realLCMS.base⟩
    (canonPreIntegrationSpace realLebesguePreIntegrationSpace)) heq
  rw [@l1IntegralCLM_canonEmbedL1LI ℝ (SuppFun realLCMS) (metricSetoid ℝ) (metricInequality ℝ)
    (eqSetoid (SuppFun realLCMS)) ⟨realLCMS.base⟩ realLebesguePreIntegrationSpace,
    @l1IntegralCLM_apply_mk ℝ (SuppFun realLCMS) (metricSetoid ℝ) (metricInequality ℝ)
      (eqSetoid (SuppFun realLCMS)) ⟨realLCMS.base⟩ realLebesguePreIntegrationSpace,
    realLebesguePreIntegrationSpace_integral, map_zero] at hval
  linarith [cutoffBall_lebesgue_ge_two]

/-- The real Banach space `L1Quotient (canonPreIntegrationSpace realLebesguePreIntegrationSpace)`
is nontrivial. -/
theorem realLebesgue_completion_nontrivial :
    @Nontrivial (@L1Quotient ℝ (CanonRep realLebesguePreIntegrationSpace)
      (metricSetoid ℝ) (metricInequality ℝ)
      (canonSetoid realLebesguePreIntegrationSpace) ⟨realLCMS.base⟩
      (canonPreIntegrationSpace realLebesguePreIntegrationSpace)) :=
  nontrivial_of_ne _ 0 realLebesgue_cutoffBall_ne_zero

end RealLebesgueWitness

section DiracNatWitness

/-- Local equality setoid on `ℕ` for the end-to-end Dirac counting pipeline witness. -/
local instance instSetoidNat : Setoid ℕ := eqSetoid ℕ

/-- Local detachable inequality on `ℕ` for the end-to-end Dirac counting pipeline witness. -/
local instance instInequalityNat : Inequality ℕ := detachableInequality ℕ

/-- Local equality setoid on `SetoidHom ℕ Bool`. -/
local instance instSetoidNatBoolHom : Setoid (SetoidHom ℕ Bool) := eqSetoid (SetoidHom ℕ Bool)

/-- Local simple-function index setoid over `diracTotalPreMeasure ℕ 0`. -/
noncomputable local instance instSetoidNatSimpleFun :
    Setoid (SimpleFun (SetoidHom ℕ Bool)) :=
  simpleIndexSetoid (diracTotalPreMeasure ℕ 0).family

/-- Local canonical representation setoid over
`simplePreIntegrationSpace (diracTotalPreMeasure ℕ 0)`. -/
noncomputable local instance instSetoidNatCanonRep :
    Setoid (CanonRep (simplePreIntegrationSpace (diracTotalPreMeasure ℕ 0))) :=
  canonSetoid (simplePreIntegrationSpace (diracTotalPreMeasure ℕ 0))

/-- Simple-function pre-integration space over `diracTotalPreMeasure ℕ 0` (end-to-end
pre-measure to simple-function pipeline on the infinite set `ℕ`). -/
noncomputable def diracNatPreIntegrationSpace :
    @PreIntegrationSpace.{0, 0, 0} ℕ (SimpleFun (SetoidHom ℕ Bool))
      instSetoidNat (detachableInequality ℕ)
      (simpleIndexSetoid (diracTotalPreMeasure ℕ 0).family) ⟨0⟩ :=
  simplePreIntegrationSpace (diracTotalPreMeasure ℕ 0)

/-- End-to-end witness that `L1Quotient (canonPreIntegrationSpace diracNatPreIntegrationSpace)`
is a nontrivial real Banach space: the embedded unit simple indicator of `ℕ` is nonzero because
its Dirac integral equals `1`. -/
theorem diracNat_unit_ne_zero :
    let u : SimpleFun (SetoidHom ℕ Bool) :=
      SimpleFun.single 1 ⟨fun _ ↦ true, fun _ ↦ Setoid.refl _⟩
    canonEmbedL1LI diracNatPreIntegrationSpace (l1Mk diracNatPreIntegrationSpace u) ≠ 0 := by
  intro u heq
  have hval := congrArg (l1IntegralCLM (canonPreIntegrationSpace diracNatPreIntegrationSpace)) heq
  rw [l1IntegralCLM_canonEmbedL1LI, l1IntegralCLM_apply_mk, map_zero] at hval
  have hu : diracNatPreIntegrationSpace.integral u = 1 := by
    change simpleRawIntegral (diracTotalPreMeasure ℕ 0).toStar u = 1
    rw [simpleRawIntegral_single, PreMeasureSpace.toStar_mu]
    change 1 * (if (⟨fun _ ↦ true, fun _ ↦ Setoid.refl _⟩ : SetoidHom ℕ Bool) 0 = true
      then (1 : ℝ) else 0) = 1
    simp
  linarith

/-- The real Banach space `L1Quotient (canonPreIntegrationSpace diracNatPreIntegrationSpace)`
is nontrivial. -/
theorem diracNat_completion_nontrivial :
    Nontrivial (L1Quotient (canonPreIntegrationSpace diracNatPreIntegrationSpace)) :=
  nontrivial_of_ne _ 0 diracNat_unit_ne_zero

end DiracNatWitness

end Papers.arxiv_2207_08684.BishopMeasure
