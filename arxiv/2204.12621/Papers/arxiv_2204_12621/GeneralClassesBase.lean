module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12621.RKHSSetting
public import PaperLib.Analysis.Fourier.RademacherMenchov.Convergence
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Topology.Order.DecreasingRearrangement

/-!
# Nested Orthonormal Basis Lemma and Weighted Orthonormal RKHS

Formalization of the general-class foundation from Section 6 of
Dolbeault, Krieg, and Ullrich (`arXiv:2204.12621v2`, `main.tex` L1346--1467), proved under
standard Lean axioms:

1. `kolmogorovWidthE_eq_zero_imp_rank_span_le`: vanishing extended Kolmogorov $k$-width forces
   `Module.rank 𝕜 (Submodule.span 𝕜 S) ≤ k`.
2. `lem_basis` (`main.tex` L1346--1385): nested dyadic subspace construction of an orthonormal
   sequence `(b_k)_{k \in \mathbb{N}_0}` in any infinite-dimensional Hilbert space achieving
   `‖f - P_m f‖ₑ ≤ 2 * kolmogorovWidthE ℂ S (m / 4)` for all `m ≥ 1` and `f ∈ S`.
3. `measurePreserving_subtypeVal_comap` and `WeightedOrthoRKHS` (`main.tex` L1414--1467):
   full-measure domain pullback $\mu_0 = \mu.\mathrm{comap}\ \mathrm{Subtype.val}$ and the
   weighted orthonormal RKHS `WeightedOrthoRKHS` with `MemLp`, `rkhsFiniteTrace`,
   `rkhsSingVal = σ`, `rkhsEffRank = ⊤`, and tail coefficient formula for `‖f - rkhsProj m f‖²`.

## Source correspondence

* `main.tex` (`arXiv:2204.12621v2`, Section 6.1):
  -  (L1346--1385): `lem_basis` and `kolmogorovWidthE_eq_zero_imp_rank_span_le`.
  - Weighted RKHS construction (L1414--1467): `WeightedOrthoRKHS` and its SVD/projection API.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped BigOperators Cardinal ComplexConjugate ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Zero-Width Rank Bound and Nested Orthonormal Basis (`lem_basis`) -/

section NestedBasis

private lemma exists_fin_linIndep_subset_of_lt_rank {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {S : Set E} {k : ℕ}
    (hk : (k : Cardinal) < Module.rank 𝕜 (Submodule.span 𝕜 S)) :
    ∃ f : Fin (k + 1) → E, (∀ i, f i ∈ S) ∧ LinearIndependent 𝕜 f := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent 𝕜 S
  let B := Module.Basis.span hb_li
  have hmk : (k : Cardinal) < Cardinal.mk b := by
    have hrank : Cardinal.mk b = Module.rank 𝕜 (Submodule.span 𝕜 b) := by
      have h := Cardinal.lift_inj.mp B.mk_eq_rank
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq] at h
      exact h
    rwa [hrank, hb_span]
  have hfin : ∃ t : Finset E, (t : Set E) ⊆ b ∧ t.card = k + 1 := by
    by_cases hb : b.Finite
    · have := hb.fintype
      have hcard : k < hb.toFinset.card := by
        rw [Set.Finite.card_toFinset]
        simpa using hmk
      exact (Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)).imp fun t ⟨hts, htc⟩ ↦
        ⟨fun x hx ↦ hb.mem_toFinset.mp (hts hx), htc⟩
    · exact Set.Infinite.exists_subset_card_eq hb (k + 1)
  obtain ⟨t, htb, htc⟩ := hfin
  let e := (Finset.equivFinOfCardEq htc).symm
  refine ⟨fun i ↦ (e i : E), fun i ↦ hb_sub (htb (e i).2), ?_⟩
  let g : Fin (k + 1) → b := fun i ↦ ⟨(e i : E), htb (e i).2⟩
  have hginj : Function.Injective g := fun i j hij ↦
    e.injective (Subtype.ext (congrArg (Subtype.val : b → E) hij))
  exact hb_li.comp g hginj

/-- If the extended Kolmogorov $k$-width of `S : Set E` vanishes, then `Submodule.span 𝕜 S` has
rank at most `k`. -/
theorem kolmogorovWidthE_eq_zero_imp_rank_span_le {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {S : Set E} {k : ℕ}
    (h : Metric.kolmogorovWidthE 𝕜 S k = 0) :
    Module.rank 𝕜 (Submodule.span 𝕜 S) ≤ k := by
  by_contra! hlt
  obtain ⟨f, hfS, hf_li⟩ := exists_fin_linIndep_subset_of_lt_rank hlt
  let U : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range f)
  let BU : Module.Basis (Fin (k + 1)) 𝕜 U := Module.Basis.span hf_li
  have : FiniteDimensional 𝕜 U := BU.finiteDimensional_of_finite
  let L : U →L[𝕜] (Fin (k + 1) → 𝕜) :=
    LinearMap.toContinuousLinearMap BU.equivFun.toLinearMap
  let C : ℝ := ((k + 1 : ℕ) : ℝ) * (‖L‖ + 1)
  have hC_pos : 0 < C := by positivity
  have hC_bound : ∀ c : Fin (k + 1) → 𝕜, ∑ i, ‖c i‖ ≤ C * ‖∑ i, c i • f i‖ := by
    intro c
    let u : U := ∑ i, c i • BU i
    have hu_val : (u : E) = ∑ i, c i • f i := by
      simp only [u, Submodule.coe_sum, Submodule.coe_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hbi : (BU i : E) = f i := congrArg Subtype.val (Module.Basis.span_apply hf_li i)
      rw [hbi]
    have hLu : L u = c := by
      change BU.equivFun u = c
      have hu_eq : u = BU.equivFun.symm c := by
        rw [Module.Basis.equivFun_symm_apply]
      rw [hu_eq, BU.equivFun.apply_symm_apply]
    have hcoord (i : Fin (k + 1)) : ‖c i‖ ≤ (‖L‖ + 1) * ‖∑ j, c j • f j‖ := by
      calc ‖c i‖ = ‖L u i‖ := by rw [hLu]
        _ ≤ ‖L u‖ := norm_le_pi_norm (L u) i
        _ ≤ ‖L‖ * ‖u‖ := L.le_opNorm u
        _ ≤ (‖L‖ + 1) * ‖u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ = (‖L‖ + 1) * ‖∑ j, c j • f j‖ := by rw [← hu_val]; rfl
    calc ∑ i : Fin (k + 1), ‖c i‖
        ≤ ∑ _i : Fin (k + 1), (‖L‖ + 1) * ‖∑ j, c j • f j‖ := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = C * ‖∑ j, c j • f j‖ := by simp [C, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  let ε : ℝ := (2 * C)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hlt_width : Metric.kolmogorovWidthE 𝕜 S k < ENNReal.ofReal ε := by
    rw [h]; exact ENNReal.ofReal_pos.mpr hε_pos
  rw [Metric.kolmogorovWidthE_def, iInf_lt_iff] at hlt_width
  obtain ⟨V, hV_lt⟩ := hlt_width
  rw [iInf_lt_iff] at hV_lt
  obtain ⟨hV_rank, hV_err⟩ := hV_lt
  have hex_v : ∀ i : Fin (k + 1), ∃ v ∈ V, ‖f i - v‖ < ε := fun i ↦ by
    have hdist : Metric.infEDist (f i) (V : Set E) < ENNReal.ofReal ε :=
      (Metric.infEdist_le_worstApproxErrorE V (hfS i)).trans_lt hV_err
    obtain ⟨v, hvV, hvd⟩ := Metric.infEDist_lt_iff.mp hdist
    rw [eDist_eq_eNorm_sub, ← ofReal_norm] at hvd
    exact ⟨v, hvV, (ENNReal.ofReal_lt_ofReal_iff hε_pos).mp hvd⟩
  choose v hvV hfv using hex_v
  have hnot_li : ¬ LinearIndependent 𝕜 (fun i : Fin (k + 1) ↦ (⟨v i, hvV i⟩ : V)) := by
    intro hli
    have hle : ((k + 1 : ℕ) : Cardinal) ≤ Module.rank 𝕜 V := natCast_le_rank_iff.mpr ⟨_, hli⟩
    have hlt' : (k : Cardinal) < (k : Cardinal) :=
      (Nat.cast_lt.mpr (Nat.lt_succ_self k)).trans_le (hle.trans hV_rank)
    exact lt_irrefl _ hlt'
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨c, hc_sum, i₀, hc_ne⟩ := hnot_li
  have hc_sum_E : ∑ i, c i • v i = 0 := by
    have hval := congrArg Subtype.val hc_sum
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hval
  have hsum_pos : 0 < ∑ i, ‖c i‖ :=
    Finset.sum_pos' (fun i _ ↦ norm_nonneg _) ⟨i₀, Finset.mem_univ _, norm_pos_iff.mpr hc_ne⟩
  have hrewrite : ∑ i, c i • f i = ∑ i, c i • (f i - v i) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hc_sum_E, sub_zero]
  have hbound : ∑ i, ‖c i‖ ≤ (1 / 2 : ℝ) * ∑ i, ‖c i‖ := by
    calc ∑ i, ‖c i‖
        ≤ C * ‖∑ i, c i • f i‖ := hC_bound c
      _ = C * ‖∑ i, c i • (f i - v i)‖ := by rw [hrewrite]
      _ ≤ C * ∑ i, ‖c i • (f i - v i)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC_pos.le
      _ ≤ C * ∑ i, ‖c i‖ * ε := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hC_pos.le
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_left (hfv i).le (norm_nonneg _)
      _ = (C * ε) * ∑ i, ‖c i‖ := by rw [← Finset.sum_mul]; ring
      _ = (1 / 2 : ℝ) * ∑ i, ‖c i‖ := by
            have hC_ne : C ≠ 0 := hC_pos.ne'
            simp [ε, hC_ne]
  linarith

private lemma finiteDimensional_of_rank_le_nat {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {n : ℕ} (h : Module.rank 𝕜 E ≤ n) :
    FiniteDimensional 𝕜 E ∧ Module.finrank 𝕜 E ≤ n := by
  let B := Module.Basis.ofVectorSpace 𝕜 E
  have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex 𝕜 E) :=
    B.finite_index_of_rank_lt_aleph0 (h.trans_lt (Cardinal.natCast_lt_aleph0))
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis B
  refine ⟨this, ?_⟩
  exact Nat.cast_le.mp ((Module.finrank_eq_rank 𝕜 E).symm ▸ h)

private lemma exists_subspace_worstApproxErrorE_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Set E) (k : ℕ) :
    ∃ W : Submodule ℂ E, FiniteDimensional ℂ W ∧ Module.finrank ℂ W ≤ k ∧
      Metric.worstApproxErrorE S W ≤ 2 * Metric.kolmogorovWidthE ℂ S k := by
  rcases eq_or_ne (Metric.kolmogorovWidthE ℂ S k) 0 with h0 | hne0
  · have hrank := kolmogorovWidthE_eq_zero_imp_rank_span_le h0
    obtain ⟨hfin, hdim⟩ := finiteDimensional_of_rank_le_nat hrank
    exact ⟨Submodule.span ℂ S, hfin, hdim,
      by rw [Metric.worstApproxErrorE_eq_zero_of_subset Submodule.subset_span]; exact bot_le⟩
  rcases eq_or_ne (Metric.kolmogorovWidthE ℂ S k) ⊤ with htop | hnetop
  · refine ⟨⊥, inferInstance, by simp, ?_⟩
    rw [htop, ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    exact le_top
  have hlt : Metric.kolmogorovWidthE ℂ S k < 2 * Metric.kolmogorovWidthE ℂ S k := by
    rw [two_mul]; exact ENNReal.lt_add_right hnetop hne0
  rw [Metric.kolmogorovWidthE_def, iInf_lt_iff] at hlt
  obtain ⟨W, hW_lt⟩ := hlt
  rw [iInf_lt_iff] at hW_lt
  obtain ⟨hW_rank, hW_err⟩ := hW_lt
  obtain ⟨hfin, hdim⟩ := finiteDimensional_of_rank_le_nat hW_rank
  exact ⟨W, hfin, hdim, hW_err.le⟩

private noncomputable def dyadicApproxSubspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (W : ℕ → Submodule ℂ E) (m : ℕ) : Submodule ℂ E :=
  ⨆ ℓ ∈ (Finset.range (m + 1)).filter (fun ℓ ↦ 2 ^ ℓ ≤ m / 2), W (2 ^ ℓ)

private lemma dyadicApproxSubspace_mono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (W : ℕ → Submodule ℂ E) :
    Monotone (dyadicApproxSubspace W) := by
  intro m₁ m₂ hm
  dsimp only [dyadicApproxSubspace]
  refine iSup₂_le fun ℓ hℓ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hℓ
  exact le_iSup₂_of_le ℓ
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hℓ.2.trans (Nat.div_le_div_right hm)⟩)
    le_rfl

private lemma finrank_iSup_finset_le {𝕜 E ι : Type*} [DivisionRing 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (s : Finset ι) (V : ι → Submodule 𝕜 E)
    (hfin : ∀ i ∈ s, FiniteDimensional 𝕜 (V i)) :
    FiniteDimensional 𝕜 (⨆ i ∈ s, V i : Submodule 𝕜 E) ∧
      Module.finrank 𝕜 (⨆ i ∈ s, V i : Submodule 𝕜 E) ≤ ∑ i ∈ s, Module.finrank 𝕜 (V i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hemp : (⨆ i ∈ (∅ : Finset ι), V i : Submodule 𝕜 E) = ⊥ := by simp
    rw [hemp, Finset.sum_empty, finrank_bot 𝕜 E]
    exact ⟨inferInstance, le_rfl⟩
  | @insert a s ha ih =>
    have ha_fin := hfin a (Finset.mem_insert_self a s)
    obtain ⟨hs_fin, hs_dim⟩ := ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hsup : (⨆ i ∈ insert a s, V i : Submodule 𝕜 E) = V a ⊔ ⨆ i ∈ s, V i := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun i hi ↦ ?_
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact le_sup_left
        · exact le_trans (le_iSup₂ (f := fun j _ ↦ V j) i hi') le_sup_right
      · exact sup_le (le_iSup₂ (f := fun j _ ↦ V j) a (Finset.mem_insert_self a s))
          (iSup₂_le fun i hi ↦ le_iSup₂ (f := fun j _ ↦ V j) i (Finset.mem_insert_of_mem hi))
    rw [hsup, Finset.sum_insert ha]
    have hfin_sup : FiniteDimensional 𝕜 (V a ⊔ ⨆ i ∈ s, V i : Submodule 𝕜 E) := inferInstance
    have hle := Submodule.finrank_sup_add_finrank_inf_eq (V a) (⨆ i ∈ s, V i)
    exact ⟨hfin_sup, by linarith⟩

private lemma sum_range_pow_two (K : ℕ) :
    ∑ ℓ ∈ Finset.range K, 2 ^ ℓ = 2 ^ K - 1 := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [pow_succ']
    omega

private lemma dyadicApproxSubspace_finite_and_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {W : ℕ → Submodule ℂ E} (hW_fin : ∀ k, FiniteDimensional ℂ (W k))
    (hW_dim : ∀ k, Module.finrank ℂ (W k) ≤ k) (m : ℕ) :
    FiniteDimensional ℂ (dyadicApproxSubspace W m) ∧
      Module.finrank ℂ (dyadicApproxSubspace W m) ≤ m := by
  obtain ⟨hfin, hdim⟩ := finrank_iSup_finset_le
    ((Finset.range (m + 1)).filter (fun ℓ ↦ 2 ^ ℓ ≤ m / 2)) (fun ℓ ↦ W (2 ^ ℓ))
    fun ℓ _ ↦ hW_fin (2 ^ ℓ)
  refine ⟨hfin, hdim.trans ?_⟩
  have hsum : ∑ ℓ ∈ (Finset.range (m + 1)).filter (fun ℓ ↦ 2 ^ ℓ ≤ m / 2),
      Module.finrank ℂ (W (2 ^ ℓ)) ≤
      ∑ ℓ ∈ (Finset.range (m + 1)).filter (fun ℓ ↦ 2 ^ ℓ ≤ m / 2), 2 ^ ℓ :=
    Finset.sum_le_sum fun ℓ _ ↦ hW_dim (2 ^ ℓ)
  refine hsum.trans ?_
  by_cases hm : m < 2
  · have hemp : (Finset.range (m + 1)).filter (fun ℓ ↦ 2 ^ ℓ ≤ m / 2) = ∅ := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        not_and]
      intro _ hpow
      have : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by decide)
      omega
    rw [hemp, Finset.sum_empty]; omega
  · have hm2 : 2 ≤ m := by omega
    have hsub : (Finset.range (m + 1)).filter (fun ℓ ↦ 2 ^ ℓ ≤ m / 2) ⊆
        Finset.range (Nat.log 2 (m / 2) + 1) := by
      intro ℓ hℓ
      simp only [Finset.mem_filter, Finset.mem_range] at hℓ ⊢
      by_contra! hge
      have hlt : m / 2 < 2 ^ (Nat.log 2 (m / 2) + 1) :=
        Nat.lt_pow_succ_log_self one_lt_two (m / 2)
      have hle : 2 ^ (Nat.log 2 (m / 2) + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hge
      omega
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [sum_range_pow_two, pow_succ']
    have hlog : 2 ^ Nat.log 2 (m / 2) ≤ m / 2 := Nat.pow_log_le_self 2 (by omega)
    omega

private lemma worstApproxErrorE_dyadicApproxSubspace_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {S : Set E} {W : ℕ → Submodule ℂ E}
    (hW_fin : ∀ k, FiniteDimensional ℂ (W k)) (hW_dim : ∀ k, Module.finrank ℂ (W k) ≤ k)
    (hW_err : ∀ k, Metric.worstApproxErrorE S (W k) ≤ 2 * Metric.kolmogorovWidthE ℂ S k)
    {m : ℕ} (hm : 1 ≤ m) :
    Metric.worstApproxErrorE S (dyadicApproxSubspace W m) ≤
      2 * Metric.kolmogorovWidthE ℂ S (m / 4) := by
  by_cases hm4 : m < 4
  · have hm4_zero : m / 4 = 0 := by omega
    have : FiniteDimensional ℂ (W 0) := hW_fin 0
    have hW0_bot : W 0 = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hW_dim 0))
    have hle : W 0 ≤ dyadicApproxSubspace W m := hW0_bot ▸ bot_le
    rw [hm4_zero]
    exact (Metric.worstApproxErrorE_anti_subspace hle).trans (hW_err 0)
  · have hm2_pos : m / 2 ≠ 0 := by omega
    let ℓ := Nat.log 2 (m / 2)
    have hpow_le : 2 ^ ℓ ≤ m / 2 := Nat.pow_log_le_self 2 hm2_pos
    have hlt_pow : m / 2 < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self one_lt_two (m / 2)
    have hpow_ge : m / 4 ≤ 2 ^ ℓ := by rw [pow_succ'] at hlt_pow; omega
    have hℓ_lt : ℓ < m + 1 :=
      (Nat.lt_pow_self one_lt_two).trans_le (hpow_le.trans (by omega))
    have hW_le : W (2 ^ ℓ) ≤ dyadicApproxSubspace W m :=
      le_iSup₂ (f := fun j _ ↦ W (2 ^ j)) ℓ
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hℓ_lt, hpow_le⟩)
    refine (Metric.worstApproxErrorE_anti_subspace hW_le).trans ((hW_err (2 ^ ℓ)).trans ?_)
    exact mul_le_mul_right (Metric.kolmogorovWidthE_antitone ℂ S hpow_ge) 2

private lemma stdOrthonormalBasis_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (D : ℕ → Submodule ℂ E) (hfin : ∀ n, FiniteDimensional ℂ (D n))
    {m' m : ℕ} (hm : m' = m) (j' : Fin (Module.finrank ℂ (D m')))
    (j : Fin (Module.finrank ℂ (D m))) (hj : j'.1 = j.1) :
    (have := hfin m'; (stdOrthonormalBasis ℂ (D m') j' : D m') : E) =
      (have := hfin m; (stdOrthonormalBasis ℂ (D m) j : D m) : E) := by
  subst hm
  have hjj : j' = j := Fin.ext hj
  subst hjj
  rfl

private lemma mem_span_orthonormal_sub_proj_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {b : ℕ → E} (hb : Orthonormal ℂ b) (m : ℕ) (f : E) :
    (∑ k ∈ Finset.range m, ⟪b k, f⟫_ℂ • b k) ∈
        Submodule.span ℂ (b '' (Finset.range m : Set ℕ)) ∧
      ∀ v ∈ Submodule.span ℂ (b '' (Finset.range m : Set ℕ)),
        ⟪f - ∑ k ∈ Finset.range m, ⟪b k, f⟫_ℂ • b k, v⟫_ℂ = 0 := by
  classical
  refine ⟨Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩), ?_⟩
  intro v hv
  refine Submodule.span_induction (fun _ ⟨k, hk, hkb⟩ ↦ ?_) (inner_zero_right _)
    (fun _ _ _ _ ha hb' ↦ by rw [inner_add_right, ha, hb', add_zero])
    (fun c _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hv
  subst hkb
  rw [Finset.mem_coe, Finset.mem_range] at hk
  rw [inner_sub_left, sum_inner]
  have hterm (i : ℕ) : ⟪⟪b i, f⟫_ℂ • b i, b k⟫_ℂ = if i = k then ⟪f, b k⟫_ℂ else 0 := by
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inner_smul_left,
        inner_self_eq_norm_sq_to_K, hb.norm_eq_one i]
      simp [inner_conj_symm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik), inner_smul_left,
        hb.inner_eq_zero hik, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range]
  simp [hk]

/-- **Nested Orthonormal Basis Lemma (`main.tex` L1346--1385, ).**
In any infinite-dimensional complex Hilbert space `E`, for every `S : Set E`, there exists an
orthonormal sequence `(b_k)_{k \in \mathbb{N}_0}` such that for all `m ≥ 1` and `f ∈ S`,
`‖f - ∑ k ∈ Finset.range m, ⟪b k, f⟫_ℂ • b k‖ₑ ≤ 2 * Metric.kolmogorovWidthE ℂ S (m / 4)`. -/
theorem lem_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional ℂ E) (S : Set E) :
    ∃ b : ℕ → E, Orthonormal ℂ b ∧
      ∀ m ≥ 1, ∀ f ∈ S,
        ‖f - ∑ k ∈ Finset.range m, ⟪b k, f⟫_ℂ • b k‖ₑ ≤
          2 * Metric.kolmogorovWidthE ℂ S (m / 4) := by
  classical
  have hexW := fun k ↦ exists_subspace_worstApproxErrorE_le S k
  choose W hW_fin hW_dim hW_err using hexW
  let U : ℕ → Submodule ℂ E := dyadicApproxSubspace W
  have hU_mono : Monotone U := dyadicApproxSubspace_mono W
  have hU_fin (m : ℕ) : FiniteDimensional ℂ (U m) :=
    (dyadicApproxSubspace_finite_and_finrank hW_fin hW_dim m).1
  have hU_dim (m : ℕ) : Module.finrank ℂ (U m) ≤ m :=
    (dyadicApproxSubspace_finite_and_finrank hW_fin hW_dim m).2
  let D : ℕ → Submodule ℂ E := fun m ↦ (U m)ᗮ ⊓ U (m + 1)
  have hD_fin (m : ℕ) : FiniteDimensional ℂ (D m) :=
    Submodule.finiteDimensional_of_le (inf_le_right : D m ≤ U (m + 1))
  let off : ℕ → ℕ := fun m ↦ Module.finrank ℂ (U m)
  have hoff_zero : off 0 = 0 := by
    have : FiniteDimensional ℂ (U 0) := hU_fin 0
    have hU0 : U 0 = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hU_dim 0))
    simp [off, hU0]
  have hoff_succ (m : ℕ) : off (m + 1) = off m + Module.finrank ℂ (D m) :=
    (@Submodule.finrank_add_inf_finrank_orthogonal ℂ E _ _ _ (U m) (U (m + 1))
      (hU_fin (m + 1)) (hU_mono (Nat.le_succ m))).symm
  have hoff_mono : Monotone off := fun m₁ m₂ hm ↦
    have := hU_fin m₂; Submodule.finrank_mono (hU_mono hm)
  let U_top : Submodule ℂ E := ⨆ m : ℕ, U m
  have hU_le_top (m : ℕ) : U m ≤ U_top := le_iSup U m
  have hU_top_fin_of_bdd : BddAbove (Set.range off) → FiniteDimensional ℂ U_top := by
    rintro ⟨R, hR⟩
    by_contra hnot
    have hrank_gt : ((R + 1 : ℕ) : Cardinal) ≤ Module.rank ℂ U_top := by
      have hge : ℵ₀ ≤ Module.rank ℂ U_top := by
        by_contra! hlt
        let B := Module.Basis.ofVectorSpace ℂ U_top
        have hfin_idx : Finite (Module.Basis.ofVectorSpaceIndex ℂ U_top) :=
          B.finite_index_of_rank_lt_aleph0 hlt
        exact hnot (Module.Finite.of_basis B)
      exact (Cardinal.natCast_lt_aleph0.le).trans hge
    obtain ⟨x, hx_li⟩ := natCast_le_rank_iff.mp hrank_gt
    have hdir : Directed (· ≤ ·) U := fun m₁ m₂ ↦ ⟨max m₁ m₂, hU_mono (le_max_left _ _),
      hU_mono (le_max_right _ _)⟩
    have hx_mem : ∀ i : Fin (R + 1), ∃ m, (x i : E) ∈ U m := fun i ↦ by
      have hmem : (x i : E) ∈ (U_top : Set E) := (x i).2
      rw [Submodule.coe_iSup_of_directed U hdir] at hmem
      exact Set.mem_iUnion.mp hmem
    choose m hm using hx_mem
    let M : ℕ := Finset.univ.sup m
    have hx_UM : ∀ i : Fin (R + 1), (x i : E) ∈ U M := fun i ↦
      hU_mono (Finset.le_sup (Finset.mem_univ i)) (hm i)
    let x' : Fin (R + 1) → U M := fun i ↦ ⟨(x i : E), hx_UM i⟩
    have hx'_li : LinearIndependent ℂ x' := by
      have hsub := hx_li.map' U_top.subtype (Submodule.ker_subtype U_top)
      have heq : (U M).subtype ∘ x' = U_top.subtype ∘ x := by ext i; rfl
      exact LinearIndependent.of_comp (U M).subtype (heq ▸ hsub)
    have hcard : R + 1 ≤ off M := by
      have := hU_fin M
      simpa [off] using hx'_li.fintype_card_le_finrank
    have hleR : off M ≤ R := hR ⟨M, rfl⟩
    omega
  have hOrth_inf : BddAbove (Set.range off) → ¬ FiniteDimensional ℂ (U_topᗮ : Submodule ℂ E) := by
    intro hbdd hfin_orth
    have : FiniteDimensional ℂ U_top := hU_top_fin_of_bdd hbdd
    have : CompleteSpace U_top := U_top.isClosed_of_finiteDimensional.completeSpace_coe
    have htop : U_top ⊔ U_topᗮ = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    have hfin_top : FiniteDimensional ℂ (⊤ : Submodule ℂ E) := htop ▸ inferInstance
    exact hinf (Module.Finite.of_injective (Submodule.topEquiv (R := ℂ) (M := E)).symm.toLinearMap
      (Submodule.topEquiv (R := ℂ) (M := E)).symm.injective)
  let R : ℕ := if BddAbove (Set.range off) then sSup (Set.range off) else 0
  have hinf_orth_w : ∀ hbdd : BddAbove (Set.range off),
      Infinite (exists_hilbertBasis ℂ (U_topᗮ : Submodule ℂ E)).choose := by
    intro hbdd
    set ex := exists_hilbertBasis ℂ (U_topᗮ : Submodule ℂ E)
    set w := ex.choose
    set e_orth := ex.choose_spec.choose
    by_contra hfin_w
    have hfin_set : Finite w := not_infinite_iff_finite.mp hfin_w
    have hsp_fin : FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range (⇑e_orth : w → (U_topᗮ : Submodule ℂ E)))) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hcl : (Submodule.span ℂ
        (Set.range (⇑e_orth : w → (U_topᗮ : Submodule ℂ E)))).topologicalClosure =
        Submodule.span ℂ (Set.range (⇑e_orth : w → (U_topᗮ : Submodule ℂ E))) :=
      Submodule.topologicalClosure_eq_self _
    have htop_eq : (⊤ : Submodule ℂ (U_topᗮ : Submodule ℂ E)) =
        Submodule.span ℂ (Set.range (⇑e_orth : w → (U_topᗮ : Submodule ℂ E))) := by
      rw [← hcl, e_orth.dense_span]
    have hfin_top : FiniteDimensional ℂ (⊤ : Submodule ℂ (U_topᗮ : Submodule ℂ E)) :=
      htop_eq ▸ hsp_fin
    exact (hOrth_inf hbdd) (Module.Finite.of_injective
      (Submodule.topEquiv (R := ℂ) (M := (U_topᗮ : Submodule ℂ E))).symm.toLinearMap
      (Submodule.topEquiv (R := ℂ) (M := (U_topᗮ : Submodule ℂ E))).symm.injective)
  let w_vec : ℕ → E := fun t ↦
    if hbdd : BddAbove (Set.range off) then
      let ex := exists_hilbertBasis ℂ (U_topᗮ : Submodule ℂ E)
      let e_orth := ex.choose_spec.choose
      ((e_orth (@Infinite.natEmbedding _ (hinf_orth_w hbdd) t) : (U_topᗮ : Submodule ℂ E)) : E)
    else 0
  have hw_orthonorm : ∀ hbdd : BddAbove (Set.range off),
      (∀ t, w_vec t ∈ (U_topᗮ : Submodule ℂ E)) ∧ Orthonormal ℂ w_vec := by
    intro hbdd
    have hw_eq : w_vec = fun t ↦
        let ex := exists_hilbertBasis ℂ (U_topᗮ : Submodule ℂ E)
        let e_orth := ex.choose_spec.choose
        ((e_orth (@Infinite.natEmbedding _ (hinf_orth_w hbdd) t) :
          (U_topᗮ : Submodule ℂ E)) : E) := by
      funext t; dsimp [w_vec]; exact dite_eq_left hbdd
    rw [hw_eq]
    set ex := exists_hilbertBasis ℂ (U_topᗮ : Submodule ℂ E)
    set w := ex.choose
    set e_orth := ex.choose_spec.choose
    refine ⟨fun t ↦ (e_orth _).2, ?_⟩
    have hinj : Function.Injective (@Infinite.natEmbedding w (hinf_orth_w hbdd)) :=
      (@Infinite.natEmbedding w (hinf_orth_w hbdd)).injective
    have horth := e_orth.orthonormal.comp _ hinj
    refine ⟨fun t ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa using horth.norm_eq_one t
    · simpa using horth.inner_eq_zero hij
  let b : ℕ → E := fun k ↦
    if hk : ∃ m, k < off (m + 1) then
      let m := Nat.find hk
      have hlt : k < off (m + 1) := Nat.find_spec hk
      have hge : off m ≤ k := by
        cases hm_eq : Nat.find hk with
        | zero => simp [m, hm_eq, hoff_zero]
        | succ m' =>
          have hmin := Nat.find_min hk (show m' < Nat.find hk by omega)
          simpa [m, hm_eq] using not_lt.mp hmin
      have := hD_fin m
      ((stdOrthonormalBasis ℂ (D m)
        ⟨k - off m, by rw [hoff_succ m] at hlt; omega⟩ : D m) : E)
    else
      w_vec (k - R)
  have hb_norm_one : ∀ k, ‖b k‖ = 1 := by
    intro k
    dsimp [b]
    split_ifs with hk
    · have := hD_fin (Nat.find hk)
      rw [Submodule.norm_coe]
      exact (stdOrthonormalBasis ℂ (D (Nat.find hk))).orthonormal.norm_eq_one _
    · have hbdd : BddAbove (Set.range off) := by
        refine ⟨k, ?_⟩
        rintro _ ⟨m, rfl⟩
        cases m with
        | zero => simp [hoff_zero]
        | succ m' => exact not_lt.mp fun hlt ↦ hk ⟨m', hlt⟩
      exact (hw_orthonorm hbdd).2.norm_eq_one (k - R)
  have hb_inner_lt : ∀ {i j}, i < j → ⟪b i, b j⟫_ℂ = 0 := by
    intro i j hij
    by_cases hi : ∃ m, i < off (m + 1)
    · by_cases hj : ∃ m, j < off (m + 1)
      · let m₁ := Nat.find hi
        let m₂ := Nat.find hj
        have hlt₁ : i < off (m₁ + 1) := Nat.find_spec hi
        have hge₁ : off m₁ ≤ i := by
          cases hm_eq : Nat.find hi with
          | zero => simp [m₁, hm_eq, hoff_zero]
          | succ m' =>
            have hmin := Nat.find_min hi (show m' < Nat.find hi by omega)
            simpa [m₁, hm_eq] using not_lt.mp hmin
        have hlt₂ : j < off (m₂ + 1) := Nat.find_spec hj
        have hge₂ : off m₂ ≤ j := by
          cases hm_eq : Nat.find hj with
          | zero => simp [m₂, hm_eq, hoff_zero]
          | succ m' =>
            have hmin := Nat.find_min hj (show m' < Nat.find hj by omega)
            simpa [m₂, hm_eq] using not_lt.mp hmin
        have hm12 : m₁ ≤ m₂ := by
          by_contra! hm21
          have hle_off : off (m₂ + 1) ≤ off m₁ := hoff_mono hm21
          omega
        rcases hm12.eq_or_lt with hm_eq | hm_lt
        · have := hD_fin m₂
          have hbi : b i = ((stdOrthonormalBasis ℂ (D m₂)
              ⟨i - off m₂, by rw [hoff_succ m₂] at hlt₂; omega⟩ : D m₂) : E) := by
            dsimp [b]; rw [dite_eq_left hi]
            exact stdOrthonormalBasis_congr D hD_fin hm_eq _ _
              (by change i - off (Nat.find hi) = i - off m₂; rw [show Nat.find hi = m₂ from hm_eq])
          have hbj : b j = ((stdOrthonormalBasis ℂ (D m₂)
              ⟨j - off m₂, by rw [hoff_succ m₂] at hlt₂; omega⟩ : D m₂) : E) := by
            dsimp [b]; rw [dite_eq_left hj]
          rw [hbi, hbj]
          have hne_fin : (⟨i - off m₂, by rw [hoff_succ m₂] at hlt₂; omega⟩ :
              Fin (Module.finrank ℂ (D m₂))) ≠
              ⟨j - off m₂, by rw [hoff_succ m₂] at hlt₂; omega⟩ := by
            intro h; have h1 := congrArg Fin.val h; dsimp at h1; rw [hm_eq] at hge₁; omega
          have horth := (stdOrthonormalBasis ℂ (D m₂)).orthonormal.inner_eq_zero hne_fin
          simpa using horth
        · have hbi_mem : b i ∈ U (m₁ + 1) := by
            dsimp [b]; rw [dite_eq_left hi]
            have := hD_fin m₁
            exact ((stdOrthonormalBasis ℂ (D m₁) _ : D m₁).2).2
          have hbi_Um2 : b i ∈ U m₂ := hU_mono hm_lt hbi_mem
          have hbj_orth : b j ∈ (U m₂)ᗮ := by
            dsimp [b]; rw [dite_eq_left hj]
            have := hD_fin m₂
            exact ((stdOrthonormalBasis ℂ (D m₂) _ : D m₂).2).1
          rw [← inner_conj_symm]
          simp [hbj_orth (b i) hbi_Um2]
      · have hbdd : BddAbove (Set.range off) := by
          refine ⟨j, ?_⟩
          rintro _ ⟨m, rfl⟩
          cases m with
          | zero => simp [hoff_zero]
          | succ m' => exact not_lt.mp fun hlt ↦ hj ⟨m', hlt⟩
        let m₁ := Nat.find hi
        have hbi_mem : b i ∈ U_top := by
          apply hU_le_top (m₁ + 1)
          dsimp [b]; rw [dite_eq_left hi]
          have := hD_fin m₁
          exact ((stdOrthonormalBasis ℂ (D m₁) _ : D m₁).2).2
        have hbj_eq : b j = w_vec (j - R) := by
          dsimp [b]; rw [dite_eq_right hj]
        have hbj_orth : b j ∈ (U_topᗮ : Submodule ℂ E) := hbj_eq ▸ (hw_orthonorm hbdd).1 (j - R)
        rw [← inner_conj_symm]
        simp [hbj_orth (b i) hbi_mem]
    · have hj : ¬ ∃ m, j < off (m + 1) := fun ⟨m, hm⟩ ↦ hi ⟨m, hij.trans hm⟩
      have hbdd : BddAbove (Set.range off) := by
        refine ⟨i, ?_⟩
        rintro _ ⟨m, rfl⟩
        cases m with
        | zero => simp [hoff_zero]
        | succ m' => exact not_lt.mp fun hlt ↦ hi ⟨m', hlt⟩
      have hR_le : R ≤ i := by
        dsimp [R]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbdd h)]
        refine csSup_le (Set.range_nonempty off) ?_
        rintro _ ⟨m, rfl⟩
        cases m with
        | zero => simp [hoff_zero]
        | succ m' => exact not_lt.mp fun hlt ↦ hi ⟨m', hlt⟩
      have hbi_eq : b i = w_vec (i - R) := by
        dsimp [b]; rw [dite_eq_right hi]
      have hbj_eq : b j = w_vec (j - R) := by
        dsimp [b]; rw [dite_eq_right hj]
      rw [hbi_eq, hbj_eq]
      exact (hw_orthonorm hbdd).2.inner_eq_zero (by omega)
  have hb_ortho : Orthonormal ℂ b := by
    refine ⟨hb_norm_one, fun i j hij ↦ ?_⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hb_inner_lt hlt
    · exact absurd rfl hij
    · rw [← inner_conj_symm, hb_inner_lt hgt, map_zero]
  have hU_le_span : ∀ m : ℕ, U m ≤ Submodule.span ℂ (b '' (Finset.range (off m) : Set ℕ)) := by
    intro m
    induction m with
    | zero =>
      have := hU_fin 0
      have hU0 : U 0 = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp (hU_dim 0))
      rw [hU0]; exact bot_le
    | succ m ih =>
      have : FiniteDimensional ℂ (U m) := hU_fin m
      have : CompleteSpace (U m) := (U m).isClosed_of_finiteDimensional.completeSpace_coe
      have hsup : U m ⊔ D m = U (m + 1) :=
        Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hU_mono (Nat.le_succ m))
      rw [← hsup]
      refine sup_le ?_ ?_
      · refine ih.trans (Submodule.span_mono ?_)
        exact Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono (hoff_mono (Nat.le_succ m))))
      · have hDm_span :
            D m ≤ Submodule.span ℂ (b '' (Finset.range (off (m + 1)) : Set ℕ)) := by
          have := hD_fin m
          let B := (stdOrthonormalBasis ℂ (D m)).toBasis
          have hbasis_mem : ∀ j : Fin (Module.finrank ℂ (D m)),
              ((B j : D m) : E) ∈
                Submodule.span ℂ (b '' (Finset.range (off (m + 1)) : Set ℕ)) := by
            intro j
            let k := off m + j.1
            have hk_lt : k < off (m + 1) := by rw [hoff_succ m]; exact Nat.add_lt_add_left j.2 _
            have hk_ex : ∃ m', k < off (m' + 1) := ⟨m, hk_lt⟩
            have hfind : Nat.find hk_ex = m := by
              refine le_antisymm (Nat.find_min' hk_ex hk_lt) ?_
              by_contra! hlt'
              have hle_off : off (Nat.find hk_ex + 1) ≤ off m := hoff_mono hlt'
              have hspec := Nat.find_spec hk_ex
              omega
            have hbk : b k = ((B j : D m) : E) := by
              dsimp [b, B]; rw [dite_eq_left hk_ex]
              exact stdOrthonormalBasis_congr D hD_fin hfind _ _
                (by change k - off (Nat.find hk_ex) = j.1; rw [hfind]; omega)
            exact Submodule.subset_span ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt), hbk⟩
          intro x hx
          have hx_rep := B.sum_equivFun ⟨x, hx⟩
          have hcoe := congrArg Subtype.val hx_rep
          rw [Submodule.coe_sum] at hcoe
          dsimp only at hcoe
          rw [← hcoe]
          refine Submodule.sum_mem _ fun j _ ↦ ?_
          rw [Submodule.coe_smul]
          exact Submodule.smul_mem _ _ (hbasis_mem j)
        exact hDm_span
  refine ⟨b, hb_ortho, fun m hm f hf ↦ ?_⟩
  let Vm := Submodule.span ℂ (b '' (Finset.range m : Set ℕ))
  have hUm_le_Vm : U m ≤ Vm :=
    (hU_le_span m).trans (Submodule.span_mono (Set.image_mono
      (Finset.coe_subset.mpr (Finset.range_mono (hU_dim m)))))
  have : FiniteDimensional ℂ Vm :=
    FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image b)
  have : CompleteSpace Vm := Vm.isClosed_of_finiteDimensional.completeSpace_coe
  have hproj : Vm.starProjection f = ∑ k ∈ Finset.range m, ⟪b k, f⟫_ℂ • b k :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (mem_span_orthonormal_sub_proj_orth hb_ortho m f).1
      (mem_span_orthonormal_sub_proj_orth hb_ortho m f).2
  calc ‖f - ∑ k ∈ Finset.range m, ⟪b k, f⟫_ℂ • b k‖ₑ
      = edist f (Vm.starProjection f) := by rw [← hproj, eDist_eq_eNorm_sub]
    _ = Metric.infEDist f (Vm : Set E) := (Metric.infEdist_eq_edist_starProjection Vm f).symm
    _ ≤ Metric.infEDist f (U m : Set E) := Metric.infEDist_anti hUm_le_Vm
    _ ≤ Metric.worstApproxErrorE S (U m) := Metric.infEdist_le_worstApproxErrorE (U m) hf
    _ ≤ 2 * Metric.kolmogorovWidthE ℂ S (m / 4) :=
        worstApproxErrorE_dyadicApproxSubspace_le hW_fin hW_dim hW_err hm

end NestedBasis

/-! ### 2. Full-Measure Subdomain Pullback Measure Transfer -/

section SubdomainMeasure

/-- The subtype inclusion `D₀ → D` is measure-preserving from `μ.comap Subtype.val` to `μ`
whenever `μ D₀ᶜ = 0` (without requiring `MeasurableSet D₀`). -/
theorem measurePreserving_subtypeVal_comap {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {D₀ : Set D} (hD₀ : μ D₀ᶜ = 0) :
    MeasurePreserving (Subtype.val : D₀ → D) (μ.comap Subtype.val) μ := by
  refine ⟨measurable_subtype_coe, Measure.ext fun s hs ↦ ?_⟩
  have hD₀_nm : NullMeasurableSet D₀ μ := compl_compl D₀ ▸ (NullMeasurableSet.of_null hD₀).compl
  rw [Measure.map_apply measurable_subtype_coe hs,
    Measure.comap_apply₀ _ _ Subtype.coe_injective
      (fun _ ht ↦ Measure.MeasurableSet.nullMeasurableSet_subtype_coe hD₀_nm ht)
      (measurable_subtype_coe hs).nullMeasurableSet,
    Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have hdiff : μ (s \ (s ∩ D₀)) = 0 :=
    measure_mono_null (fun x hx ↦ show x ∈ D₀ᶜ from fun hxD₀ ↦ hx.2 ⟨hx.1, hxD₀⟩) hD₀
  exact le_antisymm (measure_mono Set.inter_subset_left)
    ((measure_mono (Set.subset_sdiff_union s (s ∩ D₀))).trans
      ((measure_union_le _ _).trans (by rw [hdiff, zero_add])))

/-- Restriction of a `MemLp` function to a full-measure subdomain `D₀` lies in `MemLp` with
respect to `μ.comap Subtype.val`. -/
theorem memLp_comp_subtypeVal {D E : Type*} [MeasurableSpace D] {μ : Measure D}
    {D₀ : Set D} (hD₀ : μ D₀ᶜ = 0) [NormedAddCommGroup E] {f : D → E} {p : ℝ≥0∞}
    (hf : MemLp f p μ) :
    MemLp (fun x : D₀ ↦ f x.1) p (μ.comap Subtype.val) :=
  hf.comp_measurePreserving (measurePreserving_subtypeVal_comap hD₀)

/-- Bochner integral over `(D₀, μ.comap Subtype.val)` agrees with the integral over `(D, μ)`
whenever `μ D₀ᶜ = 0`. -/
theorem integral_comp_subtypeVal {D E : Type*} [MeasurableSpace D] {μ : Measure D}
    {D₀ : Set D} (hD₀ : μ D₀ᶜ = 0) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : D → E} (hf : AEStronglyMeasurable f μ) :
    ∫ x : D₀, f x.1 ∂(μ.comap Subtype.val) = ∫ x : D, f x ∂μ := by
  have hmp := measurePreserving_subtypeVal_comap hD₀
  have hf' : AEStronglyMeasurable f (Measure.map Subtype.val (μ.comap Subtype.val)) :=
    hmp.map_eq.symm ▸ hf
  conv_rhs => rw [← hmp.map_eq]
  exact (MeasureTheory.integral_map hmp.measurable.aemeasurable hf').symm

/-- An `L²(μ)`-orthonormal sequence `b : ℕ → D → ℂ` restricts to an `L²(μ.comap Subtype.val)`-
orthonormal sequence on any full-measure subdomain `D₀`. -/
theorem orthonormal_toLp_comap_subtypeVal {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {D₀ : Set D} (hD₀ : μ D₀ᶜ = 0) {b : ℕ → D → ℂ} (hb_mem : ∀ k : ℕ, MemLp (b k) 2 μ)
    (hb_ortho : Orthonormal ℂ (fun k : ℕ ↦ (hb_mem k).toLp (b k))) :
    Orthonormal ℂ (fun k : ℕ ↦
      (memLp_comp_subtypeVal hD₀ (hb_mem k)).toLp (fun x : D₀ ↦ b k x.1)) := by
  rw [orthonormal_toLp_iff] at hb_ortho ⊢
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · have hm : AEStronglyMeasurable (fun x : D ↦ ‖b k x‖ ^ 2) μ :=
      (hb_mem k).aestronglyMeasurable.norm.pow 2
    rw [integral_comp_subtypeVal hD₀ hm, hb_ortho.1 k]
  · dsimp only
    have hm : AEStronglyMeasurable (fun x : D ↦ ⟪b j x, b k x⟫_ℂ) μ :=
      (hb_mem j).aestronglyMeasurable.inner (hb_mem k).aestronglyMeasurable
    rw [integral_comp_subtypeVal hD₀ hm, hb_ortho.2 hjk]

end SubdomainMeasure

/-! ### 3. Weighted Orthonormal RKHS (`main.tex` L1414--1467) -/

section WeightedRKHS

/-- Weighted reproducing kernel Hilbert space on a full-measure subdomain `D₀ : Set D` generated by
an $L^2(\mu)$-orthonormal system `(b_k)` and positive square-summable weights `(σ_k)`. Elements
correspond to sequences `(c_k) ∈ ℓ²(ℕ)` via `f(x) = ∑' k, c_k σ_k b_k(x)`. -/
@[ext]
structure WeightedOrthoRKHS {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {b : ℕ → D → ℂ} (hb_mem : ∀ k : ℕ, MemLp (b k) 2 μ)
    (hb_ortho : Orthonormal ℂ (fun k : ℕ ↦ (hb_mem k).toLp (b k)))
    {σ : ℕ → ℝ} (hσ_pos : ∀ k : ℕ, 0 < σ k) (hσ_sum : Summable fun k : ℕ ↦ σ k ^ 2)
    {D₀ : Set D} (hD₀_null : μ D₀ᶜ = 0)
    (hK_sum : ∀ x ∈ D₀, Summable fun k : ℕ ↦ σ k ^ 2 * ‖b k x‖ ^ 2) where
  /-- The $\ell^2(\mathbb{N}_0)$ coefficient sequence `(c_k)`. -/
  coeff : lp (fun _ : ℕ ↦ ℂ) 2

namespace WeightedOrthoRKHS

section CoreInstances

variable {D : Type*} [MeasurableSpace D] {μ : Measure D}
  {b : ℕ → D → ℂ} {hb_mem : ∀ k : ℕ, MemLp (b k) 2 μ}
  {hb_ortho : Orthonormal ℂ (fun k : ℕ ↦ (hb_mem k).toLp (b k))}
  {σ : ℕ → ℝ} {hσ_pos : ∀ k : ℕ, 0 < σ k} {hσ_sum : Summable fun k : ℕ ↦ σ k ^ 2}
  {D₀ : Set D} {hD₀_null : μ D₀ᶜ = 0}
  {hK_sum : ∀ x ∈ D₀, Summable fun k : ℕ ↦ σ k ^ 2 * ‖b k x‖ ^ 2}

local notation "H" =>
  WeightedOrthoRKHS hb_mem hb_ortho hσ_pos hσ_sum hD₀_null hK_sum

theorem coeff_injective : Function.Injective (coeff : H → lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun _ _ h ↦ WeightedOrthoRKHS.ext h

/-- Underlying `AddCommGroup` structure on `WeightedOrthoRKHS`. -/
@[expose, instance_reducible]
noncomputable def coreAddCommGroup : AddCommGroup H :=
  let : Zero H := ⟨⟨0⟩⟩
  let : Add H := ⟨fun f g ↦ ⟨f.coeff + g.coeff⟩⟩
  let : Neg H := ⟨fun f ↦ ⟨-f.coeff⟩⟩
  let : Sub H := ⟨fun f g ↦ ⟨f.coeff - g.coeff⟩⟩
  let : SMul ℕ H := ⟨fun n f ↦ ⟨n • f.coeff⟩⟩
  let : SMul ℤ H := ⟨fun n f ↦ ⟨n • f.coeff⟩⟩
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Underlying complex `Module` structure on `WeightedOrthoRKHS`. -/
@[expose, instance_reducible]
noncomputable def coreModule :
    @Module ℂ H _ (coreAddCommGroup (hb_mem := hb_mem) (hb_ortho := hb_ortho)
      (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null)
      (hK_sum := hK_sum)).toAddCommMonoid :=
  let : AddCommGroup H := coreAddCommGroup (hb_mem := hb_mem) (hb_ortho := hb_ortho)
    (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum)
  let : SMul ℂ H := ⟨fun c f ↦ ⟨c • f.coeff⟩⟩
  coeff_injective.module ℂ
    { toFun := coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup H :=
  let : AddCommGroup H := coreAddCommGroup (hb_mem := hb_mem) (hb_ortho := hb_ortho)
    (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum)
  { toAddCommGroup := coreAddCommGroup (hb_mem := hb_mem) (hb_ortho := hb_ortho)
      (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum)
    norm f := ‖f.coeff‖
    dist f g := dist f.coeff g.coeff
    edist f g := edist f.coeff g.coeff
    dist_self f := dist_self f.coeff
    dist_comm f g := dist_comm f.coeff g.coeff
    dist_triangle f g h := dist_triangle f.coeff g.coeff h.coeff
    edist_dist f g := edist_dist f.coeff g.coeff
    dist_eq f g := NormedAddCommGroup.dist_eq f.coeff g.coeff
    eq_of_dist_eq_zero h := coeff_injective (eq_of_dist_eq_zero h) }

noncomputable instance instInnerProductSpace : InnerProductSpace ℂ H :=
  let : Module ℂ H := coreModule (hb_mem := hb_mem) (hb_ortho := hb_ortho)
    (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum)
  { toModule := coreModule (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos)
      (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum)
    norm_smul_le c f := norm_smul_le c f.coeff
    inner f g := ⟪f.coeff, g.coeff⟫_ℂ
    norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner f.coeff
    conj_inner_symm f g := inner_conj_symm f.coeff g.coeff
    add_left f g h := inner_add_left f.coeff g.coeff h.coeff
    smul_left f g c := inner_smul_left f.coeff g.coeff c }

@[simp] theorem coeff_zero : (0 : H).coeff = 0 := rfl
@[simp] theorem coeff_add (f g : H) : (f + g).coeff = f.coeff + g.coeff := rfl
@[simp] theorem coeff_neg (f : H) : (-f).coeff = -f.coeff := rfl
@[simp] theorem coeff_sub (f g : H) : (f - g).coeff = f.coeff - g.coeff := rfl
@[simp] theorem coeff_smul (c : ℂ) (f : H) : (c • f).coeff = c • f.coeff := rfl

private theorem inner_def (f g : H) : ⟪f, g⟫_ℂ = ⟪f.coeff, g.coeff⟫_ℂ := rfl

@[simp]
theorem norm_coeff (f : H) : ‖f.coeff‖ = ‖f‖ := rfl

/-- Canonical isometric isomorphism between `WeightedOrthoRKHS` and `ℓ²(ℕ)`. -/
@[expose] noncomputable def coeffEquiv : H ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun := coeff
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := norm_coeff f

@[simp]
theorem coeffEquiv_apply (f : H) : coeffEquiv f = f.coeff := rfl

@[simp]
theorem coeffEquiv_symm_apply (c : lp (fun _ : ℕ ↦ ℂ) 2) : (coeffEquiv (hb_mem := hb_mem)
    (hb_ortho := hb_ortho) (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null)
    (hK_sum := hK_sum)).symm c = ⟨c⟩ := rfl

theorem norm_sq_eq_tsum (f : H) : ‖f‖ ^ 2 = ∑' k : ℕ, ‖f.coeff k‖ ^ 2 := by
  rw [← norm_coeff f]
  have h := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) f.coeff
  simpa using h

instance instCompleteSpace : CompleteSpace H := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (coeffEquiv.isometry.uniformContinuous.comp_cauchySeq hu)
  refine ⟨coeffEquiv.symm v, ?_⟩
  exact ((coeffEquiv.symm.continuous.tendsto v).comp hv).congr
    fun n ↦ coeffEquiv.symm_apply_apply (u n)

instance instSeparableSpace : SeparableSpace H := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  exact (coeffEquiv (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos)
    (hσ_sum := hσ_sum) (hD₀_null := hD₀_null)
    (hK_sum := hK_sum)).symm.surjective.denseRange.separableSpace
    coeffEquiv.symm.continuous

end CoreInstances

section RKHSInstance

variable {D : Type*} [MeasurableSpace D] {μ : Measure D}
  {b : ℕ → D → ℂ} {hb_mem : ∀ k : ℕ, MemLp (b k) 2 μ}
  {hb_ortho : Orthonormal ℂ (fun k : ℕ ↦ (hb_mem k).toLp (b k))}
  {σ : ℕ → ℝ} {hσ_pos : ∀ k : ℕ, 0 < σ k} {hσ_sum : Summable fun k : ℕ ↦ σ k ^ 2}
  {D₀ : Set D} {hD₀_null : μ D₀ᶜ = 0}
  {hK_sum : ∀ x ∈ D₀, Summable fun k : ℕ ↦ σ k ^ 2 * ‖b k x‖ ^ 2}

local notation "H" =>
  WeightedOrthoRKHS hb_mem hb_ortho hσ_pos hσ_sum hD₀_null hK_sum

/-- Reproducing feature vector in `ℓ²(ℕ)` at `x : D₀` for `WeightedOrthoRKHS`. -/
@[expose] noncomputable def kerVec (σ : ℕ → ℝ) (b : ℕ → D → ℂ)
    (hK_sum : ∀ x ∈ D₀, Summable fun k : ℕ ↦ σ k ^ 2 * ‖b k x‖ ^ 2) (x : D₀) :
    lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ star ((σ k : ℂ) * b k x.1), memℓp_gen (by
    have hcongr : (fun k : ℕ ↦ ‖star ((σ k : ℂ) * b k x.1)‖ ^ (2 : ℝ≥0∞).toReal) =
        fun k ↦ σ k ^ 2 * ‖b k x.1‖ ^ 2 := by
      ext k
      simp [mul_pow, Complex.norm_real]
    rw [hcongr]
    exact hK_sum x.1 x.2)⟩

omit [MeasurableSpace D] in
private lemma inner_kerVec_eq_tsum (x : D₀) (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⟪kerVec σ b hK_sum x, c⟫_ℂ = ∑' k : ℕ, c k * (σ k : ℂ) * b k x.1 := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [RCLike.inner_apply, ← RCLike.star_def,
    show (kerVec σ b hK_sum x) k = star ((σ k : ℂ) * b k x.1) from rfl, star_star]
  ring

private lemma summable_mul_σ_sq {σ : ℕ → ℝ} (hσ_sum : Summable fun k : ℕ ↦ σ k ^ 2)
    (c : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun k : ℕ ↦ ‖c k * (σ k : ℂ)‖ ^ 2 := by
  have htend : Tendsto (fun k : ℕ ↦ σ k ^ 2) atTop (𝓝 0) := hσ_sum.tendsto_atTop_zero
  obtain ⟨M, hM⟩ := htend.bddAbove_range
  have hc_sq : Summable fun k : ℕ ↦ ‖c k‖ ^ 2 := by
    simpa using (lp.memℓp c).summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hc_sq.mul_left M)
  have hle : σ k ^ 2 ≤ M := hM ⟨k, rfl⟩
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma ae_eq_tsum_lp_of_ae_tendsto {D' : Type*} [MeasurableSpace D'] {ν : Measure D'}
    {ψ : ℕ → D' → ℂ} (hψ_mem : ∀ k : ℕ, MemLp (ψ k) 2 ν)
    (hψ_ortho : Orthonormal ℂ (fun k : ℕ ↦ (hψ_mem k).toLp (ψ k)))
    {a : ℕ → ℂ} (ha_sq : Summable fun k ↦ ‖a k‖ ^ 2) {g : D' → ℂ}
    (hg : ∀ᵐ x ∂ν, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k * ψ k x) atTop (𝓝 (g x))) :
    ((∑' k : ℕ, a k • (hψ_mem k).toLp (ψ k) : Lp ℂ 2 ν) : D' → ℂ) =ᵐ[ν] g := by
  let F : Lp ℂ 2 ν := ∑' k : ℕ, a k • (hψ_mem k).toLp (ψ k)
  have hsum_Lp : HasSum (fun k : ℕ ↦ a k • (hψ_mem k).toLp (ψ k)) F :=
    rademacherMenchov_hasSum_Lp hψ_ortho ha_sq
  obtain ⟨ns, hns_mono, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hsum_Lp.tendsto_sum_nat).exists_seq_tendsto_ae
  have hcoe : ∀ᵐ y ∂ν, ∀ k : ℕ, ((hψ_mem k).toLp (ψ k) : D' → ℂ) y = ψ k y :=
    ae_all_iff.mpr fun k ↦ (hψ_mem k).coeFn_toLp
  have hsum_ae : ∀ᵐ y ∂ν, ∀ i : ℕ,
      ((∑ k ∈ Finset.range (ns i), a k • (hψ_mem k).toLp (ψ k) : Lp ℂ 2 ν) : D' → ℂ) y =
        ∑ k ∈ Finset.range (ns i), a k * ((hψ_mem k).toLp (ψ k) : D' → ℂ) y := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hfin := Lp.coeFn_fun_finsetSum (Finset.range (ns i))
      (fun k ↦ a k • (hψ_mem k).toLp (ψ k))
    have hsm : ∀ᵐ y ∂ν, ∀ k ∈ Finset.range (ns i),
        (a k • (hψ_mem k).toLp (ψ k) : Lp ℂ 2 ν) y =
          a k * ((hψ_mem k).toLp (ψ k) : D' → ℂ) y :=
      (Finset.eventually_all (Finset.range (ns i))).mpr fun k _ ↦ by
        filter_upwards [Lp.coeFn_smul (a k) ((hψ_mem k).toLp (ψ k))] with y hy
        simpa [Pi.smul_apply, smul_eq_mul] using hy
    filter_upwards [hfin, hsm] with y hy1 hy2
    rw [hy1]
    exact Finset.sum_congr rfl hy2
  filter_upwards [hae, hcoe, hsum_ae, hg] with y hy_ae hy_coe hy_sum hy_g
  have hsub := hy_g.comp hns_mono.tendsto_atTop
  have hy_ae' : Tendsto (fun i : ℕ ↦ ∑ k ∈ Finset.range (ns i), a k * ψ k y)
      atTop (𝓝 ((F : D' → ℂ) y)) := by
    refine hy_ae.congr fun i ↦ ?_
    rw [hy_sum i]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hy_coe k]
  exact tendsto_nhds_unique hy_ae' hsub

noncomputable instance instRKHS : RKHS ℂ H D₀ ℂ where
  coeCLM := ContinuousLinearMap.pi fun x ↦ innerSL ℂ (⟨kerVec σ b hK_sum x⟩ : H)
  coeCLM_injective := by
    classical
    refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
    let a : ℕ → ℂ := fun k ↦ f.coeff k * (σ k : ℂ)
    have ha_sq : Summable fun k ↦ ‖a k‖ ^ 2 := summable_mul_σ_sq hσ_sum f.coeff
    let F : Lp ℂ 2 μ := ∑' k : ℕ, a k • (hb_mem k).toLp (b k)
    have hsum_Lp : HasSum (fun k : ℕ ↦ a k • (hb_mem k).toLp (b k)) F :=
      rademacherMenchov_hasSum_Lp hb_ortho ha_sq
    have hpt : ∀ᵐ y ∂μ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k * b k y)
        atTop (𝓝 ((0 : D → ℂ) y)) := by
      filter_upwards [ae_iff.mpr hD₀_null] with y hyD₀
      have hfx := congrFun hf ⟨y, hyD₀⟩
      change innerSL ℂ (⟨kerVec σ b hK_sum ⟨y, hyD₀⟩⟩ : H) f = 0 at hfx
      rw [innerSL_apply_apply, inner_def, inner_kerVec_eq_tsum] at hfx
      have hsumm : Summable fun k ↦ a k * b k y := by
        refine (lp.summable_inner (kerVec σ b hK_sum ⟨y, hyD₀⟩) f.coeff).congr fun k ↦ ?_
        rw [RCLike.inner_apply, ← RCLike.star_def,
          show (kerVec σ b hK_sum ⟨y, hyD₀⟩) k = star ((σ k : ℂ) * b k y) from rfl, star_star]
        dsimp [a]; ring
      have hzero : ∑' k, a k * b k y = 0 := by simpa [a, mul_assoc] using hfx
      simpa [← hzero] using hsumm.hasSum.tendsto_sum_nat
    have hF_zero : F = 0 := Lp.ext ((ae_eq_tsum_lp_of_ae_tendsto hb_mem hb_ortho ha_sq hpt).trans
      (Lp.coeFn_zero ℂ 2 μ).symm)
    refine coeff_injective (lp.ext (funext fun j ↦ ?_))
    have hinner := (innerSL ℂ ((hb_mem j).toLp (b j))).hasSum hsum_Lp
    rw [hF_zero, innerSL_apply_apply, inner_zero_right] at hinner
    have hcongr : (fun k : ℕ ↦
        (innerSL ℂ ((hb_mem j).toLp (b j))) (a k • (hb_mem k).toLp (b k))) =
        fun k ↦ if k = j then a j else 0 := by
      ext k; simp only [innerSL_apply_apply, inner_smul_right]
      split_ifs with hkj
      · subst hkj; rw [inner_self_eq_norm_sq_to_K, hb_ortho.norm_eq_one k]; simp
      · rw [hb_ortho.inner_eq_zero (Ne.symm hkj), mul_zero]
    rw [hcongr] at hinner
    have haj : a j = 0 := (hinner.unique (hasSum_ite_eq j (a j))).symm
    have hσ_ne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hσ_pos j).ne'
    exact ((mul_eq_zero.mp haj).resolve_right hσ_ne).trans (by simp)

@[simp]
theorem coe_apply (f : H) (x : D₀) :
    (f : D₀ → ℂ) x = ∑' k : ℕ, f.coeff k * (σ k : ℂ) * b k x.1 := by
  change innerSL ℂ (⟨kerVec σ b hK_sum x⟩ : H) f = _
  rw [innerSL_apply_apply, inner_def, inner_kerVec_eq_tsum]

theorem hasSum_coe_apply (f : H) (x : D₀) :
    HasSum (fun k : ℕ ↦ f.coeff k * (σ k : ℂ) * b k x.1) (f x) := by
  rw [coe_apply]
  refine Summable.hasSum ?_
  refine (lp.summable_inner (kerVec σ b hK_sum x) f.coeff).congr fun k ↦ ?_
  rw [RCLike.inner_apply, ← RCLike.star_def,
    show (kerVec σ b hK_sum x) k = star ((σ k : ℂ) * b k x.1) from rfl, star_star]
  ring

/-- Canonical `HilbertBasis ℕ ℂ (WeightedOrthoRKHS ...)` sending `k` to the `k`-th unit
coordinate vector `(c_j = δ_{jk})`, corresponding to `σ_k b_k`. -/
@[expose] noncomputable def basis : HilbertBasis ℕ ℂ H :=
  HilbertBasis.ofRepr coeffEquiv

@[simp]
theorem basis_repr (f : H) (k : ℕ) : (basis (hb_mem := hb_mem) (hb_ortho := hb_ortho)
    (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null)
    (hK_sum := hK_sum)).repr f k = f.coeff k := rfl

@[simp]
theorem inner_basis_left (k : ℕ) (f : H) :
    ⟪basis (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos) (hσ_sum := hσ_sum)
      (hD₀_null := hD₀_null) (hK_sum := hK_sum) k, f⟫_ℂ = f.coeff k := by
  rw [← (basis (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos) (hσ_sum := hσ_sum)
    (hD₀_null := hD₀_null) (hK_sum := hK_sum)).repr_apply_apply f k, basis_repr]

@[simp]
theorem basis_coeff (k : ℕ) : (basis (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos)
    (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum) k).coeff =
    lp.single 2 k (1 : ℂ) := by
  rw [← coeffEquiv_apply, ← (basis (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos)
    (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum)).repr_self]; rfl

theorem basis_apply (k : ℕ) (x : D₀) :
    (basis (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos) (hσ_sum := hσ_sum)
      (hD₀_null := hD₀_null) (hK_sum := hK_sum) k : D₀ → ℂ) x = (σ k : ℂ) * b k x.1 := by
  classical
  rw [coe_apply, basis_coeff]
  have hcongr : (fun j : ℕ ↦ (lp.single 2 k (1 : ℂ) : ℕ → ℂ) j * (σ j : ℂ) * b j x.1) =
      fun j ↦ if j = k then (σ k : ℂ) * b k x.1 else 0 := by
    ext j; simp only [lp.coeFn_single, Pi.single_apply]
    split_ifs with hjk
    · subst hjk; ring
    · ring
  rw [hcongr, tsum_ite_eq]

/-- Every element of `WeightedOrthoRKHS` is square-integrable with respect to
`μ₀ := μ.comap Subtype.val`. -/
theorem memLp (f : H) : MemLp (f : D₀ → ℂ) 2 (μ.comap Subtype.val) := by
  let μ₀ : Measure D₀ := μ.comap Subtype.val
  let b₀ : ℕ → D₀ → ℂ := fun k x ↦ b k x.1
  let hb₀_mem := fun k ↦ memLp_comp_subtypeVal hD₀_null (hb_mem k)
  let hb₀_ortho := orthonormal_toLp_comap_subtypeVal hD₀_null hb_mem hb_ortho
  let a : ℕ → ℂ := fun k ↦ f.coeff k * (σ k : ℂ)
  have ha_sq : Summable fun k ↦ ‖a k‖ ^ 2 := summable_mul_σ_sq hσ_sum f.coeff
  let F₀ : Lp ℂ 2 μ₀ := ∑' k : ℕ, a k • (hb₀_mem k).toLp (b₀ k)
  have hpt : ∀ᵐ x ∂μ₀, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k * b₀ k x)
      atTop (𝓝 ((f : D₀ → ℂ) x)) :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa [a, b₀, mul_assoc] using (hasSum_coe_apply f x).tendsto_sum_nat
  have hae : (F₀ : D₀ → ℂ) =ᵐ[μ₀] (f : D₀ → ℂ) :=
    ae_eq_tsum_lp_of_ae_tendsto hb₀_mem hb₀_ortho ha_sq hpt
  exact (Lp.memLp F₀).ae_eq hae

theorem hasSum_rkhsToLpCLM (f : H) :
    HasSum (fun k : ℕ ↦ (f.coeff k * (σ k : ℂ)) •
        (memLp_comp_subtypeVal hD₀_null (hb_mem k)).toLp (fun x : D₀ ↦ b k x.1))
      (rkhsToLpCLM H (μ.comap Subtype.val) memLp f) := by
  let μ₀ : Measure D₀ := μ.comap Subtype.val
  let b₀ : ℕ → D₀ → ℂ := fun k x ↦ b k x.1
  let hb₀_mem := fun k ↦ memLp_comp_subtypeVal hD₀_null (hb_mem k)
  let hb₀_ortho := orthonormal_toLp_comap_subtypeVal hD₀_null hb_mem hb_ortho
  let a : ℕ → ℂ := fun k ↦ f.coeff k * (σ k : ℂ)
  have ha_sq : Summable fun k ↦ ‖a k‖ ^ 2 := summable_mul_σ_sq hσ_sum f.coeff
  let F₀ : Lp ℂ 2 μ₀ := ∑' k : ℕ, a k • (hb₀_mem k).toLp (b₀ k)
  have hsum_Lp : HasSum (fun k : ℕ ↦ a k • (hb₀_mem k).toLp (b₀ k)) F₀ :=
    rademacherMenchov_hasSum_Lp hb₀_ortho ha_sq
  have hpt : ∀ᵐ x ∂μ₀, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k * b₀ k x)
      atTop (𝓝 ((f : D₀ → ℂ) x)) :=
    Filter.Eventually.of_forall fun x ↦ by
      simpa [a, b₀, mul_assoc] using (hasSum_coe_apply f x).tendsto_sum_nat
  have heq : rkhsToLpCLM H μ₀ memLp f = F₀ := Lp.ext ((memLp f).coeFn_toLp.trans
    (ae_eq_tsum_lp_of_ae_tendsto hb₀_mem hb₀_ortho ha_sq hpt).symm)
  exact heq ▸ hsum_Lp

theorem rkhsToLpCLM_basis (k : ℕ) :
    rkhsToLpCLM H (μ.comap Subtype.val) memLp (basis (hb_mem := hb_mem) (hb_ortho := hb_ortho)
      (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum) k) =
      (σ k : ℂ) • (memLp_comp_subtypeVal hD₀_null (hb_mem k)).toLp (fun x : D₀ ↦ b k x.1) := by
  classical
  have hsum := hasSum_rkhsToLpCLM (basis (hb_mem := hb_mem) (hb_ortho := hb_ortho)
    (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum) k)
  have hcongr : (fun j : ℕ ↦ ((basis (hb_mem := hb_mem) (hb_ortho := hb_ortho)
        (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null)
        (hK_sum := hK_sum) k).coeff j * (σ j : ℂ)) •
        (memLp_comp_subtypeVal hD₀_null (hb_mem j)).toLp (fun x : D₀ ↦ b j x.1)) =
      fun j ↦ if j = k then
        (σ k : ℂ) • (memLp_comp_subtypeVal hD₀_null (hb_mem k)).toLp (fun x : D₀ ↦ b k x.1)
      else 0 := by
    ext1 j
    rw [basis_coeff, lp.coeFn_single, Pi.single_apply]
    split_ifs with hjk
    · subst hjk; simp
    · simp
  rw [hcongr] at hsum
  exact hsum.unique (hasSum_ite_eq k _)

/-- `WeightedOrthoRKHS` has finite trace with respect to `μ.comap Subtype.val`. -/
theorem rkhsFiniteTrace_weightedOrthoRKHS :
    rkhsFiniteTrace H (μ.comap Subtype.val) := by
  let μ₀ : Measure D₀ := μ.comap Subtype.val
  let e : HilbertBasis ℕ ℂ H := basis
  rw [rkhsFiniteTrace_iff_hilbertSchmidtEnergy_ne_top (memLp (hb_mem := hb_mem)
    (hb_ortho := hb_ortho) (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null)
    (hK_sum := hK_sum)) e, ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hb₀_ortho := orthonormal_toLp_comap_subtypeVal hD₀_null hb_mem hb_ortho
  have hcongr : (fun k : ℕ ↦ ‖rkhsToLpCLM H μ₀ memLp (e k)‖ₑ ^ 2) =
      fun k ↦ ENNReal.ofReal (σ k ^ 2) := by
    ext k
    rw [rkhsToLpCLM_basis, eNorm_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (hσ_pos k).le, ← ofReal_norm, hb₀_ortho.norm_eq_one k, ENNReal.ofReal_one,
      mul_one, ← ENNReal.ofReal_pow (hσ_pos k).le]
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hσ_sum]
  exact ENNReal.ofReal_ne_top

theorem isCompactOperator_rkhsToLpCLM :
    IsCompactOperator (rkhsToLpCLM H (μ.comap Subtype.val)
      (memLp (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos)
        (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum))) :=
  isCompactOperator_of_rkhsFiniteTrace _ (rkhsFiniteTrace_weightedOrthoRKHS)

theorem rkhsSingVal_eq (hσ_anti : Antitone σ) (k : ℕ) :
    rkhsSingVal H (μ.comap Subtype.val) memLp k = σ k := by
  let μ₀ : Measure D₀ := μ.comap Subtype.val
  let e : HilbertBasis ℕ ℂ H := basis
  have hb₀_ortho := orthonormal_toLp_comap_subtypeVal hD₀_null hb_mem hb_ortho
  have hpair : Pairwise fun i j ↦
      ⟪rkhsToLpCLM H μ₀ memLp (e i), rkhsToLpCLM H μ₀ memLp (e j)⟫_ℂ = 0 := by
    intro i j hij
    rw [rkhsToLpCLM_basis, rkhsToLpCLM_basis, inner_smul_left, inner_smul_right,
      hb₀_ortho.inner_eq_zero hij, mul_zero, mul_zero]
  rw [rkhsSingVal_def, e.singularValue_eq_decreasingRearrangement hpair k]
  have hnorm (j : ℕ) : ‖rkhsToLpCLM H μ₀ memLp (e j)‖ = σ j := by
    rw [rkhsToLpCLM_basis, norm_smul, hb₀_ortho.norm_eq_one j, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hσ_pos j).le]
  simp_rw [hnorm]
  refine le_antisymm ?_ ?_
  · refine TauCeti.decreasingRearrangement_le_of_card_le (hσ_pos k).le (s := Finset.range k)
      (by simp) fun i hi ↦ hσ_anti (not_lt.mp (by simpa using hi))
  · refine TauCeti.le_decreasingRearrangement
      ⟨σ 0, by rintro _ ⟨i, rfl⟩; exact hσ_anti (Nat.zero_le i)⟩
      (s := Finset.range (k + 1)) (by simp) fun i hi ↦
      hσ_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem rkhsEffRank_eq_top :
    rkhsEffRank H (μ.comap Subtype.val) (memLp (hb_mem := hb_mem) (hb_ortho := hb_ortho)
      (hσ_pos := hσ_pos) (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum)) = ⊤ := by
  let μ₀ : Measure D₀ := μ.comap Subtype.val
  let e : HilbertBasis ℕ ℂ H := basis
  have hb₀_ortho := orthonormal_toLp_comap_subtypeVal hD₀_null hb_mem hb_ortho
  have hpair : Pairwise fun i j ↦
      ⟪rkhsToLpCLM H μ₀ memLp (e i), rkhsToLpCLM H μ₀ memLp (e j)⟫_ℂ = 0 := by
    intro i j hij
    rw [rkhsToLpCLM_basis, rkhsToLpCLM_basis, inner_smul_left, inner_smul_right,
      hb₀_ortho.inner_eq_zero hij, mul_zero, mul_zero]
  have hnorm (j : ℕ) : ‖rkhsToLpCLM H μ₀ memLp (e j)‖ = σ j := by
    rw [rkhsToLpCLM_basis, norm_smul, hb₀_ortho.norm_eq_one j, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hσ_pos j).le]
  have hbdd : BddAbove (Set.range σ) := by
    obtain ⟨M, hM⟩ := hσ_sum.tendsto_atTop_zero.bddAbove_range
    refine ⟨max M 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hi : σ i ^ 2 ≤ M := hM ⟨i, rfl⟩
    rcases le_or_gt (σ i) 1 with h1 | h1
    · exact h1.trans (le_max_right _ _)
    · have hle_sq : σ i ≤ σ i ^ 2 := by nlinarith
      exact (hle_sq.trans hi).trans (le_max_left _ _)
  have hlt (k : ℕ) : (k : ℕ∞) < rkhsEffRank H μ₀ memLp := by
    rw [lt_rkhsEffRank_iff, rkhsSingVal_def, e.singularValue_eq_decreasingRearrangement hpair k]
    simp_rw [hnorm]
    let s := Finset.range (k + 1)
    have hs_ne : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
    let m := s.inf' hs_ne σ
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ hσ_pos i
    exact hm_pos.trans_le (TauCeti.le_decreasingRearrangement hbdd (s := s) (by simp [s])
      fun i hi ↦ Finset.inf'_le σ hi)
  refine eq_top_iff.mpr (le_of_not_gt fun htop ↦ ?_)
  have hlt' := hlt (rkhsEffRank H μ₀ memLp).toNat
  rw [ENat.natCast_toNat htop.ne] at hlt'
  exact lt_irrefl _ hlt'

private lemma inner_rkhsToLpCLM_basis_left (j : ℕ) (g : H) :
    ⟪rkhsToLpCLM H (μ.comap Subtype.val) memLp g,
        rkhsToLpCLM H (μ.comap Subtype.val) memLp (basis j)⟫_ℂ =
      ((σ j ^ 2 : ℝ) : ℂ) * ⟪g, basis j⟫_ℂ := by
  let μ₀ : Measure D₀ := μ.comap Subtype.val
  let b₀ : ℕ → D₀ → ℂ := fun k x ↦ b k x.1
  let hb₀_mem := fun k ↦ memLp_comp_subtypeVal hD₀_null (hb_mem k)
  let hb₀_ortho := orthonormal_toLp_comap_subtypeVal hD₀_null hb_mem hb_ortho
  have hinner_lp : ⟪(hb₀_mem j).toLp (b₀ j), rkhsToLpCLM H μ₀ memLp g⟫_ℂ =
      (σ j : ℂ) * ⟪basis j, g⟫_ℂ := by
    have hsum := (innerSL ℂ ((hb₀_mem j).toLp (b₀ j))).hasSum (hasSum_rkhsToLpCLM g)
    have hcongr : (fun k : ℕ ↦ (innerSL ℂ ((hb₀_mem j).toLp (b₀ j)))
          ((g.coeff k * (σ k : ℂ)) • (hb₀_mem k).toLp (b₀ k))) =
        fun k ↦ if k = j then g.coeff j * (σ j : ℂ) else 0 := by
      ext k; simp only [innerSL_apply_apply, inner_smul_right]
      split_ifs with hkj
      · subst hkj; rw [inner_self_eq_norm_sq_to_K, hb₀_ortho.norm_eq_one k]; simp
      · rw [hb₀_ortho.inner_eq_zero (Ne.symm hkj), mul_zero]
    rw [hcongr] at hsum
    have heq := (hsum.unique (hasSum_ite_eq j _)).symm
    rw [innerSL_apply_apply] at heq
    change g.coeff j * (σ j : ℂ) = ⟪(hb₀_mem j).toLp (b₀ j), rkhsToLpCLM H μ₀ memLp g⟫_ℂ at heq
    rw [← heq, inner_basis_left, mul_comm]
  rw [← inner_conj_symm, rkhsToLpCLM_basis, inner_smul_left, Complex.conj_ofReal, hinner_lp]
  calc star ((σ j : ℂ) * ((σ j : ℂ) * ⟪basis j, g⟫_ℂ))
      = star (⟪basis j, g⟫_ℂ) * (star (σ j : ℂ) * star (σ j : ℂ)) := by
          simp [mul_assoc, mul_comm]
    _ = ((σ j ^ 2 : ℝ) : ℂ) * ⟪g, basis j⟫_ℂ := by
          rw [RCLike.star_def, Complex.conj_ofReal, inner_conj_symm]; push_cast; ring

theorem rkhsProj_apply_eq (hσ_anti : StrictAnti σ)
    (hcomp : IsCompactOperator (rkhsToLpCLM H (μ.comap Subtype.val)
      (memLp (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos)
        (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum))))
    (m : ℕ) (f : H) :
    rkhsProj H (μ.comap Subtype.val) memLp hcomp m f =
      ∑ k ∈ Finset.range m, f.coeff k • basis k := by
  classical
  let μ₀ : Measure D₀ := μ.comap Subtype.val
  let e : HilbertBasis ℕ ℂ H := basis
  have hk_lt_eff (k : ℕ) : (k : ℕ∞) < rkhsEffRank H μ₀ memLp := by
    rw [rkhsEffRank_eq_top]; exact WithTop.coe_lt_top k
  have hterm (k : ℕ) :
      ⟪rkhsRightSingVec H μ₀ memLp hcomp k, f⟫_ℂ • rkhsRightSingVec H μ₀ memLp hcomp k =
        f.coeff k • e k := by
    have hk := hk_lt_eff k
    let vk := rkhsRightSingVec H μ₀ memLp hcomp k
    let bk := rkhsLeftSingVec H μ₀ memLp hcomp k
    have horth_basis (j : ℕ) (hjk : k ≠ j) : ⟪e j, vk⟫_ℂ = 0 := by
      have h1 := inner_rkhsToLpCLM_leftSingVec_right hcomp hk (e j)
      have h2 := inner_rkhsToLpCLM_basis_left j bk
      rw [rkhsSingVal_eq hσ_anti.antitone k] at h1
      have heq : ((σ k ^ 2 : ℝ) : ℂ) * ⟪bk, e j⟫_ℂ = ((σ j ^ 2 : ℝ) : ℂ) * ⟪bk, e j⟫_ℂ :=
        h1.symm.trans h2
      have hdiff_ne : ((σ k ^ 2 : ℝ) : ℂ) - ((σ j ^ 2 : ℝ) : ℂ) ≠ 0 := by
        intro hzero
        have hsq : σ k ^ 2 = σ j ^ 2 := by
          exact_mod_cast sub_eq_zero.mp hzero
        have hσ_eq : σ k = σ j := (sq_eq_sq₀ (hσ_pos k).le (hσ_pos j).le).mp hsq
        exact hjk (hσ_anti.injective hσ_eq)
      have hsub_zero : (((σ k ^ 2 : ℝ) : ℂ) - ((σ j ^ 2 : ℝ) : ℂ)) * ⟪bk, e j⟫_ℂ = 0 := by
        rw [sub_mul, heq, sub_self]
      have hbk_zero : ⟪bk, e j⟫_ℂ = 0 := (mul_eq_zero.mp hsub_zero).resolve_left hdiff_ne
      have hvk_eq : vk = (σ k : ℂ) • bk := by
        dsimp [vk, bk]
        rw [rkhsRightSingVec_eq_smul_leftSingVec hcomp hk, rkhsSingVal_eq hσ_anti.antitone k,
          ← algebraMap_smul ℂ (σ k) _]
        rfl
      rw [hvk_eq, inner_smul_right, ← inner_conj_symm (e j) bk, hbk_zero, map_zero, mul_zero]
    have hvk_rep : vk = ⟪e k, vk⟫_ℂ • e k := by
      have hsum := e.hasSum_repr vk
      have hcongr : (fun j : ℕ ↦ e.repr vk j • e j) =
          fun j ↦ if j = k then ⟪e k, vk⟫_ℂ • e k else 0 := by
        ext j
        rw [e.repr_apply_apply]
        split_ifs with hjk
        · subst hjk; rfl
        · rw [horth_basis j (Ne.symm hjk), zero_smul]
      rw [hcongr] at hsum
      exact hsum.unique (hasSum_ite_eq k _)
    have hvk_norm : ‖vk‖ = 1 :=
      (orthonormal_rkhsRightSingVec hcomp).norm_eq_one ⟨k, hk⟩
    have hek_norm : ‖e k‖ = 1 := e.orthonormal.norm_eq_one k
    have hphase_norm : ‖⟪e k, vk⟫_ℂ‖ = 1 := by
      have h := congrArg norm hvk_rep
      rw [hvk_norm, norm_smul, hek_norm, mul_one] at h
      exact h.symm
    have hphase_sq : star ⟪e k, vk⟫_ℂ * ⟪e k, vk⟫_ℂ = (1 : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', hphase_norm]; simp
    change ⟪vk, f⟫_ℂ • vk = _
    rw [hvk_rep, inner_smul_left, smul_smul]
    have hmul : (starRingEnd ℂ) ⟪e k, vk⟫_ℂ * ⟪e k, f⟫_ℂ * ⟪e k, vk⟫_ℂ = f.coeff k := by
      calc (starRingEnd ℂ) ⟪e k, vk⟫_ℂ * ⟪e k, f⟫_ℂ * ⟪e k, vk⟫_ℂ
          = (star ⟪e k, vk⟫_ℂ * ⟪e k, vk⟫_ℂ) * ⟪e k, f⟫_ℂ := by rw [← RCLike.star_def]; ring
        _ = 1 * f.coeff k := by rw [hphase_sq, inner_basis_left]
        _ = f.coeff k := one_mul _
    rw [hmul]
  rw [rkhsProj_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hk_lt_eff k) h)]
  exact hterm k

theorem norm_sq_sub_rkhsProj (hσ_anti : StrictAnti σ)
    (hcomp : IsCompactOperator (rkhsToLpCLM H (μ.comap Subtype.val)
      (memLp (hb_mem := hb_mem) (hb_ortho := hb_ortho) (hσ_pos := hσ_pos)
        (hσ_sum := hσ_sum) (hD₀_null := hD₀_null) (hK_sum := hK_sum))))
    (m : ℕ) (f : H) :
    ‖f - rkhsProj H (μ.comap Subtype.val) memLp hcomp m f‖ ^ 2 =
      ∑' k : {k : ℕ // m ≤ k}, ‖f.coeff k.1‖ ^ 2 := by
  let e : HilbertBasis ℕ ℂ H := basis
  rw [rkhsProj_apply_eq hσ_anti hcomp m f]
  have hhas : HasSum (fun k : {k : ℕ // m ≤ k} ↦ f.coeff k.1 • e k.1)
      (f - ∑ k ∈ Finset.range m, f.coeff k • e k) := by
    have hfull : HasSum (fun k : ℕ ↦ f.coeff k • e k) f := by
      simpa only [e, basis_repr] using e.hasSum_repr f
    have hshift : HasSum (fun j : ℕ ↦ f.coeff (j + m) • e (j + m))
        (f - ∑ k ∈ Finset.range m, f.coeff k • e k) :=
      (hasSum_nat_add_iff (f := fun k : ℕ ↦ f.coeff k • e k) m).mpr
        (by simpa only [sub_add_cancel] using hfull)
    let eqv : ℕ ≃ {k : ℕ // m ≤ k} :=
      ⟨fun j ↦ ⟨j + m, Nat.le_add_left m j⟩,
       fun k ↦ k.1 - m,
       fun j ↦ Nat.add_sub_cancel j m,
       fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2)⟩
    rw [← eqv.hasSum_iff]
    exact hshift.congr_fun fun j ↦ rfl
  have hpair : Pairwise fun j k : {k : ℕ // m ≤ k} ↦
      ⟪f.coeff j.1 • e j.1, f.coeff k.1 • e k.1⟫_ℂ = 0 := by
    intro j k hjk
    have hne : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
    rw [inner_smul_left, inner_smul_right, e.orthonormal.inner_eq_zero hne, mul_zero, mul_zero]
  have hsum_sq := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hpair hhas
  have hcongr : (fun k : {k : ℕ // m ≤ k} ↦ ‖f.coeff k.1 • e k.1‖ ^ 2) =
      fun k ↦ ‖f.coeff k.1‖ ^ 2 := by
    ext k; rw [norm_smul, e.orthonormal.norm_eq_one k.1, mul_one]
  rw [hcongr] at hsum_sq
  exact hsum_sq.tsum_eq.symm

end RKHSInstance

end WeightedOrthoRKHS

end WeightedRKHS

end Papers.arxiv_2204_12621
