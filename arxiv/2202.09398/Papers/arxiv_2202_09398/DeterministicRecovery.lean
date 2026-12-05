module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Fereydounian, Aryan Mokhtari,
   Ramtin Pedarsani, Hamed Hassani, "Provably Private Distributed Averaging Consensus: An
   Information-Theoretic Approach", arXiv:2202.09398, https://arxiv.org/abs/2202.09398, DOI:
   https://doi.org/10.1109/tit.2023.3300711. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09398.InformativeHorizon

import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-!
# Deterministic Recovery Criterion and Rank Dichotomy in PPAC

This module formalizes almost-everywhere Borel deterministic recovery of private initial values in
the Provably Private Averaging Consensus (PPAC) protocol, proving that under a neighbor choice and
mutually independent continuous randomness sources admitting Lebesgue densities, node $i$ can
deterministically recover $u_j$ from its observed history $\mathfrak{D}_i(t)$ if and only if
removing column $j$ from $\mathfrak{R}_i^{q(t)}$ strictly decreases its rank (and that rank drop
implies infinite mutual-information privacy leakage), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_09398.CanDeterministicallyRecover`,
  `Papers.arxiv_2202_09398.canDeterministicallyRecover_def`,
  `Papers.arxiv_2202_09398.canDeterministicallyRecover_iff`: measurable almost-everywhere
  deterministic recovery predicate.
* `Papers.arxiv_2202_09398.exists_linear_recovery_of_rank_submatrix_lt`,
  `Papers.arxiv_2202_09398.exists_linear_recovery_of_case2`,
  `Papers.arxiv_2202_09398.canDeterministicallyRecover_ppacObsRV_iff`,
  `Papers.arxiv_2202_09398.canDeterministicallyRecover_informativeObs_of_case2`,
  `Papers.arxiv_2202_09398.canDeterministicallyRecover_of_case2`,
  `Papers.arxiv_2202_09398.ppacPrivacyLeakage_eq_top_of_case2`,
  `Papers.arxiv_2202_09398.ppacPrivacyLeakageInf_eq_top_of_case2`: algebraic linear recovery and
  infinite privacy leakage under rank drop.
* `Papers.arxiv_2202_09398.not_canDeterministicallyRecover_informativeObs_of_case1`,
  `Papers.arxiv_2202_09398.not_canDeterministicallyRecover_of_case1`,
  `Papers.arxiv_2202_09398.canDeterministicallyRecover_informativeObs_iff_case2`,
  `Papers.arxiv_2202_09398.canDeterministicallyRecover_iff_case2`: impossibility of deterministic
  recovery under rank preservation and the exact rank-drop characterization.

## Source correspondence

* , `\eqref{case1}`, `\eqref{case2}` in
  `arxiv.tex` and `appendix.tex`:
  `CanDeterministicallyRecover`, `exists_linear_recovery_of_rank_submatrix_lt`,
  `exists_linear_recovery_of_case2`, `canDeterministicallyRecover_ppacObsRV_iff`,
  `canDeterministicallyRecover_informativeObs_of_case2`, `canDeterministicallyRecover_of_case2`,
  `ppacPrivacyLeakage_eq_top_of_case2`, `ppacPrivacyLeakageInf_eq_top_of_case2`,
  `not_canDeterministicallyRecover_informativeObs_of_case1`,
  `not_canDeterministicallyRecover_of_case1`,
  `canDeterministicallyRecover_informativeObs_iff_case2`,
  `canDeterministicallyRecover_iff_case2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09398

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Matrix

/-! ### 1. Measurable Almost-Everywhere Deterministic Recovery -/

section DeterministicRecovery

/-- A random variable $X : \Omega \to \mathbb{R}$ is **deterministically recoverable** from an
observation $D : \Omega \to \beta$ under $P$ if there exists a Borel-measurable reconstruction map
$f : \beta \to \mathbb{R}$ with $f(D(\omega)) = X(\omega)$ $P$-almost everywhere. -/
def CanDeterministicallyRecover {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (D : Ω → β) (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ f : β → ℝ, Measurable f ∧ (fun ω ↦ f (D ω)) =ᵐ[P] X

/-- Logical characterization of `CanDeterministicallyRecover`. -/
theorem canDeterministicallyRecover_def {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    (D : Ω → β) (X : Ω → ℝ) (P : Measure Ω) :
    CanDeterministicallyRecover D X P ↔
      ∃ f : β → ℝ, Measurable f ∧ (fun ω ↦ f (D ω)) =ᵐ[P] X := by rfl

/-- Pointwise equivalence for `CanDeterministicallyRecover`. -/
@[simp, grind =] theorem canDeterministicallyRecover_iff {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {D : Ω → β} {X : Ω → ℝ} {P : Measure Ω} :
    CanDeterministicallyRecover D X P ↔
      ∃ f : β → ℝ, Measurable f ∧ (fun ω ↦ f (D ω)) =ᵐ[P] X := by rfl

section MeasureHelpers

private lemma measure_pi_absolutelyContinuous_fin :
    ∀ {n : ℕ} {μ ν : Fin n → Measure ℝ} [∀ k, SigmaFinite (μ k)] [∀ k, SigmaFinite (ν k)],
      (∀ k, μ k ≪ ν k) → Measure.pi μ ≪ Measure.pi ν
  | 0, μ, ν, _, _, _ => by rw [Measure.pi_of_empty μ 0, Measure.pi_of_empty ν 0]
  | n + 1, μ, ν, _, _, hac => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hμ : Measure.pi μ =
        ((μ 0).prod (Measure.pi fun j ↦ μ (Fin.succAbove 0 j))).map e.symm := by
      rw [← (measurePreserving_piFinSuccAbove μ 0).map_eq, MeasurableEquiv.map_symm_map]
    have hν : Measure.pi ν =
        ((ν 0).prod (Measure.pi fun j ↦ ν (Fin.succAbove 0 j))).map e.symm := by
      rw [← (measurePreserving_piFinSuccAbove ν 0).map_eq, MeasurableEquiv.map_symm_map]
    rw [hμ, hν]
    exact ((hac 0).prod (measure_pi_absolutelyContinuous_fin fun j ↦ hac _)).map e.symm.measurable

private lemma measure_pi_absolutelyContinuous {ι : Type*} [Fintype ι] {μ ν : ι → Measure ℝ}
    [∀ s, SigmaFinite (μ s)] [∀ s, SigmaFinite (ν s)] (hac : ∀ s, μ s ≪ ν s) :
    Measure.pi μ ≪ Measure.pi ν := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).map_eq, ← (measurePreserving_piCongrLeft ν e).map_eq]
  exact (measure_pi_absolutelyContinuous_fin fun k ↦ hac (e k)).map
    (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e).measurable

private lemma map_shear_volume_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ((volume : Measure ℝ).prod (volume : Measure (ι → ℝ))).map
      (fun p : ℝ × (ι → ℝ) ↦ (p.1, p.2 + p.1 • a)) =
      (volume : Measure ℝ).prod (volume : Measure (ι → ℝ)) := by
  let Φ : ℝ × (ι → ℝ) → ℝ × (ι → ℝ) := fun p ↦ (p.1, p.2 + p.1 • a)
  have hΦ_meas : Measurable Φ := by dsimp only [Φ]; fun_prop
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hΦ_meas (hs.prod ht), Measure.prod_apply (hΦ_meas (hs.prod ht))]
  have hslice : ∀ x : ℝ, (volume : Measure (ι → ℝ)) (Prod.mk x ⁻¹' (Φ ⁻¹' (s ×ˢ t))) =
      s.indicator (fun _ ↦ (volume : Measure (ι → ℝ)) t) x := fun x ↦ by
    by_cases hx : x ∈ s
    · have hpre : Prod.mk x ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = (· + x • a) ⁻¹' t := by ext y; simp [Φ, hx]
      rw [hpre, Set.indicator_of_mem hx, measure_preimage_add_right]
    · have hpre : Prod.mk x ⁻¹' (Φ ⁻¹' (s ×ˢ t)) = ∅ := by ext y; simp [Φ, hx]
      rw [hpre, Set.indicator_of_notMem hx, measure_empty]
  rw [lintegral_congr hslice, lintegral_indicator hs, setLIntegral_const, mul_comm]

private lemma mutualInfoRV_self_eq_top_of_hasPDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} [HasPDF X P volume] :
    InformationTheory.mutualInfoRV X X P = ⊤ := by
  let μX : Measure ℝ := P.map X
  let ρ : Measure (ℝ × ℝ) := P.map fun ω ↦ (X ω, X ω)
  have hX : AEMeasurable X P := HasPDF.aemeasurable X P volume
  have hac : μX ≪ volume := HasPDF.absolutelyContinuous
  let Δ : Set (ℝ × ℝ) := { z | z.1 = z.2 }
  have hΔ_meas : MeasurableSet Δ := measurableSet_eq_fun measurable_fst measurable_snd
  have hprod_zero : (μX.prod μX) Δ = 0 := by
    rw [Measure.prod_apply hΔ_meas]
    have hsing : ∀ x : ℝ, μX (Prod.mk x ⁻¹' Δ) = 0 := fun x ↦ by
      have hpre : Prod.mk x ⁻¹' Δ = {x} := by ext y; simp [Δ, eq_comm]
      rw [hpre]; exact hac (measure_singleton x)
    rw [lintegral_congr hsing, lintegral_zero]
  have hρ_one : ρ Δ = 1 := by
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hX) hΔ_meas]
    have hpre : (fun ω ↦ (X ω, X ω)) ⁻¹' Δ = Set.univ := by ext ω; simp [Δ]
    rw [hpre, measure_univ]
  have hnot_ac : ¬ ρ ≪ ρ.fst.prod ρ.snd := by
    rw [Measure.fst_map_prodMk₀ hX hX, Measure.snd_map_prodMk₀ hX hX]
    exact fun hρ_ac ↦ one_ne_zero (hρ_one.symm.trans (hρ_ac hprod_zero))
  rw [mutualInfoRV_def, mutualInfo_def]; exact klDiv_of_not_ac hnot_ac

private lemma mutualInfoRV_eq_top_of_canDeterministicallyRecover {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → β} (hD : AEMeasurable D P) {X : Ω → ℝ} [HasPDF X P volume]
    (hrec : CanDeterministicallyRecover D X P) :
    InformationTheory.mutualInfoRV D X P = ⊤ := by
  obtain ⟨f, hf_meas, hae⟩ := hrec
  have hle := InformationTheory.mutualInfoRV_comp_le hD (HasPDF.aemeasurable X P volume)
    hf_meas measurable_id
  have hcongr : P.map (fun ω ↦ ((f ∘ D) ω, id (X ω))) = P.map (fun ω ↦ (X ω, X ω)) :=
    Measure.map_congr (hae.prodMk Filter.EventuallyEq.rfl)
  have heq : InformationTheory.mutualInfoRV (f ∘ D) (id ∘ X) P =
      InformationTheory.mutualInfoRV X X P := by
    rw [mutualInfoRV_def, mutualInfoRV_def]; exact congrArg mutualInfo hcongr
  rw [heq, mutualInfoRV_self_eq_top_of_hasPDF] at hle; exact eq_top_iff.mpr hle

end MeasureHelpers

/-! ### 2. Algebraic Linear Recovery and Rank Dichotomy Characterization -/

section PPACRecovery
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Algebraic linear recovery under rank drop**: if $\mathrm{rank}(\mathfrak{R}_{i,-j}^r) <
\mathrm{rank}(\mathfrak{R}_i^r)$ under a neighbor choice $m$, there exists a deterministic weight
vector $\mathbf{c}$ (depending only on $G, m, W, i, j, r$) such that $\mathbf{c}^\top
\mathfrak{D}_i^r = u_j$ for every realization of $(u, \eta)$. -/
theorem exists_linear_recovery_of_rank_submatrix_lt {m : V → V} (hm : IsNeighborChoice G m)
    (W : Matrix V V ℝ) (i j : V) (r : ℕ)
    (hrank : (ppacInformativeSubmatrix G m W i j r).rank <
      (ppacInformativeMatrix G m W i r).rank) :
    ∃ c : PPACInformativeRowIdx G m W i r → ℝ, ∀ (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ),
      c ⬝ᵥ ppacInformativeObsVec G m W u η i r = u j := by
  have hnot_li : ¬ LinearIndependent ℝ (ppacInformativeSubmatrix G m W i j r).row := fun hli ↦
    hrank.ne (hli.rank_matrix.trans (rank_ppacInformativeMatrix G m W i r).symm)
  obtain ⟨g, hg_sub, row₀, hrow₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  let v : PPACSourceIdx G m → ℝ := ∑ row, g row • ppacInformativeMatrix G m W i r row
  have hv_ne_zero : v ≠ 0 := fun hv0 ↦ hrow₀
    (Fintype.linearIndependent_iff.mp (linearIndependent_ppacInformativeMatrix_rows G m W i r)
      g hv0 row₀)
  have hv_compl : ∀ s : PPACSourceIdx G m, s ≠ Sum.inl j → v s = 0 := fun s hs ↦ by
    simpa [v, Finset.sum_apply, Pi.smul_apply] using congr_fun hg_sub ⟨s, hs⟩
  have hv_j : v (Sum.inl j) ≠ 0 := fun hvj ↦ hv_ne_zero (funext fun s ↦ by
    by_cases hs : s = Sum.inl j <;> simp [hs, hvj, hv_compl])
  refine ⟨(v (Sum.inl j))⁻¹ • g, fun u η ↦ ?_⟩
  rw [ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix G hm W u η i r,
    Matrix.dotProduct_mulVec]
  have hvecMul : ((v (Sum.inl j))⁻¹ • g) ᵥ* ppacInformativeMatrix G m W i r =
      (v (Sum.inl j))⁻¹ • v := by
    ext s; simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, v, Finset.sum_apply,
      mul_assoc, Finset.mul_sum]
  rw [hvecMul, dotProduct, Fintype.sum_eq_single (Sum.inl j)]
  · simp [inv_mul_cancel₀ hv_j]
  · intro s hs; simp [hv_compl s hs]

/-- **Algebraic linear recovery under unit rank drop**
($\mathrm{rank}(\mathfrak{R}_{i,-j}^r) + 1 = \mathrm{rank}(\mathfrak{R}_i^r)$). -/
theorem exists_linear_recovery_of_case2 {m : V → V} (hm : IsNeighborChoice G m)
    (W : Matrix V V ℝ) (i j : V) (r : ℕ)
    (hcase2 : (ppacInformativeSubmatrix G m W i j r).rank + 1 =
      (ppacInformativeMatrix G m W i r).rank) :
    ∃ c : PPACInformativeRowIdx G m W i r → ℝ, ∀ (u : V → ℝ) (η : PPACNoiseIdx G m → ℝ),
      c ⬝ᵥ ppacInformativeObsVec G m W u η i r = u j :=
  exists_linear_recovery_of_rank_submatrix_lt G hm W i j r (by omega)

/-- Under a neighbor choice $m$, deterministic recovery of any random variable $X$ from the full
finite-horizon observation $\mathfrak{D}_i(t)$ is equivalent to deterministic recovery from the
informative data $\mathfrak{D}_i^{q(t)}$. -/
theorem canDeterministicallyRecover_ppacObsRV_iff {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (i : V) (t : ℕ) (X : Ω → ℝ) :
    CanDeterministicallyRecover (ppacObsRV G m W u η i t) X P ↔
      CanDeterministicallyRecover
        (ppacInformativeObsRV G m W u η i (ppacInformativeCount G m W i t)) X P := by
  let r := ppacInformativeCount G m W i t
  let M_inf : PPACInformativeRowIdx G m W i r → PPACSourceIdx G m → ℝ :=
    fun idx col ↦ ppacInformativeMatrix G m W i r idx col
  constructor
  · rintro ⟨f, hf_meas, hae⟩
    have hmem : ∀ row : PPACObsRowIdx G m i t, ppacObsMatrix G m W i t row ∈
        Submodule.span ℝ (Set.range M_inf) := fun row ↦ by
      change _ ∈ Submodule.span ℝ (Set.range (ppacInformativeMatrix G m W i r))
      rw [← span_range_ppacObsMatrix_eq G m W i t]; exact Submodule.subset_span ⟨row, rfl⟩
    choose c hc using fun row ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hmem row)
    let ψ : (PPACInformativeRowIdx G m W i r → ℝ) → (PPACObsRowIdx G m i t → ℝ) :=
      fun z row ↦ (c row).sum fun idx a ↦ a * z idx
    have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun row ↦ by
      simp only [ψ, Finsupp.sum]
      exact Finset.measurable_sum _ fun idx _ ↦ (measurable_pi_apply idx).const_mul _
    have hψ_eq : ∀ ω : Ω,
        ψ (ppacInformativeObsRV G m W u η i r ω) = ppacObsRV G m W u η i t ω := fun ω ↦ by
      ext row; dsimp only [ψ]
      rw [Finsupp.sum, ppacObsRV_apply, ppacObsVec_eq_mulVec_ppacObsMatrix G hm W (u ω) (η ω) i t]
      change ∑ idx ∈ (c row).support, (c row) idx * ppacInformativeObsRV G m W u η i r ω idx =
        ppacObsMatrix G m W i t row ⬝ᵥ ppacSourceVec G m (u ω) (η ω)
      rw [← hc row, Finsupp.sum, sum_dotProduct]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [smul_dotProduct, smul_eq_mul, ppacInformativeObsRV_apply,
        ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix G hm W (u ω) (η ω) i r]; rfl
    exact ⟨f ∘ ψ, hf_meas.comp hψ_meas, hae.mono fun ω hω ↦ by
      dsimp only [Function.comp_apply]; rwa [hψ_eq ω]⟩
  · rintro ⟨g, hg_meas, hae⟩
    let π : (PPACObsRowIdx G m i t → ℝ) → (PPACInformativeRowIdx G m W i r → ℝ) :=
      fun z row ↦ z (informativeToObsRow G m W i t row)
    have hπ_meas : Measurable π :=
      measurable_pi_iff.mpr fun row ↦ measurable_pi_apply (informativeToObsRow G m W i t row)
    have hπ_eq : ∀ ω : Ω,
        π (ppacObsRV G m W u η i t ω) = ppacInformativeObsRV G m W u η i r ω := fun ω ↦ by
      ext row
      simp only [π, ppacObsRV_apply, ppacInformativeObsRV_apply]
      exact ppacObsVec_comp_informativeToObsRow G m W i (u ω) (η ω) t row
    exact ⟨g ∘ π, hg_meas.comp hπ_meas, hae.mono fun ω hω ↦ by
      dsimp only [Function.comp_apply]; rwa [hπ_eq ω]⟩

/-- When $\mathrm{rank}(\mathfrak{R}_{i,-j}^r) + 1 = \mathrm{rank}(\mathfrak{R}_i^r)$, $u_j$ is
deterministically recoverable from $\mathfrak{D}_i^r$. -/
theorem canDeterministicallyRecover_informativeObs_of_case2 {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (i j : V) (r : ℕ)
    (hcase2 : (ppacInformativeSubmatrix G m W i j r).rank + 1 =
      (ppacInformativeMatrix G m W i r).rank) :
    CanDeterministicallyRecover (ppacInformativeObsRV G m W u η i r) (fun ω ↦ u ω j) P := by
  obtain ⟨c, hc⟩ := exists_linear_recovery_of_case2 G hm W i j r hcase2
  have hcont : Continuous fun z : PPACInformativeRowIdx G m W i r → ℝ ↦ c ⬝ᵥ z := by
    simp only [dotProduct]; fun_prop
  refine ⟨fun z ↦ c ⬝ᵥ z, hcont.measurable, Filter.Eventually.of_forall fun ω ↦ ?_⟩
  dsimp only
  rw [ppacInformativeObsRV_def]
  exact hc (u ω) (η ω)

/-- When $\mathrm{rank}(\mathfrak{R}_{i,-j}^{q(t)}) + 1 = \mathrm{rank}(\mathfrak{R}_i^{q(t)})$,
$u_j$ is deterministically recoverable from $\mathfrak{D}_i(t)$. -/
theorem canDeterministicallyRecover_of_case2 {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) (W : Matrix V V ℝ) (u : Ω → V → ℝ)
    (η : Ω → PPACNoiseIdx G m → ℝ) (P : Measure Ω) (i j : V) (t : ℕ)
    (hcase2 : (ppacInformativeSubmatrix G m W i j (ppacInformativeCount G m W i t)).rank + 1 =
      (ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t)).rank) :
    CanDeterministicallyRecover (ppacObsRV G m W u η i t) (fun ω ↦ u ω j) P :=
  (canDeterministicallyRecover_ppacObsRV_iff G hm W u η P i t _).mpr
    (canDeterministicallyRecover_informativeObs_of_case2 G hm W u η P i j _ hcase2)

/-- When $\mathrm{rank}(\mathfrak{R}_{i,-j}^{q(t)}) + 1 = \mathrm{rank}(\mathfrak{R}_i^{q(t)})$
under the PPAC continuous randomness model, the finite-horizon privacy leakage is infinite:
$\pi_i^{(j)}(t) = \infty$. -/
theorem ppacPrivacyLeakage_eq_top_of_case2 {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) (i j : V) (t : ℕ)
    (hcase2 : (ppacInformativeSubmatrix G m W i j (ppacInformativeCount G m W i t)).rank + 1 =
      (ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t)).rank) :
    ppacPrivacyLeakage G m W u η P i j t = ⊤ := by
  have : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  have : HasPDF (fun ω ↦ u ω j) P volume := by simpa using hRand.hasPDF (Sum.inl j)
  let M := ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t)
  have hD_ae : AEMeasurable
      (ppacInformativeObsRV G m W u η i (ppacInformativeCount G m W i t)) P := by
    have heq : ppacInformativeObsRV G m W u η i (ppacInformativeCount G m W i t) =
        M.mulVecLin ∘ ppacSourceRV G m u η :=
      funext fun ω ↦ by
        dsimp only [Function.comp_apply, M]
        rw [ppacInformativeObsRV_def, ppacSourceRV_def]
        exact ppacInformativeObsVec_eq_mulVec_ppacInformativeMatrix G hm W (u ω) (η ω) i _
    rw [heq]
    exact M.mulVecLin.continuous_of_finiteDimensional.measurable.comp_aemeasurable
      hRand.aemeasurable_sourceRV
  rw [ppacPrivacyLeakage_eq_mutualInfoRV_informativeObs G hm hRand W i j t]
  exact mutualInfoRV_eq_top_of_canDeterministicallyRecover hD_ae
    (canDeterministicallyRecover_informativeObs_of_case2 G hm W u η P i j _ hcase2)

/-- When $\mathrm{rank}(\mathfrak{R}_{i,-j}^k) + 1 = \mathrm{rank}(\mathfrak{R}_i^k)$ at
$k = |\mathrm{ppacInformativeSeq}|$ under the PPAC continuous randomness model, the asymptotic
privacy leakage is infinite: $\pi_i^{(j)}(\infty) = \infty$. -/
theorem ppacPrivacyLeakageInf_eq_top_of_case2 {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) (i j : V)
    (hcase2 : (ppacInformativeSubmatrix G m W i j (ppacInformativeSeq G m W i).length).rank + 1 =
      (ppacInformativeMatrix G m W i (ppacInformativeSeq G m W i).length).rank) :
    ppacPrivacyLeakageInf G m W u η P i j = ⊤ := by
  rw [ppacPrivacyLeakageInf_eq_ppacPrivacyLeakage_of_ge G hm hRand W i j (le_refl _)]
  refine ppacPrivacyLeakage_eq_top_of_case2 G hm hRand W i j _ ?_
  rwa [ppacInformativeCount_eq_length_of_ge G m W i (le_refl _)]

/-- **Impossibility of deterministic recovery under rank preservation**: when
$\mathrm{rank}(\mathfrak{R}_{i,-j}^r) = \mathrm{rank}(\mathfrak{R}_i^r)$ under a neighbor choice
$m$ and the PPAC continuous randomness model, $u_j$ cannot be deterministically recovered from
$\mathfrak{D}_i^r$. -/
theorem not_canDeterministicallyRecover_informativeObs_of_case1 {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) (i j : V) (r : ℕ)
    (hcase1 : (ppacInformativeSubmatrix G m W i j r).rank =
      (ppacInformativeMatrix G m W i r).rank) :
    ¬ CanDeterministicallyRecover (ppacInformativeObsRV G m W u η i r) (fun ω ↦ u ω j) P := by
  have : IsProbabilityMeasure P := hRand.isProbabilityMeasure
  let RowIdx := PPACInformativeRowIdx G m W i r
  let SubCol := { s : PPACSourceIdx G m // s ≠ Sum.inl j }
  let L : (SubCol → ℝ) →ₗ[ℝ] (RowIdx → ℝ) := (ppacInformativeSubmatrix G m W i j r).mulVecLin
  have hL_cont : Continuous L := L.continuous_of_finiteDimensional
  have hL_surj : Function.Surjective L :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr
      (hcase1.trans (rank_ppacInformativeMatrix G m W i r))
  let g_compl : Ω → SubCol → ℝ := fun ω s ↦ ppacSourceRV G m u η ω s.1
  have hg_ae : AEMeasurable g_compl P :=
    aemeasurable_pi_iff.mpr fun s ↦ hRand.aemeasurable_source s.1
  have hg_pi : P.map g_compl =
      Measure.pi fun s : SubCol ↦ P.map (fun ω ↦ ppacSourceRV G m u η ω s.1) :=
    (hRand.iIndepFun.precomp Subtype.val_injective).map_fun_eq_pi_map
      fun s ↦ hRand.aemeasurable_source s.1
  have hg_ac : P.map g_compl ≪ (volume : Measure (SubCol → ℝ)) := by
    rw [hg_pi, volume_pi]
    exact measure_pi_absolutelyContinuous fun s ↦ (hRand.hasPDF s.1).absolutelyContinuous
  let Y : Ω → RowIdx → ℝ := ⇑L ∘ g_compl
  have hY_ae : AEMeasurable Y P := hL_cont.measurable.comp_aemeasurable hg_ae
  have hY_ac : P.map Y ≪ (volume : Measure (RowIdx → ℝ)) := by
    obtain ⟨c, _, hc_map⟩ := L.exists_map_addHaar_eq_smul_addHaar
      (volume : Measure (SubCol → ℝ)) (volume : Measure (RowIdx → ℝ)) hL_surj
    rw [← AEMeasurable.map_map_of_aemeasurable hL_cont.measurable.aemeasurable hg_ae]
    refine Measure.AbsolutelyContinuous.mk fun E hE hvol_E ↦ ?_
    have hvol_pre : (volume : Measure (SubCol → ℝ)) (L ⁻¹' E) = 0 := by
      have hsmul : ((volume : Measure (SubCol → ℝ)).map L) E = 0 := by
        rw [hc_map, smul_apply, hvol_E, smul_zero]
      rwa [Measure.map_apply hL_cont.measurable hE] at hsmul
    rw [Measure.map_apply hL_cont.measurable hE]; exact hg_ac hvol_pre
  let X : Ω → ℝ := fun ω ↦ u ω j
  have hX_ae : AEMeasurable X P := hRand.aemeasurable_u j
  have hX_pdf : HasPDF X P volume := by simpa [X] using hRand.hasPDF (Sum.inl j)
  have hind_XY : X ⟂ᵢ[P] Y := (hRand.indepFun_u_compl j).comp measurable_id hL_cont.measurable
  have hXY_ac : P.map (fun ω ↦ (X ω, Y ω)) ≪
      (volume : Measure ℝ).prod (volume : Measure (RowIdx → ℝ)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX_ae hY_ae).mp hind_XY]
    exact hX_pdf.absolutelyContinuous.prod hY_ac
  let a_col : RowIdx → ℝ := fun row ↦ ppacInformativeMatrix G m W i r row (Sum.inl j)
  let Φ : ℝ × (RowIdx → ℝ) → ℝ × (RowIdx → ℝ) := fun p ↦ (p.1, p.2 + p.1 • a_col)
  have hΦ_meas : Measurable Φ := by dsimp only [Φ]; fun_prop
  have hXD_eq : (fun ω ↦ (X ω, ppacInformativeObsRV G m W u η i r ω)) =
      Φ ∘ fun ω ↦ (X ω, Y ω) := funext fun ω ↦ Prod.ext rfl (by
    dsimp only [Function.comp_apply, Φ, Y, L, g_compl, X, a_col]
    simp_rw [ppacSourceRV_apply]
    rw [ppacInformativeObsRV_def,
      ppacInformativeObsVec_eq_smul_add_mulVec_submatrix G hm W (u ω) (η ω) i j r, add_comm]
    rfl)
  have hXD_ac : P.map (fun ω ↦ (X ω, ppacInformativeObsRV G m W u η i r ω)) ≪
      (volume : Measure ℝ).prod (volume : Measure (RowIdx → ℝ)) := by
    rw [hXD_eq, ← AEMeasurable.map_map_of_aemeasurable hΦ_meas.aemeasurable (hX_ae.prodMk hY_ae),
      ← map_shear_volume_eq a_col]
    exact hXY_ac.map hΦ_meas
  rintro ⟨f, hf_meas, hae⟩
  let Γ_f : Set (ℝ × (RowIdx → ℝ)) := { p | p.1 = f p.2 }
  have hΓ_meas : MeasurableSet Γ_f :=
    measurableSet_eq_fun measurable_fst (hf_meas.comp measurable_snd)
  have hvol_Γ : ((volume : Measure ℝ).prod (volume : Measure (RowIdx → ℝ))) Γ_f = 0 := by
    rw [← Measure.prod_swap (μ := (volume : Measure (RowIdx → ℝ))) (ν := (volume : Measure ℝ)),
      Measure.map_apply measurable_swap hΓ_meas, Measure.prod_apply (measurable_swap hΓ_meas)]
    have hsing : ∀ z : RowIdx → ℝ,
        (volume : Measure ℝ) (Prod.mk z ⁻¹' (Prod.swap ⁻¹' Γ_f)) = 0 := fun z ↦ by
      have hpre : Prod.mk z ⁻¹' (Prod.swap ⁻¹' Γ_f) = {f z} := by ext x; simp [Γ_f]
      rw [hpre]; exact measure_singleton _
    rw [lintegral_congr hsing, lintegral_zero]
  have hP_Γ_zero := hXD_ac hvol_Γ
  have hD_ae : AEMeasurable (ppacInformativeObsRV G m W u η i r) P := by
    rw [show ppacInformativeObsRV G m W u η i r = Prod.snd ∘ Φ ∘ fun ω ↦ (X ω, Y ω) from
      congrArg (Prod.snd ∘ ·) hXD_eq]
    exact (measurable_snd.comp hΦ_meas).comp_aemeasurable (hX_ae.prodMk hY_ae)
  rw [Measure.map_apply_of_aemeasurable (hX_ae.prodMk hD_ae) hΓ_meas] at hP_Γ_zero
  have hae_univ : ((fun ω ↦ (X ω, ppacInformativeObsRV G m W u η i r ω)) ⁻¹' Γ_f : Set Ω)
      =ᵐ[P] Set.univ := by
    filter_upwards [hae] with ω hω
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]; exact hω.symm
  have hP_Γ_one : P ((fun ω ↦ (X ω, ppacInformativeObsRV G m W u η i r ω)) ⁻¹' Γ_f) = 1 := by
    rw [measure_congr hae_univ, measure_univ]
  exact one_ne_zero (hP_Γ_one.symm.trans hP_Γ_zero)

/-- When $\mathrm{rank}(\mathfrak{R}_{i,-j}^{q(t)}) = \mathrm{rank}(\mathfrak{R}_i^{q(t)})$ under a
neighbor choice $m$ and the PPAC continuous randomness model, $u_j$ cannot be deterministically
recovered from $\mathfrak{D}_i(t)$. -/
theorem not_canDeterministicallyRecover_of_case1 {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) (i j : V) (t : ℕ)
    (hcase1 : (ppacInformativeSubmatrix G m W i j (ppacInformativeCount G m W i t)).rank =
      (ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t)).rank) :
    ¬ CanDeterministicallyRecover (ppacObsRV G m W u η i t) (fun ω ↦ u ω j) P := by
  rw [canDeterministicallyRecover_ppacObsRV_iff G hm W u η P i t]
  exact not_canDeterministicallyRecover_informativeObs_of_case1 G hm hRand W i j _ hcase1

/-- Exact deterministic recovery criterion on $\mathfrak{D}_i^r$: under a neighbor choice $m$ and
the PPAC continuous randomness model, $u_j$ is deterministically recoverable from
$\mathfrak{D}_i^r$ if and only if $\mathrm{rank}(\mathfrak{R}_{i,-j}^r) + 1 =
\mathrm{rank}(\mathfrak{R}_i^r)$. -/
theorem canDeterministicallyRecover_informativeObs_iff_case2 {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) (i j : V) (r : ℕ) :
    CanDeterministicallyRecover (ppacInformativeObsRV G m W u η i r) (fun ω ↦ u ω j) P ↔
      (ppacInformativeSubmatrix G m W i j r).rank + 1 =
        (ppacInformativeMatrix G m W i r).rank := by
  refine ⟨fun hrec ↦ ?_, canDeterministicallyRecover_informativeObs_of_case2 G hm W u η P i j r⟩
  rcases rank_ppacInformativeSubmatrix_eq_or_add_one G m W i j r with hcase1 | hcase2
  · exact False.elim
      (not_canDeterministicallyRecover_informativeObs_of_case1 G hm hRand W i j r hcase1 hrec)
  · exact hcase2

/-- Exact deterministic recovery criterion on $\mathfrak{D}_i(t)$: under a neighbor choice $m$ and
the PPAC continuous randomness model, node $i$ can deterministically recover $u_j$ from
$\mathfrak{D}_i(t)$ if and only if $\mathrm{rank}(\mathfrak{R}_{i,-j}^{q(t)}) + 1 =
\mathrm{rank}(\mathfrak{R}_i^{q(t)})$. -/
theorem canDeterministicallyRecover_iff_case2 {Ω : Type*} [MeasurableSpace Ω]
    {m : V → V} (hm : IsNeighborChoice G m) {u : Ω → V → ℝ} {η : Ω → PPACNoiseIdx G m → ℝ}
    {P : Measure Ω} (hRand : IsPPACRandomness G m u η P) (W : Matrix V V ℝ) (i j : V) (t : ℕ) :
    CanDeterministicallyRecover (ppacObsRV G m W u η i t) (fun ω ↦ u ω j) P ↔
      (ppacInformativeSubmatrix G m W i j (ppacInformativeCount G m W i t)).rank + 1 =
        (ppacInformativeMatrix G m W i (ppacInformativeCount G m W i t)).rank := by
  rw [canDeterministicallyRecover_ppacObsRV_iff G hm W u η P i t,
    canDeterministicallyRecover_informativeObs_iff_case2 G hm hRand W i j]

end PPACRecovery
end DeterministicRecovery

end Papers.arxiv_2202_09398
