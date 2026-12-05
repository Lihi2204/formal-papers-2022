module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Ciaci, "Locally almost square
   Banach lattices", arXiv:2210.13306, https://arxiv.org/abs/2210.13306. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13306.MainResult
public import PaperLib.Analysis.Normed.BanachLattice.Ultrapower
public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.KoetheBochnerLattice

import Mathlib.Topology.Metrizable.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# The Diameter Two Property for Positively Locally Almost Square Banach Lattices

This module formalizes Section 3 of Stefano Ciaci, *"Locally almost square Banach lattices"*
(`arXiv:2210.13306`), showing that every nontrivial `positive LASQ` Banach lattice has the
diameter two property (`D2P`) and establishing its Köthe–Bochner and Banach ultrapower stability
corollaries under standard Lean axioms (the separating `L₁([0, 1])` non-reversibility witness
lives in `Papers/arxiv_2210_13306/L1Counterexample.lean`):

1. **`positive LASQ` implies `D2P`** (`IsPositiveLASQ.hasD2P`, `hasD2P_c0_via_main`):
   Using the weakly null almost-`M`-orthogonal net from `exists_weaklyNull_net_of_isPositiveLASQ`,
   every nonempty relatively weakly open subset of the closed unit ball of a nontrivial
   `positive LASQ` Banach lattice has diameter `2`, exemplified by `c₀ = C₀(ℕ, ℝ)`.
2. **Köthe–Bochner stability** (`isPositiveLASQ_koetheBochner`, `hasD2P_koetheBochner`,
   `koetheBochner_lp_two_c0_hasD2P`):
   For any measure space `(Ω, μ)`, Köthe function space `Z`, and `positive LASQ` Banach lattice `X`,
   the Köthe–Bochner space `KoetheBochner μ Z X` is `positive LASQ` (and has `D2P` when `Z` and
   `X` are nontrivial).
3. **Banach ultrapower stability** (`isPositiveLASQ_banachUltrapower`, `hasD2P_banachUltrapower`,
   `banachUltrapower_hyperfilter_c0_hasD2P`):
   Along any ultrafilter `U`, `BanachUltrapower U X` preserves `positive LASQ` (and `D2P` when `X`
   is nontrivial).

## Main declarations

- `Papers.arxiv_2210_13306.IsPositiveLASQ.hasD2P`,
  `Papers.arxiv_2210_13306.hasD2P_c0_via_main`
- `Papers.arxiv_2210_13306.isPositiveLASQ_koetheBochner`,
  `Papers.arxiv_2210_13306.hasD2P_koetheBochner`,
  `Papers.arxiv_2210_13306.koetheBochner_lp_two_c0_hasD2P`
- `Papers.arxiv_2210_13306.isPositiveLASQ_banachUltrapower`,
  `Papers.arxiv_2210_13306.hasD2P_banachUltrapower`,
  `Papers.arxiv_2210_13306.banachUltrapower_hyperfilter_c0_hasD2P`

## Source correspondence

-  (`main.tex:197-210`):
  `IsPositiveLASQ.hasD2P`, `hasD2P_c0_via_main`.
-  (`main.tex:216-229`):
  `isPositiveLASQ_koetheBochner`, `hasD2P_koetheBochner`, `koetheBochner_lp_two_c0_hasD2P`.
-  (`main.tex:233-235`):
  `isPositiveLASQ_banachUltrapower`, `hasD2P_banachUltrapower`,
  `banachUltrapower_hyperfilter_c0_hasD2P`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2210_13306

/-! ### Local Helpers for Weak Neighborhoods and Concrete Nontriviality -/

section Helpers

private lemma exists_fin_strongDual_ball_subset_weakSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (WeakSpace ℝ E)} (hU : IsOpen U) {x₀ : E}
    (hx₀ : toWeakSpace ℝ E x₀ ∈ U) :
    ∃ (m : ℕ) (g : Fin m → StrongDual ℝ E) (δ : ℝ), 0 < δ ∧
      { x : E | ∀ j : Fin m, |g j x - g j x₀| < δ } ⊆ (toWeakSpace ℝ E) ⁻¹' U := by
  let f : WeakSpace ℝ E → (StrongDual ℝ E → ℝ) := fun x φ ↦ φ ((toWeakSpace ℝ E).symm x)
  have hf_open : @IsOpen (WeakSpace ℝ E) (TopologicalSpace.induced f Pi.topologicalSpace) U := hU
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hf_open
  have hW_nhds : W ∈ 𝓝 (f (toWeakSpace ℝ E x₀)) :=
    hW_open.mem_nhds (by rw [← Set.mem_preimage, hW_eq]; exact hx₀)
  rw [nhds_pi, Filter.mem_pi'] at hW_nhds
  obtain ⟨I, t, ht_nhds, hpi_sub⟩ := hW_nhds
  choose r hr_pos hr_sub using fun φ : StrongDual ℝ E ↦
    Metric.mem_nhds_iff.mp (by simpa [f] using ht_nhds φ)
  by_cases hI : I.Nonempty
  · let δ : ℝ := I.inf' hI r
    refine ⟨I.card, fun j ↦ (I.equivFin.symm j).1, δ,
      (Finset.lt_inf'_iff hI).mpr fun φ _ ↦ hr_pos φ, fun x hx ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    refine hpi_sub fun φ hφ ↦ hr_sub φ ?_
    have hgx : |φ x - φ x₀| < δ := by simpa using hx (I.equivFin ⟨φ, hφ⟩)
    simpa [f, Real.dist_eq] using hgx.trans_le (Finset.inf'_le r hφ)
  · refine ⟨0, Fin.elim0, 1, one_pos, fun x _ ↦ ?_⟩
    rw [Set.mem_preimage, ← hW_eq, Set.mem_preimage]
    exact hpi_sub fun φ hφ ↦ False.elim (hI ⟨φ, hφ⟩)

private lemma nontrivial_c0_nat : Nontrivial C₀(ℕ, ℝ) := by
  refine nontrivial_of_ne (ZeroAtInftyContinuousMap.single 0 (1 : ℝ)) 0 fun h ↦ ?_
  have hnorm : ‖ZeroAtInftyContinuousMap.single 0 (1 : ℝ)‖ = 0 := by rw [h, norm_zero]
  simp at hnorm

private lemma smul_nonneg_solid {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X] {c : ℝ} (hc : 0 ≤ c) {w : X}
    (hw : 0 ≤ w) : 0 ≤ c • w := by
  have hnn : ∀ n : ℕ, n ≠ 0 → ∀ u : X, 0 ≤ n • u → 0 ≤ u := fun n hn u hnu ↦ by
    have hinf_add : ∀ a b : X, 0 ≤ a → 0 ≤ b → a ⊓ b = 0 → ∀ k : ℕ, a ⊓ k • b = 0 :=
      fun a b ha hb hab k ↦ by
        induction k with
        | zero => simp [inf_eq_right.mpr ha]
        | succ k ih =>
          refine le_antisymm ?_ (le_inf ha (nsmul_nonneg hb (k + 1)))
          rw [succ_nsmul]
          have hsub : a ⊓ (k • b + b) - a ⊓ (k • b) ≤ a ⊓ b := by
            refine le_inf ((sub_le_self _ (le_inf ha (nsmul_nonneg hb k))).trans inf_le_left) ?_
            rw [sub_eq_add_neg, neg_inf, add_sup, ← sub_eq_add_neg, ← sub_eq_add_neg]
            exact sup_le ((sub_nonpos.mpr inf_le_left).trans hb)
              (sub_le_iff_le_add'.mpr (inf_le_right.trans (add_comm (k • b) b ▸ le_rfl)))
          calc a ⊓ (k • b + b) ≤ a ⊓ (k • b) + a ⊓ b := le_add_of_sub_left_le hsub
            _ = 0 := by rw [ih, hab, add_zero]
    have hsub : n • u⁺ - n • u⁻ = n • u := by rw [← nsmul_sub, posPart_sub_negPart]
    have hle : n • u⁻ ≤ n • u⁺ := sub_nonneg.mp (hsub.symm ▸ hnu)
    have h1 : u⁺ ⊓ n • u⁻ = 0 :=
      hinf_add u⁺ u⁻ (posPart_nonneg u) (negPart_nonneg u) (posPart_inf_negPart_eq_zero u) n
    have h2 : n • u⁻ ⊓ n • u⁺ = 0 :=
      hinf_add (n • u⁻) u⁺ (nsmul_nonneg (negPart_nonneg u) n) (posPart_nonneg u)
        (inf_comm (n • u⁻) u⁺ ▸ h1) n
    have hzero : (n : ℝ) • u⁻ = 0 := by
      rw [Nat.cast_smul_eq_nsmul ℝ]
      rwa [inf_eq_left.mpr hle] at h2
    exact negPart_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (Nat.cast_ne_zero.mpr hn))
  have hrat : ∀ q : ℚ, 0 ≤ q → 0 ≤ (q : ℝ) • w := fun q hq ↦ by
    have hm : 0 ≤ q.num := Rat.num_nonneg.mpr hq
    have hq_eq : (q : ℝ) * (q.den : ℝ) = (q.num.toNat : ℝ) := by
      have hrat_eq : q * (q.den : ℚ) = (q.num.toNat : ℚ) := by
        rw [Rat.mul_den_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg hm]
      exact_mod_cast hrat_eq
    have hmul : q.den • ((q : ℝ) • w) = q.num.toNat • w := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm (q.den : ℝ) (q : ℝ), hq_eq,
        Nat.cast_smul_eq_nsmul ℝ]
    exact hnn q.den q.den_nz _ (hmul.symm ▸ nsmul_nonneg hw q.num.toNat)
  have hq_exists : ∀ k : ℕ, ∃ q : ℚ, c < (q : ℝ) ∧ (q : ℝ) < c + 1 / (k + 1 : ℝ) := fun k ↦
    exists_rat_btwn (lt_add_of_pos_right c (by positivity))
  choose q hq_lo hq_hi using hq_exists
  have hq_lim : Tendsto (fun k : ℕ ↦ (q k : ℝ)) atTop (𝓝 c) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := c)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun k ↦ (hq_lo k).le) (fun k ↦ (hq_hi k).le)
  have hsmul_lim : Tendsto (fun k : ℕ ↦ (q k : ℝ) • w) atTop (𝓝 (c • w)) :=
    ((continuous_id.smul continuous_const).tendsto c).comp hq_lim
  exact KoetheFunctionSpace.isClosed_nonneg.mem_of_tendsto hsmul_lim
    (Filter.Eventually.of_forall fun k ↦ hrat (q k) (Rat.cast_nonneg.mp (hc.trans (hq_lo k).le)))

end Helpers

/-! ### Positively Locally Almost Square Implies the Diameter Two Property -/

section PositiveLASQToD2P

/-- Every nontrivial `positive LASQ` real Banach lattice has the diameter two property (`D2P`). -/
theorem IsPositiveLASQ.hasD2P {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] [Nontrivial X] (h : IsPositiveLASQ X) :
    NormedSpace.HasD2P X := by
  rw [NormedSpace.hasD2P_iff_forall_lt]
  intro U hU hne ε hε
  obtain ⟨z₀, hz₀_U, hz₀_ball⟩ := hne
  obtain ⟨m, g, δ, hδ, hg_sub⟩ := exists_fin_strongDual_ball_subset_weakSpace hU hz₀_U
  let T : X →L[ℝ] (Fin m → ℝ) := ContinuousLinearMap.pi g
  have hw₀ : ∃ w₀ : X, w₀ ≠ 0 ∧ T w₀ = 0 := by
    by_contra hnone; push Not at hnone
    have hfin : FiniteDimensional ℝ X := Module.Finite.of_injective T.toLinearMap
      ((injective_iff_map_eq_zero T.toLinearMap).mpr fun x hx ↦
        by_contra fun hx0 ↦ hnone x hx0 hx)
    exact NormedSpace.not_finiteDimensional_of_isLASQ h.isLASQ
  obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := hw₀
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let b : ℝ := (2 + ‖z₀‖) / ‖w₀‖
  have hb_nonneg : 0 ≤ b := div_nonneg (by positivity) hw₀_pos.le
  let φ : ℝ → ℝ := fun t ↦ ‖z₀ + t • w₀‖
  have hφ_cont : Continuous φ :=
    continuous_norm.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hφ0 : φ 0 ≤ 1 := by simpa [φ] using mem_closedBall_zero_iff.mp hz₀_ball
  have hφb : 1 ≤ φ b := by
    have hbw : ‖b • w₀‖ = 2 + ‖z₀‖ := by
      rw [norm_smul, Real.norm_of_nonneg hb_nonneg, div_mul_cancel₀ _ hw₀_pos.ne']
    have htri : ‖b • w₀‖ ≤ ‖z₀ + b • w₀‖ + ‖z₀‖ := by
      calc ‖b • w₀‖ = ‖(z₀ + b • w₀) - z₀‖ := by congr 1; abel
      _ ≤ ‖z₀ + b • w₀‖ + ‖z₀‖ := norm_sub_le _ _
    dsimp [φ]; linarith
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc hb_nonneg hφ_cont.continuousOn ⟨hφ0, hφb⟩
  let y : X := z₀ + t₀ • w₀
  have hy_sphere : y ∈ Metric.sphere (0 : X) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right, φ, y] using ht₀
  have hgy : ∀ j : Fin m, g j y = g j z₀ := fun j ↦ by
    have hgj : g j w₀ = 0 := by simpa [T] using congr_fun hw₀_ker j
    simp [y, hgj]
  obtain ⟨I, instPre, instDir, instNe, x, hweak, hnorm, hadd, hsub⟩ :=
    exists_weaklyNull_net_of_isPositiveLASQ h hy_sphere
  let M : I → ℝ := fun α ↦ max 1 (max ‖y + x α‖ ‖y - x α‖)
  have hM_pos : ∀ α : I, 0 < M α := fun α ↦ lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hM_lim : Tendsto M atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max (hadd.max hsub)
  have hMinv_lim : Tendsto (fun α ↦ (M α)⁻¹) atTop (𝓝 1) := by
    simpa using hM_lim.inv₀ one_ne_zero
  let u : I → X := fun α ↦ (M α)⁻¹ • (y + x α)
  let v : I → X := fun α ↦ (M α)⁻¹ • (y - x α)
  have hball_of : ∀ (α : I) (z : X), ‖z‖ ≤ M α → (M α)⁻¹ • z ∈ Metric.closedBall (0 : X) 1 :=
    fun α z hz ↦ by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hM_pos α).le)]
      calc (M α)⁻¹ * ‖z‖ ≤ (M α)⁻¹ * M α :=
            mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (hM_pos α).le)
        _ = 1 := inv_mul_cancel₀ (hM_pos α).ne'
  have hu_ball : ∀ α, u α ∈ Metric.closedBall (0 : X) 1 :=
    fun α ↦ hball_of α (y + x α) ((le_max_left _ _).trans (le_max_right 1 _))
  have hv_ball : ∀ α, v α ∈ Metric.closedBall (0 : X) 1 :=
    fun α ↦ hball_of α (y - x α) ((le_max_right _ _).trans (le_max_right 1 _))
  have hweak_coord : ∀ j : Fin m, Tendsto (fun α ↦ g j (x α)) atTop (𝓝 0) := fun j ↦ by
    have heval : Continuous (fun w : WeakSpace ℝ X ↦ g j ((toWeakSpace ℝ X).symm w)) :=
      WeakBilin.eval_continuous (topDualPairing ℝ X).flip (g j)
    simpa [Function.comp_def] using (heval.tendsto 0).comp hweak
  have hU_of : ∀ (wnet : I → X),
      (∀ j : Fin m, Tendsto (fun α ↦ g j (wnet α)) atTop (𝓝 (g j z₀))) →
        ∀ᶠ α in atTop, wnet α ∈ (toWeakSpace ℝ X) ⁻¹' U := fun wnet hw_lim ↦ by
    have hev : ∀ j : Fin m, ∀ᶠ α in atTop, |g j (wnet α) - g j z₀| < δ := fun j ↦
      ((hw_lim j).eventually (Metric.ball_mem_nhds (g j z₀) hδ)).mono fun α hα ↦ by
        simpa [Real.dist_eq] using hα
    exact (Filter.eventually_all.mpr hev).mono fun α hα ↦ hg_sub hα
  have hu_U : ∀ᶠ α in atTop, u α ∈ (toWeakSpace ℝ X) ⁻¹' U := hU_of u fun j ↦ by
    have hgu : (fun α ↦ g j (u α)) = fun α ↦ (M α)⁻¹ * (g j y + g j (x α)) := by
      funext α; simp [u, map_smul, map_add, smul_eq_mul]; ring
    rw [hgu, ← hgy j]
    simpa using hMinv_lim.mul (tendsto_const_nhds.add (hweak_coord j))
  have hv_U : ∀ᶠ α in atTop, v α ∈ (toWeakSpace ℝ X) ⁻¹' U := hU_of v fun j ↦ by
    have hgv : (fun α ↦ g j (v α)) = fun α ↦ (M α)⁻¹ * (g j y - g j (x α)) := by
      funext α; simp [v, map_smul, map_sub, smul_eq_mul, mul_sub]
    rw [hgv, ← hgy j]
    simpa using hMinv_lim.mul (tendsto_const_nhds.sub (hweak_coord j))
  have hdiff_lim : Tendsto (fun α ↦ ‖u α - v α‖) atTop (𝓝 2) := by
    have hnorm_eq : (fun α ↦ ‖u α - v α‖) = fun α ↦ 2 * (M α)⁻¹ * ‖x α‖ := by
      funext α
      have heq : u α - v α = (2 * (M α)⁻¹) • x α := by
        dsimp [u, v]
        rw [← smul_sub, show (y + x α) - (y - x α) = (2 : ℝ) • x α by rw [two_smul]; abel,
          smul_smul, mul_comm (M α)⁻¹ 2]
      rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_eq]
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hMinv_lim).mul hnorm
  have hdiff_ev : ∀ᶠ α in atTop, 2 - ε < ‖u α - v α‖ :=
    (tendsto_order.mp hdiff_lim).1 (2 - ε) (by linarith)
  obtain ⟨α, hn_u, hn_v, hn_dist⟩ := (hu_U.and (hv_U.and hdiff_ev)).exists
  exact ⟨u α, ⟨hn_u, hu_ball α⟩, v α, ⟨hn_v, hv_ball α⟩, hn_dist⟩

/-- The sequence space `c₀ = C₀(ℕ, ℝ)` has `D2P`, obtained via `IsPositiveLASQ.hasD2P`. -/
theorem hasD2P_c0_via_main : NormedSpace.HasD2P C₀(ℕ, ℝ) := by
  have : Nontrivial C₀(ℕ, ℝ) := nontrivial_c0_nat
  exact isPositiveLASQ_c0.hasD2P

end PositiveLASQToD2P

/-! ### Stability Under Köthe–Bochner Spaces -/

section KoetheBochnerStability

private lemma continuous_posPart {X : Type*} [NormedAddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [HasSolidNorm X] : Continuous (fun x : X ↦ x⁺) := by
  have hlip : LipschitzWith 1 (fun x : X ↦ x⁺) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, posPart_def] using
        norm_sup_sub_sup_le_norm a b 0
  exact hlip.continuous

/-- If `X` is a `positive LASQ` Banach lattice and `Z` is a Köthe function space over `(Ω, μ)`,
then the Köthe–Bochner space `KoetheBochner μ Z X` is `positive LASQ`. -/
theorem isPositiveLASQ_koetheBochner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [Lattice Z]
    [IsOrderedAddMonoid Z] [PosSMulMono ℝ Z] [HasSolidNorm Z]
    [MeasureTheory.KoetheFunctionSpace μ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    (hX : IsPositiveLASQ X) :
    IsPositiveLASQ (MeasureTheory.KoetheBochner μ Z X) := by
  rw [isPositiveLASQ_iff_nonneg]
  intro Φ hΦ hΦ0 ε hε
  have hΦ_norm : ‖Φ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hΦ
  let f₀ : Ω → X := Φ.val.aestronglyMeasurable.mk Φ.val
  have hf₀_meas : StronglyMeasurable f₀ := Φ.val.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_ae : (Φ.val : Ω → X) =ᵐ[μ] f₀ := Φ.val.aestronglyMeasurable.ae_eq_mk
  let f : Ω → X := fun ω ↦ (f₀ ω)⁺
  have hf_meas : StronglyMeasurable f := continuous_posPart.comp_stronglyMeasurable hf₀_meas
  have hf_nonneg : ∀ ω, 0 ≤ f ω := fun ω ↦ posPart_nonneg (f₀ ω)
  have hf_ae : (Φ.val : Ω → X) =ᵐ[μ] f := by
    filter_upwards [hf₀_ae, KoetheBochner.nonneg_iff_ae.mp hΦ0] with ω hω h0
    rw [hω]; exact (posPart_eq_self.mpr (hω ▸ h0)).symm
  let v : Ω → X := fun ω ↦ ‖f ω‖⁻¹ • f ω
  have hv_meas : StronglyMeasurable v :=
    (hf_meas.norm.measurable.inv.stronglyMeasurable).smul hf_meas
  let Spos : Set X := Metric.sphere (0 : X) 1 ∩ {x : X | 0 ≤ x}
  let T : Set X := Set.range v ∩ Spos
  have hv_mem : ∀ ω, f ω ≠ 0 → v ω ∈ Spos := fun ω hfω ↦ by
    have hpos : 0 < ‖f ω‖ := norm_pos_iff.mpr hfω
    refine ⟨?_, smul_nonneg_solid (inv_nonneg.mpr hpos.le) (hf_nonneg ω)⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']
  have hf_exists_ne : ∃ ω₀ : Ω, f ω₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hval0 : Φ.val = 0 := AEEqFun.ext <| by
      filter_upwards [hf_ae, (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] X) : Ω → X) =ᵐ[μ] 0)]
        with ω h1 h2
      rw [h1, h2, Pi.zero_apply, hall ω]
    have hΦ0' : Φ = 0 := KoetheBochner.ext hval0
    rw [hΦ0', norm_zero] at hΦ_norm
    exact zero_ne_one hΦ_norm
  have hT_ne : T.Nonempty := by
    obtain ⟨ω₀, hω₀⟩ := hf_exists_ne
    exact ⟨v ω₀, ⟨ω₀, rfl⟩, hv_mem ω₀ hω₀⟩
  have hT_sep : TopologicalSpace.IsSeparable T :=
    hv_meas.isSeparable_range.mono Set.inter_subset_left
  obtain ⟨D, hD_sub, hD_count, hT_sub⟩ := hT_sep.exists_countable_dense_subset
  have hD_ne : D.Nonempty := by
    by_contra hDe
    rw [Set.not_nonempty_iff_eq_empty.mp hDe, closure_empty] at hT_sub
    obtain ⟨x, hx⟩ := hT_ne
    exact hT_sub hx
  obtain ⟨ySeq, hySeq_surj⟩ := (Set.countable_iff_exists_surjective hD_ne).mp hD_count
  let yVal : ℕ → X := fun n ↦ (ySeq n).1
  have hy_mem : ∀ n : ℕ, yVal n ∈ Spos := fun n ↦ (hD_sub (ySeq n).2).2
  have hz_ex : ∀ n : ℕ, ∃ z ∈ Metric.sphere (0 : X) 1, 0 ≤ z ∧ ‖yVal n + z‖ ≤ 1 + ε / 2 :=
    fun n ↦ by
      obtain ⟨z, hz, hz0, hadd, -⟩ :=
        (isPositiveLASQ_iff X).mp hX (yVal n) (hy_mem n).1 (ε / 2) (by positivity)
      exact ⟨z, hz, hz0, hadd⟩
  choose z hz_sphere hz_nonneg hz_add using hz_ex
  let B : ℕ → Set Ω := fun n ↦ {ω : Ω | f ω ≠ 0 ∧ ‖v ω - yVal n‖ ≤ ε / 2}
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦ by
    have h1 : MeasurableSet {ω : Ω | f ω ≠ 0} := by
      rw [show {ω : Ω | f ω ≠ 0} = (fun ω ↦ ‖f ω‖) ⁻¹' {0}ᶜ by ext; simp]
      exact (hf_meas.norm.measurable) (measurableSet_singleton 0).compl
    have h2 : MeasurableSet {ω : Ω | ‖v ω - yVal n‖ ≤ ε / 2} :=
      ((hv_meas.sub stronglyMeasurable_const).norm.measurable) measurableSet_Iic
    exact h1.inter h2
  have hB_cover : ∀ ω, f ω ≠ 0 → ∃ n : ℕ, ω ∈ B n := fun ω hfω ↦ by
    have hvT : v ω ∈ T := ⟨⟨ω, rfl⟩, hv_mem ω hfω⟩
    obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp (hT_sub hvT) (ε / 2) (by positivity)
    obtain ⟨n, hn⟩ := hySeq_surj ⟨d, hd⟩
    refine ⟨n, hfω, ?_⟩
    simpa [yVal, hn, dist_eq_norm] using hdist.le
  let A : ℕ → Set Ω := disjointed B
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := MeasurableSet.disjointed hB_meas
  have hA_disj : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed B
  have hA_cover : ∀ ω, f ω ≠ 0 → ∃! n : ℕ, ω ∈ A n := fun ω hfω ↦ by
    have hmem : ω ∈ ⋃ n, A n := by
      rw [iUnion_disjointed, Set.mem_iUnion]
      exact hB_cover ω hfω
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    refine ⟨n, hn, fun m hm ↦ ?_⟩
    by_contra hne
    exact (Set.disjoint_left.mp (hA_disj hne)) hm hn
  let h : Ω → X := fun ω ↦ ∑' n : ℕ, (A n).indicator (fun ω ↦ ‖f ω‖ • z n) ω
  let hN : ℕ → Ω → X := fun N ω ↦ ∑ n ∈ Finset.range N, (A n).indicator (fun ω ↦ ‖f ω‖ • z n) ω
  have hhN_meas : ∀ N : ℕ, StronglyMeasurable (hN N) := fun N ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦
      (hf_meas.norm.smul stronglyMeasurable_const).indicator (hA_meas n)
  have hh_val_zero : ∀ ω, f ω = 0 → h ω = 0 ∧ ∀ N, hN N ω = 0 := fun ω hfω ↦ by
    have hnot : ∀ n : ℕ, ω ∉ A n := fun n hn ↦ (disjointed_subset B n hn).1 hfω
    constructor
    · dsimp [h]; simp [hnot]
    · intro N; dsimp [hN]; simp [hnot]
  have hh_val_ne : ∀ ω, f ω ≠ 0 → ∃ n₀ : ℕ, ω ∈ A n₀ ∧ h ω = ‖f ω‖ • z n₀ ∧
      ∀ N, n₀ < N → hN N ω = ‖f ω‖ • z n₀ := fun ω hfω ↦ by
    obtain ⟨n₀, hn₀, huniq⟩ := hA_cover ω hfω
    have hnot : ∀ n : ℕ, n ≠ n₀ → ω ∉ A n := fun n hne hn ↦ hne (huniq n hn)
    refine ⟨n₀, hn₀, ?_, fun N hN_gt ↦ ?_⟩
    · dsimp [h]
      rw [tsum_eq_single n₀]
      · simp [hn₀]
      · intro n hne; simp [hnot n hne]
    · dsimp [hN]
      rw [Finset.sum_eq_single n₀]
      · simp [hn₀]
      · intro n _ hne; simp [hnot n hne]
      · intro hmem; exact (hmem (Finset.mem_range.mpr hN_gt)).elim
  have hh_tendsto : Tendsto hN atTop (𝓝 h) := by
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hfω : f ω = 0
    · obtain ⟨h0, hN0⟩ := hh_val_zero ω hfω
      rw [h0]
      exact tendsto_const_nhds.congr fun N ↦ (hN0 N).symm
    · obtain ⟨n₀, -, h0, hN0⟩ := hh_val_ne ω hfω
      rw [h0]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (n₀ + 1)] with N hN_ge
      exact (hN0 N (by omega)).symm
  have hh_meas : StronglyMeasurable h := stronglyMeasurable_of_tendsto atTop hhN_meas hh_tendsto
  have hh_nonneg : ∀ ω, 0 ≤ h ω := fun ω ↦ by
    by_cases hfω : f ω = 0
    · rw [(hh_val_zero ω hfω).1]
    · obtain ⟨n₀, -, heq, -⟩ := hh_val_ne ω hfω
      rw [heq]
      exact smul_nonneg_solid (norm_nonneg _) (hz_nonneg n₀)
  have hh_norm : ∀ ω, ‖h ω‖ = ‖f ω‖ := fun ω ↦ by
    by_cases hfω : f ω = 0
    · rw [(hh_val_zero ω hfω).1, hfω, norm_zero]
    · obtain ⟨n₀, -, heq, -⟩ := hh_val_ne ω hfω
      have hz1 : ‖z n₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz_sphere n₀
      rw [heq, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hz1, mul_one]
  have hh_add_le : ∀ ω, ‖f ω + h ω‖ ≤ (1 + ε) * ‖f ω‖ := fun ω ↦ by
    by_cases hfω : f ω = 0
    · rw [(hh_val_zero ω hfω).1, hfω, add_zero, norm_zero, mul_zero]
    · obtain ⟨n₀, hn₀, heq, -⟩ := hh_val_ne ω hfω
      have hn₀B : ω ∈ B n₀ := disjointed_subset B n₀ hn₀
      have hpos : 0 < ‖f ω‖ := norm_pos_iff.mpr hfω
      have hf_eq : f ω = ‖f ω‖ • v ω := by
        dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      have hvz : ‖v ω + z n₀‖ ≤ 1 + ε := by
        calc ‖v ω + z n₀‖ = ‖(v ω - yVal n₀) + (yVal n₀ + z n₀)‖ := by congr 1; abel
          _ ≤ ‖v ω - yVal n₀‖ + ‖yVal n₀ + z n₀‖ := norm_add_le _ _
          _ ≤ ε / 2 + (1 + ε / 2) := add_le_add hn₀B.2 (hz_add n₀)
          _ = 1 + ε := by ring
      have h_sum_eq : f ω + h ω = ‖f ω‖ • (v ω + z n₀) := by
        rw [heq, smul_add, ← hf_eq]
      rw [h_sum_eq, norm_smul, Real.norm_of_nonneg hpos.le]
      exact (mul_le_mul_of_nonneg_left hvz hpos.le).trans_eq (mul_comm _ _)
  let hAE : Ω →ₘ[μ] X := AEEqFun.mk h hh_meas.aestronglyMeasurable
  have hh_ae : (hAE : Ω → X) =ᵐ[μ] h := AEEqFun.coeFn_mk h hh_meas.aestronglyMeasurable
  have hnp_eq : AEEqFun.normProfile hAE =
      KoetheFunctionSpace.toAEEqFun (μ := μ) Φ.normElement := by
    apply AEEqFun.ext
    filter_upwards [AEEqFun.coeFn_normProfile hAE, hh_ae,
      Φ.coeFn_toAEEqFun_normElement, hf_ae] with ω hnp hhω hΦnp hfω
    rw [hnp, hhω, hh_norm ω, hΦnp, hfω]
  let Ψ : KoetheBochner μ Z X := ⟨hAE, ⟨Φ.normElement, hnp_eq.symm⟩⟩
  have hΨ_normEl : Ψ.normElement = Φ.normElement :=
    KoetheFunctionSpace.ext (μ := μ) (by rw [Ψ.toAEEqFun_normElement, hnp_eq])
  have hΨ_norm : ‖Ψ‖ = 1 := by
    rw [KoetheBochner.norm_def, hΨ_normEl, ← KoetheBochner.norm_def, hΦ_norm]
  have hΨ_nonneg : 0 ≤ Ψ := by
    rw [KoetheBochner.nonneg_iff_ae]
    filter_upwards [hh_ae] with ω hω
    exact hω ▸ hh_nonneg ω
  have hadd_norm : ‖Φ + Ψ‖ ≤ 1 + ε := by
    have hdom : |KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ + Ψ).normElement| ≤
        |KoetheFunctionSpace.toAEEqFun (μ := μ) ((1 + ε) • Φ.normElement)| := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards
        [AEEqFun.coeFn_abs
          (KoetheFunctionSpace.toAEEqFun (μ := μ) (Φ + Ψ).normElement),
         AEEqFun.coeFn_abs
          (KoetheFunctionSpace.toAEEqFun (μ := μ) ((1 + ε) • Φ.normElement)),
         (Φ + Ψ).coeFn_toAEEqFun_normElement,
         map_smul (KoetheFunctionSpace.toAEEqFun (μ := μ)) (1 + ε) Φ.normElement ▸
          AEEqFun.coeFn_smul (1 + ε)
            (KoetheFunctionSpace.toAEEqFun (μ := μ) Φ.normElement),
         Φ.coeFn_toAEEqFun_normElement, AEEqFun.coeFn_add Φ.val Ψ.val, hf_ae, hh_ae]
        with ω h1 h2 h3 h4 h5 hadd hfω hhω
      have hval_add : ((Φ + Ψ).val : Ω → X) ω = Φ.val ω + Ψ.val ω := hadd
      rw [h1, h2, h3, hval_add, h4, Pi.smul_apply, smul_eq_mul, h5, hfω, hhω,
        abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))]
      exact hh_add_le ω
    calc ‖Φ + Ψ‖ = ‖(Φ + Ψ).normElement‖ := KoetheBochner.norm_def (Φ + Ψ)
      _ ≤ ‖(1 + ε) • Φ.normElement‖ := KoetheFunctionSpace.norm_le_norm_of_abs_toAEEqFun_le hdom
      _ = 1 + ε := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), ← KoetheBochner.norm_def, hΦ_norm,
            mul_one]
  exact ⟨Ψ, by simpa [Metric.mem_sphere, dist_zero_right] using hΨ_norm, hΨ_nonneg, hadd_norm⟩

/-- If `X` is a `positive LASQ` Banach lattice and `Z` is a nontrivial Köthe function space over
`(Ω, μ)`, then `KoetheBochner μ Z X` has the diameter two property (`D2P`). -/
theorem hasD2P_koetheBochner {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z X : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [Lattice Z] [IsOrderedAddMonoid Z]
    [PosSMulMono ℝ Z] [HasSolidNorm Z] [MeasureTheory.KoetheFunctionSpace μ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    [Nontrivial Z] [Nontrivial X] (hX : IsPositiveLASQ X) :
    NormedSpace.HasD2P (MeasureTheory.KoetheBochner μ Z X) :=
  (isPositiveLASQ_koetheBochner hX).hasD2P

/-- Concrete witness: the Köthe–Bochner space `L₂([0, 1]; c₀)` has the diameter two property
(`D2P`). -/
theorem koetheBochner_lp_two_c0_hasD2P :
    NormedSpace.HasD2P
      (MeasureTheory.KoetheBochner
        ((MeasureTheory.volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (MeasureTheory.Lp ℝ 2 ((MeasureTheory.volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)))
        C₀(ℕ, ℝ)) := by
  have : Nontrivial (MeasureTheory.Lp ℝ 2
      ((MeasureTheory.volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) :=
    MeasureTheory.nontrivial_and_isBanachFunctionSpace_lp_two_Icc.1
  have : Nontrivial C₀(ℕ, ℝ) := nontrivial_c0_nat
  exact hasD2P_koetheBochner isPositiveLASQ_c0

end KoetheBochnerStability

/-! ### Stability Under Banach Ultrapowers -/

section UltrapowerStability

/-- If `X` is a `positive LASQ` Banach lattice and `U` is an ultrafilter on `ι`, then the Banach
ultrapower `BanachUltrapower U X` is `positive LASQ`. -/
theorem isPositiveLASQ_banachUltrapower {ι : Type*} (U : Ultrafilter ι) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    (hX : IsPositiveLASQ X) : IsPositiveLASQ (BanachUltrapower U X) := by
  rw [isPositiveLASQ_iff_nonneg]
  intro y hy hy0 ε hε
  obtain ⟨u, hu_nonneg, rfl⟩ := (BanachUltrapower.nonneg_iff_exists_nonneg U).mp hy0
  have hu_norm : ‖BanachUltrapower.ofLp U u‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hy
  have htend : Tendsto (fun i : ι ↦ ‖u i‖) (U : Filter ι) (𝓝 1) := by
    simpa [hu_norm] using BanachUltrapower.tendsto_norm_ofLp U u
  let η : ℝ := min (1 / 2) (ε / 3)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 2 := min_le_left _ _
  let S : Set ι := {i : ι | |‖u i‖ - 1| < η}
  have hS : S ∈ (U : Filter ι) :=
    (htend.eventually (Metric.ball_mem_nhds (1 : ℝ) hη_pos)).mono fun _ hi ↦ by
      simpa [S, Real.dist_eq] using hi
  have hchoice : ∀ i : ι, i ∈ S →
      ∃ z ∈ Metric.sphere (0 : X) 1, 0 ≤ z ∧ ‖‖u i‖⁻¹ • u i + z‖ ≤ 1 + ε / 3 := by
    intro i hi
    have hlt : |‖u i‖ - 1| < η := hi
    have hui_pos : 0 < ‖u i‖ := by linarith [(abs_lt.mp hlt).1, hη_le]
    have huHat : ‖u i‖⁻¹ • u i ∈ Metric.sphere (0 : X) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hui_pos.le), inv_mul_cancel₀ hui_pos.ne']
    obtain ⟨z, hz, hz0, hadd, -⟩ :=
      (isPositiveLASQ_iff X).mp hX (‖u i‖⁻¹ • u i) huHat (ε / 3) (by positivity)
    exact ⟨z, hz, hz0, hadd⟩
  classical
  let v : ι → X := fun i ↦ if hi : i ∈ S then Classical.choose (hchoice i hi) else 0
  have hv_bdd : Bornology.IsBounded (Set.range v) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hi : i ∈ S
    · have hmem := (Classical.choose_spec (hchoice i hi)).1
      have hv_eq : v i = Classical.choose (hchoice i hi) := by simp [v, hi]
      rw [hv_eq]
      exact (by simpa [Metric.mem_sphere, dist_zero_right] using hmem :
        ‖Classical.choose (hchoice i hi)‖ = 1).le
    · simp [v, hi]
  have hv_nonneg : ∀ i : ι, 0 ≤ v i := fun i ↦ by
    by_cases hi : i ∈ S
    · have h0 := (Classical.choose_spec (hchoice i hi)).2.1
      have hv_eq : v i = Classical.choose (hchoice i hi) := by simp [v, hi]
      rwa [hv_eq]
    · simp [v, hi]
  let x : BanachUltrapower U X := BanachUltrapower.mk U v hv_bdd
  have hx_nonneg : 0 ≤ x := BanachUltrapower.mk_nonneg_of_forall U hv_bdd hv_nonneg
  have hx_norm : ‖x‖ = 1 := by
    have hev : ∀ᶠ i in (U : Filter ι), ‖v i‖ = 1 := by
      filter_upwards [hS] with i hi
      have hmem := (Classical.choose_spec (hchoice i hi)).1
      have hv_eq : v i = Classical.choose (hchoice i hi) := by simp [v, hi]
      rw [hv_eq]
      simpa [Metric.mem_sphere, dist_zero_right] using hmem
    exact tendsto_nhds_unique (BanachUltrapower.tendsto_norm_mk U hv_bdd)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have huv_bdd : Bornology.IsBounded (Set.range fun i ↦ u i + v i) := by
    obtain ⟨Cu, hCu⟩ := isBounded_iff_forall_norm_le.mp (BanachUltrapower.isBounded_range_lp u)
    obtain ⟨Cv, hCv⟩ := isBounded_iff_forall_norm_le.mp hv_bdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : X)]
    refine ⟨Cu + Cv, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le (u i) (v i)).trans
      (add_le_add (hCu (u i) ⟨i, rfl⟩) (hCv (v i) ⟨i, rfl⟩))
  have hadd_norm : ‖BanachUltrapower.ofLp U u + x‖ ≤ 1 + ε := by
    have heq :
        BanachUltrapower.ofLp U u + x = BanachUltrapower.mk U (fun i ↦ u i + v i) huv_bdd :=
      rfl
    rw [heq]
    refine BanachUltrapower.norm_mk_le_of_eventually_le U huv_bdd ?_
    filter_upwards [hS] with i hi
    have hlt : |‖u i‖ - 1| < η := hi
    have hui_pos : 0 < ‖u i‖ := by linarith [(abs_lt.mp hlt).1, hη_le]
    have hv_eq : v i = Classical.choose (hchoice i hi) := by simp [v, hi]
    have hspec := (Classical.choose_spec (hchoice i hi)).2.2
    rw [← hv_eq] at hspec
    have hu_split : u i + v i = (‖u i‖ - 1) • (‖u i‖⁻¹ • u i) + (‖u i‖⁻¹ • u i + v i) := by
      rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hui_pos.ne', one_smul]
      abel
    have huHat_norm : ‖‖u i‖⁻¹ • u i‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hui_pos.le), inv_mul_cancel₀ hui_pos.ne']
    calc ‖u i + v i‖ ≤ ‖(‖u i‖ - 1) • (‖u i‖⁻¹ • u i)‖ + ‖‖u i‖⁻¹ • u i + v i‖ := by
          rw [hu_split]; exact norm_add_le _ _
      _ = |‖u i‖ - 1| * 1 + ‖‖u i‖⁻¹ • u i + v i‖ := by
          rw [norm_smul, Real.norm_eq_abs, huHat_norm]
      _ ≤ ε / 3 + (1 + ε / 3) := by
          have hη_eps : η ≤ ε / 3 := min_le_right _ _
          linarith
      _ ≤ 1 + ε := by linarith
  exact ⟨x, by simpa [Metric.mem_sphere, dist_zero_right] using hx_norm, hx_nonneg, hadd_norm⟩

/-- If `X` is a nontrivial `positive LASQ` Banach lattice and `U` is an ultrafilter on `ι`, then
`BanachUltrapower U X` has the diameter two property (`D2P`). -/
theorem hasD2P_banachUltrapower {ι : Type*} (U : Ultrafilter ι) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    [Nontrivial X] (hX : IsPositiveLASQ X) :
    NormedSpace.HasD2P (BanachUltrapower U X) :=
  (isPositiveLASQ_banachUltrapower U hX).hasD2P

/-- Concrete witness: the Banach ultrapower of `c₀ = C₀(ℕ, ℝ)` along `Filter.hyperfilter ℕ` has
the diameter two property (`D2P`). -/
theorem banachUltrapower_hyperfilter_c0_hasD2P :
    NormedSpace.HasD2P (BanachUltrapower (Filter.hyperfilter ℕ) C₀(ℕ, ℝ)) := by
  have : Nontrivial C₀(ℕ, ℝ) := nontrivial_c0_nat
  exact hasD2P_banachUltrapower (Filter.hyperfilter ℕ) isPositiveLASQ_c0

end UltrapowerStability

end Papers.arxiv_2210_13306
