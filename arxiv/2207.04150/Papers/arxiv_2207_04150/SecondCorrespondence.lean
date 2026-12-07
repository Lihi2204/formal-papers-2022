module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v3),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BohrRank.CompactConvolution
public import PaperLib.GroupTheory.Amenable.PositiveDefiniteDecomp
public import PaperLib.GroupTheory.Amenable.SubgroupDensity
public import PaperLib.Topology.Algebra.Group.BohrCompactification
public import Papers.arxiv_2207_04150.Background
public import Papers.arxiv_2207_04150.RadonNikodym

/-!
# Second Correspondence Principle (§7)

Formalization of Section 7 of Griesmer–Le–Lê, *Bohr sets in
sumsets II: countable abelian groups* (`arXiv:2207.04150v3`;
`main.tex` lines 1625–1702).

## Main declarations
* `prop_correspondence_principle_bohr_counterexample`: counterexample on `ℤ` showing
  that Proposition 7.1 fails with `ρ_{-B}^λ` in the
  third convolution factor for a non-symmetric extremal mean `λ`.
* `claim_decomp_phi_repaired`: repaired Claim 7.2, decomposing
  `1_B *_{λ} 1_{-B}` into `(ρ_B^λ * ρ_{-B}^{λ.invConj}) ∘ τ` plus a mean-null function.
* `prop_correspondence_principle_bohr_repaired`: repaired Proposition 7.1: every `g : G` at which
  `(ρ_A^ν * (ρ_B^λ * ρ_{-B}^{λ.invConj}))(τ g) > 0` lies in `A + B - B`.

## Source correspondence
`main.tex` Section 7 (`\label{sec:second_correspondence}`,
lines 1625–1702): Proposition 7.1 and Claim 7.2.

## Formalization notes
Claim 7.2 and Proposition 7.1
(`\label{prop:correspondence_principle_bohr}`, lines 1631–1690) state the decomposition and
correspondence principle with `ρ_{-B}^λ` rather than `ρ_{-B}^{λ.invConj}`. On `ℤ` with
`P = {n > 0 | n ≡ 1 (mod 3)}`, `A = P`, `B = P ∪ (-P)`, and an
extremal invariant mean `λ` assigning mass `1` to `{n > 0}`, the un-inverted convolution
`ρ_A^λ * ρ_B^λ * ρ_{-B}^λ` equals `1 / 9 > 0` at `τ 0` while `0 ∉ A + B - B`
(`prop_correspondence_principle_bohr_counterexample`). Replacing the third factor by
`ρ_{-B}^{λ.invConj}` yields the sharp repaired statements (`claim_decomp_phi_repaired`,
`prop_correspondence_principle_bohr_repaired`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open TopologicalAddGroup hiding setIndicatorUCB
open scoped BoundedContinuousFunction BigOperators ENNReal Pointwise

/-! ### Private Helpers -/

private lemma setIndicatorUCB_eq_topologicalAddGroup {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (A : Set G) :
    setIndicatorUCB A = TopologicalAddGroup.setIndicatorUCB A :=
  UCB.ext fun _ ↦ by simp

private lemma setIndicatorUCB_eq_addIndicator {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (A : Set G) :
    setIndicatorUCB A = UCB.addIndicator A :=
  UCB.ext fun _ ↦ by simp

private lemma haarRealConv_congr_ae {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {f₁ f₂ g₁ g₂ : K → ℝ} (hf : f₁ =ᵐ[addHaarProb K] f₂) (hg : g₁ =ᵐ[addHaarProb K] g₂) (x : K) :
    haarRealConv f₁ g₁ x = haarRealConv f₂ g₂ x := by
  rw [haarRealConv_def, haarRealConv_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, (measurePreserving_sub_left_addHaarProb K x).quasiMeasurePreserving.ae hg]
    with y hfy hgy
  rw [hfy, hgy]

/-! ### Section 7: Second Correspondence Principle -/

section SecondCorrespondence

/-- **Formalization note 2 counterexample (`prop:correspondence_principle_bohr`,
`main.tex` L1631–1690)**: on `G = ℤ`, `K = AddBohrCompactification ℤ`,
`τ = AddBohrCompactification.of ℤ`, with `P = {n : ℤ | 0 < n ∧ n % 3 = 1}`, `A = P`,
`B = P ∪ (-P)`, and an extremal left-invariant mean `λ` concentrated on `{n : ℤ | 0 < n}`,
the un-inverted convolution
`ρ_A^λ * ρ_B^λ * ρ_{-B}^λ` is strictly positive at `τ 0` while `0 ∉ A + B - B`. -/
theorem prop_correspondence_principle_bohr_counterexample :
    ∃ (A B : Set ℤ) (lam : Mean (Multiplicative ℤ)),
      lam.IsExtremalLeftInvariant ∧
      0 < haarRealConv (setRnDensity (AddBohrCompactification.of ℤ) lam A)
        (haarRealConv (setRnDensity (AddBohrCompactification.of ℤ) lam B)
          (setRnDensity (AddBohrCompactification.of ℤ) lam (-B)))
        (AddBohrCompactification.of ℤ 0) ∧
      (0 : ℤ) ∉ A + B - B := by
  let Pos : Set ℤ := {n : ℤ | 0 < n}
  let P : Set ℤ := {n : ℤ | 0 < n ∧ n % 3 = 1}
  let B : Set ℤ := P ∪ -P
  have hnegB : -B = B := by
    ext n; simp only [B, Set.mem_neg, Set.mem_union, neg_neg]; exact or_comm
  have h0_notMem : (0 : ℤ) ∉ P + B - B := by
    rintro ⟨_, ⟨a, ha, b₁, hb₁, rfl⟩, b₂, hb₂, hsum⟩
    rcases ha with ⟨ha0, ha3⟩
    rcases hb₁ with ⟨hb₁0, hb₁3⟩ | ⟨hb₁0, hb₁3⟩ <;>
      rcases hb₂ with ⟨hb₂0, hb₂3⟩ | ⟨hb₂0, hb₂3⟩ <;>
      dsimp only [Set.mem_neg, Set.mem_ofPred_eq] at * <;> omega
  have hdPos : upperBanachDensity Pos = 1 := by
    refine le_antisymm (upperBanachDensity_le_one Pos) ?_
    let F : ℕ → Finset ℤ := fun N ↦ translateFinset (1 : ℤ) (Finset.Ico (0 : ℤ) ((N : ℤ) + 1))
    have hF : IsFolnerSeq F := isFolnerSeq_Ico_zero_nat.translate (fun _ ↦ (1 : ℤ))
    have hfd : folnerDensity F Pos = fun _ ↦ 1 := funext fun N ↦ by
      rw [folnerDensity_def]
      have hsum : ∑ x ∈ F N, Pos.indicator (1 : ℤ → ℝ) x = ((F N).card : ℝ) := calc
        ∑ x ∈ F N, Pos.indicator (1 : ℤ → ℝ) x
            = ∑ _x ∈ F N, (1 : ℝ) := Finset.sum_congr rfl fun x hx ↦ by
              have hx' : (0 : ℤ) ≤ -1 + x := (Finset.mem_Ico.mp (mem_translateFinset.mp hx)).1
              exact Set.indicator_of_mem (show (0 : ℤ) < x by omega) (1 : ℤ → ℝ)
        _ = ((F N).card : ℝ) := by simp
      rw [hsum, div_self (hF.cast_card_pos N).ne']
    have hfu : folnerUpperDensity F Pos = 1 := by
      rw [folnerUpperDensity_def, hfd]; exact tendsto_const_nhds.limsup_eq
    simpa [hfu] using folnerUpperDensity_le_upperBanachDensity hF Pos
  obtain ⟨lam, hlam_ext, hlam_Pos⟩ := exists_isExtremalLeftInvariant_apply_eq_upperBanachDensity Pos
  rw [hdPos] at hlam_Pos
  have hlam_inv : lam.IsLeftInvariant := hlam_ext.isLeftInvariant
  have hlam_negP : lam (setIndicatorUCB (-P)) = 0 := by
    have hle : setIndicatorUCB (-P) ≤ 1 - setIndicatorUCB Pos := UCB.le_def.2 fun x ↦ by
      change (setIndicatorUCB (-P) : Multiplicative ℤ →ᵇ ℝ) x ≤
        ((1 - setIndicatorUCB Pos : UCB (Multiplicative ℤ)) : Multiplicative ℤ →ᵇ ℝ) x
      by_cases hx : 0 < x.toAdd
      · have hnot : x.toAdd ∉ -P := fun h ↦ by have : 0 < -x.toAdd := h.1; omega
        simp [Pos, hx, hnot]
      · by_cases hmem : x.toAdd ∈ -P <;> simp [Pos, hx, hmem]
    have hnonneg : 0 ≤ lam (setIndicatorUCB (-P)) :=
      map_nonneg lam (UCB.le_def.2 fun x ↦ by
        rw [setIndicatorUCB_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hupper := OrderHomClass.mono lam hle
    rw [map_sub, lam.map_one, hlam_Pos, sub_self] at hupper
    exact le_antisymm hupper hnonneg
  have hlam_P : lam (setIndicatorUCB P) = 1 / 3 := by
    have hsum : setIndicatorUCB P +
        UCB.leftTranslation (Multiplicative.ofAdd (1 : ℤ)) (setIndicatorUCB P) +
        UCB.leftTranslation (Multiplicative.ofAdd (2 : ℤ)) (setIndicatorUCB P) =
        setIndicatorUCB Pos := UCB.ext fun x ↦ by
      have h1 : ((Multiplicative.ofAdd (1 : ℤ))⁻¹ * x).toAdd = x.toAdd - 1 := by
        change -1 + x.toAdd = x.toAdd - 1; abel
      have h2 : ((Multiplicative.ofAdd (2 : ℤ))⁻¹ * x).toAdd = x.toAdd - 2 := by
        change -2 + x.toAdd = x.toAdd - 2; abel
      simp only [Subalgebra.coe_add, FunLike.coe_add, Pi.add_apply, UCB.leftTranslation_apply,
        setIndicatorUCB_apply, h1, h2]
      by_cases h0 : 0 < x.toAdd
      · have hmod : x.toAdd % 3 = 0 ∨ x.toAdd % 3 = 1 ∨ x.toAdd % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · have c0 : x.toAdd ∉ P := fun h ↦ by have := h.2; omega
          have c1 : x.toAdd - 1 ∉ P := fun h ↦ by have := h.2; omega
          have c2 : x.toAdd - 2 ∈ P := ⟨by omega, by omega⟩
          simp [Pos, h0, c0, c1, c2]
        · have c0 : x.toAdd ∈ P := ⟨h0, hm⟩
          have c1 : x.toAdd - 1 ∉ P := fun h ↦ by have := h.2; omega
          have c2 : x.toAdd - 2 ∉ P := fun h ↦ by have := h.2; omega
          simp [Pos, h0, c0, c1, c2]
        · have c0 : x.toAdd ∉ P := fun h ↦ by have := h.2; omega
          have c1 : x.toAdd - 1 ∈ P := ⟨by omega, by omega⟩
          have c2 : x.toAdd - 2 ∉ P := fun h ↦ by have := h.2; omega
          simp [Pos, h0, c0, c1, c2]
      · have c0 : x.toAdd ∉ P := fun h ↦ h0 h.1
        have c1 : x.toAdd - 1 ∉ P := fun h ↦ by have := h.1; omega
        have c2 : x.toAdd - 2 ∉ P := fun h ↦ by have := h.1; omega
        simp [Pos, h0, c0, c1, c2]
    have hval := congrArg lam hsum
    rw [map_add, map_add, hlam_inv.apply_leftTranslation, hlam_inv.apply_leftTranslation,
      hlam_Pos] at hval
    linarith
  let K := AddBohrCompactification ℤ
  let τ : ℤ →ₜ+ K := AddBohrCompactification.of ℤ
  let m : Measure K := addHaarProb K
  have hτ : DenseRange τ := AddBohrCompactification.denseRange_of ℤ
  have hB_ae : setRnDensity τ lam B =ᵐ[m] setRnDensity τ lam P := by
    have hmono : setRnDensity τ lam P ≤ᵐ[m] setRnDensity τ lam B :=
      setRnDensity_mono_ae hτ hlam_inv Set.subset_union_left
    have hadd_ucb : setIndicatorUCB B = setIndicatorUCB P + setIndicatorUCB (-P) :=
      UCB.ext fun x ↦ by
        simp only [Subalgebra.coe_add, FunLike.coe_add, Pi.add_apply, setIndicatorUCB_apply]
        by_cases hp : x.toAdd ∈ P
        · have hnp : x.toAdd ∉ -P := fun h ↦ by have := hp.1; have := h.1; omega
          simp [B, hp, hnp]
        · by_cases hnp : x.toAdd ∈ -P <;> simp [B, hp, hnp]
    have hint_diff : ∫ x, (setRnDensity τ lam B x - setRnDensity τ lam P x) ∂m = 0 := by
      rw [integral_sub ((memLp_setRnDensity τ lam B 2).integrable one_le_two)
            ((memLp_setRnDensity τ lam P 2).integrable one_le_two),
        integral_setRnDensity hτ hlam_inv B, integral_setRnDensity hτ hlam_inv P,
        ← setIndicatorUCB_eq_topologicalAddGroup, ← setIndicatorUCB_eq_topologicalAddGroup,
        hadd_ucb, map_add, hlam_negP, add_zero, sub_self]
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (hmono.mono fun _ h ↦ sub_nonneg.mpr h)
      (((memLp_setRnDensity τ lam B 2).integrable one_le_two).sub
        ((memLp_setRnDensity τ lam P 2).integrable one_le_two))).mp hint_diff
    exact h0.mono fun _ hx ↦ sub_eq_zero.mp hx
  let π : K →ₜ+ ZMod 3 := AddBohrCompactification.liftDiscrete (Int.castAddHom (ZMod 3))
  have hπ_surj : Surjective π := fun y ↦ by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective (n := 3) y
    exact ⟨τ n, AddBohrCompactification.liftDiscrete_of (Int.castAddHom (ZMod 3)) n⟩
  let C₁ : Set K := π ⁻¹' {(1 : ZMod 3)}
  have hC₁_closed : IsClosed C₁ := (isClosed_discrete _).preimage π.continuous
  have hC₁_meas : MeasurableSet C₁ := hC₁_closed.measurableSet
  have hmC₁ : m.real C₁ = 1 / 3 := by
    have hmap : Measure.map π m = addHaarProb (ZMod 3) := map_addHaarProb_eq π hπ_surj
    have h1 : m C₁ = addHaarProb (ZMod 3) {(1 : ZMod 3)} := by
      rw [← hmap, Measure.map_apply (f := (π : K → ZMod 3)) π.continuous.measurable
        (measurableSet_singleton _)]
    have hsing : ∀ z : ZMod 3, addHaarProb (ZMod 3) {z} = addHaarProb (ZMod 3) {(1 : ZMod 3)} :=
      fun z ↦ by
        have hpre : ((1 - z + ·) ⁻¹' ({(1 : ZMod 3)} : Set (ZMod 3))) = {z} := by
          ext y; constructor <;> intro hy <;>
            (simp only [Set.mem_preimage, Set.mem_singleton_iff] at hy ⊢; linear_combination hy)
        rw [← hpre, measure_preimage_add]
    have htot : (1 : ℝ≥0∞) = 3 * addHaarProb (ZMod 3) {(1 : ZMod 3)} := by
      have huniv : (Set.univ : Set (ZMod 3)) = {0} ∪ ({1} ∪ {2}) := by
        ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_iff]
        fin_cases x
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hd0 : Disjoint ({(0 : ZMod 3)} : Set (ZMod 3)) ({1} ∪ {2}) :=
        Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
          rw [Set.mem_singleton_iff] at hx1; subst hx1
          rcases hx2 with h | h <;> exact absurd h (by decide)
      have hd1 : Disjoint ({(1 : ZMod 3)} : Set (ZMod 3)) {2} :=
        Set.disjoint_singleton.mpr (by decide)
      calc (1 : ℝ≥0∞) = addHaarProb (ZMod 3) Set.univ := measure_univ.symm
        _ = addHaarProb (ZMod 3) {0} + (addHaarProb (ZMod 3) {1} + addHaarProb (ZMod 3) {2}) := by
          rw [huniv,
            measure_union hd0 ((measurableSet_singleton _).union (measurableSet_singleton _)),
            measure_union hd1 (measurableSet_singleton _)]
        _ = 3 * addHaarProb (ZMod 3) {(1 : ZMod 3)} := by
          rw [hsing 0, hsing 2]; ring
    have hreal := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_one, ENNReal.toReal_mul, show (3 : ℝ≥0∞).toReal = 3 by norm_num] at hreal
    rw [measureReal_def, h1]; linarith
  have hP_ae : setRnDensity τ lam P =ᵐ[m] C₁.indicator 1 := by
    have hsub : closure (τ '' P) ⊆ C₁ := hC₁_closed.closure_subset_iff.mpr <| by
      rintro _ ⟨n, ⟨_, hn3⟩, rfl⟩
      change π (τ n) = 1
      have hπn : π (τ n) = (n : ZMod 3) :=
        AddBohrCompactification.liftDiscrete_of (Int.castAddHom (ZMod 3)) n
      rw [hπn, ← ZMod.intCast_mod n 3, show ((3 : ℕ) : ℤ) = 3 from rfl, hn3]; norm_num
    have hle : setRnDensity τ lam P ≤ᵐ[m] C₁.indicator 1 := by
      filter_upwards [(lem_supp_rho_A hτ hlam_inv P).2] with x hx
      by_cases hxC : x ∈ C₁
      · rw [Set.indicator_of_mem hxC]; exact (setRnDensity_mem_Icc τ lam P x).2
      · rw [Set.indicator_of_notMem hxC, hx (fun hc ↦ hxC (hsub hc))]
    have hC₁_int : Integrable (C₁.indicator (1 : K → ℝ)) m :=
      (integrable_const (1 : ℝ)).indicator hC₁_meas
    have hint_C₁ : ∫ x, C₁.indicator (1 : K → ℝ) x ∂m = 1 / 3 := by
      rw [integral_indicator_one hC₁_meas, hmC₁]
    have hint_diff : ∫ x, (C₁.indicator (1 : K → ℝ) x - setRnDensity τ lam P x) ∂m = 0 := by
      rw [integral_sub hC₁_int ((memLp_setRnDensity τ lam P 2).integrable one_le_two),
        hint_C₁, integral_setRnDensity hτ hlam_inv P, ← setIndicatorUCB_eq_topologicalAddGroup,
        hlam_P, sub_self]
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun _ h ↦ sub_nonneg.mpr h)
      (hC₁_int.sub ((memLp_setRnDensity τ lam P 2).integrable one_le_two))).mp hint_diff
    exact h0.mono fun _ hx ↦ (sub_eq_zero.mp hx).symm
  refine ⟨P, B, lam, hlam_ext, ?_, h0_notMem⟩
  have hB_eq : setRnDensity τ lam B =ᵐ[m] C₁.indicator 1 := hB_ae.trans hP_ae
  have hnegB_eq : setRnDensity τ lam (-B) =ᵐ[m] C₁.indicator 1 := by rw [hnegB]; exact hB_eq
  have hconv_eq : haarRealConv (setRnDensity τ lam P)
      (haarRealConv (setRnDensity τ lam B) (setRnDensity τ lam (-B))) (τ 0) =
      haarRealConv (C₁.indicator 1) (haarRealConv (C₁.indicator 1) (C₁.indicator 1)) 0 := by
    rw [map_zero]
    exact haarRealConv_congr_ae hP_ae
      (Eventually.of_forall fun z ↦ haarRealConv_congr_ae hB_eq hnegB_eq z) 0
  rw [hconv_eq]
  have hinner : ∀ x ∈ C₁,
      haarRealConv (C₁.indicator (1 : K → ℝ)) (C₁.indicator 1) (-x) = 1 / 3 := fun x hx ↦ by
    rw [haarRealConv_def]
    have heq : (fun y ↦ C₁.indicator (1 : K → ℝ) y * C₁.indicator 1 (-x - y)) =
        C₁.indicator (1 : K → ℝ) := funext fun y ↦ by
      by_cases hy : y ∈ C₁
      · have hxy : -x - y ∈ C₁ := by
          change π (-x - y) = 1
          rw [map_sub, map_neg, show π x = 1 from hx, show π y = 1 from hy]; decide
        simp [hy, hxy]
      · simp [hy]
    rw [heq, integral_indicator_one hC₁_meas, hmC₁]
  have houter : haarRealConv (C₁.indicator (1 : K → ℝ))
      (haarRealConv (C₁.indicator 1) (C₁.indicator 1)) 0 = 1 / 9 := by
    rw [haarRealConv_def]
    have heq : (fun x ↦ C₁.indicator (1 : K → ℝ) x *
          haarRealConv (C₁.indicator 1) (C₁.indicator 1) (0 - x)) =
        fun x ↦ C₁.indicator (1 : K → ℝ) x * (1 / 3) := funext fun x ↦ by
      by_cases hx : x ∈ C₁
      · rw [zero_sub, hinner x hx]
      · simp [hx]
    rw [heq, integral_mul_const, integral_indicator_one hC₁_meas, hmC₁]; norm_num
  rw [houter]; norm_num

/-- **Repaired Claim 7.2 (`\label{claim:decomp_phi}`, `main.tex` L1663–1690)**: for discrete abelian
`G`, `B ⊆ G`, and extremal left-invariant `lam`, the function
`φ = 1_B *_{lam} 1_{-B}` decomposes as `(ρ_B^{lam} * ρ_{-B}^{lam.invConj}) ∘ τ + ψ` with `ψ` a
mean-null function (`TopologicalGroup.IsMeanNull`). -/
theorem claim_decomp_phi_repaired {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (B : Set G) {lam : Mean (Multiplicative G)}
    (hlam : lam.IsExtremalLeftInvariant) :
    TopologicalGroup.IsMeanNull
      (ComplexUCB.ofReal (UCB.meanConv lam (setIndicatorUCB B) (setIndicatorUCB (-B))) -
        ComplexUCB.compAddDenseHom (AddBohrCompactification.of G)
          ⟨fun z ↦ (haarRealConv
              (setRnDensity (AddBohrCompactification.of G) lam B)
              (setRnDensity (AddBohrCompactification.of G) lam.invConj (-B)) z : ℂ),
            Complex.continuous_ofReal.comp
              (continuous_haarRealConv
                (memLp_setRnDensity (AddBohrCompactification.of G) lam B 2)
                (memLp_setRnDensity (AddBohrCompactification.of G) lam.invConj (-B) 2))⟩) := by
  let K := AddBohrCompactification G
  let τ : G →ₜ+ K := AddBohrCompactification.of G
  have hτ : DenseRange τ := AddBohrCompactification.denseRange_of G
  let φ : UCB (Multiplicative G) := UCB.meanConv lam (setIndicatorUCB B) (setIndicatorUCB (-B))
  have hpd : IsPositiveDefiniteSub (fun g : G ↦
      ((φ : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) : ℂ)) := by
    simpa [φ, setIndicatorUCB_eq_addIndicator] using
      TopologicalGroup.isPositiveDefiniteSub_meanConv_indicator_neg hlam.isLeftInvariant B
  obtain ⟨h, ψ, hψ_null, hφ_split, -, -⟩ :=
    TopologicalGroup.exists_bohrContinuous_add_isMeanNull_of_isPositiveDefiniteSub hpd
  have hφ_ucb : ComplexUCB.ofReal φ = ComplexUCB.compAddDenseHom τ h + ψ :=
    ComplexUCB.ext fun x ↦ by simpa [τ] using hφ_split x.toAdd
  let f : K → ℝ := setRnDensity τ lam B
  let g : K → ℝ := setRnDensity τ lam.invConj (-B)
  have hf_mem : MemLp f 2 (addHaarProb K) := memLp_setRnDensity τ lam B 2
  have hg_mem : MemLp g 2 (addHaarProb K) := memLp_setRnDensity τ lam.invConj (-B) 2
  let η : C(K, ℝ) := ⟨haarRealConv f g, continuous_haarRealConv hf_mem hg_mem⟩
  have hh_eq : (h : K → ℂ) = fun z ↦ (η z : ℂ) := by
    refine eq_of_continuous_of_haarFourierCoeff_eq h.continuous
      (Complex.continuous_ofReal.comp η.continuous) fun χ' ↦ ?_
    let cχ : C(K, ℂ) := conjCharCMap χ'
    have hlhs : haarFourierCoeff (h : K → ℂ) χ' =
        lam.toComplexMean (ComplexUCB.compAddDenseHom τ cχ * ComplexUCB.ofReal φ) := by
      rw [hφ_ucb, mul_add, map_add,
        (hψ_null.mul_left _).apply_toComplexMean_eq_zero hlam.isLeftInvariant, add_zero,
        show ComplexUCB.compAddDenseHom τ cχ * ComplexUCB.compAddDenseHom τ h =
          ComplexUCB.compAddDenseHom τ (cχ * h) from ComplexUCB.ext fun _ ↦ by simp,
        lem_uniqueness_Bohr_complex hτ hlam.isLeftInvariant (cχ * h), haarFourierCoeff_def]
      exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by simp [cχ, mul_comm]
    let f₁ := ComplexUCB.compAddDenseHom τ cχ * ComplexUCB.ofReal (setIndicatorUCB B)
    let f₂ := ComplexUCB.compAddDenseHom τ cχ * ComplexUCB.ofReal (setIndicatorUCB (-B))
    have hconv_eq : ComplexUCB.compAddDenseHom τ cχ * ComplexUCB.ofReal φ =
        ComplexUCB.meanConv lam f₁ f₂ := ComplexUCB.ext fun s ↦ by
      have hpull : f₁ * ComplexUCB.leftTranslation s (ComplexUCB.invComp f₂) =
          (cχ (τ s.toAdd)) • ComplexUCB.ofReal (setIndicatorUCB B *
            UCB.leftTranslation s (UCB.invComp (setIndicatorUCB (-B)))) :=
        ComplexUCB.ext fun x ↦ by
          have hchar : cχ (τ x.toAdd) * cχ (τ (s.toAdd - x.toAdd)) = cχ (τ s.toAdd) := by
            simp only [cχ, conjCharCMap_apply]
            rw [← star_mul', ← Circle.coe_mul, ← map_mul, ← ofAdd_add, ← map_add, add_sub_cancel]
          have hinv : (s⁻¹ * x)⁻¹.toAdd = s.toAdd - x.toAdd := by
            change -(-s.toAdd + x.toAdd) = s.toAdd - x.toAdd; abel
          simp only [f₁, f₂, MulMemClass.coe_mul, FunLike.coe_mul, Pi.mul_apply,
            ComplexUCB.compAddDenseHom_apply, ComplexUCB.ofReal_apply,
            ComplexUCB.leftTranslation_apply, ComplexUCB.invComp_apply, SetLike.val_smul,
            FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hinv, UCB.leftTranslation_apply,
            UCB.invComp_apply, Complex.ofReal_mul]
          rw [← hchar]; ring
      simp only [MulMemClass.coe_mul, FunLike.coe_mul, Pi.mul_apply,
        ComplexUCB.compAddDenseHom_apply, ComplexUCB.ofReal_apply, ComplexUCB.meanConv_apply,
        hpull, map_smul, smul_eq_mul, ComplexMean.apply_ofReal, Mean.toMean_toComplexMean,
        φ, UCB.meanConv_apply]
    have hfc (μ' : Mean (Multiplicative G)) (hμ' : μ'.IsLeftInvariant) (S : Set G) :
        μ'.toComplexMean (ComplexUCB.compAddDenseHom τ cχ *
          ComplexUCB.ofReal (setIndicatorUCB S)) =
          haarFourierCoeff (fun z ↦ (setRnDensity τ μ' S z : ℂ)) χ' := by
      have h1 := (haarFourierCoeff_rnDensity hτ hμ' (S.indicator 1)
        (fun x ↦ by classical by_cases hx : x ∈ S <;> simp [Set.indicator, hx]) χ').symm
      rw [← TopologicalAddGroup.setIndicatorUCB_def,
        ← setIndicatorUCB_eq_topologicalAddGroup S] at h1
      exact h1.trans (congrArg (fun u ↦ haarFourierCoeff u χ')
        (funext fun z ↦ by rw [setRnDensity_def]))
    have hfC : MemLp (fun z ↦ (f z : ℂ)) 2 (addHaarProb K) := Complex.ofRealCLM.comp_memLp' hf_mem
    have hgC : MemLp (fun z ↦ (g z : ℂ)) 2 (addHaarProb K) := Complex.ofRealCLM.comp_memLp' hg_mem
    rw [hlhs, hconv_eq, lem_inv_mean_need_one_extremal_conv_complex hlam hlam.isLeftInvariant f₁ f₂,
      hfc lam hlam.isLeftInvariant B, hfc lam.invConj hlam.isLeftInvariant.invConj (-B),
      ← haarFourierCoeff_haarConv hfC hgC χ']
    exact haarFourierCoeff_congr_ae
      (Eventually.of_forall fun z ↦ (ofReal_haarRealConv f g z).symm) χ'
  have hsub : ComplexUCB.ofReal (UCB.meanConv lam (setIndicatorUCB B) (setIndicatorUCB (-B))) -
      ComplexUCB.compAddDenseHom (AddBohrCompactification.of G)
        ⟨fun z ↦ (haarRealConv
            (setRnDensity (AddBohrCompactification.of G) lam B)
            (setRnDensity (AddBohrCompactification.of G) lam.invConj (-B)) z : ℂ),
          Complex.continuous_ofReal.comp
            (continuous_haarRealConv
              (memLp_setRnDensity (AddBohrCompactification.of G) lam B 2)
              (memLp_setRnDensity (AddBohrCompactification.of G) lam.invConj (-B) 2))⟩ = ψ := by
    have hcomp_eq : ComplexUCB.compAddDenseHom τ h =
        ComplexUCB.compAddDenseHom (AddBohrCompactification.of G)
          ⟨fun z ↦ (haarRealConv
              (setRnDensity (AddBohrCompactification.of G) lam B)
              (setRnDensity (AddBohrCompactification.of G) lam.invConj (-B)) z : ℂ),
            Complex.continuous_ofReal.comp
              (continuous_haarRealConv
                (memLp_setRnDensity (AddBohrCompactification.of G) lam B 2)
                (memLp_setRnDensity (AddBohrCompactification.of G) lam.invConj (-B) 2))⟩ :=
      ComplexUCB.ext fun x ↦ by
        simpa [τ, η, f, g] using congrFun hh_eq (τ x.toAdd)
    rw [← hcomp_eq]
    change ComplexUCB.ofReal φ - ComplexUCB.compAddDenseHom τ h = ψ
    rw [hφ_ucb, add_sub_cancel_left]
  rw [hsub]; exact hψ_null

/-- **Repaired Proposition 7.1 (`\label{prop:correspondence_principle_bohr}`, Second Correspondence
Principle, `main.tex` L1631–1702)**: for discrete abelian `G`, subsets `A, B ⊆ G`, left-invariant
mean `ν`, and extremal left-invariant mean `lam`, every `g : G` at which
`(ρ_A^ν * (ρ_B^{lam} * ρ_{-B}^{lam.invConj}))(τ g) > 0` belongs to `A + B - B`. -/
theorem prop_correspondence_principle_bohr_repaired {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (A B : Set G) {ν lam : Mean (Multiplicative G)}
    (hν : ν.IsLeftInvariant) (hlam : lam.IsExtremalLeftInvariant) {g : G}
    (hpos : 0 < haarRealConv (setRnDensity (AddBohrCompactification.of G) ν A)
      (haarRealConv (setRnDensity (AddBohrCompactification.of G) lam B)
        (setRnDensity (AddBohrCompactification.of G) lam.invConj (-B)))
      (AddBohrCompactification.of G g)) :
    g ∈ A + B - B := by
  let K := AddBohrCompactification G
  let τ : G →ₜ+ K := AddBohrCompactification.of G
  let φ : UCB (Multiplicative G) := UCB.meanConv lam (setIndicatorUCB B) (setIndicatorUCB (-B))
  let η : C(K, ℝ) := ⟨haarRealConv (setRnDensity τ lam B) (setRnDensity τ lam.invConj (-B)),
    continuous_haarRealConv (memLp_setRnDensity τ lam B 2)
      (memLp_setRnDensity τ lam.invConj (-B) 2)⟩
  let θ : UCB (Multiplicative G) := UCB.meanConv ν (setIndicatorUCB A) φ
  have hψ_null := claim_decomp_phi_repaired B hlam
  have hθ_eq : (θ : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
      haarRealConv (setRnDensity τ ν A) η (τ g) := by
    let ηC : C(K, ℂ) := ⟨fun z ↦ (haarRealConv
        (setRnDensity τ lam B) (setRnDensity τ lam.invConj (-B)) z : ℂ),
      Complex.continuous_ofReal.comp
        (continuous_haarRealConv (memLp_setRnDensity τ lam B 2)
          (memLp_setRnDensity τ lam.invConj (-B) 2))⟩
    let ψ := ComplexUCB.ofReal φ - ComplexUCB.compAddDenseHom τ ηC
    have hψ_null' : TopologicalGroup.IsMeanNull ψ := hψ_null
    have hsplit : ComplexUCB.ofReal φ = ComplexUCB.ofReal (UCB.compAddDenseHom τ η) + ψ := by
      have hη_ucb : ComplexUCB.compAddDenseHom τ ηC =
          ComplexUCB.ofReal (UCB.compAddDenseHom τ η) :=
        ComplexUCB.ext fun _ ↦ by simp [ηC, η]
      rw [← hη_ucb]; dsimp only [ψ]; abel
    have hreal_eq : (θ : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) =
        (UCB.meanConv ν (setIndicatorUCB A) (UCB.compAddDenseHom τ η) :
          Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) := Complex.ofReal_injective <| by
      have hnull0 : (ComplexUCB.meanConv ν (ComplexUCB.ofReal (setIndicatorUCB A)) ψ :
          Multiplicative G →ᵇ ℂ) (Multiplicative.ofAdd g) = 0 := by
        rw [hψ_null'.meanConv_right_eq_zero hν]; rfl
      calc ((θ : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) : ℂ)
          = (ComplexUCB.meanConv ν (ComplexUCB.ofReal (setIndicatorUCB A))
              (ComplexUCB.ofReal φ) : Multiplicative G →ᵇ ℂ) (Multiplicative.ofAdd g) := by
            rw [ComplexUCB.meanConv_apply, UCB.meanConv_apply,
              show ComplexUCB.ofReal (setIndicatorUCB A) *
                  ComplexUCB.leftTranslation (Multiplicative.ofAdd g)
                    (ComplexUCB.invComp (ComplexUCB.ofReal φ)) =
                ComplexUCB.ofReal (setIndicatorUCB A *
                  UCB.leftTranslation (Multiplicative.ofAdd g) (UCB.invComp φ)) from
                ComplexUCB.ext fun _ ↦ by simp,
              ComplexMean.apply_ofReal, Mean.toMean_toComplexMean]
        _ = (ComplexUCB.meanConv ν (ComplexUCB.ofReal (setIndicatorUCB A))
              (ComplexUCB.ofReal (UCB.compAddDenseHom τ η)) : Multiplicative G →ᵇ ℂ)
                (Multiplicative.ofAdd g) +
            (ComplexUCB.meanConv ν (ComplexUCB.ofReal (setIndicatorUCB A)) ψ :
              Multiplicative G →ᵇ ℂ) (Multiplicative.ofAdd g) := by
            rw [hsplit, ComplexUCB.meanConv_apply, ComplexUCB.meanConv_apply,
              ComplexUCB.meanConv_apply, map_add, map_add, mul_add, map_add]
        _ = ((UCB.meanConv ν (setIndicatorUCB A) (UCB.compAddDenseHom τ η) :
              Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) : ℂ) := by
            rw [hnull0, add_zero, ComplexUCB.meanConv_apply, UCB.meanConv_apply,
              show ComplexUCB.ofReal (setIndicatorUCB A) *
                  ComplexUCB.leftTranslation (Multiplicative.ofAdd g)
                    (ComplexUCB.invComp (ComplexUCB.ofReal (UCB.compAddDenseHom τ η))) =
                ComplexUCB.ofReal (setIndicatorUCB A *
                  UCB.leftTranslation (Multiplicative.ofAdd g)
                    (UCB.invComp (UCB.compAddDenseHom τ η))) from
                ComplexUCB.ext fun _ ↦ by simp,
              ComplexMean.apply_ofReal, Mean.toMean_toComplexMean]
    rw [hreal_eq, setIndicatorUCB_eq_topologicalAddGroup A,
      meanConv_indicator_compAddDenseHom_eq (AddBohrCompactification.denseRange_of G) hν η A g,
      haarRealConv_comm]
  have hθ_ne : (θ : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) ≠ 0 := by
    rw [hθ_eq]; exact hpos.ne'
  by_contra hnot; apply hθ_ne; rw [UCB.meanConv_apply]
  suffices setIndicatorUCB A * UCB.leftTranslation (Multiplicative.ofAdd g) (UCB.invComp φ) = 0 by
    rw [this, map_zero]
  refine UCB.ext fun x ↦ ?_
  have hmul := mul_leftTranslation_invComp_add_apply (setIndicatorUCB A) φ g x.toAdd
  rw [ofAdd_toAdd] at hmul; rw [hmul, setIndicatorUCB_apply]
  by_cases hxA : x.toAdd ∈ A
  · suffices (φ : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd (g - x.toAdd)) = 0 by
      rw [this, mul_zero]; rfl
    rw [UCB.meanConv_apply]
    suffices setIndicatorUCB B * UCB.leftTranslation (Multiplicative.ofAdd (g - x.toAdd))
        (UCB.invComp (setIndicatorUCB (-B))) = 0 by rw [this, map_zero]
    refine UCB.ext fun y ↦ ?_
    have hm2 := mul_leftTranslation_invComp_add_apply (setIndicatorUCB B) (setIndicatorUCB (-B))
      (g - x.toAdd) y.toAdd
    rw [ofAdd_toAdd] at hm2; rw [hm2, setIndicatorUCB_apply, setIndicatorUCB_apply, toAdd_ofAdd]
    by_cases hyB : y.toAdd ∈ B
    · have hnotB : (g - x.toAdd) - y.toAdd ∉ -B := fun hneg ↦ hnot <| by
        have hb₂ : y.toAdd + x.toAdd - g ∈ B := by
          simpa [Set.mem_neg, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hneg
        have hg : g = x.toAdd + y.toAdd - (y.toAdd + x.toAdd - g) := by abel
        rw [hg]; exact Set.sub_mem_sub (Set.add_mem_add hxA hyB) hb₂
      simp [Set.indicator_of_notMem hnotB]
    · simp [Set.indicator_of_notMem hyB]
  · simp [Set.indicator_of_notMem hxA]

end SecondCorrespondence

end Papers.arxiv_2207_04150
