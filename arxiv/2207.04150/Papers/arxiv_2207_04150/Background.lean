module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v1),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BohrRank.Basic
public import PaperLib.Combinatorics.BohrRank.CompactSumsets
public import PaperLib.Dynamics.Ergodic.SpatialKroneckerFactor
public import PaperLib.GroupTheory.Amenable.MeanConvolution
public import PaperLib.Topology.Algebra.Group.DenseGroupRotation
public import Papers.arxiv_2207_04150.FolnerMean

import PaperLib.GroupTheory.Amenable.CompactDensity
import PaperLib.GroupTheory.Amenable.PositiveDefiniteDecomp
import PaperLib.Topology.Algebra.Group.BohrCompactification
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Invariant Mean Fubini, Bogolyubov's Theorem, Bohr-Set Lemmas, and Group Rotations

Formalizes §§1.1, 2.5, 2.7, and 3 of Griesmer–Le–Lê, *Bohr sets in sumsets II: countable abelian
groups* (`arXiv:2207.04150v1`; `main.tex`):
- §1.1 `\label{th:bogo}`: `bogolyubov_int` (`bogolyubov_of_invariantMean`, `bogolyubov_countable`).
- §2.5 `\label{lem:inv_mean_need_one_extremal}`, `\label{eq:fubini}`:
  `exists_isExtremalLeftInvariant_apply_eq_upperBanachDensity`, `lem_inv_mean_need_one_extremal`,
  `lem_inv_mean_need_one_extremal_complex`, `lem_inv_mean_need_one_extremal_bounded`,
  `lem_inv_mean_need_one_extremal_conv`, `lem_inv_mean_need_one_extremal_conv_complex`.
- §2.7 `\label{lem:from_kronecker_up}`, `\label{lem:phiB_Bohr}`: `lem_from_kronecker_up`,
  `lem_from_kronecker_up_discrete`, `not_isBohrSet_image_finiteIndex_zmod_twelve` (counterexample
  on `ZMod 12` with `φ(x) = 2x` showing `φ(B)` need not *be* a Bohr set), and the sharp repair
  `containsBohrSetOfRank_image_of_finiteIndex_discrete` (`φ(B)` *contains* a Bohr set).
- §3 `\label{lem:phiStarProperties}`, `\label{lem:rotations}`:
  `lem_phiStarProperties`, `lem_Embeddings_dense`, `lem_Embeddings_endo`, `ergodic_groupRotation`,
  `lem_rotations_spectrum`, `lem_rotations_factor`, `lem_rotations_kronecker`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open TopologicalAddGroup hiding setIndicatorUCB
open scoped BoundedContinuousFunction BigOperators ENNReal Pointwise symmDiff

/-! ### Section 1: Invariant Means, Extremal Attainment, and Fubini Factorization (§2.5) -/

section InvariantMeanFubini
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

private lemma setIndicatorUCB_eq_topologicalAddGroup (A : Set G) :
    setIndicatorUCB A = TopologicalAddGroup.setIndicatorUCB A := UCB.ext fun _ ↦ by simp
private lemma setIndicatorUCB_eq_addIndicator (A : Set G) :
    setIndicatorUCB A = UCB.addIndicator A := UCB.ext fun _ ↦ by simp

/-- Bauer maximum principle (`main.tex` §2.5): `A ⊆ G` attains `upperBanachDensity A` at an
extremal invariant mean on any countable discrete abelian group `G`. -/
theorem exists_isExtremalLeftInvariant_apply_eq_upperBanachDensity [Countable G] (A : Set G) :
    ∃ m : Mean (Multiplicative G),
      m.IsExtremalLeftInvariant ∧ m (setIndicatorUCB A) = upperBanachDensity A := by
  obtain ⟨m, hm, hm_eq⟩ := Mean.exists_isExtremalLeftInvariant_apply_eq_sSup (setIndicatorUCB A)
  refine ⟨m, hm, hm_eq.trans ?_⟩
  rw [upperBanachDensity_eq_sSup_invariantMean A]; congr 1; ext; simp

/-- Additive evaluation of the integrand in `UCB.meanCorr`: `(f * L_s g)(t) = f(t) * g(t - s)`. -/
theorem mul_leftTranslation_add_apply (f g : UCB (Multiplicative G)) (s t : G) :
    ((f * UCB.leftTranslation (Multiplicative.ofAdd s) g :
        UCB (Multiplicative G)) : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd t) =
      (f : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd t) *
        (g : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd (t - s)) := by
  simp [show (Multiplicative.ofAdd s)⁻¹ * Multiplicative.ofAdd t = Multiplicative.ofAdd (t - s) from
    Multiplicative.toAdd.injective (by change -s + t = t - s; abel)]

/-- Additive evaluation of `UCB.meanConv`: `(f * L_s (invComp g))(t) = f(t) * g(s - t)`. -/
theorem mul_leftTranslation_invComp_add_apply (f g : UCB (Multiplicative G)) (s t : G) :
    ((f * UCB.leftTranslation (Multiplicative.ofAdd s) (UCB.invComp g) :
        UCB (Multiplicative G)) : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd t) =
      (f : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd t) *
        (g : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd (s - t)) := by
  simp [show ((Multiplicative.ofAdd s)⁻¹ * Multiplicative.ofAdd t)⁻¹ =
    Multiplicative.ofAdd (s - t) from
      Multiplicative.toAdd.injective (by change -(-s + t) = s - t; abel)]

/-- **Lemma 2.1 (`lem:inv_mean_need_one_extremal`, eq. `eq:fubini`, real `UCB`)**:
`μ (s ↦ m (t ↦ f t * g (t - s))) = m f * m g` for extremal `m` and invariant `μ`. -/
theorem lem_inv_mean_need_one_extremal {m μ : Mean (Multiplicative G)}
    (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsLeftInvariant) (f g : UCB (Multiplicative G)) :
    μ (UCB.meanCorr m f g) = m f * m g := hm.apply_meanCorr_of_commGroup hμ f g

/-- **Lemma 2.1 (`lem:inv_mean_need_one_extremal`, eq. `eq:fubini`, complex `ComplexUCB`)**. -/
theorem lem_inv_mean_need_one_extremal_complex {m μ : Mean (Multiplicative G)}
    (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsLeftInvariant)
    (f g : ComplexUCB (Multiplicative G)) :
    μ.toComplexMean (ComplexUCB.meanCorr m f g) = m.toComplexMean f * m.toComplexMean g :=
  hm.toComplexMean_apply_meanCorr_of_commGroup hμ f g

/-- Explicit bounded-function form of `lem:inv_mean_need_one_extremal` (`eq:fubini`):
`∬ f(t) g(t - s) dm(t) dμ(s) = m(f) m(g)`. -/
theorem lem_inv_mean_need_one_extremal_bounded {m μ : Mean (Multiplicative G)}
    (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsLeftInvariant)
    {f g : G → ℝ} {Cf Cg : ℝ} (hf : ∀ x, ‖f x‖ ≤ Cf) (hg : ∀ x, ‖g x‖ ≤ Cg) :
    have hCf : 0 ≤ Cf := (norm_nonneg (f 0)).trans (hf 0)
    have hCg : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hg 0)
    have hinner : ∀ s : G, ∀ t : Multiplicative G, ‖f t.toAdd * g (t.toAdd - s)‖ ≤ Cf * Cg :=
      fun s t ↦ (norm_mul _ _).trans_le
        (mul_le_mul (hf t.toAdd) (hg (t.toAdd - s)) (norm_nonneg _) hCf)
    have houter : ∀ s : Multiplicative G,
        ‖m (UCB.ofBounded (fun t : Multiplicative G ↦ f t.toAdd * g (t.toAdd - s.toAdd))
          (Cf * Cg) (hinner s.toAdd))‖ ≤ Cf * Cg := fun s ↦ by
      rw [Real.norm_eq_abs]
      exact (m.abs_apply_le_norm _).trans
        (UCB.norm_ofBounded_le _ (mul_nonneg hCf hCg) (hinner s.toAdd))
    μ (UCB.ofBounded (fun s : Multiplicative G ↦
        m (UCB.ofBounded (fun t : Multiplicative G ↦ f t.toAdd * g (t.toAdd - s.toAdd))
          (Cf * Cg) (hinner s.toAdd))) (Cf * Cg) houter) =
      m (UCB.ofBounded (fun t : Multiplicative G ↦ f t.toAdd) Cf fun t ↦ hf t.toAdd) *
        m (UCB.ofBounded (fun t : Multiplicative G ↦ g t.toAdd) Cg fun t ↦ hg t.toAdd) := by
  intro _ _ hinner houter
  let fU := UCB.ofBounded (fun t : Multiplicative G ↦ f t.toAdd) Cf fun t ↦ hf t.toAdd
  let gU := UCB.ofBounded (fun t : Multiplicative G ↦ g t.toAdd) Cg fun t ↦ hg t.toAdd
  rw [show UCB.ofBounded (fun s : Multiplicative G ↦
      m (UCB.ofBounded (fun t : Multiplicative G ↦ f t.toAdd * g (t.toAdd - s.toAdd))
        (Cf * Cg) (hinner s.toAdd))) (Cf * Cg) houter = UCB.meanCorr m fU gU from UCB.ext fun s ↦ by
    rw [UCB.ofBounded_apply, UCB.meanCorr_apply]; congr 1
    exact UCB.ext fun t ↦ by
      simpa [fU, gU] using (mul_leftTranslation_add_apply fU gU s.toAdd t.toAdd).symm]
  exact lem_inv_mean_need_one_extremal hm hμ fU gU

/-- Convolution companion to `lem:inv_mean_need_one_extremal` (`UCB`). -/
theorem lem_inv_mean_need_one_extremal_conv {m μ : Mean (Multiplicative G)}
    (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsLeftInvariant) (f g : UCB (Multiplicative G)) :
    μ (UCB.meanConv m f g) = m f * m.invConj g := hm.apply_meanConv_of_commGroup hμ f g

/-- Convolution companion to `lem:inv_mean_need_one_extremal` (`ComplexUCB`). -/
theorem lem_inv_mean_need_one_extremal_conv_complex {m μ : Mean (Multiplicative G)}
    (hm : m.IsExtremalLeftInvariant) (hμ : μ.IsLeftInvariant)
    (f g : ComplexUCB (Multiplicative G)) :
    μ.toComplexMean (ComplexUCB.meanConv m f g) = m.toComplexMean f * m.invConj.toComplexMean g :=
  hm.toComplexMean_apply_meanConv_of_commGroup hμ f g

end InvariantMeanFubini

/-! ### Section 2: Quantitative Discrete Bogolyubov Theorem (§1.1 `th:bogo`) -/

section DiscreteBogolyubov
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

private lemma toComplexMean_compAddDenseHom_addHaarProb {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (h : C(K, ℂ)) :
    ν.toComplexMean (ComplexUCB.compAddDenseHom τ h) = ∫ z, h z ∂(addHaarProb K) := by
  let hre : C(K, ℝ) := ⟨fun z ↦ (h z).re, Complex.continuous_re.comp h.continuous⟩
  let him : C(K, ℝ) := ⟨fun z ↦ (h z).im, Complex.continuous_im.comp h.continuous⟩
  rw [Mean.toComplexMean_apply,
    show ComplexUCB.re (ComplexUCB.compAddDenseHom τ h) = UCB.compAddDenseHom τ hre from
      UCB.ext fun _ ↦ by simp [hre],
    show ComplexUCB.im (ComplexUCB.compAddDenseHom τ h) = UCB.compAddDenseHom τ him from
      UCB.ext fun _ ↦ by simp [him],
    hν.apply_compAddDenseHom hτ hre, hν.apply_compAddDenseHom hτ him,
    eq_addHaarProb_of_isAddLeftInvariant K (BohrCompactification.addHaarProb K)]
  symm
  rw [integral_congr_ae (Eventually.of_forall fun z ↦ (Complex.re_add_im (h z)).symm),
    integral_add ((hre.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).ofReal)
      (((him.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).ofReal).mul_const _),
    integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]; rfl

private lemma mem_sub_of_meanConv_ne_zero {m : Mean (Multiplicative G)} {A : Set G} {t : G}
    (ht : (UCB.meanConv m (TopologicalAddGroup.setIndicatorUCB A)
      (TopologicalAddGroup.setIndicatorUCB (-A)) : Multiplicative G →ᵇ ℝ)
        (Multiplicative.ofAdd t) ≠ 0) : t ∈ A - A := by
  by_contra hnot; apply ht; rw [UCB.meanConv_apply]
  suffices TopologicalAddGroup.setIndicatorUCB A * UCB.leftTranslation (Multiplicative.ofAdd t)
      (UCB.invComp (TopologicalAddGroup.setIndicatorUCB (-A))) = 0 by rw [this, map_zero]
  refine UCB.ext fun x ↦ ?_
  have hmul := mul_leftTranslation_invComp_add_apply (TopologicalAddGroup.setIndicatorUCB A)
    (TopologicalAddGroup.setIndicatorUCB (-A)) t x.toAdd
  rw [ofAdd_toAdd] at hmul
  rw [hmul, TopologicalAddGroup.setIndicatorUCB_apply, TopologicalAddGroup.setIndicatorUCB_apply,
    toAdd_ofAdd]
  by_cases hxA : x.toAdd ∈ A
  · simp [Set.indicator_of_notMem (show t - x.toAdd ∉ -A from fun hneg ↦ hnot
      ⟨x.toAdd, hxA, x.toAdd - t, by simpa [Set.mem_neg, neg_sub] using hneg, sub_sub_cancel _ _⟩)]
  · simp [Set.indicator_of_notMem hxA]

private lemma mem_fourfold_sub_of_meanConv_self_ne_zero {m : Mean (Multiplicative G)} {A : Set G}
    {w : G} (hw : (UCB.meanConv m (UCB.meanConv m (TopologicalAddGroup.setIndicatorUCB A)
        (TopologicalAddGroup.setIndicatorUCB (-A))) (UCB.meanConv m
        (TopologicalAddGroup.setIndicatorUCB A) (TopologicalAddGroup.setIndicatorUCB (-A))) :
      Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd w) ≠ 0) : w ∈ A - A + A - A := by
  set u := UCB.meanConv m (TopologicalAddGroup.setIndicatorUCB A)
    (TopologicalAddGroup.setIndicatorUCB (-A))
  have hex : ∃ x : G, (u : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd x) ≠ 0 ∧
      (u : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd (w - x)) ≠ 0 := by
    by_contra hall; push Not at hall; apply hw; rw [UCB.meanConv_apply]
    suffices u * UCB.leftTranslation (Multiplicative.ofAdd w) (UCB.invComp u) = 0 by
      rw [this, map_zero]
    refine UCB.ext fun x ↦ ?_
    have hmul := mul_leftTranslation_invComp_add_apply u u w x.toAdd
    rw [ofAdd_toAdd] at hmul; rw [hmul]
    by_cases hx : (u : Multiplicative G →ᵇ ℝ) x = 0
    · rw [hx, zero_mul]; rfl
    · rw [hall x.toAdd (by rwa [ofAdd_toAdd]), mul_zero]; rfl
  obtain ⟨x, hx1, hx2⟩ := hex
  obtain ⟨a₁, ha₁, a₂, ha₂, hxa⟩ := mem_sub_of_meanConv_ne_zero hx1
  obtain ⟨a₃, ha₃, a₄, ha₄, hwa⟩ := mem_sub_of_meanConv_ne_zero hx2
  change a₁ - a₂ = x at hxa; change a₃ - a₄ = w - x at hwa
  rw [show w = a₁ - a₂ + a₃ - a₄ from calc
    w = x + (w - x) := by abel
    _ = (a₁ - a₂) + (a₃ - a₄) := by rw [← hwa, ← hxa]
    _ = a₁ - a₂ + a₃ - a₄ := by abel]
  exact Set.sub_mem_sub (Set.add_mem_add (Set.sub_mem_sub ha₁ ha₂) ha₃) ha₄

/-- **Quantitative Discrete Bogolyubov Theorem (invariant-mean form)**: if a left-invariant mean
`ν` on discrete abelian `G` assigns `A ⊆ G` mass `≥ δ > 0`, then `A - A + A - A` contains a
Bohr-`(⌊2 / δ ^ 2⌋₊, √2)` set. -/
theorem bogolyubov_of_invariantMean {A : Set G} {δ : ℝ} (hδ : 0 < δ)
    {ν : Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (hA : δ ≤ ν (setIndicatorUCB A)) :
    ContainsBohrSetOfRank ⌊2 / δ ^ 2⌋₊ (Real.sqrt 2) (A - A + A - A) := by
  let bG := AddBohrCompactification G; let τ : G →ₜ+ bG := AddBohrCompactification.of G
  have hτ : DenseRange τ := AddBohrCompactification.denseRange_of G
  obtain ⟨m, hm, hm_sup⟩ := Mean.exists_isExtremalLeftInvariant_apply_eq_sSup (setIndicatorUCB A)
  have hm_ge : δ ≤ m (TopologicalAddGroup.setIndicatorUCB A) := by
    rw [← setIndicatorUCB_eq_topologicalAddGroup A, hm_sup]
    exact hA.trans (le_csSup (Mean.bddAbove_apply_isLeftInvariant _) ⟨ν, hν, rfl⟩)
  let u := UCB.meanConv m (TopologicalAddGroup.setIndicatorUCB A)
    (TopologicalAddGroup.setIndicatorUCB (-A))
  have hpd : IsPositiveDefiniteSub (fun g : G ↦
      ((u : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd g) : ℂ)) := by
    have h_ind (S : Set G) : TopologicalAddGroup.setIndicatorUCB S = UCB.addIndicator S :=
      (setIndicatorUCB_eq_topologicalAddGroup S).symm.trans (setIndicatorUCB_eq_addIndicator S)
    simpa [u, h_ind] using
      TopologicalGroup.isPositiveDefiniteSub_meanConv_indicator_neg hm.isLeftInvariant A
  obtain ⟨η, ψ, hψ_null, hu_split, -, -⟩ :=
    TopologicalGroup.exists_bohrContinuous_add_isMeanNull_of_isPositiveDefiniteSub hpd
  have hu_ucb : ComplexUCB.ofReal u = ComplexUCB.compAddDenseHom τ η + ψ :=
    ComplexUCB.ext fun x ↦ by simpa [τ] using hu_split x.toAdd
  let f : bG → ℝ := setRnDensity τ m A; let f_neg : bG → ℝ := fun z ↦ f (-z)
  have hf_mem : MemLp f 2 (addHaarProb bG) := memLp_setRnDensity τ m A 2
  have hf_neg_mem : MemLp f_neg 2 (addHaarProb bG) :=
    hf_mem.comp_measurePreserving (Measure.measurePreserving_neg _)
  let h : C(bG, ℝ) := ⟨haarRealConv f f_neg, continuous_haarRealConv hf_mem hf_neg_mem⟩
  have hη_eq : (η : bG → ℂ) = fun z ↦ (h z : ℂ) := by
    refine eq_of_continuous_of_haarFourierCoeff_eq η.continuous
      (Complex.continuous_ofReal.comp h.continuous) fun χ' ↦ ?_
    let cχ : C(bG, ℂ) := conjCharCMap χ'
    have hlhs : haarFourierCoeff (η : bG → ℂ) χ' =
        m.toComplexMean (ComplexUCB.compAddDenseHom τ cχ * ComplexUCB.ofReal u) := by
      rw [hu_ucb, mul_add, map_add,
        (hψ_null.mul_left _).apply_toComplexMean_eq_zero hm.isLeftInvariant, add_zero,
        show ComplexUCB.compAddDenseHom τ cχ * ComplexUCB.compAddDenseHom τ η =
          ComplexUCB.compAddDenseHom τ (cχ * η) from ComplexUCB.ext fun _ ↦ by simp,
        toComplexMean_compAddDenseHom_addHaarProb hτ hm.isLeftInvariant (cχ * η),
        haarFourierCoeff_def]
      exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by simp [cχ, mul_comm]
    let f₁ := ComplexUCB.compAddDenseHom τ cχ *
      ComplexUCB.ofReal (TopologicalAddGroup.setIndicatorUCB A)
    let f₂ := ComplexUCB.compAddDenseHom τ cχ *
      ComplexUCB.ofReal (TopologicalAddGroup.setIndicatorUCB (-A))
    have hconv_eq : ComplexUCB.compAddDenseHom τ cχ * ComplexUCB.ofReal u =
        ComplexUCB.meanConv m f₁ f₂ := ComplexUCB.ext fun s ↦ by
      have hpull : f₁ * ComplexUCB.leftTranslation s (ComplexUCB.invComp f₂) =
          (cχ (τ s.toAdd)) • ComplexUCB.ofReal (TopologicalAddGroup.setIndicatorUCB A *
            UCB.leftTranslation s (UCB.invComp (TopologicalAddGroup.setIndicatorUCB (-A)))) := by
        refine ComplexUCB.ext fun x ↦ ?_
        have hchar : cχ (τ x.toAdd) * cχ (τ (s.toAdd - x.toAdd)) = cχ (τ s.toAdd) := by
          simp only [cχ, conjCharCMap_apply]
          rw [← star_mul', ← Circle.coe_mul, ← map_mul, ← ofAdd_add, ← map_add, add_sub_cancel]
        have hinv : (s⁻¹ * x)⁻¹.toAdd = s.toAdd - x.toAdd := by
          change -(-s.toAdd + x.toAdd) = s.toAdd - x.toAdd; abel
        simp only [f₁, f₂, MulMemClass.coe_mul, FunLike.coe_mul, Pi.mul_apply,
          ComplexUCB.compAddDenseHom_apply, ComplexUCB.ofReal_apply,
          ComplexUCB.leftTranslation_apply, ComplexUCB.invComp_apply, SetLike.val_smul,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hinv, UCB.leftTranslation_apply,
          UCB.invComp_apply, Complex.ofReal_mul]; rw [← hchar]; ring
      simp only [MulMemClass.coe_mul, FunLike.coe_mul, Pi.mul_apply,
        ComplexUCB.compAddDenseHom_apply, ComplexUCB.ofReal_apply, ComplexUCB.meanConv_apply,
        hpull, map_smul, smul_eq_mul, ComplexMean.apply_ofReal, Mean.toMean_toComplexMean,
        u, UCB.meanConv_apply]
    have hfc_eq (μ' : Mean (Multiplicative G)) (hμ' : μ'.IsLeftInvariant) (S : Set G) :
        μ'.toComplexMean (ComplexUCB.compAddDenseHom τ cχ *
          ComplexUCB.ofReal (TopologicalAddGroup.setIndicatorUCB S)) =
          haarFourierCoeff (fun z ↦ (setRnDensity τ μ' S z : ℂ)) χ' := by
      have h1 := (haarFourierCoeff_rnDensity hτ hμ' (S.indicator 1)
        (fun g ↦ by classical by_cases hg : g ∈ S <;> simp [Set.indicator, hg]) χ').symm
      rw [← TopologicalAddGroup.setIndicatorUCB_def] at h1
      exact h1.trans (congrArg (fun g ↦ haarFourierCoeff g χ')
        (funext fun z ↦ by rw [setRnDensity_def]))
    have hfC : MemLp (fun z ↦ (f z : ℂ)) 2 (addHaarProb bG) := Complex.ofRealCLM.comp_memLp' hf_mem
    have hfnC : MemLp (fun z ↦ (f_neg z : ℂ)) 2 (addHaarProb bG) :=
      Complex.ofRealCLM.comp_memLp' hf_neg_mem
    rw [hlhs, hconv_eq, hm.toComplexMean_apply_meanConv_of_commGroup hm.isLeftInvariant f₁ f₂,
      hfc_eq m hm.isLeftInvariant A, (hfc_eq m.invConj hm.isLeftInvariant.invConj (-A)).trans
        (haarFourierCoeff_congr_ae ((setRnDensity_neg_invConj_ae hτ hm.isLeftInvariant A).mono
          fun _ hx ↦ congrArg ((↑) : ℝ → ℂ) hx) χ'), ← haarFourierCoeff_haarConv hfC hfnC χ']
    exact haarFourierCoeff_congr_ae
      (Eventually.of_forall fun z ↦ (ofReal_haarRealConv f f_neg z).symm) χ'
  have hconv_val : ∀ w : G, (UCB.meanConv m u u : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd w) =
      haarRealConv h h (τ w) := fun w ↦ by
    let H := ComplexUCB.ofReal (UCB.compAddDenseHom τ h)
    have huH : ComplexUCB.ofReal u = H + ψ := by
      rw [hu_ucb]; congr 1
      exact ComplexUCB.ext fun x ↦ by simpa [H] using congrFun hη_eq (τ x.toAdd)
    let hwC : C(bG, ℝ) := ⟨fun z ↦ h z * h (τ w - z),
      h.continuous.mul (h.continuous.comp (continuous_const.sub continuous_id))⟩
    refine Complex.ofReal_injective ?_
    calc ((UCB.meanConv m u u : Multiplicative G →ᵇ ℝ) (Multiplicative.ofAdd w) : ℂ)
        = (ComplexUCB.meanConv m (H + ψ) (H + ψ) : Multiplicative G →ᵇ ℂ)
            (Multiplicative.ofAdd w) := by
          rw [← huH, ComplexUCB.meanConv_apply, UCB.meanConv_apply,
            show ComplexUCB.ofReal u * ComplexUCB.leftTranslation (Multiplicative.ofAdd w)
                (ComplexUCB.invComp (ComplexUCB.ofReal u)) =
              ComplexUCB.ofReal (u * UCB.leftTranslation (Multiplicative.ofAdd w) (UCB.invComp u))
                from ComplexUCB.ext fun _ ↦ by simp,
            ComplexMean.apply_ofReal, Mean.toMean_toComplexMean]
      _ = (ComplexUCB.meanConv m H H : Multiplicative G →ᵇ ℂ) (Multiplicative.ofAdd w) := by
          rw [ComplexUCB.meanConv_apply, ComplexUCB.meanConv_apply, map_add, map_add, add_mul,
            mul_add, mul_add, map_add, map_add, map_add,
            ((hψ_null.invComp.leftTranslation _).mul_left H).apply_toComplexMean_eq_zero
              hm.isLeftInvariant,
            (hψ_null.mul_right _).apply_toComplexMean_eq_zero hm.isLeftInvariant,
            (hψ_null.mul_right _).apply_toComplexMean_eq_zero hm.isLeftInvariant,
            add_zero, add_zero, add_zero]
      _ = ((haarRealConv h h (τ w) : ℝ) : ℂ) := by
          rw [ComplexUCB.meanConv_apply,
            show H * ComplexUCB.leftTranslation (Multiplicative.ofAdd w) (ComplexUCB.invComp H) =
              ComplexUCB.ofReal (UCB.compAddDenseHom τ hwC) from ComplexUCB.ext fun x ↦ by
                have heq : -τ x.toAdd + τ w = τ w - τ x.toAdd := by abel
                simp [H, hwC, heq],
            ComplexMean.apply_ofReal, Mean.toMean_toComplexMean,
            hm.isLeftInvariant.apply_compAddDenseHom hτ hwC,
            eq_addHaarProb_of_isAddLeftInvariant bG (BohrCompactification.addHaarProb bG),
            haarRealConv_def]; rfl
  have hbohr_bG : ContainsBohrSetOfRank ⌊2 / δ ^ 2⌋₊ (Real.sqrt 2)
      (Function.support (haarRealConv h h)) :=
    containsBohrSetOfRank_fourfold_haarRealConv (measurable_setRnDensity τ m A).aestronglyMeasurable
      (Eventually.of_forall (setRnDensity_mem_Icc τ m A)) hδ
      (by rw [integral_setRnDensity hτ hm.isLeftInvariant A]; exact hm_ge)
  refine (hbohr_bG.preimage τ.toAddMonoidHom τ.continuous).mono le_rfl
    (Real.sqrt_pos.mpr two_pos) le_rfl fun w hw ↦ ?_
  change haarRealConv h h (τ w) ≠ 0 at hw
  rw [← hconv_val w] at hw; exact mem_fourfold_sub_of_meanConv_self_ne_zero hw

/-- **Quantitative Bogolyubov Theorem for countable abelian groups**: if `0 < upperBanachDensity A`
for `A ⊆ G`, then `A - A + A - A` contains a Bohr-`(⌊2 / d^*(A) ^ 2⌋₊, √2)` set. -/
theorem bogolyubov_countable [Countable G] {A : Set G} (hA : 0 < upperBanachDensity A) :
    ContainsBohrSetOfRank ⌊2 / (upperBanachDensity A) ^ 2⌋₊ (Real.sqrt 2) (A - A + A - A) :=
  let ⟨_, hν, hν_eq⟩ := exists_invariantMean_apply_eq_upperBanachDensity A
  bogolyubov_of_invariantMean hA hν hν_eq.ge

/-- **Theorem A (`th:bogo`, Bogolyubov)**: if `A ⊆ ℤ` has positive upper Banach density, then
`A - A + A - A` contains a Bohr-`(⌊2 / d^*(A) ^ 2⌋₊, √2)` set. -/
theorem bogolyubov_int {A : Set ℤ} (hA : 0 < upperBanachDensity A) :
    ContainsBohrSetOfRank ⌊2 / (upperBanachDensity A) ^ 2⌋₊ (Real.sqrt 2) (A - A + A - A) :=
  bogolyubov_countable hA

end DiscreteBogolyubov

/-! ### Section 3: Lemmas on Bohr Sets (§2.7 `lem:from_kronecker_up`, `lem:phiB_Bohr`) -/

section BohrSetLemmas

/-- **Lemma 2.2 (`lem:from_kronecker_up`, topological form)**: the preimage of a Bohr-`(k, η)` set
under a continuous additive homomorphism is a Bohr-`(k, η)` set. -/
theorem lem_from_kronecker_up {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] (τ : G →+ H) (hτ : Continuous τ)
    {k : ℕ} {η : ℝ} {B : Set H} (hB : IsBohrSetOfRank k η B) : IsBohrSetOfRank k η (τ ⁻¹' B) :=
  hB.preimage τ hτ

/-- **Lemma 2.2 (`lem:from_kronecker_up`, discrete-domain form)**: for any homomorphism `τ : G →+ H`
from a discrete abelian group `G`, the preimage of a Bohr-`(k, η)` set in `H` is Bohr-`(k, η)`. -/
theorem lem_from_kronecker_up_discrete {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [AddCommGroup H] [TopologicalSpace H] (τ : G →+ H)
    {k : ℕ} {η : ℝ} {B : Set H} (hB : IsBohrSetOfRank k η B) : IsBohrSetOfRank k η (τ ⁻¹' B) :=
  hB.preimage_discrete τ

/-! #### Formalization note 1 (`lem:phiB_Bohr`): counterexample on `ZMod 12` and sharp repair -/

private lemma sqrt3_mul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

private def zeta12 : Circle :=
  ⟨⟨Real.sqrt 3 / 2, 1 / 2⟩, mem_sphere_zero_iff_norm.mpr <| by
    have hsq : ‖(⟨Real.sqrt 3 / 2, 1 / 2⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp; nlinarith [sqrt3_mul]
    nlinarith [norm_nonneg (⟨Real.sqrt 3 / 2, 1 / 2⟩ : ℂ)]⟩

private lemma zeta12_pow_two : (zeta12 : ℂ) ^ 2 = ⟨1 / 2, Real.sqrt 3 / 2⟩ := by
  rw [sq]; apply Complex.ext <;> simp [zeta12] <;> nlinarith [sqrt3_mul]
private lemma zeta12_pow_three : (zeta12 : ℂ) ^ 3 = Complex.I := by
  rw [pow_succ, zeta12_pow_two]; apply Complex.ext <;> simp [zeta12] <;> nlinarith [sqrt3_mul]
private lemma zeta12_pow_four : (zeta12 : ℂ) ^ 4 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  rw [pow_succ, zeta12_pow_three]; apply Complex.ext <;> simp [zeta12]; ring
private lemma zeta12_pow_five : (zeta12 : ℂ) ^ 5 = ⟨-(Real.sqrt 3 / 2), 1 / 2⟩ := by
  rw [pow_succ, zeta12_pow_four]; apply Complex.ext <;> simp [zeta12] <;> nlinarith [sqrt3_mul]
private lemma zeta12_pow_six : (zeta12 : ℂ) ^ 6 = -1 := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, zeta12_pow_three, Complex.I_sq]
private lemma zeta12_pow_twelve : zeta12 ^ 12 = 1 := Circle.coe_injective <| by
  rw [Circle.coe_pow, show (12 : ℕ) = 6 * 2 from rfl, pow_mul, zeta12_pow_six]; norm_num
private lemma zeta12_pow_mod (k : ℕ) : zeta12 ^ k = zeta12 ^ (k % 12) := by
  conv_lhs => rw [← Nat.div_add_mod k 12]
  rw [pow_add, pow_mul, zeta12_pow_twelve, one_pow, one_mul]

private def charZMod12 (m : ℕ) : PontryaginDual (Multiplicative (ZMod 12)) where
  toFun g := zeta12 ^ (m * g.toAdd.val)
  map_one' := by simp
  map_mul' a b := by
    change zeta12 ^ (m * (a.toAdd + b.toAdd).val) =
      zeta12 ^ (m * a.toAdd.val) * zeta12 ^ (m * b.toAdd.val)
    rw [← pow_add, ← mul_add, ZMod.val_add]
    conv_lhs => rw [zeta12_pow_mod]
    conv_rhs => rw [zeta12_pow_mod]
    congr 1; exact Nat.ModEq.mul_left m (Nat.mod_modEq _ 12)
  continuous_toFun := continuous_of_discreteTopology

private lemma norm_sub_one_lt_three_halves_iff (z : Circle) :
    ‖(z : ℂ) - 1‖ < 3 / 2 ↔ (-1 / 8 : ℝ) < (z : ℂ).re := by
  have h1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have hn : ‖(z : ℂ)‖ ^ 2 = 1 := by rw [Circle.norm_coe, one_pow]
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hn
  have hsq : ‖(z : ℂ) - 1‖ ^ 2 = 2 - 2 * (z : ℂ).re := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
  constructor <;> intro h <;> nlinarith [norm_nonneg ((z : ℂ) - 1)]

private lemma norm_zeta12_pow_lt_iff {k : ℕ} (hk : k < 12) :
    ‖(zeta12 : ℂ) ^ k - 1‖ < 3 / 2 ↔
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
  rw [← Circle.coe_pow, norm_sub_one_lt_three_halves_iff, Circle.coe_pow]
  have h3gt : (1 : ℝ) < Real.sqrt 3 := by nlinarith [sqrt3_mul, Real.sqrt_nonneg 3]
  let re (j : ℕ) : ℝ := ((zeta12 : ℂ) ^ j).re
  change (-1 / 8 : ℝ) < re k ↔ _
  have hinv (j : ℕ) (hj : j ≤ 12) : re (12 - j) = re j := by
    have hp : zeta12 ^ (12 - j) = (zeta12 ^ j)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_add, Nat.sub_add_cancel hj, zeta12_pow_twelve])
    simp only [re, ← Circle.coe_pow, hp, Circle.coe_inv_eq_conj, Complex.conj_re]
  interval_cases k
  · simp [re]; norm_num
  · simp [re, zeta12]; linarith
  · simp [re, zeta12_pow_two]; norm_num
  · simp [re, zeta12_pow_three]; norm_num
  · simp [re, zeta12_pow_four]; norm_num
  · simp [re, zeta12_pow_five]; linarith
  · simp [re, zeta12_pow_six]; norm_num
  · rw [show re 7 = re 5 from hinv 5 (by decide)]; simp [re, zeta12_pow_five]; linarith
  · rw [show re 8 = re 4 from hinv 4 (by decide)]; simp [re, zeta12_pow_four]; norm_num
  · rw [show re 9 = re 3 from hinv 3 (by decide)]; simp [re, zeta12_pow_three]; norm_num
  · rw [show re 10 = re 2 from hinv 2 (by decide)]; simp [re, zeta12_pow_two]; norm_num
  · rw [show re 11 = re 1 from hinv 1 (by decide)]; simp [re, zeta12]; linarith

/-- **Formalization note 1 counterexample (`lem:phiB_Bohr`, `main.tex` L821–824)**:
on `G = ZMod 12`, `φ(x) = 2x` has finite index `[G : φ(G)] = 2`, and
`B = bohrSet {χ₁, χ₅} (3/2) = {0, 2, 3, 9, 10}` is a Bohr-`(2, 3/2)` set whose image
`φ '' B = {0, 4, 6, 8}` is NOT a Bohr set in `ZMod 12`. -/
theorem not_isBohrSet_image_finiteIndex_zmod_twelve :
    ∃ (φ : ZMod 12 →+ ZMod 12) (B : Set (ZMod 12)),
      φ.range.FiniteIndex ∧ φ.range.index = 2 ∧
      IsBohrSetOfRank 2 (3 / 2 : ℝ) B ∧ ¬ IsBohrSet (φ '' B) := by
  have hdec_rng : ∀ x : ZMod 12,
      (∃ y : ZMod 12, 2 * y = x) ↔ x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 10 := by decide
  have hdec_B : ∀ x : ZMod 12,
      ((1 * x.val % 12 = 0 ∨ 1 * x.val % 12 = 1 ∨ 1 * x.val % 12 = 2 ∨ 1 * x.val % 12 = 3 ∨
          1 * x.val % 12 = 9 ∨ 1 * x.val % 12 = 10 ∨ 1 * x.val % 12 = 11) ∧
        (5 * x.val % 12 = 0 ∨ 5 * x.val % 12 = 1 ∨ 5 * x.val % 12 = 2 ∨ 5 * x.val % 12 = 3 ∨
          5 * x.val % 12 = 9 ∨ 5 * x.val % 12 = 10 ∨ 5 * x.val % 12 = 11)) ↔
        x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 9 ∨ x = 10 := by decide
  classical
  let φ : ZMod 12 →+ ZMod 12 :=
    { toFun := (2 * ·), map_zero' := by decide, map_add' := fun a b ↦ mul_add 2 a b }
  let Λ : Finset (PontryaginDual (Multiplicative (ZMod 12))) := {charZMod12 1, charZMod12 5}
  let B : Set (ZMod 12) := bohrSet Λ (3 / 2)
  have hidx : φ.range.index = 2 := by
    have hmul := AddSubgroup.index_mul_card φ.range
    have hcard : Nat.card (ZMod 12) = 12 := by rw [Nat.card_eq_fintype_card, ZMod.card]
    have hrcard : Nat.card φ.range = 6 := by
      change Nat.card (φ.range : Set (ZMod 12)) = 6
      rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card',
        show (φ.range : Set (ZMod 12)).toFinset = {0, 2, 4, 6, 8, 10} by
          ext x; simp only [Set.mem_toFinset, SetLike.mem_coe, AddMonoidHom.mem_range,
            Finset.mem_insert, Finset.mem_singleton, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          exact hdec_rng x]; decide
    rw [hcard, hrcard] at hmul; omega
  have hmem_B : ∀ x : ZMod 12, x ∈ B ↔ x = 0 ∨ x = 2 ∨ x = 3 ∨ x = 9 ∨ x = 10 := fun x ↦ by
    have heval (m : ℕ) : ((charZMod12 m (Multiplicative.ofAdd x) : Circle) : ℂ) =
        (zeta12 : ℂ) ^ ((m * x.val) % 12) := by
      rw [show charZMod12 m (Multiplicative.ofAdd x) = zeta12 ^ ((m * x.val) % 12) from
        zeta12_pow_mod _, Circle.coe_pow]
    simp only [B, Λ, mem_bohrSet, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, heval, norm_zeta12_pow_lt_iff (Nat.mod_lt _ (by decide))]; exact hdec_B x
  refine ⟨φ, B, ⟨by omega⟩, hidx, ⟨by norm_num, Λ, Finset.card_le_two, rfl⟩, ?_⟩
  rintro ⟨k, η', -, Γ, -, hEq⟩
  have h4_mem : (4 : ZMod 12) ∈ φ '' B := ⟨2, (hmem_B 2).mpr (by simp), by decide⟩
  have h6_mem : (6 : ZMod 12) ∈ φ '' B := ⟨3, (hmem_B 3).mpr (by simp), by decide⟩
  have h2_not : (2 : ZMod 12) ∉ φ '' B := fun ⟨x, hx, hφx⟩ ↦ by
    rcases (hmem_B x).mp hx with rfl | rfl | rfl | rfl | rfl <;> exact absurd hφx (by decide)
  rw [hEq, mem_bohrSet] at h4_mem h6_mem h2_not; push Not at h2_not
  obtain ⟨γ, hγ, hle⟩ := h2_not
  have hlt4 := h4_mem γ hγ; have hlt6 := h6_mem γ hγ
  set z : Circle := γ (Multiplicative.ofAdd (2 : ZMod 12))
  have hz2 : (γ (Multiplicative.ofAdd (4 : ZMod 12)) : ℂ) = (z : ℂ) ^ 2 := by
    rw [show (4 : ZMod 12) = 2 + 2 from by decide, ofAdd_add, map_mul, Circle.coe_mul, sq]
  have hz3 : (γ (Multiplicative.ofAdd (6 : ZMod 12)) : ℂ) = (z : ℂ) ^ 3 := by
    rw [show (6 : ZMod 12) = 2 + 2 + 2 from by decide, ofAdd_add, ofAdd_add, map_mul, map_mul,
      Circle.coe_mul, Circle.coe_mul]; ring
  have hz6 : (z : ℂ) ^ 6 = 1 := by
    rw [← Circle.coe_pow, show z ^ 6 = 1 by rw [← map_pow, ← ofAdd_nsmul,
      show (6 : ℕ) • (2 : ZMod 12) = 0 from by decide, ofAdd_zero, map_one], Circle.coe_one]
  rcases mul_eq_zero.mp (show ((z : ℂ) ^ 3 - 1) * ((z : ℂ) ^ 3 + 1) = 0 by
      linear_combination hz6) with hcube | hcube
  · have hnorm_eq : ‖(z : ℂ) ^ 2 - 1‖ = ‖(z : ℂ) - 1‖ := calc
      ‖(z : ℂ) ^ 2 - 1‖ = ‖(z : ℂ)‖ * ‖(z : ℂ) ^ 2 - 1‖ := by rw [Circle.norm_coe, one_mul]
      _ = ‖(z : ℂ) * ((z : ℂ) ^ 2 - 1)‖ := (norm_mul _ _).symm
      _ = ‖1 - (z : ℂ)‖ := by congr 1; linear_combination sub_eq_zero.mp hcube
      _ = ‖(z : ℂ) - 1‖ := norm_sub_rev 1 (z : ℂ)
    rw [hz2, hnorm_eq] at hlt4; exact not_lt.mpr hle hlt4
  · have hnorm6 : ‖(z : ℂ) ^ 3 - 1‖ = 2 := by rw [eq_neg_of_add_eq_zero_left hcube]; norm_num
    have hnorm2 : ‖(z : ℂ) - 1‖ ≤ 2 :=
      (norm_sub_le (z : ℂ) 1).trans (by rw [Circle.norm_coe, norm_one]; norm_num)
    rw [hz3, hnorm6] at hlt6; exact not_lt.mpr (hle.trans hnorm2) hlt6

/-- **Repaired Lemma 2.3 (`lem:phiB_Bohr`, discrete abelian groups)**: if `φ : G →+ G` has
`[G : φ(G)] ≤ m < ∞` and `B` is Bohr-`(k, η)`, then `φ '' B` contains a
Bohr-`(bohrImageRankBound k η m, √2)` set. -/
theorem containsBohrSetOfRank_image_of_finiteIndex_discrete {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (φ : G →+ G) [φ.range.FiniteIndex]
    {k m : ℕ} {η : ℝ} {B : Set G} (hm : φ.range.index ≤ m) (hB : IsBohrSetOfRank k η B) :
    ContainsBohrSetOfRank (bohrImageRankBound k η m) (Real.sqrt 2) (φ '' B) := by
  classical
  rcases hB with ⟨hη, Λ, hk, rfl⟩; let A : Set G := bohrSet Λ (η / 4)
  obtain ⟨F, hF_card, hF_cover⟩ :=
    exists_finset_translates_cover_bohrSet Λ hk (div_pos hη (by norm_num : (0 : ℝ) < 4))
  have hF_pos : 0 < F.card := by
    rcases Set.mem_iUnion₂.mp (hF_cover ▸ Set.mem_univ (0 : G)) with ⟨t, ht, _⟩
    exact Finset.card_pos.mpr ⟨t, ht⟩
  have hM_pos : (0 : ℝ) < (bohrCoverBound k (η / 4) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hF_pos hF_card)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le φ.range.index_pos hm)
  let _ : Fintype (G ⧸ φ.range) := φ.range.fintypeQuotientOfFiniteIndex
  let S : Finset G := (Finset.univ ×ˢ F).image fun p : (G ⧸ φ.range) × G ↦ Quotient.out p.1 + φ p.2
  have hS_cover : ∀ x : G, ∃ s ∈ S, x ∈ (fun y : G ↦ s + y) '' (φ '' A) := fun x ↦ by
    set q : G ⧸ φ.range := QuotientAddGroup.mk x
    rcases QuotientAddGroup.eq.mp (Quotient.out_eq q) with ⟨y, hy⟩
    rcases Set.mem_iUnion₂.mp (hF_cover ▸ Set.mem_univ y) with ⟨t, htF, a, haA, rfl⟩
    refine ⟨Quotient.out q + φ t,
      Finset.mem_image.mpr ⟨(q, t), Finset.mem_product.mpr ⟨Finset.mem_univ _, htF⟩, rfl⟩,
      φ a, ⟨a, haA, rfl⟩, ?_⟩
    change (Quotient.out q + φ t) + φ a = x; rw [add_assoc, ← map_add, hy]; abel
  have hS_card : S.card ≤ m * bohrCoverBound k (η / 4) := calc
    S.card ≤ (Finset.univ ×ˢ F).card := Finset.card_image_le
    _ = Fintype.card (G ⧸ φ.range) * F.card := Finset.card_product _ _
    _ = φ.range.index * F.card := by rw [φ.range.index_eq_card, Nat.card_eq_fintype_card]
    _ ≤ m * bohrCoverBound k (η / 4) := Nat.mul_le_mul hm hF_card
  obtain ⟨ν, hν⟩ := Amenable.exists_isLeftInvariant (G := Multiplicative G)
  let ind := setIndicatorUCB (φ '' A)
  have hsum_ge : (1 : UCB (Multiplicative G)) ≤
      ∑ s ∈ S, UCB.leftTranslation (Multiplicative.ofAdd s) ind := by
    refine UCB.le_def.2 fun x ↦ ?_
    obtain ⟨s₀, hs₀, y, hy, hsy⟩ := hS_cover x.toAdd; dsimp only at hsy
    have hnn : ∀ s ∈ S, 0 ≤ (UCB.leftTranslation (Multiplicative.ofAdd s) ind :
        Multiplicative G →ᵇ ℝ) x := fun s _ ↦ by
      rw [UCB.leftTranslation_apply, setIndicatorUCB_apply]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hone : (UCB.leftTranslation (Multiplicative.ofAdd s₀) ind :
        Multiplicative G →ᵇ ℝ) x = 1 := by
      have hmem : ((Multiplicative.ofAdd s₀)⁻¹ * x).toAdd ∈ φ '' A := by
        change -s₀ + x.toAdd ∈ φ '' A; rwa [← hsy, neg_add_cancel_left]
      rw [UCB.leftTranslation_apply, setIndicatorUCB_apply, Set.indicator_of_mem hmem]; rfl
    have hval : ((∑ s ∈ S, UCB.leftTranslation (Multiplicative.ofAdd s) ind :
        UCB (Multiplicative G)) : Multiplicative G →ᵇ ℝ) x =
        ∑ s ∈ S, (UCB.leftTranslation (Multiplicative.ofAdd s) ind : Multiplicative G →ᵇ ℝ) x := by
      simp
    change (1 : ℝ) ≤ _; rw [hval, ← hone]; exact Finset.single_le_sum hnn hs₀
  have h1_le : (1 : ℝ) ≤ ((m : ℝ) * (bohrCoverBound k (η / 4) : ℝ)) * ν ind := by
    have hmono := OrderHomClass.mono ν hsum_ge
    rw [ν.map_one, map_sum] at hmono
    simp_rw [hν.apply_leftTranslation, Finset.sum_const, nsmul_eq_mul] at hmono
    refine hmono.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card)
      (map_nonneg ν (UCB.le_def.2 fun x ↦ ?_)))
    change 0 ≤ (ind : Multiplicative G →ᵇ ℝ) x
    rw [setIndicatorUCB_apply]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  set δ : ℝ := 1 / ((m : ℝ) * (bohrCoverBound k (η / 4) : ℝ))
  have hfour := bogolyubov_of_invariantMean (one_div_pos.mpr (mul_pos hm_pos hM_pos)) hν
    ((div_le_iff₀ (mul_pos hm_pos hM_pos)).mpr (by rwa [mul_comm]))
  rw [show ⌊2 / δ ^ 2⌋₊ = bohrImageRankBound k η m by
    rw [bohrImageRankBound_def]; congr 1; simp only [δ]; field_simp [hm_pos.ne', hM_pos.ne']]
    at hfour
  refine hfour.mono le_rfl (Real.sqrt_pos.mpr two_pos) le_rfl ?_
  rintro _ ⟨_, ⟨_, ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, rfl⟩,
    _, ⟨a₄, ha₄, rfl⟩, rfl⟩
  exact ⟨a₁ - a₂ + a₃ - a₄, bohrSet_fourfold_subset Λ η
    (Set.sub_mem_sub (Set.add_mem_add (Set.sub_mem_sub ha₁ ha₂) ha₃) ha₄),
    by simp [map_add, map_sub]⟩

/-- Superset corollary of `containsBohrSetOfRank_image_of_finiteIndex_discrete`. -/
theorem containsBohrSetOfRank_image_of_finiteIndex_discrete_of_contains {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] (φ : G →+ G) [φ.range.FiniteIndex]
    {k m : ℕ} {η : ℝ} {S : Set G} (hm : φ.range.index ≤ m) (hS : ContainsBohrSetOfRank k η S) :
    ContainsBohrSetOfRank (bohrImageRankBound k η m) (Real.sqrt 2) (φ '' S) :=
  let ⟨_, hB, hBS⟩ := containsBohrSetOfRank_iff_exists_subset.mp hS
  (containsBohrSetOfRank_image_of_finiteIndex_discrete φ hm hB).mono le_rfl
    (Real.sqrt_pos.mpr two_pos) le_rfl (Set.image_mono hBS)

end BohrSetLemmas

/-! ### Section 4: Dense Images of Discrete Groups and Group Rotations (§3) -/

section DenseImagesAndRotations

/-- **Lemma 3.1 (`lem:phiStarProperties`)**: (i) `dualMap φ` is continuous and
(ii) `(φ*)* (e_x) = e_{φ(x)}`. -/
theorem lem_phiStarProperties {Γ : Type*} [AddCommGroup Γ] [TopologicalSpace Γ] (φ : Γ →ₜ+ Γ) :
    Continuous (dualMap φ) ∧
      ∀ x : Γ, PontryaginDual.map (dualMap φ) (evalPontryagin x) = evalPontryagin (φ x) :=
  ⟨(dualMap φ).continuous, pontryaginDual_map_dualMap_evalPontryagin φ⟩

/-- **Lemma 3.2(i) (`lem:Embeddings`)**: `evalToDual Λ : G →ₜ+ DiscreteDual Λ` has dense range. -/
theorem lem_Embeddings_dense {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) : DenseRange (evalToDual Λ) :=
  denseRange_evalToDual Λ

/-- **Lemma 3.2(ii) (`lem:Embeddings`)**: a `Λ`-preserving endomorphism `φ : G →+ G` induces
`φ̃ : DiscreteDual Λ →ₜ+ DiscreteDual Λ` with `φ̃ ∘ τ = τ ∘ φ` and index `≤ [G : φ(G)]`. -/
theorem lem_Embeddings_endo {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) (φ : G →+ G)
    (hΛ : ∀ χ ∈ Λ, compChar φ continuous_of_discreteTopology χ ∈ Λ) :
    ∃ φ_tilde : DiscreteDual Λ →ₜ+ DiscreteDual Λ,
      (∀ g : G, φ_tilde (evalToDual Λ g) = evalToDual Λ (φ g)) ∧
      ENat.card (DiscreteDual Λ ⧸ φ_tilde.toAddMonoidHom.range) ≤ ENat.card (G ⧸ φ.range) ∧
      (φ.range.FiniteIndex →
        φ_tilde.toAddMonoidHom.range.FiniteIndex ∧
          φ_tilde.toAddMonoidHom.range.index ≤ φ.range.index) := by
  let φ_tilde := inducedDualEndoDiscrete Λ φ hΛ
  have hfin : φ.range.FiniteIndex → φ_tilde.toAddMonoidHom.range.FiniteIndex ∧
      φ_tilde.toAddMonoidHom.range.index ≤ φ.range.index := fun h ↦
    @inducedDualEndoDiscrete_finiteIndex_and_index_range_le G _ _ _ Λ φ hΛ h
  refine ⟨φ_tilde, inducedDualEndoDiscrete_evalToDual Λ φ hΛ, ?_, hfin⟩
  by_cases hfi : φ.range.FiniteIndex
  · obtain ⟨hfi', hle⟩ := hfin hfi
    have _ : Finite (G ⧸ φ.range) := AddSubgroup.finite_quotient_of_finiteIndex
    have _ : Finite (DiscreteDual Λ ⧸ φ_tilde.toAddMonoidHom.range) :=
      AddSubgroup.finite_quotient_of_finiteIndex
    rw [ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, ← AddSubgroup.index_eq_card,
      ← AddSubgroup.index_eq_card]; exact Nat.cast_le.mpr hle
  · have _ : Infinite (G ⧸ φ.range) := not_finite_iff_infinite.mp fun _ ↦
      hfi AddSubgroup.finiteIndex_of_finite_quotient
    rw [ENat.card_eq_top_of_infinite (α := G ⧸ φ.range)]; exact le_top

/-- Ergodicity of `R_g(z) = z + evalToDual Λ g` on `(DiscreteDual Λ, addHaarProb)` (§3). -/
theorem ergodic_groupRotation {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) :
    ∀ E : Set (DiscreteDual Λ), MeasurableSet E →
      (∀ g : G, addHaarProb (DiscreteDual Λ)
        (((fun z ↦ z + evalToDual Λ g) ⁻¹' E) ∆ E) = 0) →
      addHaarProb (DiscreteDual Λ) E = 0 ∨ addHaarProb (DiscreteDual Λ) E = 1 := by
  intro E hE hinv
  let μ := addHaarProb (DiscreteDual Λ); let f : DiscreteDual Λ → ℂ := E.indicator 1
  have hf : MemLp f 2 μ := MemLp.of_bound (aestronglyMeasurable_const.indicator hE) 1 <|
    Eventually.of_forall fun z ↦ by by_cases hz : z ∈ E <;> simp [f, hz]
  have heig : ∀ g : G, (fun z ↦ f (z + evalToDual Λ g)) =ᵐ[μ]
      fun z ↦ (((1 : PontryaginDual (Multiplicative G)) (Multiplicative.ofAdd g) : Circle) : ℂ) *
        f z := fun g ↦ by
    have hsub : {z | f (z + evalToDual Λ g) ≠ f z} ⊆
        ((fun z ↦ z + evalToDual Λ g) ⁻¹' E) ∆ E := by
      intro z hz; by_contra hnot; apply hz
      simp only [Set.mem_symmDiff, Set.mem_preimage, not_or, not_and, not_not] at hnot
      by_cases hzE : z ∈ E
      · simp [f, hzE, hnot.2 hzE]
      · simp [f, hzE, mt hnot.1 hzE]
    filter_upwards [ae_iff.mpr (measure_mono_null hsub (hinv g))] with z hz
    simpa [not_ne_iff] using hz
  set c : ℂ := haarFourierCoeff f (evalChar Λ (1 : Λ))
  have hfc : f =ᵐ[μ] fun _ ↦ c := (rotation_eigenfunction_ae_eq_smul (Subgroup.one_mem Λ) hf
    heig).mono fun z hz ↦ by
      rw [show (⟨1, Subgroup.one_mem Λ⟩ : Λ) = (1 : Λ) from rfl, evalChar_one] at hz
      simpa [c] using hz
  obtain ⟨z₀, hz₀⟩ := hfc.exists
  by_cases hz₀E : z₀ ∈ E
  · right; have hc1 : c = 1 := by simpa [f, hz₀E] using hz₀.symm
    have hEc : μ Eᶜ = 0 := ae_iff.mp <| by
      filter_upwards [hfc] with z hz; by_contra hnot; simp [f, hnot, hc1] at hz
    have hadd := measure_add_measure_compl (μ := μ) hE
    rw [hEc, add_zero, measure_univ] at hadd; exact hadd
  · left; have hc0 : c = 0 := by simpa [f, hz₀E] using hz₀.symm
    have hnot : ∀ᵐ z ∂μ, z ∉ E := by
      filter_upwards [hfc] with z hz hmem; simp [f, hmem, hc0] at hz
    simpa [ae_iff] using hnot

/-- **Lemma 3.3(i) (`lem:rotations`)**: the group rotation `R_g(z) = z + evalToDual Λ g` on
`(DiscreteDual Λ, addHaarProb)` has eigenvalue subgroup `Λ` and 1D eigenspaces `ℂ · v_ξ`. -/
theorem lem_rotations_spectrum {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) :
    let R : G → DiscreteDual Λ → DiscreteDual Λ := fun g z ↦ z + evalToDual Λ g
    have hmp : ∀ g : G, MeasurePreserving (R g) (addHaarProb (DiscreteDual Λ))
        (addHaarProb (DiscreteDual Λ)) := fun _ ↦ measurePreserving_add_right _ _
    spatialEigenvalueSubgroup R hmp (ergodic_groupRotation Λ) = Λ ∧
      ∀ (ξ : PontryaginDual (Multiplicative G)) (hξ : ξ ∈ Λ)
        (v : Lp ℂ 2 (addHaarProb (DiscreteDual Λ))),
        (∀ g : G, Lp.compMeasurePreserving (R g) (hmp g) v =
          (ξ (Multiplicative.ofAdd g) : ℂ) • v) ↔
        ∃ c : ℂ, (v : DiscreteDual Λ → ℂ) =ᵐ[addHaarProb (DiscreteDual Λ)]
          fun z ↦ c * (z ⟨ξ, hξ⟩ : ℂ) := by
  intro R hmp; let μ := addHaarProb (DiscreteDual Λ)
  have heig_iff (ξ : PontryaginDual (Multiplicative G)) (v : Lp ℂ 2 μ) :
      (∀ g : G, Lp.compMeasurePreserving (R g) (hmp g) v = (ξ (Multiplicative.ofAdd g) : ℂ) • v) ↔
        ∀ g : G, (fun z ↦ (v : DiscreteDual Λ → ℂ) (R g z)) =ᵐ[μ]
          fun z ↦ (ξ (Multiplicative.ofAdd g) : ℂ) * v z := by
    refine forall_congr' fun g ↦ ?_; rw [Lp.ext_iff]; constructor <;> intro h
    · filter_upwards [Lp.coeFn_compMeasurePreserving v (hmp g), h,
        Lp.coeFn_smul (ξ (Multiplicative.ofAdd g) : ℂ) v] with z h1 h2 h3
      exact h1.symm.trans (h2.trans (by simpa [Pi.smul_apply, smul_eq_mul] using h3))
    · filter_upwards [Lp.coeFn_compMeasurePreserving v (hmp g), h,
        Lp.coeFn_smul (ξ (Multiplicative.ofAdd g) : ℂ) v] with z h1 h2 h3
      exact h1.trans (h2.trans (by simpa [Pi.smul_apply, smul_eq_mul] using h3.symm))
  refine ⟨?_, fun ξ hξ v ↦ ?_⟩
  · ext ξ
    rw [mem_spatialEigenvalueSubgroup_iff, ← isRotationEigenvalue_iff Λ ξ, isRotationEigenvalue_def]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ heig_iff ξ v
  · rw [heig_iff ξ v, mem_span_evalChar_iff_rotation_eigenfunction hξ v,
      Submodule.mem_span_singleton]
    refine exists_congr fun c ↦ ?_; rw [Lp.ext_iff]
    have hbasis : ((c • haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩) : Lp ℂ 2 μ) :
        DiscreteDual Λ → ℂ) =ᵐ[μ] fun z ↦ c * (z ⟨ξ, hξ⟩ : ℂ) := by
      filter_upwards [Lp.coeFn_smul c (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩)),
        coeFn_haarCharacterBasis (evalChar Λ ⟨ξ, hξ⟩)] with z h1 h2
      simpa [Pi.smul_apply, smul_eq_mul, haarCharacterCMap_apply] using
        h1.trans (congrArg (c * ·) h2)
    exact ⟨fun h ↦ h.symm.trans hbasis, fun h ↦ hbasis.trans h.symm⟩

/-- **Lemma 3.3(ii) (`lem:rotations`)**: `restrictDual h : DiscreteDual Λ₂ →ₜ+ DiscreteDual Λ₁`
is a surjective, Haar-measure-preserving factor map intertwining the group rotations. -/
theorem lem_rotations_factor {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {Λ₁ Λ₂ : Subgroup (PontryaginDual (Multiplicative G))} (h : Λ₁ ≤ Λ₂) :
    let π := restrictDual h
    Surjective π ∧ MeasurePreserving π (addHaarProb (DiscreteDual Λ₂))
        (addHaarProb (DiscreteDual Λ₁)) ∧
      ∀ (g : G) (z : DiscreteDual Λ₂), π (z + evalToDual Λ₂ g) = π z + evalToDual Λ₁ g :=
  ⟨surjective_restrictDual h, measurePreserving_restrictDual h,
    fun g z ↦ restrictDual_add_evalToDual h z g⟩

/-- **Lemma 3.3(iii) (`lem:rotations`)**: for an ergodic `G`-system `(X, μ, T)` with separable
`L²(μ)` and eigenvalue subgroup `Λ`, `(DiscreteDual Λ, addHaarProb, R)` is the spatial Kronecker
factor and dominates every group-rotation factor of `(X, μ, T)`. -/
theorem lem_rotations_kronecker {G X : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [SeparableSpace (Lp ℂ 2 μ)]
    {T : G → X → X} (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) :
    let Λ := spatialEigenvalueSubgroup T hT_mp hT_erg
    ∃ (π : X → DiscreteDual Λ) (hπ_mp : MeasurePreserving π μ (addHaarProb (DiscreteDual Λ))),
      Countable Λ ∧ Measurable π ∧
      (∀ g : G, ∀ᵐ x ∂μ, π (T g x) = π x + evalToDual Λ g) ∧
      LinearMap.range (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ π hπ_mp).toLinearMap =
        (Submodule.span ℂ {v : Lp ℂ 2 μ | ∃ χ : PontryaginDual (Multiplicative G),
          ∀ g : G, Lp.compMeasurePreserving (T g) (hT_mp g) v =
            (χ (Multiplicative.ofAdd g) : ℂ) • v}).topologicalClosure ∧
      ∀ (Λ' : Subgroup (PontryaginDual (Multiplicative G))) (p : X → DiscreteDual Λ'),
        MeasurePreserving p μ (addHaarProb (DiscreteDual Λ')) →
        (∀ g : G, ∀ᵐ x ∂μ, p (T g x) = p x + evalToDual Λ' g) → Λ' ≤ Λ := by
  obtain ⟨π, hπ_mp, hcount, hmeas, hequiv, hrange⟩ := exists_spatialKroneckerFactor hT_mp hT_erg
  refine ⟨π, hπ_mp, hcount, hmeas, hequiv, hrange, fun Λ' p hp_mp hp_eq ξ hξ ↦ ?_⟩
  rw [mem_spatialEigenvalueSubgroup_iff]
  let b := haarCharacterBasis (DiscreteDual Λ') (evalChar Λ' ⟨ξ, hξ⟩)
  let v : Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ p hp_mp b
  refine ⟨v, fun h0 ↦ ?_, fun g ↦ Lp.ext ?_⟩
  · have hnorm : ‖v‖ = 1 := by
      simpa [v] using (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ p hp_mp).norm_map b |>.trans
        ((haarCharacterBasis (DiscreteDual Λ')).orthonormal.1 _)
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  · have hb_ae : (b : DiscreteDual Λ' → ℂ) =ᵐ[addHaarProb (DiscreteDual Λ')]
        fun z ↦ (z ⟨ξ, hξ⟩ : ℂ) :=
      (coeFn_haarCharacterBasis (evalChar Λ' ⟨ξ, hξ⟩)).mono fun z hz ↦ by
        simpa [haarCharacterCMap_apply] using hz
    have hv_ae : (v : X → ℂ) =ᵐ[μ] fun x ↦ (p x ⟨ξ, hξ⟩ : ℂ) :=
      (Lp.coeFn_compMeasurePreserving b hp_mp).trans (hp_mp.quasiMeasurePreserving.ae_eq_comp hb_ae)
    filter_upwards [Lp.coeFn_compMeasurePreserving v (hT_mp g),
      (hT_mp g).quasiMeasurePreserving.ae_eq_comp hv_ae, hv_ae, hp_eq g,
      Lp.coeFn_smul (ξ (Multiplicative.ofAdd g) : ℂ) v] with x h1 h2 h3 h4 h5
    have h2' : (v : X → ℂ) (T g x) = (p (T g x) ⟨ξ, hξ⟩ : ℂ) := h2
    have h5' : (((ξ (Multiplicative.ofAdd g) : ℂ) • v : Lp ℂ 2 μ) : X → ℂ) x =
        (ξ (Multiplicative.ofAdd g) : ℂ) * (v : X → ℂ) x := h5
    calc (Lp.compMeasurePreserving (T g) (hT_mp g) v : X → ℂ) x
        = (v : X → ℂ) (T g x) := h1
      _ = (p (T g x) ⟨ξ, hξ⟩ : ℂ) := h2'
      _ = ((p x + evalToDual Λ' g) ⟨ξ, hξ⟩ : ℂ) := by rw [h4]
      _ = (ξ (Multiplicative.ofAdd g) : ℂ) * (p x ⟨ξ, hξ⟩ : ℂ) := by
          rw [DiscreteDual.add_apply, evalToDual_apply, Circle.coe_mul, mul_comm]
      _ = (ξ (Multiplicative.ofAdd g) : ℂ) * (v : X → ℂ) x := by rw [h3]
      _ = (((ξ (Multiplicative.ofAdd g) : ℂ) • v : Lp ℂ 2 μ) : X → ℂ) x := h5'.symm

end DenseImagesAndRotations
end Papers.arxiv_2207_04150
end
