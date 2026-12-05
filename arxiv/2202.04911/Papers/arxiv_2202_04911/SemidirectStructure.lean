module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengkui Ye, Yanxin Zhao, "The group of
   quasi-isometries of the real line cannot act effectively on the line", arXiv:2202.04911,
   https://arxiv.org/abs/2202.04911, DOI: https://doi.org/10.2140/agt.2023.23.3835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04911.QuasiIsometryPL
public import PaperLib.GroupTheory.SpecificGroups.DiffeomorphismGroupsCritical.OneManifoldRigidity
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Orientation-Preserving Subgroup and Semidirect Structure of $\mathrm{QI}(\mathbb{R})$

This module constructs the orientation-sign homomorphism on $\mathrm{QI}(\mathbb{R})$, its
index-$2$ kernel $\mathrm{QI}^+(\mathbb{R})$, the half-line embeddings of
$\mathrm{QI}([0, \infty))$ and $\mathrm{QI}((-\infty, 0])$, and the semidirect product
decomposition $\mathrm{QI}(\mathbb{R}) \simeq^* (\mathrm{QI}([0, \infty)) \times
\mathrm{QI}((-\infty, 0])) \rtimes \langle t \rangle$, under standard Lean axioms.

## Main declarations

- `orientationSignQI`, `orientationPreservingQI`, `mem_orientationPreservingQI_mk_iff`,
  `mem_orientationPreservingQI_of_biLipschitz_homeomorph`,
  `exists_strictMono_biLipschitz_rep_of_mem_orientationPreservingQI`,
  `orientationSignQI_realNeg`, `realNeg_notMem_orientationPreservingQI`,
  `mem_or_mul_realNeg_mem_orientationPreservingQI`: orientation-sign homomorphism and the index-$2$
  normal subgroup $\mathrm{QI}^+(\mathbb{R})$.
- `extPosSelf`, `extNegSelf`, `extPosHom`, `extNegHom`, `injective_extPosHom`,
  `injective_extNegHom`, `commute_extPosHom_extNegHom`, `posHalfLineMulEquivNegHalfLine`,
  `realNeg_mul_extPosHom_mul_realNeg_inv`, `orientationPreservingQIMulEquivProd`,
  `conjReflectionAut`, `quasiIsometryGroupRealMulEquivSemidirect`, `lemma_2_1`: half-line
  embeddings and the direct/semidirect product decompositions.

## Source correspondence

- `main.tex`, Section 2 (`\label{lem1}`):
  - Orientation-preserving subgroup $\mathrm{QI}^+(\mathbb{R})$:
    `orientationSignQI`, `orientationPreservingQI`,
    `mem_orientationPreservingQI_of_biLipschitz_homeomorph`,
    `exists_strictMono_biLipschitz_rep_of_mem_orientationPreservingQI`.
  - Lemma `\label{lem1}`: `extPosHom`, `extNegHom`, `posHalfLineMulEquivNegHalfLine`,
    `orientationPreservingQIMulEquivProd`, `conjReflectionAut`,
    `quasiIsometryGroupRealMulEquivSemidirect`, `lemma_2_1`.

-/

@[expose] public section

open Set Function
open scoped NNReal

namespace Papers.arxiv_2202_04911

/-! ### Orientation Sign Homomorphism and $\mathrm{QI}^+(\mathbb{R})$ -/

section OrientationSign

private lemma tendsto_atTop_atTop_of_boundedDist {f₁ f₂ : ℝ → ℝ} (h : Metric.BoundedDist f₁ f₂) :
    Filter.Tendsto f₁ Filter.atTop Filter.atTop ↔
      Filter.Tendsto f₂ Filter.atTop Filter.atTop := by
  obtain ⟨C, hC⟩ := h; simp only [Filter.tendsto_atTop_atTop]
  constructor <;> intro htend M <;> obtain ⟨N, hN⟩ := htend (M + C) <;> refine ⟨N, fun x hx ↦ ?_⟩
  · have h2 : |f₁ x - f₂ x| ≤ C := by simpa only [Real.dist_eq] using hC x
    linarith [hN x hx, (abs_sub_le_iff.mp h2).1]
  · have h2 : |f₁ x - f₂ x| ≤ C := by simpa only [Real.dist_eq] using hC x
    linarith [hN x hx, (abs_sub_le_iff.mp h2).2]

private lemma tendsto_atTop_atBot_iff_neg {f : ℝ → ℝ} :
    Filter.Tendsto f Filter.atTop Filter.atBot ↔
      Filter.Tendsto (fun x ↦ -f x) Filter.atTop Filter.atTop := by
  simp only [Filter.tendsto_atTop_atBot, Filter.tendsto_atTop_atTop]
  exact ⟨fun h M ↦ let ⟨N, hN⟩ := h (-M); ⟨N, fun x hx ↦ by linarith [hN x hx]⟩,
    fun h M ↦ let ⟨N, hN⟩ := h (-M); ⟨N, fun x hx ↦ by linarith [hN x hx]⟩⟩

private lemma tendsto_atBot_atTop_iff_comp_neg {f : ℝ → ℝ} :
    Filter.Tendsto f Filter.atBot Filter.atTop ↔
      Filter.Tendsto (fun x ↦ f (-x)) Filter.atTop Filter.atTop := by
  simp only [Filter.tendsto_atBot_atTop, Filter.tendsto_atTop_atTop]
  exact ⟨fun h M ↦ let ⟨N, hN⟩ := h M; ⟨-N, fun x hx ↦ hN (-x) (by linarith)⟩,
    fun h M ↦ let ⟨N, hN⟩ := h M; ⟨-N, fun x hx ↦ by
      simpa only [neg_neg] using hN (-x) (by linarith)⟩⟩

private lemma tendsto_atBot_atBot_iff_neg_comp_neg {f : ℝ → ℝ} :
    Filter.Tendsto f Filter.atBot Filter.atBot ↔
      Filter.Tendsto (fun x ↦ -f (-x)) Filter.atTop Filter.atTop := by
  simp only [Filter.tendsto_atBot_atBot, Filter.tendsto_atTop_atTop]
  refine ⟨fun h M ↦ let ⟨N, hN⟩ := h (-M); ⟨-N, fun x hx ↦ by linarith [hN (-x) (by linarith)]⟩,
    fun h M ↦ let ⟨N, hN⟩ := h (-M); ⟨-N, fun x hx ↦ ?_⟩⟩
  have := hN (-x) (by linarith); simp only [neg_neg] at this; linarith

private lemma not_tendsto_atTop_and_atBot {f : ℝ → ℝ}
    (h1 : Filter.Tendsto f Filter.atTop Filter.atTop)
    (h2 : Filter.Tendsto f Filter.atTop Filter.atBot) : False := by
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp h1 1
  obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atBot.mp h2 0
  linarith [hN₁ (max N₁ N₂) (le_max_left _ _), hN₂ (max N₁ N₂) (le_max_right _ _)]

private lemma homeomorph_real_tendsto_dichotomy (g : ℝ ≃ₜ ℝ) :
    (StrictMono g ∧ Filter.Tendsto g Filter.atTop Filter.atTop ∧
      Filter.Tendsto g Filter.atBot Filter.atBot) ∨
    (StrictAnti g ∧ Filter.Tendsto g Filter.atTop Filter.atBot ∧
      Filter.Tendsto g Filter.atBot Filter.atTop) := by
  rcases g.continuous.strictMono_of_inj g.injective with hm | ha
  · refine Or.inl ⟨hm, Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨g.symm M, fun x hx ↦ ?_⟩,
      Filter.tendsto_atBot_atBot.mpr fun M ↦ ⟨g.symm M, fun x hx ↦ ?_⟩⟩ <;>
      simpa only [Homeomorph.apply_symm_apply] using hm.monotone hx
  · refine Or.inr ⟨ha, Filter.tendsto_atTop_atBot.mpr fun M ↦ ⟨g.symm M, fun x hx ↦ ?_⟩,
      Filter.tendsto_atBot_atTop.mpr fun M ↦ ⟨g.symm M, fun x hx ↦ ?_⟩⟩ <;>
      simpa only [Homeomorph.apply_symm_apply] using ha.antitone hx

private lemma selfQuasiIsometry_real_tendsto_dichotomy (f : Metric.SelfQuasiIsometry ℝ) :
    (Filter.Tendsto f Filter.atTop Filter.atTop ∧ Filter.Tendsto f Filter.atBot Filter.atBot) ∨
    (Filter.Tendsto f Filter.atTop Filter.atBot ∧ Filter.Tendsto f Filter.atBot Filter.atTop) := by
  obtain ⟨_, _, g, _, _, hbd⟩ := exists_biLipschitz_homeomorph_boundedDist_real f
  have hbd_neg : Metric.BoundedDist (fun x ↦ -g x) (fun x ↦ -f x) :=
    let ⟨C, hC⟩ := hbd; ⟨C, fun x ↦ by simpa only [dist_neg_neg] using hC x⟩
  have hbd_neg_comp : Metric.BoundedDist (fun x ↦ -g (-x)) (fun x ↦ -f (-x)) :=
    let ⟨C, hC⟩ := hbd; ⟨C, fun x ↦ by simpa only [dist_neg_neg] using hC (-x)⟩
  rcases homeomorph_real_tendsto_dichotomy g with ⟨_, ht1, ht2⟩ | ⟨_, ht1, ht2⟩
  · exact Or.inl ⟨(tendsto_atTop_atTop_of_boundedDist hbd).mp ht1,
      tendsto_atBot_atBot_iff_neg_comp_neg.mpr ((tendsto_atTop_atTop_of_boundedDist hbd_neg_comp).mp
        (tendsto_atBot_atBot_iff_neg_comp_neg.mp ht2))⟩
  · exact Or.inr ⟨tendsto_atTop_atBot_iff_neg.mpr ((tendsto_atTop_atTop_of_boundedDist hbd_neg).mp
        (tendsto_atTop_atBot_iff_neg.mp ht1)), tendsto_atBot_atTop_iff_comp_neg.mpr
      ((tendsto_atTop_atTop_of_boundedDist (hbd.comp_right _)).mp
        (tendsto_atBot_atTop_iff_comp_neg.mp ht2))⟩

/-- The orientation-sign homomorphism $\mathrm{QI}(\mathbb{R}) \to \mathbb{Z}^\times$, sending
$[f]$ to $1$ when $f(x) \to +\infty$ as $x \to +\infty$ and to $-1$ when $f(x) \to -\infty$ as
$x \to +\infty$. -/
noncomputable def orientationSignQI : Metric.QuasiIsometryGroup ℝ →* ℤˣ where
  toFun q := Quotient.liftOn q
    (fun f ↦ @ite _ (Filter.Tendsto f Filter.atTop Filter.atTop) (Classical.propDecidable _) 1 (-1))
    (fun f₁ f₂ h ↦ by
      classical
      simp only [Metric.SelfQuasiIsometry.boundedDistSetoid_iff] at h
      rw [tendsto_atTop_atTop_of_boundedDist h])
  map_one' := by
    classical
    change @ite _ (Filter.Tendsto (Metric.SelfQuasiIsometry.id ℝ) Filter.atTop Filter.atTop)
      (Classical.propDecidable _) 1 (-1) = 1
    have h1 : Filter.Tendsto (Metric.SelfQuasiIsometry.id ℝ) Filter.atTop Filter.atTop :=
      Filter.tendsto_id
    split_ifs; rfl
  map_mul' a b := by
    classical
    refine Metric.QuasiIsometryGroup.ind (fun f₁ ↦
      Metric.QuasiIsometryGroup.ind (fun f₂ ↦ ?_) b) a
    change @ite _ (Filter.Tendsto (f₁ ∘ f₂) Filter.atTop Filter.atTop)
        (Classical.propDecidable _) (1 : ℤˣ) (-1) =
      @ite _ (Filter.Tendsto f₁ Filter.atTop Filter.atTop) (Classical.propDecidable _) 1 (-1) *
        @ite _ (Filter.Tendsto f₂ Filter.atTop Filter.atTop) (Classical.propDecidable _) 1 (-1)
    have hnt : ∀ {h : ℝ → ℝ}, Filter.Tendsto h Filter.atTop Filter.atBot →
        ¬ Filter.Tendsto h Filter.atTop Filter.atTop := fun hb ht ↦
      not_tendsto_atTop_and_atBot ht hb
    rcases selfQuasiIsometry_real_tendsto_dichotomy f₁ with ⟨hf1t, hf1b⟩ | ⟨hf1t, hf1b⟩ <;>
      rcases selfQuasiIsometry_real_tendsto_dichotomy f₂ with ⟨hf2t, _⟩ | ⟨hf2t, _⟩
    · simp [hf1t, hf2t, hf1t.comp hf2t]
    · simp [hf1t, hnt hf2t, hnt (hf1b.comp hf2t)]
    · simp [hnt hf1t, hf2t, hnt (hf1t.comp hf2t)]
    · simp [hnt hf1t, hnt hf2t, hf1b.comp hf2t]

/-- Evaluation of `orientationSignQI` on a quotient representative. -/
theorem orientationSignQI_mk (f : Metric.SelfQuasiIsometry ℝ) :
    orientationSignQI (Metric.QuasiIsometryGroup.mk f) =
      @ite _ (Filter.Tendsto f Filter.atTop Filter.atTop) (Classical.propDecidable _) 1 (-1) := rfl

/-- `orientationSignQI (mk f)` equals $1$ iff $f(x) \to +\infty$ as $x \to +\infty$. -/
@[simp, grind =]
theorem orientationSignQI_mk_eq_one_iff {f : Metric.SelfQuasiIsometry ℝ} :
    orientationSignQI (Metric.QuasiIsometryGroup.mk f) = 1 ↔
      Filter.Tendsto f Filter.atTop Filter.atTop := by
  classical
  rw [orientationSignQI_mk]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The orientation-preserving quasi-isometry subgroup $\mathrm{QI}^+(\mathbb{R})$, defined as
the kernel of `orientationSignQI`. -/
noncomputable def orientationPreservingQI : Subgroup (Metric.QuasiIsometryGroup ℝ) :=
  orientationSignQI.ker

/-- Definitional unfolding of `orientationPreservingQI`. -/
theorem orientationPreservingQI_def : orientationPreservingQI = orientationSignQI.ker := rfl

/-- `orientationPreservingQI` is a normal subgroup of $\mathrm{QI}(\mathbb{R})$. -/
instance orientationPreservingQI_normal : orientationPreservingQI.Normal :=
  orientationSignQI.normal_ker

/-- A class $[f] \in \mathrm{QI}(\mathbb{R})$ lies in `orientationPreservingQI` if and only if
$f(x) \to +\infty$ as $x \to +\infty$. -/
@[simp, grind =]
theorem mem_orientationPreservingQI_mk_iff {f : Metric.SelfQuasiIsometry ℝ} :
    Metric.QuasiIsometryGroup.mk f ∈ orientationPreservingQI ↔
      Filter.Tendsto f Filter.atTop Filter.atTop := by
  rw [orientationPreservingQI_def, MonoidHom.mem_ker, orientationSignQI_mk_eq_one_iff]

/-- A bi-Lipschitz self-homeomorphism $g : \mathbb{R} \simeqₜ \mathbb{R}$ represents an element of
`orientationPreservingQI` if and only if $g$ is strictly monotone. -/
theorem mem_orientationPreservingQI_of_biLipschitz_homeomorph
    {K₁ K₂ : ℝ≥0} {g : ℝ ≃ₜ ℝ} (hg : BiLipschitzWith K₁ K₂ g) :
    Metric.QuasiIsometryGroup.mk (Metric.SelfQuasiIsometry.ofBiLipschitzEquiv g.toEquiv hg) ∈
      orientationPreservingQI ↔ StrictMono g := by
  rw [mem_orientationPreservingQI_mk_iff]
  rcases homeomorph_real_tendsto_dichotomy g with ⟨hm, ht, _⟩ | ⟨ha, ht, _⟩
  · exact iff_of_true ht hm
  · exact iff_of_false (fun htop ↦ not_tendsto_atTop_and_atBot htop ht)
      (fun hm ↦ lt_asymm (hm zero_lt_one) (ha zero_lt_one))

/-- Variant of `mem_orientationPreservingQI_of_biLipschitz_homeomorph` stated via
`SelfQuasiIsometry.ofBiLipschitzHomeomorph`. -/
theorem mem_orientationPreservingQI_ofBiLipschitzHomeomorph
    {K₁ K₂ : ℝ≥0} {g : ℝ ≃ₜ ℝ} (hg : BiLipschitzWith K₁ K₂ g) :
    Metric.QuasiIsometryGroup.mk (SelfQuasiIsometry.ofBiLipschitzHomeomorph g hg) ∈
      orientationPreservingQI ↔ StrictMono g :=
  mem_orientationPreservingQI_of_biLipschitz_homeomorph hg

/-- Every element of `orientationPreservingQI` is represented by a strictly monotone bi-Lipschitz
self-homeomorphism $g : \mathbb{R} \simeqₜ \mathbb{R}$ satisfying $g(0) = 0$. -/
theorem exists_strictMono_biLipschitz_rep_of_mem_orientationPreservingQI
    {q : Metric.QuasiIsometryGroup ℝ} (hq : q ∈ orientationPreservingQI) :
    ∃ (K₁ K₂ : ℝ≥0) (g : ℝ ≃ₜ ℝ) (hg : BiLipschitzWith K₁ K₂ g),
      StrictMono g ∧ g 0 = 0 ∧
      q = Metric.QuasiIsometryGroup.mk
        (Metric.SelfQuasiIsometry.ofBiLipschitzEquiv g.toEquiv hg) := by
  obtain ⟨K₁, K₂, g, hg, hg0, rfl⟩ := exists_biLipschitz_homeomorph_rep_real q
  exact ⟨K₁, K₂, g, hg, (mem_orientationPreservingQI_of_biLipschitz_homeomorph hg).mp hq, hg0, rfl⟩

/-- The reflection class $t = [x \mapsto -x]$ has orientation sign $-1$. -/
@[simp]
theorem orientationSignQI_realNeg : orientationSignQI Metric.QuasiIsometryGroup.realNeg = -1 := by
  classical
  rw [Metric.QuasiIsometryGroup.realNeg_def, Metric.QuasiIsometryGroup.ofIsometryEquivHom_apply,
    orientationSignQI_mk]
  have hnt : ¬ Filter.Tendsto (Metric.SelfQuasiIsometry.ofIsometryEquiv
      Metric.QuasiIsometryGroup.realNegIsometryEquiv) Filter.atTop Filter.atTop := fun htop ↦
    not_tendsto_atTop_and_atBot htop Filter.tendsto_neg_atTop_atBot
  split_ifs with h
  · exact False.elim (hnt h)
  · rfl

/-- The reflection class $t = [x \mapsto -x]$ does not belong to `orientationPreservingQI`. -/
theorem realNeg_notMem_orientationPreservingQI :
    Metric.QuasiIsometryGroup.realNeg ∉ orientationPreservingQI := by
  rw [orientationPreservingQI_def, MonoidHom.mem_ker, orientationSignQI_realNeg]; decide

/-- The reflection class $t = [x \mapsto -x]$ is an involution: $t^2 = 1$. -/
@[simp]
theorem realNeg_sq_eq_one : Metric.QuasiIsometryGroup.realNeg ^ 2 = 1 := by
  rw [sq, Metric.QuasiIsometryGroup.realNeg_def, Metric.QuasiIsometryGroup.ofIsometryEquivHom_apply,
    Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_eq_one_iff]
  exact ⟨0, fun x ↦ by simp⟩

/-- The inverse of `Metric.QuasiIsometryGroup.realNeg` is itself. -/
@[simp]
theorem realNeg_inv_eq :
    Metric.QuasiIsometryGroup.realNeg⁻¹ = Metric.QuasiIsometryGroup.realNeg := by
  rw [inv_eq_iff_mul_eq_one, ← sq, realNeg_sq_eq_one]

/-- Every element $q \in \mathrm{QI}(\mathbb{R})$ satisfies $q \in \mathrm{QI}^+(\mathbb{R})$ or
$q \cdot t \in \mathrm{QI}^+(\mathbb{R})$. -/
theorem mem_or_mul_realNeg_mem_orientationPreservingQI (q : Metric.QuasiIsometryGroup ℝ) :
    q ∈ orientationPreservingQI ∨
      q * Metric.QuasiIsometryGroup.realNeg ∈ orientationPreservingQI := by
  rcases Int.units_eq_one_or (orientationSignQI q) with h | h
  · left; rwa [orientationPreservingQI_def, MonoidHom.mem_ker]
  · right
    rw [orientationPreservingQI_def, MonoidHom.mem_ker, map_mul, h, orientationSignQI_realNeg]
    decide

end OrientationSign

/-! ### Half-Line Embeddings and Semidirect Product Structure -/

section HalfLineAndSemidirect

/-- Isometric equivalence $x \mapsto -x$ between $[0, \infty)$ and $(-\infty, 0]$. -/
def posToNegIsometry : Set.Ici (0 : ℝ) ≃ᵢ Set.Iic (0 : ℝ) where
  toFun x := ⟨-x.1, neg_nonpos.mpr x.2⟩
  invFun y := ⟨-y.1, neg_nonneg.mpr y.2⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv y := Subtype.ext (neg_neg y.1)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [Subtype.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]

/-- Pointwise evaluation of `posToNegIsometry`. -/
@[simp, grind =]
theorem posToNegIsometry_apply (x : Set.Ici (0 : ℝ)) : (posToNegIsometry x : ℝ) = -x.1 := rfl

/-- Pointwise evaluation of `posToNegIsometry.symm`. -/
@[simp, grind =]
theorem posToNegIsometry_symm_apply (y : Set.Iic (0 : ℝ)) :
    (posToNegIsometry.symm y : ℝ) = -y.1 := rfl

/-- Conjugation by the reflection $x \mapsto -x$ induces a group isomorphism
$\mathrm{QI}([0, \infty)) \simeq^* \mathrm{QI}((-\infty, 0])$. -/
noncomputable def posHalfLineMulEquivNegHalfLine :
    Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ≃*
      Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ)) :=
  Metric.QuasiIsometryGroup.mulEquivOfQuasiInverse
    posToNegIsometry.isQuasiIsometry posToNegIsometry.symm.isQuasiIsometry
    ⟨0, fun y ↦ by simp⟩ ⟨0, fun x ↦ by simp⟩

private lemma extPosFun_isQuasiIsometry (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) :
    ∃ L C : ℝ, Metric.IsQuasiIsometry L C
      (fun x : ℝ ↦ if 0 ≤ x then (f ⟨max x 0, le_max_right x 0⟩ : ℝ) else x) := by
  obtain ⟨L, C, hf⟩ := f.isQuasiIsometry
  let D : ℝ := (f ⟨0, le_rfl⟩ : ℝ); have hD : 0 ≤ D := (f ⟨0, le_rfl⟩).2
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then (f ⟨max x 0, le_max_right x 0⟩ : ℝ) else x
  have hg_pos : ∀ {u : ℝ} (hu : 0 ≤ u), g u = (f ⟨u, Set.mem_Ici.mpr hu⟩ : ℝ) := fun hu ↦ by
    dsimp only [g]; split_ifs
    exact congrArg (fun z : Set.Ici (0 : ℝ) ↦ (f z : ℝ)) (Subtype.ext (max_eq_left hu))
  have hg_neg : ∀ {u : ℝ}, ¬ 0 ≤ u → g u = u := fun hu ↦ by dsimp only [g]; split_ifs; rfl
  refine ⟨L, C + D, ⟨⟨hf.1.one_le, add_nonneg hf.1.nonneg hD, fun x y ↦ ?_⟩, fun y ↦ ?_⟩⟩
  · change L⁻¹ * dist x y - (C + D) ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ L * dist x y + (C + D)
    have hcase : ∀ {u v : ℝ}, u < 0 → 0 ≤ v →
        L⁻¹ * dist u v - (C + D) ≤ dist (g u) (g v) ∧
          dist (g u) (g v) ≤ L * dist u v + (C + D) := by
      intro u v hu hv; rw [hg_pos hv, hg_neg (not_le.mpr hu)]
      set fv : ℝ := (f ⟨v, Set.mem_Ici.mpr hv⟩ : ℝ); have hfv : 0 ≤ fv := (f _).2
      rw [dist_comm u v, Real.dist_eq, abs_of_nonneg (by linarith),
        dist_comm u fv, Real.dist_eq, abs_of_nonneg (by linarith)]
      have hhi : |fv - D| ≤ L * v + C := by
        have hd := hf.1.dist_le ⟨v, Set.mem_Ici.mpr hv⟩ ⟨0, le_rfl⟩
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero,
          abs_of_nonneg hv] at hd; exact hd
      have hlo : L⁻¹ * v - C ≤ |fv - D| := by
        have hd := hf.1.le_dist ⟨v, Set.mem_Ici.mpr hv⟩ ⟨0, le_rfl⟩
        rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero,
          abs_of_nonneg hv] at hd; exact hd
      have h1 : fv ≤ |fv - D| + D := by
        simpa only [sub_add_cancel, abs_of_nonneg hfv, abs_of_nonneg hD] using abs_add_le (fv - D) D
      have h2 : |fv - D| ≤ fv + D := (le_total D fv).elim
        (fun h ↦ by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith)
        (fun h ↦ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; linarith)
      have h3 := le_mul_of_one_le_left (by linarith : 0 ≤ -u) hf.1.one_le
      have h4 := mul_le_of_le_one_left (by linarith : 0 ≤ -u) (inv_le_one_of_one_le₀ hf.1.one_le)
      have h5 : L⁻¹ * (v - u) = L⁻¹ * v + L⁻¹ * (-u) := by ring
      have h6 : L * (v - u) = L * v + L * (-u) := by ring
      constructor <;> linarith
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · rw [hg_pos hx, hg_pos hy]
      have hlo := hf.1.le_dist ⟨x, Set.mem_Ici.mpr hx⟩ ⟨y, Set.mem_Ici.mpr hy⟩
      have hhi := hf.1.dist_le ⟨x, Set.mem_Ici.mpr hx⟩ ⟨y, Set.mem_Ici.mpr hy⟩
      change L⁻¹ * dist x y - C ≤ dist (f ⟨x, Set.mem_Ici.mpr hx⟩ : ℝ)
        (f ⟨y, Set.mem_Ici.mpr hy⟩ : ℝ) at hlo
      change dist (f ⟨x, Set.mem_Ici.mpr hx⟩ : ℝ) (f ⟨y, Set.mem_Ici.mpr hy⟩ : ℝ) ≤
        L * dist x y + C at hhi
      exact ⟨by linarith, by linarith⟩
    · rw [dist_comm x y, dist_comm (g x) (g y)]; exact hcase (not_le.mp hy) hx
    · exact hcase (not_le.mp hx) hy
    · rw [hg_neg hx, hg_neg hy]
      have h1 := mul_le_of_le_one_left (dist_nonneg (x := x) (y := y))
        (inv_le_one_of_one_le₀ hf.1.one_le)
      have h2 := le_mul_of_one_le_left (dist_nonneg (x := x) (y := y)) hf.1.one_le
      exact ⟨by linarith [hf.1.nonneg, hD], by linarith [hf.1.nonneg, hD]⟩
  · change ∃ x, dist (g x) y ≤ C + D; by_cases hy : 0 ≤ y
    · obtain ⟨x, hx⟩ := hf.exists_dist_le ⟨y, Set.mem_Ici.mpr hy⟩
      refine ⟨x.1, ?_⟩; rw [hg_pos (Set.mem_Ici.mp x.2)]
      change dist (f x : ℝ) y ≤ C at hx; linarith
    · refine ⟨y, ?_⟩; rw [hg_neg hy, dist_self]; linarith [hf.1.nonneg]

/-- Extends a self-quasi-isometry $f$ of $[0, \infty)$ to a self-quasi-isometry of $\mathbb{R}$
by the identity on $(-\infty, 0)$. -/
noncomputable def extPosSelf (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) :
    Metric.SelfQuasiIsometry ℝ :=
  ⟨fun x ↦ if 0 ≤ x then (f ⟨max x 0, le_max_right x 0⟩ : ℝ) else x,
    by exact extPosFun_isQuasiIsometry f⟩

/-- Pointwise evaluation of `extPosSelf`. -/
@[simp, grind =]
theorem extPosSelf_apply (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) (x : ℝ) :
    extPosSelf f x = if 0 ≤ x then (f ⟨max x 0, le_max_right x 0⟩ : ℝ) else x := rfl

private lemma extPosSelf_apply_nonneg (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)))
    {x : ℝ} (hx : 0 ≤ x) : extPosSelf f x = (f ⟨x, Set.mem_Ici.mpr hx⟩ : ℝ) := by
  rw [extPosSelf_apply]; split_ifs
  exact congrArg (fun z : Set.Ici (0 : ℝ) ↦ (f z : ℝ)) (Subtype.ext (max_eq_left hx))

private lemma extPosSelf_apply_neg (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ)))
    {x : ℝ} (hx : x < 0) : extPosSelf f x = x := by simp [extPosSelf_apply, not_le.mpr hx]

private lemma extNegFun_eq_conj (f : Metric.SelfQuasiIsometry (Set.Iic (0 : ℝ))) :
    (fun x : ℝ ↦ if x ≤ 0 then (f ⟨min x 0, min_le_right x 0⟩ : ℝ) else x) =
      Metric.QuasiIsometryGroup.conjSelfQuasiIsometry
        Metric.QuasiIsometryGroup.realNegIsometryEquiv.isQuasiIsometry
        Metric.QuasiIsometryGroup.realNegIsometryEquiv.isQuasiIsometry
        (extPosSelf (Metric.QuasiIsometryGroup.conjSelfQuasiIsometry
          posToNegIsometry.symm.isQuasiIsometry posToNegIsometry.isQuasiIsometry f)) := by
  ext x; simp only [Metric.QuasiIsometryGroup.conjSelfQuasiIsometry_apply,
    Metric.QuasiIsometryGroup.realNegIsometryEquiv_apply, extPosSelf_apply]
  split_ifs with hx1 hx2 hx2
  · simp [show posToNegIsometry ⟨max (-x) 0, le_max_right _ _⟩ = ⟨min x 0, min_le_right _ _⟩ by
      ext; simp [max_eq_left hx2, min_eq_left hx1]]
  · exfalso; linarith
  · exfalso; linarith
  · ring

private lemma extNegFun_isQuasiIsometry (f : Metric.SelfQuasiIsometry (Set.Iic (0 : ℝ))) :
    ∃ L C : ℝ, Metric.IsQuasiIsometry L C
      (fun x : ℝ ↦ if x ≤ 0 then (f ⟨min x 0, min_le_right x 0⟩ : ℝ) else x) := by
  rw [extNegFun_eq_conj f]
  exact (Metric.QuasiIsometryGroup.conjSelfQuasiIsometry
    Metric.QuasiIsometryGroup.realNegIsometryEquiv.isQuasiIsometry
    Metric.QuasiIsometryGroup.realNegIsometryEquiv.isQuasiIsometry
    (extPosSelf (Metric.QuasiIsometryGroup.conjSelfQuasiIsometry
      posToNegIsometry.symm.isQuasiIsometry posToNegIsometry.isQuasiIsometry f))).isQuasiIsometry

/-- Extends a self-quasi-isometry $f$ of $(-\infty, 0]$ to a self-quasi-isometry of $\mathbb{R}$
by the identity on $(0, \infty)$. -/
noncomputable def extNegSelf (f : Metric.SelfQuasiIsometry (Set.Iic (0 : ℝ))) :
    Metric.SelfQuasiIsometry ℝ :=
  ⟨fun x ↦ if x ≤ 0 then (f ⟨min x 0, min_le_right x 0⟩ : ℝ) else x,
    by exact extNegFun_isQuasiIsometry f⟩

/-- Pointwise evaluation of `extNegSelf`. -/
@[simp, grind =]
theorem extNegSelf_apply (f : Metric.SelfQuasiIsometry (Set.Iic (0 : ℝ))) (x : ℝ) :
    extNegSelf f x = if x ≤ 0 then (f ⟨min x 0, min_le_right x 0⟩ : ℝ) else x := rfl

private lemma extNegSelf_apply_nonpos (f : Metric.SelfQuasiIsometry (Set.Iic (0 : ℝ)))
    {x : ℝ} (hx : x ≤ 0) : extNegSelf f x = (f ⟨x, Set.mem_Iic.mpr hx⟩ : ℝ) := by
  rw [extNegSelf_apply]; split_ifs
  exact congrArg (fun z : Set.Iic (0 : ℝ) ↦ (f z : ℝ)) (Subtype.ext (min_eq_left hx))

private lemma extNegSelf_apply_pos (f : Metric.SelfQuasiIsometry (Set.Iic (0 : ℝ)))
    {x : ℝ} (hx : 0 < x) : extNegSelf f x = x := by simp [extNegSelf_apply, not_le.mpr hx]

/-- Canonical embedding $\mathrm{QI}([0, \infty)) \to^* \mathrm{QI}(\mathbb{R})$ extending
each quasi-isometry of $[0, \infty)$ by the identity on $(-\infty, 0)$. -/
noncomputable def extPosHom :
    Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) →* Metric.QuasiIsometryGroup ℝ where
  toFun := Quotient.lift (fun f ↦ Metric.QuasiIsometryGroup.mk (extPosSelf f)) fun f₁ f₂ h ↦ by
    obtain ⟨B, hB0, hB⟩ := Metric.boundedDist_iff_exists_nonneg.mp h
    refine Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨B, fun x ↦ ?_⟩
    by_cases hx : 0 ≤ x
    · rw [extPosSelf_apply_nonneg f₁ hx, extPosSelf_apply_nonneg f₂ hx]; exact hB ⟨x, hx⟩
    · rw [extPosSelf_apply_neg f₁ (not_le.mp hx), extPosSelf_apply_neg f₂ (not_le.mp hx),
        dist_self]; exact hB0
  map_one' := Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨0, fun x ↦ by
    by_cases hx : 0 ≤ x
    · simp [extPosSelf_apply_nonneg _ hx]
    · simp [extPosSelf_apply_neg _ (not_le.mp hx)]⟩
  map_mul' a b := Metric.QuasiIsometryGroup.ind (fun f₁ ↦
    Metric.QuasiIsometryGroup.ind (fun f₂ ↦ Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨0, fun x ↦ by
      by_cases hx : 0 ≤ x
      · simp [Metric.SelfQuasiIsometry.comp_apply, extPosSelf_apply_nonneg _ hx,
          extPosSelf_apply_nonneg _ (f₂ ⟨x, hx⟩).2]
      · simp [Metric.SelfQuasiIsometry.comp_apply, extPosSelf_apply_neg _ (not_le.mp hx)]⟩) b) a

/-- Action of `extPosHom` on representatives. -/
@[simp, grind =]
theorem extPosHom_mk (f : Metric.SelfQuasiIsometry (Set.Ici (0 : ℝ))) :
    extPosHom (Metric.QuasiIsometryGroup.mk f) = Metric.QuasiIsometryGroup.mk (extPosSelf f) := rfl

/-- Canonical embedding $\mathrm{QI}((-\infty, 0]) \to^* \mathrm{QI}(\mathbb{R})$ extending
each quasi-isometry of $(-\infty, 0]$ by the identity on $(0, \infty)$. -/
noncomputable def extNegHom :
    Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ)) →* Metric.QuasiIsometryGroup ℝ where
  toFun := Quotient.lift (fun f ↦ Metric.QuasiIsometryGroup.mk (extNegSelf f)) fun f₁ f₂ h ↦ by
    obtain ⟨B, hB0, hB⟩ := Metric.boundedDist_iff_exists_nonneg.mp h
    refine Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨B, fun x ↦ ?_⟩
    by_cases hx : x ≤ 0
    · rw [extNegSelf_apply_nonpos f₁ hx, extNegSelf_apply_nonpos f₂ hx]; exact hB ⟨x, hx⟩
    · rw [extNegSelf_apply_pos f₁ (not_le.mp hx), extNegSelf_apply_pos f₂ (not_le.mp hx),
        dist_self]; exact hB0
  map_one' := Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨0, fun x ↦ by
    by_cases hx : x ≤ 0
    · simp [extNegSelf_apply_nonpos _ hx]
    · simp [extNegSelf_apply_pos _ (not_le.mp hx)]⟩
  map_mul' a b := Metric.QuasiIsometryGroup.ind (fun f₁ ↦
    Metric.QuasiIsometryGroup.ind (fun f₂ ↦ Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨0, fun x ↦ by
      by_cases hx : x ≤ 0
      · simp [Metric.SelfQuasiIsometry.comp_apply, extNegSelf_apply_nonpos _ hx,
          extNegSelf_apply_nonpos _ (f₂ ⟨x, hx⟩).2]
      · simp [Metric.SelfQuasiIsometry.comp_apply, extNegSelf_apply_pos _ (not_le.mp hx)]⟩) b) a

/-- Action of `extNegHom` on representatives. -/
@[simp, grind =]
theorem extNegHom_mk (f : Metric.SelfQuasiIsometry (Set.Iic (0 : ℝ))) :
    extNegHom (Metric.QuasiIsometryGroup.mk f) = Metric.QuasiIsometryGroup.mk (extNegSelf f) := rfl

/-- `extPosHom` is injective. -/
theorem injective_extPosHom : Function.Injective extPosHom := by
  intro a b; refine Metric.QuasiIsometryGroup.ind (fun f₁ ↦
    Metric.QuasiIsometryGroup.ind (fun f₂ hab ↦ ?_) b) a
  obtain ⟨B, hB⟩ := Metric.QuasiIsometryGroup.mk_eq_iff.mp hab
  refine Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨B, fun x ↦ ?_⟩
  have hx := hB x.1
  rwa [extPosSelf_apply_nonneg f₁ (Set.mem_Ici.mp x.2),
    extPosSelf_apply_nonneg f₂ (Set.mem_Ici.mp x.2)] at hx

/-- `extNegHom` is injective. -/
theorem injective_extNegHom : Function.Injective extNegHom := by
  intro a b; refine Metric.QuasiIsometryGroup.ind (fun f₁ ↦
    Metric.QuasiIsometryGroup.ind (fun f₂ hab ↦ ?_) b) a
  obtain ⟨B, hB⟩ := Metric.QuasiIsometryGroup.mk_eq_iff.mp hab
  refine Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨B, fun x ↦ ?_⟩
  have hx := hB x.1
  rwa [extNegSelf_apply_nonpos f₁ (Set.mem_Iic.mp x.2),
    extNegSelf_apply_nonpos f₂ (Set.mem_Iic.mp x.2)] at hx

/-- The image of `extPosHom` lies in `orientationPreservingQI`. -/
theorem extPosHom_mem_orientationPreservingQI
    (a : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) :
    extPosHom a ∈ orientationPreservingQI := by
  refine Metric.QuasiIsometryGroup.ind (fun f ↦ ?_) a
  rw [extPosHom_mk, mem_orientationPreservingQI_mk_iff, Filter.tendsto_atTop_atTop]
  obtain ⟨L, C, hf⟩ := f.isQuasiIsometry
  intro M; let D : ℝ := (f ⟨0, le_rfl⟩ : ℝ); have hD : 0 ≤ D := (f ⟨0, le_rfl⟩).2
  refine ⟨max 0 (L * (M + C + D)), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (le_max_left _ _).trans hx; rw [extPosSelf_apply_nonneg f hx0]
  have hlo : L⁻¹ * x - C ≤ |(f ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - D| := by
    have hd := hf.1.le_dist ⟨x, Set.mem_Ici.mpr hx0⟩ ⟨0, le_rfl⟩
    rw [Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg hx0] at hd; exact hd
  have hfx : 0 ≤ (f ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) := (f _).2
  have habs : |(f ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) - D| ≤ (f ⟨x, Set.mem_Ici.mpr hx0⟩ : ℝ) + D :=
    (le_total D _).elim (fun h ↦ by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith)
      (fun h ↦ by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; linarith)
  have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) (inv_nonneg.mpr hf.1.pos.le)
  have heq : L⁻¹ * (L * (M + C + D)) - C = M + D := by have := hf.1.pos; field_simp; ring
  linarith

/-- The image of `extNegHom` lies in `orientationPreservingQI`. -/
theorem extNegHom_mem_orientationPreservingQI
    (b : Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :
    extNegHom b ∈ orientationPreservingQI := by
  refine Metric.QuasiIsometryGroup.ind (fun f ↦ ?_) b
  rw [extNegHom_mk, mem_orientationPreservingQI_mk_iff, Filter.tendsto_atTop_atTop]
  intro M; refine ⟨max 1 M, fun x hx ↦ ?_⟩
  rw [extNegSelf_apply_pos f (by linarith [le_max_left (1 : ℝ) M])]
  exact (le_max_right (1 : ℝ) M).trans hx

/-- Membership of `extPosHom a * extNegHom b` in `orientationPreservingQI`. -/
theorem extPosHom_mul_extNegHom_mem_orientationPreservingQI
    (a : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)))
    (b : Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :
    extPosHom a * extNegHom b ∈ orientationPreservingQI :=
  orientationPreservingQI.mul_mem
    (extPosHom_mem_orientationPreservingQI a) (extNegHom_mem_orientationPreservingQI b)

/-- Conjugating `extPosHom a` by the reflection $t = [x \mapsto -x]$ yields
`extNegHom (posHalfLineMulEquivNegHalfLine a)`. -/
theorem realNeg_mul_extPosHom_mul_realNeg_inv
    (a : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ))) :
    Metric.QuasiIsometryGroup.realNeg * extPosHom a * Metric.QuasiIsometryGroup.realNeg⁻¹ =
      extNegHom (posHalfLineMulEquivNegHalfLine a) := by
  refine Metric.QuasiIsometryGroup.ind (fun f ↦ ?_) a
  rw [realNeg_inv_eq, extPosHom_mk,
    show posHalfLineMulEquivNegHalfLine (Metric.QuasiIsometryGroup.mk f) =
      Metric.QuasiIsometryGroup.mk (Metric.QuasiIsometryGroup.conjSelfQuasiIsometry
        posToNegIsometry.isQuasiIsometry posToNegIsometry.symm.isQuasiIsometry f) from rfl,
    extNegHom_mk, Metric.QuasiIsometryGroup.realNeg_def,
    Metric.QuasiIsometryGroup.ofIsometryEquivHom_apply, Metric.QuasiIsometryGroup.mk_mul_mk,
    Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_eq_iff]
  refine ⟨0, fun x ↦ ?_⟩
  simp only [Metric.SelfQuasiIsometry.comp_apply, Metric.SelfQuasiIsometry.ofIsometryEquiv_apply,
    Metric.QuasiIsometryGroup.realNegIsometryEquiv_apply]
  by_cases hx : x ≤ 0
  · rw [extPosSelf_apply_nonneg _ (neg_nonneg.mpr hx), extNegSelf_apply_nonpos _ hx,
      Metric.QuasiIsometryGroup.conjSelfQuasiIsometry_apply,
      show (⟨-x, Set.mem_Ici.mpr (neg_nonneg.mpr hx)⟩ : Set.Ici (0 : ℝ)) =
        posToNegIsometry.symm ⟨x, Set.mem_Iic.mpr hx⟩ from Subtype.ext rfl,
      posToNegIsometry_apply, dist_self]
  · have hxp : 0 < x := not_le.mp hx
    rw [extPosSelf_apply_neg _ (neg_lt_zero.mpr hxp), extNegSelf_apply_pos _ hxp, neg_neg,
      dist_self]

/-- Conjugating `extNegHom b` by the reflection $t = [x \mapsto -x]$ yields
`extPosHom (posHalfLineMulEquivNegHalfLine.symm b)`. -/
theorem realNeg_mul_extNegHom_mul_realNeg_inv
    (b : Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :
    Metric.QuasiIsometryGroup.realNeg * extNegHom b * Metric.QuasiIsometryGroup.realNeg⁻¹ =
      extPosHom (posHalfLineMulEquivNegHalfLine.symm b) := by
  have h := realNeg_mul_extPosHom_mul_realNeg_inv (posHalfLineMulEquivNegHalfLine.symm b)
  rw [posHalfLineMulEquivNegHalfLine.apply_symm_apply] at h; rw [← h, realNeg_inv_eq]
  simp only [mul_assoc]
  rw [← sq, realNeg_sq_eq_one, mul_one, ← mul_assoc Metric.QuasiIsometryGroup.realNeg, ← sq,
    realNeg_sq_eq_one, one_mul]

private lemma exists_strictMono_biLipschitz_homeomorph_rep_neg
    (q : Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :
    ∃ (K₁ K₂ : ℝ≥0) (g : Set.Iic (0 : ℝ) ≃ₜ Set.Iic (0 : ℝ)) (hg : BiLipschitzWith K₁ K₂ g),
      StrictMono g ∧ g ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ ∧
      q = Metric.QuasiIsometryGroup.mk (SelfQuasiIsometry.ofBiLipschitzHomeomorph g hg) := by
  obtain ⟨K₁, K₂, g, hg, hg_mono, hg0, hq⟩ :=
    exists_strictMono_biLipschitz_homeomorph_rep_pos (posHalfLineMulEquivNegHalfLine.symm q)
  let g' : Set.Iic (0 : ℝ) ≃ₜ Set.Iic (0 : ℝ) :=
    posToNegIsometry.symm.toHomeomorph.trans (g.trans posToNegIsometry.toHomeomorph)
  have hg'_bilip : BiLipschitzWith K₁ K₂ g' := by
    change BiLipschitzWith K₁ K₂ (posToNegIsometry ∘ g ∘ posToNegIsometry.symm)
    simpa only [one_mul, mul_one] using posToNegIsometry.isometry.biLipschitzWith.comp
      (hg.comp posToNegIsometry.symm.isometry.biLipschitzWith)
  have hg'_mono : StrictMono g' := fun x y hxy ↦ Subtype.coe_lt_coe.mp (neg_lt_neg
    (Subtype.coe_lt_coe.mpr (hg_mono (Subtype.coe_lt_coe.mp (neg_lt_neg
      (Subtype.coe_lt_coe.mpr hxy))))))
  have hg'0 : g' ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ := by
    ext; simp [g', show posToNegIsometry.symm ⟨0, le_rfl⟩ = ⟨0, le_rfl⟩ from Subtype.ext neg_zero,
      hg0]
  refine ⟨K₁, K₂, g', hg'_bilip, hg'_mono, hg'0, ?_⟩
  have hq' := congrArg posHalfLineMulEquivNegHalfLine hq
  rw [posHalfLineMulEquivNegHalfLine.apply_symm_apply] at hq'; rw [hq']
  exact Metric.QuasiIsometryGroup.mk_eq_iff.mpr ⟨0, fun x ↦ by simp [g']⟩

/-- The images of `extPosHom` and `extNegHom` commute elementwise in $\mathrm{QI}(\mathbb{R})$. -/
theorem commute_extPosHom_extNegHom
    (a : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)))
    (b : Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :
    extPosHom a * extNegHom b = extNegHom b * extPosHom a := by
  obtain ⟨_, _, g₁, hg₁, hmono₁, hg₁0, rfl⟩ := exists_strictMono_biLipschitz_homeomorph_rep_pos a
  obtain ⟨_, _, g₂, hg₂, hmono₂, hg₂0, rfl⟩ := exists_strictMono_biLipschitz_homeomorph_rep_neg b
  rw [extPosHom_mk, extNegHom_mk, Metric.QuasiIsometryGroup.mk_mul_mk,
    Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_eq_iff]
  refine ⟨0, fun x ↦ ?_⟩; rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
  · have hg2_lt : (g₂ ⟨x, Set.mem_Iic.mpr hxlt.le⟩ : ℝ) < 0 := by
      simpa only [hg₂0] using Subtype.coe_lt_coe.mpr (hmono₂ (show (⟨x, Set.mem_Iic.mpr hxlt.le⟩ :
        Set.Iic (0 : ℝ)) < ⟨0, le_rfl⟩ from hxlt))
    rw [Metric.SelfQuasiIsometry.comp_apply, Metric.SelfQuasiIsometry.comp_apply,
      extNegSelf_apply_nonpos _ hxlt.le, SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
      extPosSelf_apply_neg _ hg2_lt, extPosSelf_apply_neg _ hxlt,
      extNegSelf_apply_nonpos _ hxlt.le, SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply, dist_self]
  · have h0pos : extPosSelf (SelfQuasiIsometry.ofBiLipschitzHomeomorph g₁ hg₁) 0 = 0 := by
      rw [extPosSelf_apply_nonneg _ le_rfl, SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
        show (⟨0, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici (0 : ℝ)) = ⟨0, le_rfl⟩ from rfl, hg₁0]
    have h0neg : extNegSelf (SelfQuasiIsometry.ofBiLipschitzHomeomorph g₂ hg₂) 0 = 0 := by
      rw [extNegSelf_apply_nonpos _ le_rfl, SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
        show (⟨0, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic (0 : ℝ)) = ⟨0, le_rfl⟩ from rfl, hg₂0]
    rw [Metric.SelfQuasiIsometry.comp_apply, Metric.SelfQuasiIsometry.comp_apply,
      h0neg, h0pos, h0neg, dist_self]
  · have hg1_gt : 0 < (g₁ ⟨x, Set.mem_Ici.mpr hxgt.le⟩ : ℝ) := by
      simpa only [hg₁0] using Subtype.coe_lt_coe.mpr (hmono₁ (show (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) <
        ⟨x, Set.mem_Ici.mpr hxgt.le⟩ from hxgt))
    rw [Metric.SelfQuasiIsometry.comp_apply, Metric.SelfQuasiIsometry.comp_apply,
      extNegSelf_apply_pos _ hxgt, extPosSelf_apply_nonneg _ hxgt.le,
      SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply, extNegSelf_apply_pos _ hg1_gt, dist_self]

private lemma prodToOrientationPreservingQI_bijective :
    Function.Bijective
      (fun p : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ×
          Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ)) ↦
        (⟨extPosHom p.1 * extNegHom p.2,
          extPosHom_mul_extNegHom_mem_orientationPreservingQI p.1 p.2⟩ :
          orientationPreservingQI)) := by
  constructor
  · intro p q hpq
    have hcoe : extPosHom p.1 * extNegHom p.2 = extPosHom q.1 * extNegHom q.2 :=
      congrArg Subtype.val hpq
    obtain ⟨_, _, g₁, hg₁, _, hg₁0, hp1⟩ := exists_strictMono_biLipschitz_homeomorph_rep_pos p.1
    obtain ⟨_, _, g₂, hg₂, hmono₂, hg₂0, hp2⟩ :=
      exists_strictMono_biLipschitz_homeomorph_rep_neg p.2
    obtain ⟨_, _, h₁, hh₁, _, hh₁0, hq1⟩ := exists_strictMono_biLipschitz_homeomorph_rep_pos q.1
    obtain ⟨_, _, h₂, hh₂, hmonoh₂, hh₂0, hq2⟩ :=
      exists_strictMono_biLipschitz_homeomorph_rep_neg q.2
    rw [hp1, hp2, hq1, hq2, extPosHom_mk, extNegHom_mk, extPosHom_mk, extNegHom_mk,
      Metric.QuasiIsometryGroup.mk_mul_mk, Metric.QuasiIsometryGroup.mk_mul_mk,
      Metric.QuasiIsometryGroup.mk_eq_iff] at hcoe
    obtain ⟨B, hB⟩ := hcoe
    have h1 : p.1 = q.1 := by
      rw [hp1, hq1, Metric.QuasiIsometryGroup.mk_eq_iff]; refine ⟨B, fun x ↦ ?_⟩
      rcases eq_or_lt_of_le (Set.mem_Ici.mp x.2) with hx0 | hxpos
      · rw [show x = ⟨0, le_rfl⟩ from Subtype.ext hx0.symm,
          SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
          SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply, hg₁0, hh₁0, dist_self]
        exact dist_nonneg.trans (hB 0)
      · have hx := hB x.1
        rw [Metric.SelfQuasiIsometry.comp_apply, Metric.SelfQuasiIsometry.comp_apply,
          extNegSelf_apply_pos _ hxpos, extNegSelf_apply_pos _ hxpos,
          extPosSelf_apply_nonneg _ hxpos.le, extPosSelf_apply_nonneg _ hxpos.le,
          SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
          SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
          show (⟨x.1, Set.mem_Ici.mpr hxpos.le⟩ : Set.Ici (0 : ℝ)) = x from Subtype.ext rfl] at hx
        exact hx
    have h2 : p.2 = q.2 := by
      rw [hp2, hq2, Metric.QuasiIsometryGroup.mk_eq_iff]; refine ⟨B, fun x ↦ ?_⟩
      rcases eq_or_lt_of_le (Set.mem_Iic.mp x.2) with hx0 | hxneg
      · rw [show x = ⟨0, le_rfl⟩ from Subtype.ext hx0,
          SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
          SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply, hg₂0, hh₂0, dist_self]
        exact dist_nonneg.trans (hB 0)
      · have hx := hB x.1
        have hg2_lt : (g₂ x : ℝ) < 0 := by
          simpa only [hg₂0] using Subtype.coe_lt_coe.mpr (hmono₂ (show x < ⟨0, le_rfl⟩ from hxneg))
        have hh2_lt : (h₂ x : ℝ) < 0 := by
          simpa only [hh₂0] using Subtype.coe_lt_coe.mpr (hmonoh₂ (show x < ⟨0, le_rfl⟩ from hxneg))
        rw [Metric.SelfQuasiIsometry.comp_apply, Metric.SelfQuasiIsometry.comp_apply,
          extNegSelf_apply_nonpos _ (Set.mem_Iic.mp x.2),
          extNegSelf_apply_nonpos _ (Set.mem_Iic.mp x.2),
          SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
          SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
          show (⟨x.1, Set.mem_Iic.mpr (Set.mem_Iic.mp x.2)⟩ : Set.Iic (0 : ℝ)) = x from
            Subtype.ext rfl, extPosSelf_apply_neg _ hg2_lt, extPosSelf_apply_neg _ hh2_lt] at hx
        exact hx
    exact Prod.ext h1 h2
  · rintro ⟨q, hq⟩
    obtain ⟨K₁, K₂, g, hg, hg_mono, hg0, rfl⟩ :=
      exists_strictMono_biLipschitz_rep_of_mem_orientationPreservingQI hq
    obtain ⟨gpos, hgpos_val, _, hgpos, hgpos0⟩ := restrictIciHomeomorph_spec hg hg_mono hg0
    obtain ⟨gneg, hgneg_val, _, hgneg, hgneg0⟩ := restrictIicHomeomorph_spec hg hg_mono hg0
    let fpos := SelfQuasiIsometry.ofBiLipschitzHomeomorph gpos hgpos
    let fneg := SelfQuasiIsometry.ofBiLipschitzHomeomorph gneg hgneg
    refine ⟨(Metric.QuasiIsometryGroup.mk fpos, Metric.QuasiIsometryGroup.mk fneg), Subtype.ext ?_⟩
    dsimp only; rw [extPosHom_mk, extNegHom_mk, Metric.QuasiIsometryGroup.mk_mul_mk,
      Metric.QuasiIsometryGroup.mk_eq_iff]
    refine ⟨0, fun x ↦ ?_⟩; rw [Metric.SelfQuasiIsometry.comp_apply]
    rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
    · have hgx : g x < 0 := hg0 ▸ hg_mono hxlt
      rw [extNegSelf_apply_nonpos _ hxlt.le, SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply,
        hgneg_val, extPosSelf_apply_neg _ hgx]; simp [dist_self]
    · have hL0 : (extPosSelf fpos) ((extNegSelf fneg) 0) = 0 := by
        rw [extNegSelf_apply_nonpos _ le_rfl]; change (extPosSelf fpos) (gneg ⟨0, le_rfl⟩ : ℝ) = 0
        rw [hgneg0]; change (extPosSelf fpos) 0 = 0
        rw [extPosSelf_apply_nonneg _ le_rfl]; change (gpos ⟨0, le_rfl⟩ : ℝ) = 0; rw [hgpos0]
      rw [hL0]; simp [hg0]
    · rw [extNegSelf_apply_pos _ hxgt, extPosSelf_apply_nonneg _ hxgt.le,
        SelfQuasiIsometry.ofBiLipschitzHomeomorph_apply, hgpos_val]; simp [dist_self]

/-- Group isomorphism $\mathrm{QI}^+(\mathbb{R}) \simeq^* \mathrm{QI}([0, \infty)) \times
\mathrm{QI}((-\infty, 0])$. -/
noncomputable def orientationPreservingQIMulEquivProd :
    orientationPreservingQI ≃*
      (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ×
        Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :=
  (MulEquiv.ofBijective
    ({ toFun := fun p ↦ ⟨extPosHom p.1 * extNegHom p.2,
        extPosHom_mul_extNegHom_mem_orientationPreservingQI p.1 p.2⟩,
       map_one' := Subtype.ext (by simp),
       map_mul' := fun p q ↦ by
         ext; simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul, mul_assoc]
         rw [← mul_assoc (extPosHom q.1), commute_extPosHom_extNegHom q.1 p.2, mul_assoc] } :
      (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ×
          Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) →* orientationPreservingQI)
    (by exact prodToOrientationPreservingQI_bijective)).symm

/-- Inverse evaluation of `orientationPreservingQIMulEquivProd`. -/
@[simp, grind =]
theorem orientationPreservingQIMulEquivProd_symm_apply
    (p : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ×
      Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :
    (orientationPreservingQIMulEquivProd.symm p : Metric.QuasiIsometryGroup ℝ) =
      extPosHom p.1 * extNegHom p.2 := rfl

/-- Forward evaluation of `orientationPreservingQIMulEquivProd` on `extPosHom a * extNegHom b`. -/
@[simp, grind =]
theorem orientationPreservingQIMulEquivProd_apply_extPosHom_mul_extNegHom
    (a : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)))
    (b : Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :
    orientationPreservingQIMulEquivProd
        ⟨extPosHom a * extNegHom b, extPosHom_mul_extNegHom_mem_orientationPreservingQI a b⟩ =
      (a, b) :=
  orientationPreservingQIMulEquivProd.apply_symm_apply (a, b)

/-- Conjugation action of $\langle t \rangle \le \mathrm{QI}(\mathbb{R})$ on
$\mathrm{QI}([0, \infty)) \times \mathrm{QI}((-\infty, 0])$, obtained by transporting
`MulAut.conjNormal` on `orientationPreservingQI` along `orientationPreservingQIMulEquivProd`. -/
noncomputable def conjReflectionAut :
    Subgroup.zpowers Metric.QuasiIsometryGroup.realNeg →*
      MulAut (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ×
        Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :=
  (MulAut.congr orientationPreservingQIMulEquivProd).toMonoidHom.comp
    ((MulAut.conjNormal (H := orientationPreservingQI)).comp
      (Subgroup.zpowers Metric.QuasiIsometryGroup.realNeg).subtype)

/-- Evaluating `conjReflectionAut` at the generator $t = [x \mapsto -x]$ swaps the two half-line
factors via `posHalfLineMulEquivNegHalfLine`. -/
@[simp]
theorem conjReflectionAut_realNeg
    (a : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)))
    (b : Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :
    conjReflectionAut ⟨Metric.QuasiIsometryGroup.realNeg,
        Subgroup.mem_zpowers Metric.QuasiIsometryGroup.realNeg⟩ (a, b) =
      (posHalfLineMulEquivNegHalfLine.symm b, posHalfLineMulEquivNegHalfLine a) := by
  apply orientationPreservingQIMulEquivProd.symm.injective; ext1
  have hL : (orientationPreservingQIMulEquivProd.symm (conjReflectionAut
      ⟨Metric.QuasiIsometryGroup.realNeg, Subgroup.mem_zpowers _⟩ (a, b)) :
      Metric.QuasiIsometryGroup ℝ) = Metric.QuasiIsometryGroup.realNeg *
      (extPosHom a * extNegHom b) * Metric.QuasiIsometryGroup.realNeg⁻¹ := by
    simp [conjReflectionAut, MulAut.conjNormal_apply]
  rw [hL, orientationPreservingQIMulEquivProd_symm_apply, ← realNeg_mul_extPosHom_mul_realNeg_inv a,
    ← realNeg_mul_extNegHom_mul_realNeg_inv b, commute_extPosHom_extNegHom]; group

private lemma zpowers_realNeg_eq_one_or (k : Subgroup.zpowers Metric.QuasiIsometryGroup.realNeg) :
    (k : Metric.QuasiIsometryGroup ℝ) = 1 ∨
      (k : Metric.QuasiIsometryGroup ℝ) = Metric.QuasiIsometryGroup.realNeg := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp k.2; rw [← hm]
  suffices h : ∀ n : ℤ, Metric.QuasiIsometryGroup.realNeg ^ n = 1 ∨
      Metric.QuasiIsometryGroup.realNeg ^ n = Metric.QuasiIsometryGroup.realNeg from h m
  intro n; induction n using Int.induction_on with
  | zero => left; simp
  | succ i ih =>
    rw [zpow_add, zpow_one]
    exact ih.elim (fun h ↦ Or.inr (by rw [h, one_mul]))
      (fun h ↦ Or.inl (by rw [h, ← sq, realNeg_sq_eq_one]))
  | pred i ih =>
    rw [zpow_sub, zpow_one]
    exact ih.elim (fun h ↦ Or.inr (by rw [h, one_mul, realNeg_inv_eq]))
      (fun h ↦ Or.inl (by rw [h, mul_inv_cancel]))

/-- Complementarity decomposition: $\mathrm{QI}^+(\mathbb{R})$ and $\langle t \rangle$ are
complementary subgroups of $\mathrm{QI}(\mathbb{R})$. -/
theorem orientationPreservingQI_isComplement'_zpowers_realNeg :
    orientationPreservingQI.IsComplement' (Subgroup.zpowers Metric.QuasiIsometryGroup.realNeg) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]; constructor
  · rintro ⟨⟨q₁, hq₁⟩, k₁⟩ ⟨⟨q₂, hq₂⟩, k₂⟩ heq
    have heq' : q₁ * (k₁ : Metric.QuasiIsometryGroup ℝ) = q₂ * (k₂ : Metric.QuasiIsometryGroup ℝ) :=
      heq
    have hk_mem : (k₁ : Metric.QuasiIsometryGroup ℝ) * (k₂ : Metric.QuasiIsometryGroup ℝ)⁻¹ ∈
        orientationPreservingQI := by
      have h : q₁ * ((k₁ : Metric.QuasiIsometryGroup ℝ) * (k₂ : Metric.QuasiIsometryGroup ℝ)⁻¹) =
          q₂ := by rw [← mul_assoc, heq', mul_assoc, mul_inv_cancel, mul_one]
      rw [eq_inv_mul_iff_mul_eq.mpr h]
      exact orientationPreservingQI.mul_mem (orientationPreservingQI.inv_mem hq₁) hq₂
    have hk_eq : k₁ = k₂ := (zpowers_realNeg_eq_one_or (k₁ * k₂⁻¹)).elim
      (fun h1 ↦ mul_inv_eq_one.mp (Subtype.ext h1))
      (fun ht ↦ False.elim (realNeg_notMem_orientationPreservingQI (ht ▸ hk_mem)))
    subst hk_eq; exact Prod.ext (Subtype.ext (mul_right_cancel heq')) rfl
  · intro q; rcases mem_or_mul_realNeg_mem_orientationPreservingQI q with hq | hqt
    · exact ⟨⟨⟨q, hq⟩, 1⟩, by simp⟩
    · refine ⟨⟨⟨q * Metric.QuasiIsometryGroup.realNeg, hqt⟩,
        ⟨Metric.QuasiIsometryGroup.realNeg, Subgroup.mem_zpowers _⟩⟩, ?_⟩
      change q * Metric.QuasiIsometryGroup.realNeg * Metric.QuasiIsometryGroup.realNeg = q
      rw [mul_assoc, ← sq, realNeg_sq_eq_one, mul_one]

/-- Group isomorphism decomposing $\mathrm{QI}(\mathbb{R})$ as the semidirect product
$(\mathrm{QI}([0, \infty)) \times \mathrm{QI}((-\infty, 0])) \rtimes \langle t \rangle$, where
$t = [x \mapsto -x]$ acts by conjugation. -/
noncomputable def quasiIsometryGroupRealMulEquivSemidirect :
    Metric.QuasiIsometryGroup ℝ ≃*
      (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ×
          Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) ⋊[conjReflectionAut]
        Subgroup.zpowers Metric.QuasiIsometryGroup.realNeg :=
  let liftHom := SemidirectProduct.lift
    (orientationPreservingQI.subtype.comp orientationPreservingQIMulEquivProd.symm.toMonoidHom)
    (Subgroup.zpowers Metric.QuasiIsometryGroup.realNeg).subtype
    (fun g ↦ by ext ⟨a, b⟩; simp [conjReflectionAut])
  (MulEquiv.ofBijective liftHom ((Subgroup.isComplement_iff_bijective _ _).mp
    orientationPreservingQI_isComplement'_zpowers_realNeg |>.comp
      ((Equiv.prodCongr orientationPreservingQIMulEquivProd.symm.toEquiv
        (Equiv.refl _)).bijective.comp SemidirectProduct.equivProd.bijective))).symm

/-- Inverse evaluation of `quasiIsometryGroupRealMulEquivSemidirect`. -/
@[simp, grind =]
theorem quasiIsometryGroupRealMulEquivSemidirect_symm_apply
    (x : (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ×
        Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) ⋊[conjReflectionAut]
      Subgroup.zpowers Metric.QuasiIsometryGroup.realNeg) :
    quasiIsometryGroupRealMulEquivSemidirect.symm x =
      extPosHom x.left.1 * extNegHom x.left.2 * (x.right : Metric.QuasiIsometryGroup ℝ) := rfl

/-- Evaluation of `quasiIsometryGroupRealMulEquivSemidirect` on elements of
`orientationPreservingQI`. -/
@[simp]
theorem quasiIsometryGroupRealMulEquivSemidirect_extPos_mul_extNeg
    (a : Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)))
    (b : Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) :
    quasiIsometryGroupRealMulEquivSemidirect (extPosHom a * extNegHom b) =
      SemidirectProduct.inl (a, b) := by
  apply quasiIsometryGroupRealMulEquivSemidirect.symm.injective
  rw [MulEquiv.symm_apply_apply, quasiIsometryGroupRealMulEquivSemidirect_symm_apply]; simp

/-- Evaluation of `quasiIsometryGroupRealMulEquivSemidirect` on the reflection class
$t = [x \mapsto -x]$. -/
@[simp]
theorem quasiIsometryGroupRealMulEquivSemidirect_realNeg :
    quasiIsometryGroupRealMulEquivSemidirect Metric.QuasiIsometryGroup.realNeg =
      SemidirectProduct.inr ⟨Metric.QuasiIsometryGroup.realNeg, Subgroup.mem_zpowers _⟩ := by
  apply quasiIsometryGroupRealMulEquivSemidirect.symm.injective; simp

/-- The subgroups `extPosHom.range` and `extNegHom.range` generate `orientationPreservingQI`. -/
theorem extPosHom_range_sup_extNegHom_range :
    extPosHom.range ⊔ extNegHom.range = orientationPreservingQI := by
  refine le_antisymm (sup_le (by rintro _ ⟨a, rfl⟩; exact extPosHom_mem_orientationPreservingQI a)
    (by rintro _ ⟨b, rfl⟩; exact extNegHom_mem_orientationPreservingQI b)) fun q hq ↦ ?_
  obtain ⟨⟨a, b⟩, hab⟩ := orientationPreservingQIMulEquivProd.symm.surjective ⟨q, hq⟩
  rw [show q = extPosHom a * extNegHom b by
    simpa only [orientationPreservingQIMulEquivProd_symm_apply] using congrArg Subtype.val hab.symm]
  exact Subgroup.mul_mem _ (le_sup_left (a := extPosHom.range) (b := extNegHom.range) ⟨a, rfl⟩)
    (le_sup_right (a := extPosHom.range) (b := extNegHom.range) ⟨b, rfl⟩)

/-- The subgroups `extPosHom.range` and `extNegHom.range` intersect trivially. -/
theorem disjoint_extPosHom_range_extNegHom_range :
    Disjoint extPosHom.range extNegHom.range := by
  rw [Subgroup.disjoint_def]; rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have heq : orientationPreservingQIMulEquivProd.symm (a, 1) =
      orientationPreservingQIMulEquivProd.symm (1, b) := by ext1; simp [hb]
  have ha1 : a = 1 := congrArg Prod.fst (orientationPreservingQIMulEquivProd.symm.injective heq)
  rw [ha1, map_one]

/-- Semidirect and direct product decomposition of the quasi-isometry group of $\mathbb{R}$:
$\mathrm{QI}(\mathbb{R}) = \mathrm{QI}^+(\mathbb{R}) \rtimes \langle t \rangle$ via complementarity
with $\langle t \rangle$ ($t = [x \mapsto -x]$), $\mathrm{QI}^+(\mathbb{R}) \simeq^*
\mathrm{QI}([0, \infty)) \times \mathrm{QI}((-\infty, 0])$, $\mathrm{QI}(\mathbb{R}) \simeq^*
(\mathrm{QI}([0, \infty)) \times \mathrm{QI}((-\infty, 0])) \rtimes \langle t \rangle$,
$\mathrm{QI}([0, \infty)) \simeq^* \mathrm{QI}((-\infty, 0])$, and `extPosHom`, `extNegHom`
embed the half-line quasi-isometry groups into $\mathrm{QI}^+(\mathbb{R})$ as commuting
complementary subgroups. -/
theorem lemma_2_1 :
    orientationPreservingQI.IsComplement' (Subgroup.zpowers Metric.QuasiIsometryGroup.realNeg) ∧
      Nonempty (orientationPreservingQI ≃*
        Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ×
          Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) ∧
      Nonempty (Metric.QuasiIsometryGroup ℝ ≃*
        (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ×
            Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) ⋊[conjReflectionAut]
          Subgroup.zpowers Metric.QuasiIsometryGroup.realNeg) ∧
      Nonempty (Metric.QuasiIsometryGroup (Set.Ici (0 : ℝ)) ≃*
        Metric.QuasiIsometryGroup (Set.Iic (0 : ℝ))) ∧
      Function.Injective extPosHom ∧ Function.Injective extNegHom ∧
      (∀ a b, extPosHom a * extNegHom b = extNegHom b * extPosHom a) ∧
      extPosHom.range ⊔ extNegHom.range = orientationPreservingQI ∧
      Disjoint extPosHom.range extNegHom.range :=
  ⟨orientationPreservingQI_isComplement'_zpowers_realNeg,
    ⟨orientationPreservingQIMulEquivProd⟩, ⟨quasiIsometryGroupRealMulEquivSemidirect⟩,
    ⟨posHalfLineMulEquivNegHalfLine⟩, injective_extPosHom, injective_extNegHom,
    commute_extPosHom_extNegHom, extPosHom_range_sup_extNegHom_range,
    disjoint_extPosHom_range_extNegHom_range⟩

end HalfLineAndSemidirect

end Papers.arxiv_2202_04911

end
