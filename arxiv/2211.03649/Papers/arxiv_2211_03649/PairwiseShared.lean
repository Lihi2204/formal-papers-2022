module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Charpenay, Maël le Treust, Aline
   Roumy, "Optimal Zero-Error Coding for Computing under Pairwise Shared Side Information",
   arXiv:2211.03649 (v1), https://arxiv.org/abs/2211.03649. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.GraphEntropy.AlonOrlitsky
public import Papers.arxiv_2211_03649.General

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Pairwise Shared Side Information and Single-Letter Optimal Rate

Sections 4 and 6 of Charpenay–le Treust–Roumy (`arXiv:2211.03649v1`): the pairwise shared side
information condition (`PairwiseSharedSI` and its support-restricted variant
`PairwiseSharedSIOnPos`), the auxiliary graphs $G^f_z$ (`auxGraph`, `auxGraphPMF`), the
disjoint-union-of-OR-products decomposition of $G_{[n]}$, empirical-type prefix colorings
$\mathcal{S}_n$, the single-letter optimal rate theorem $R^* = \sum_z P_{g(Y)}(z) H_\kappa(G^f_z)$,
and concrete disjoint-union witnesses. (Probabilistic AND/OR products live in
`Papers.arxiv_2211_03649.GraphProducts` and `PaperLib.InformationTheory.Entropy.GraphEntropy`,
and the full-support refinement lives in `Papers.arxiv_2211_03649.FullSupport`.)

## Main declarations

- `Papers.arxiv_2211_03649.PairwiseSharedSI`,
  `Papers.arxiv_2211_03649.PairwiseSharedSIOnPos`: pairwise shared side information hypotheses.
- `Papers.arxiv_2211_03649.auxGraph`, `Papers.arxiv_2211_03649.auxGraphPMF`: one-shot
  auxiliary probabilistic graphs $(G^f_z, P_{X \mid g(Y) = z})$.
- `Papers.arxiv_2211_03649.charGraph_isProbIso_disjointUnion`: exact decomposition
  $G_{[n]} \simeq \bigsqcup_{z^n \in \mathcal{Z}^n} \bigvee_{t \le n} G^f_{z_t}$.
- `Papers.arxiv_2211_03649.EmpType`, `Papers.arxiv_2211_03649.IsPrefixTypeColoring`,
  `Papers.arxiv_2211_03649.prefixTypeEntropy`.
- `Papers.arxiv_2211_03649.lemma_proofA1`, `Papers.arxiv_2211_03649.lemma_proofA2`,
  `Papers.arxiv_2211_03649.lemma_proofA3`.
- `Papers.arxiv_2211_03649.optimalRate_of_pairwiseSharedSI`,
  `Papers.arxiv_2211_03649.optimalRate_of_pairwiseSharedSIOnPos`.
- `Papers.arxiv_2211_03649.figDisjoint_witness`,
  `Papers.arxiv_2211_03649.lemma_proofA2_cycleGraph_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.03649v1`), Sections 4 and 6:
- `\label{section:PSside information}`, `\label{eq:HypA}`: `PairwiseSharedSI`, `auxGraph`,
  `auxGraphPMF`.
- `\label{def:ORAND}`, `\label{prop:wheee}`: imported from
  `PaperLib.InformationTheory.Entropy.GraphEntropy.{OrProduct,Korner,AlonOrlitsky}` and
  `Papers.arxiv_2211_03649.GraphProducts`.
- `\label{th:mainA}`, `\label{eq:Thmaingen}`: `optimalRate_of_pairwiseSharedSI`.
- `\label{section:proofmainA}`, `\label{lemma:proofA3}`: `charGraph_isProbIso_disjointUnion`,
  `figDisjoint_witness`, `EmpType`, `IsPrefixTypeColoring`, `lemma_proofA1`, `lemma_proofA2`,
  `lemma_proofA3`.

## Formalization Notes

Equations `eq:proofA38`–`eq:proofA39` in the paper's proof of Lemma 3 (`lemma:proofA3`) are
replaced here by the uniform $n$-type Alon–Orlitsky upper bound
`exists_forall_sum_eq_chromaticEntropy_piOrProd_orPow_le`; see `Papers/arxiv_2211_03649/Errata.lean`
and `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset Function InformationTheory MeasureTheory Set SimpleGraph

namespace Papers.arxiv_2211_03649

/-! ### 1. Pairwise Shared Side Information and Auxiliary Graphs $G^f_z$ -/

section AuxiliaryGraphs

variable {X Y Z U : Type*}

/-- **Pairwise shared side information** hypothesis: for every $z \in \mathcal{Z}$ and every
pair $x, x' \in \mathcal{X}$, there exists $y \in g^{-1}(z)$ with
$P_{X, Y}(x, y) > 0$ and $P_{X, Y}(x', y) > 0$. -/
def PairwiseSharedSI (P_XY : PMF (X × Y)) (g : Y → Z) : Prop :=
  ∀ (z : Z) (x x' : X), ∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 ∧ P_XY (x', y) ≠ 0

/-- Definitional unfolding of `PairwiseSharedSI`. -/
lemma pairwiseSharedSI_def (P_XY : PMF (X × Y)) (g : Y → Z) :
    PairwiseSharedSI P_XY g =
      ∀ (z : Z) (x x' : X), ∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 ∧ P_XY (x', y) ≠ 0 := rfl

/-- Unfolding equivalence for `PairwiseSharedSI`. -/
@[simp, grind =] lemma pairwiseSharedSI_iff {P_XY : PMF (X × Y)} {g : Y → Z} :
    PairwiseSharedSI P_XY g ↔
      ∀ (z : Z) (x x' : X), ∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 ∧ P_XY (x', y) ≠ 0 := Iff.rfl

/-- Real-product characterization of `PairwiseSharedSI`: $P_{X, Y}(x, y) P_{X, Y}(x', y) > 0$. -/
theorem pairwiseSharedSI_iff_toReal_mul_pos {P_XY : PMF (X × Y)} {g : Y → Z} :
    PairwiseSharedSI P_XY g ↔ ∀ (z : Z) (x x' : X), ∃ y : Y, g y = z ∧
      0 < (P_XY (x, y)).toReal * (P_XY (x', y)).toReal := by
  refine forall₃_congr fun z x x' ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  have hne₁ : P_XY (x, y) ≠ ⊤ := P_XY.apply_ne_top (x, y)
  have hne₂ : P_XY (x', y) ≠ ⊤ := P_XY.apply_ne_top (x', y)
  constructor
  · rintro ⟨h1, h2⟩
    exact mul_pos (ENNReal.toReal_pos h1 hne₁) (ENNReal.toReal_pos h2 hne₂)
  · intro hpos
    have h1 : (P_XY (x, y)).toReal ≠ 0 := fun h ↦ by simp [h] at hpos
    have h2 : (P_XY (x', y)).toReal ≠ 0 := fun h ↦ by simp [h] at hpos
    exact ⟨fun h ↦ h1 (by simp [h]), fun h ↦ h2 (by simp [h])⟩

/-- Support-restricted **pairwise shared side information** hypothesis: for every
$z \in \mathrm{supp}(P_{g(Y)})$, every pair $(x, x')$ shares some $y \in g^{-1}(z)$. -/
def PairwiseSharedSIOnPos (P_XY : PMF (X × Y)) (g : Y → Z) : Prop :=
  ∀ z : Z, P_XY.map (g ∘ Prod.snd) z ≠ 0 →
    ∀ (x x' : X), ∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 ∧ P_XY (x', y) ≠ 0

/-- Definitional unfolding of `PairwiseSharedSIOnPos`. -/
lemma pairwiseSharedSIOnPos_def (P_XY : PMF (X × Y)) (g : Y → Z) :
    PairwiseSharedSIOnPos P_XY g = (∀ z : Z, P_XY.map (g ∘ Prod.snd) z ≠ 0 →
      ∀ (x x' : X), ∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 ∧ P_XY (x', y) ≠ 0) := rfl

/-- Unfolding equivalence for `PairwiseSharedSIOnPos`. -/
@[simp, grind =] lemma pairwiseSharedSIOnPos_iff {P_XY : PMF (X × Y)} {g : Y → Z} :
    PairwiseSharedSIOnPos P_XY g ↔ ∀ z : Z, P_XY.map (g ∘ Prod.snd) z ≠ 0 →
      ∀ (x x' : X), ∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 ∧ P_XY (x', y) ≠ 0 := Iff.rfl

/-- `PairwiseSharedSI` implies `PairwiseSharedSIOnPos`. -/
lemma PairwiseSharedSI.onPos {P_XY : PMF (X × Y)} {g : Y → Z} (h : PairwiseSharedSI P_XY g) :
    PairwiseSharedSIOnPos P_XY g := fun z _ ↦ h z

/-- Under `PairwiseSharedSI`, the marginal distribution $P_{g(Y)}$ has full support on
$\mathcal{Z}$. -/
lemma PairwiseSharedSI.map_g_snd_ne_zero {P_XY : PMF (X × Y)} {g : Y → Z}
    (h : PairwiseSharedSI P_XY g) (z : Z) : P_XY.map (g ∘ Prod.snd) z ≠ 0 := by
  obtain ⟨⟨x₀, _⟩, _⟩ := P_XY.support_nonempty
  obtain ⟨y, hy, hxy, _⟩ := h z x₀ x₀
  exact ((P_XY.map (g ∘ Prod.snd)).mem_support_iff z).mp <|
    (PMF.mem_support_map_iff _ P_XY z).mpr ⟨(x₀, y), hxy, hy⟩

/-- Every full-support joint distribution $P_{X, Y}$ satisfies `PairwiseSharedSIOnPos` for any
function $g : \mathcal{Y} \to \mathcal{Z}$. -/
theorem pairwiseSharedSIOnPos_of_fullSupport {P_XY : PMF (X × Y)}
    (hsupp : ∀ xy : X × Y, P_XY xy ≠ 0) (g : Y → Z) : PairwiseSharedSIOnPos P_XY g := by
  intro z hz x x'
  obtain ⟨⟨_, y⟩, _, rfl⟩ :=
    (PMF.mem_support_map_iff _ P_XY z).mp (((P_XY.map (g ∘ Prod.snd)).mem_support_iff z).mpr hz)
  exact ⟨y, rfl, hsupp (x, y), hsupp (x', y)⟩

/-- Every full-support joint distribution $P_{X, Y}$ with surjective $g$ satisfies
`PairwiseSharedSI`. -/
theorem pairwiseSharedSI_of_fullSupport {P_XY : PMF (X × Y)} (hsupp : ∀ xy : X × Y, P_XY xy ≠ 0)
    {g : Y → Z} (hg : Function.Surjective g) : PairwiseSharedSI P_XY g := fun z x x' ↦ by
  obtain ⟨y, hy⟩ := hg z
  exact ⟨y, hy, hsupp (x, y), hsupp (x', y)⟩

/-- The one-shot **auxiliary graph** $G^f_z$ on $\mathcal{X}$: $x$ and $x'$ are adjacent iff there
exists $y \in g^{-1}(z)$ with $P_{X, Y}(x, y) > 0$, $P_{X, Y}(x', y) > 0$, and
$f(x, y) \ne f(x', y)$. -/
def auxGraph (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (z : Z) : SimpleGraph X where
  Adj x x' := ∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 ∧ P_XY (x', y) ≠ 0 ∧ f (x, y) ≠ f (x', y)
  symm := ⟨fun _ _ ⟨y, hy, h1, h2, hf⟩ ↦ ⟨y, hy, h2, h1, hf.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, _, hf⟩ ↦ hf rfl⟩

/-- Definitional unfolding of `auxGraph`. -/
lemma auxGraph_def (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (z : Z) (x x' : X) :
    (auxGraph P_XY f g z).Adj x x' =
      (∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 ∧ P_XY (x', y) ≠ 0 ∧ f (x, y) ≠ f (x', y)) := rfl

/-- Adjacency characterization for `auxGraph`. -/
@[simp, grind =] theorem auxGraph_adj {P_XY : PMF (X × Y)} {f : X × Y → U} {g : Y → Z} {z : Z}
    {x x' : X} :
    (auxGraph P_XY f g z).Adj x x' ↔
      ∃ y : Y, g y = z ∧ P_XY (x, y) ≠ 0 ∧ P_XY (x', y) ≠ 0 ∧ f (x, y) ≠ f (x', y) := Iff.rfl

/-- Characterization of `auxGraph` adjacency in terms of conditional support
$g^{-1}(z) \cap \mathrm{supp}\,P_{Y \mid X = x} \cap \mathrm{supp}\,P_{Y \mid X = x'}$. -/
theorem auxGraph_adj_iff_fiberCond {P_XY : PMF (X × Y)} {f : X × Y → U} {g : Y → Z} {z : Z}
    {x x' : X} (hx : P_XY.map Prod.fst x ≠ 0) (hx' : P_XY.map Prod.fst x' ≠ 0) :
    (auxGraph P_XY f g z).Adj x x' ↔ ∃ y : Y, g y = z ∧
      (x, y) ∈ (P_XY.fiberCond Prod.fst x hx).support ∧
      (x', y) ∈ (P_XY.fiberCond Prod.fst x' hx').support ∧ f (x, y) ≠ f (x', y) := by
  simp only [auxGraph_adj, PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff, true_and, PMF.mem_support_iff]

/-- Conditional vertex distribution $P_{X \mid g(Y) = z}$ on $\mathcal{X}$ for `auxGraph`
(totalized by $P_X$ when $P_{g(Y)}(z) = 0$). -/
def auxGraphPMF (P_XY : PMF (X × Y)) (g : Y → Z) (z : Z) : PMF X := by
  classical
  exact if hz : P_XY.map (g ∘ Prod.snd) z ≠ 0 then
    (P_XY.fiberCond (g ∘ Prod.snd) z hz).map Prod.fst
  else P_XY.map Prod.fst

/-- Definitional unfolding of `auxGraphPMF`. -/
lemma auxGraphPMF_def (P_XY : PMF (X × Y)) (g : Y → Z) (z : Z) :
    auxGraphPMF P_XY g z = by
      classical
      exact if hz : P_XY.map (g ∘ Prod.snd) z ≠ 0 then
        (P_XY.fiberCond (g ∘ Prod.snd) z hz).map Prod.fst
      else P_XY.map Prod.fst := rfl

/-- When $P_{g(Y)}(z) \ne 0$, `auxGraphPMF` equals the `Prod.fst` marginal of the fiber conditional
of $P_{X, Y}$ on $g(Y) = z$. -/
lemma auxGraphPMF_of_ne_zero (P_XY : PMF (X × Y)) (g : Y → Z) {z : Z}
    (hz : P_XY.map (g ∘ Prod.snd) z ≠ 0) :
    auxGraphPMF P_XY g z = (P_XY.fiberCond (g ∘ Prod.snd) z hz).map Prod.fst := by
  classical
  rw [auxGraphPMF_def, dite_eq_left hz]

/-- Pointwise evaluation of `auxGraphPMF` when $P_{g(Y)}(z) \ne 0$:
$P_{X \mid g(Y) = z}(x) = P_{X, g(Y)}(x, z) \cdot P_{g(Y)}(z)^{-1}$. -/
theorem auxGraphPMF_apply_of_ne_zero (P_XY : PMF (X × Y)) (g : Y → Z) {z : Z}
    (hz : P_XY.map (g ∘ Prod.snd) z ≠ 0) (x : X) :
    auxGraphPMF P_XY g z x = inputMarginal P_XY g (x, z) * (P_XY.map (g ∘ Prod.snd) z)⁻¹ := by
  classical
  rw [auxGraphPMF_of_ne_zero P_XY g hz, PMF.map_apply, inputMarginal_def, PMF.map_apply]
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun ⟨x', y'⟩ ↦ ?_
  by_cases hx : x = x' <;> by_cases hy : g y' = z
  · simp [hx, hy, PMF.fiberCond_apply]
  · simp [hx, hy, Ne.symm hy, PMF.fiberCond_apply]
  · simp [hx]
  · simp [hx]

end AuxiliaryGraphs

/-! ### 2. Structural Decomposition of $G_{[n]}$ into Disjoint Union of OR Products -/

section Decomposition

variable {X Y Z U : Type*}

private lemma nInputPMF_apply_eq_prod_aux (P_XY : PMF (X × Y)) (g : Y → Z) (n : ℕ)
    (x : Fin n → X) (z : Fin n → Z) :
    nInputPMF P_XY g n (x, z) =
      (PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd)) z *
        ∏ t : Fin n, auxGraphPMF P_XY g (z t) (x t) := by
  rw [nInputPMF_apply, PMF.pi_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  by_cases hz : P_XY.map (g ∘ Prod.snd) (z t) = 0
  · have himg0 : inputMarginal P_XY g (x t, z t) = 0 := by
      have hle : inputMarginal P_XY g (x t, z t) ≤ P_XY.map (g ∘ Prod.snd) (z t) := by
        rw [inputMarginal_def, PMF.map_apply, PMF.map_apply]
        exact tsum_le_tsum fun ⟨x', y'⟩ ↦ by
          by_cases h1 : (x t, z t) = (x', g y')
          · have hgy : z t = g y' := (Prod.mk.inj h1).2
            dsimp only [Function.comp_def]
            rw [ite_eq_left h1, ite_eq_left hgy]
          · rw [ite_eq_right h1]
            exact zero_le
      exact le_antisymm (hle.trans_eq hz) zero_le
    simp [hz, himg0]
  · rw [auxGraphPMF_apply_of_ne_zero P_XY g hz, mul_left_comm,
      ENNReal.mul_inv_cancel hz ((P_XY.map (g ∘ Prod.snd)).apply_ne_top (z t)), mul_one]

private def charGraphSigmaEquiv (n : ℕ) (X Z : Type*) :
    ((Fin n → X) × (Fin n → Z)) ≃ Σ _ : Fin n → Z, (Fin n → X) where
  toFun v := ⟨v.2, v.1⟩
  invFun w := (w.2, w.1)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma map_charGraphSigmaEquiv_nInputPMF (P_XY : PMF (X × Y)) (g : Y → Z) (n : ℕ) :
    (nInputPMF P_XY g n).map (charGraphSigmaEquiv n X Z) =
      PMF.sigmaMix (PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd))
        (fun z ↦ PMF.pi fun t ↦ auxGraphPMF P_XY g (z t)) := by
  classical
  ext ⟨z, x⟩
  rw [PMF.map_apply, tsum_eq_single (x, z)]
  · have hfix : (⟨z, x⟩ : Σ _ : Fin n → Z, Fin n → X) = charGraphSigmaEquiv n X Z (x, z) := rfl
    rw [ite_eq_left hfix, nInputPMF_apply_eq_prod_aux P_XY g n x z, PMF.sigmaMix_apply,
      PMF.pi_apply, PMF.pi_apply]
  · rintro ⟨x', z'⟩ hne
    have hne' : (⟨z, x⟩ : Σ _ : Fin n → Z, Fin n → X) ≠ charGraphSigmaEquiv n X Z (x', z') :=
      fun h ↦ hne (by
        have hz : z = z' := congrArg Sigma.fst h
        subst hz
        have hx : x = x' := by simpa [charGraphSigmaEquiv] using h
        subst hx
        rfl)
    simp [hne']

/-- Structural decomposition under `PairwiseSharedSIOnPos`:
$G_{[n]}$ is probabilistically isomorphic to the disjoint union over $z^n \in \mathcal{Z}^n$ of
$\bigvee_{t \le n} G^f_{z_t}$ on positive-probability $z^n$ fibers and `⊥` off the support of
$P_{g(Y)}^n$. -/
theorem charGraph_isProbIso_disjointUnion_of_onPos {P_XY : PMF (X × Y)} {g : Y → Z}
    (h : PairwiseSharedSIOnPos P_XY g) (f : X × Y → U) (n : ℕ) :
    (charGraph P_XY f g n).IsProbIso (nInputPMF P_XY g n)
      (SimpleGraph.disjointUnion fun z : Fin n → Z ↦
        by classical exact if ∀ t : Fin n, P_XY.map (g ∘ Prod.snd) (z t) ≠ 0 then
          SimpleGraph.piOrProd fun t ↦ auxGraph P_XY f g (z t)
        else ⊥)
      (PMF.sigmaMix (PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd))
        (fun z ↦ PMF.pi fun t ↦ auxGraphPMF P_XY g (z t))) := by
  classical
  refine (SimpleGraph.isProbIso_iff _ _ _ _).mpr
    ⟨⟨charGraphSigmaEquiv n X Z, ?_⟩, map_charGraphSigmaEquiv_nInputPMF P_XY g n⟩
  rintro ⟨x, z⟩ ⟨x', z'⟩
  simp only [charGraphSigmaEquiv, Equiv.coe_fn_mk, SimpleGraph.disjointUnion_adj, charGraph_adj]
  constructor
  · rintro ⟨hz_eq, hadj⟩
    subst hz_eq
    refine ⟨rfl, ?_⟩
    by_cases hpos : ∀ t : Fin n, P_XY.map (g ∘ Prod.snd) (z t) ≠ 0
    · rw [ite_eq_left hpos, SimpleGraph.piOrProd_adj] at hadj
      obtain ⟨t₀, y₀, hy₀, hp1, hp2, hf⟩ := hadj
      have hshare : ∀ t : Fin n, ∃ y : Y,
          g y = z t ∧ P_XY (x t, y) ≠ 0 ∧ P_XY (x' t, y) ≠ 0 :=
        fun t ↦ h (z t) (hpos t) (x t) (x' t)
      choose y_share hy_g hy_p1 hy_p2 using hshare
      refine ⟨fun t ↦ if t = t₀ then y₀ else y_share t, fun t ↦ ?_, fun t ↦ ?_, t₀, ?_⟩
      · by_cases ht : t = t₀ <;> simp [ht, hy₀, hy_g]
      · by_cases ht : t = t₀ <;> simp [ht, hp1, hp2, hy_p1, hy_p2]
      · simpa using hf
    · rw [ite_eq_right hpos] at hadj
      exact absurd hadj (by simp)
  · rintro ⟨hz_eq, y, hy, hp, t₀, ht₀⟩
    subst hz_eq
    refine ⟨rfl, ?_⟩
    have hpos : ∀ t : Fin n, P_XY.map (g ∘ Prod.snd) (z t) ≠ 0 := fun t ↦
      ((P_XY.map (g ∘ Prod.snd)).mem_support_iff (z t)).mp <|
        (PMF.mem_support_map_iff _ P_XY (z t)).mpr ⟨(x t, y t), (hp t).1, hy t⟩
    rw [ite_eq_left hpos, SimpleGraph.piOrProd_adj]
    exact ⟨t₀, y t₀, hy t₀, (hp t₀).1, (hp t₀).2, ht₀⟩

/-- **Disjoint-union decomposition** under `PairwiseSharedSI`:
$G_{[n]} \simeq \bigsqcup_{z^n \in \mathcal{Z}^n} \bigvee_{t \le n} G^f_{z_t}$. -/
theorem charGraph_isProbIso_disjointUnion {P_XY : PMF (X × Y)} {g : Y → Z}
    (h : PairwiseSharedSI P_XY g) (f : X × Y → U) (n : ℕ) :
    (charGraph P_XY f g n).IsProbIso (nInputPMF P_XY g n)
      (SimpleGraph.disjointUnion fun z : Fin n → Z ↦
        SimpleGraph.piOrProd fun t ↦ auxGraph P_XY f g (z t))
      (PMF.sigmaMix (PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd))
        (fun z ↦ PMF.pi fun t ↦ auxGraphPMF P_XY g (z t))) := by
  have h0 := charGraph_isProbIso_disjointUnion_of_onPos h.onPos f n
  have heq : (SimpleGraph.disjointUnion fun z : Fin n → Z ↦
      by classical exact if ∀ t : Fin n, P_XY.map (g ∘ Prod.snd) (z t) ≠ 0 then
        SimpleGraph.piOrProd fun t ↦ auxGraph P_XY f g (z t)
      else ⊥) =
      SimpleGraph.disjointUnion fun z : Fin n → Z ↦
        SimpleGraph.piOrProd fun t ↦ auxGraph P_XY f g (z t) := by
    congr 1
    funext z
    classical
    exact ite_eq_left fun t ↦ h.map_g_snd_ne_zero (z t)
  rwa [heq] at h0

end Decomposition

/-! ### 3. Empirical Types, Colorings in $\mathcal{S}_n$, and Key Lemmas -/

section PrefixTypeProof

variable {X Y Z U : Type*}

/-- Empirical count vector $k : \mathcal{Z} \to \mathbb{N}$ of a length-$n$ sequence, representing
the empirical distribution (type) $Q_n(z) = k(z)/n \in \Delta_n(\mathcal{Z})$. -/
@[ext]
structure EmpType (Z : Type*) [Fintype Z] (n : ℕ) where
  /-- Symbol occurrence counts in a length-$n$ sequence. -/
  count : Z → ℕ
  /-- Total count equals $n$. -/
  sum_eq : ∑ z : Z, count z = n

instance instDecidableEqEmpType [Fintype Z] (n : ℕ) :
    DecidableEq (EmpType Z n) := fun k₁ k₂ ↦ by
  cases k₁; cases k₂
  simp only [EmpType.mk.injEq]
  exact inferInstanceAs (Decidable (_ = _))

instance instFintypeEmpType [Fintype Z] (n : ℕ) : Fintype (EmpType Z n) := by
  classical
  let e : EmpType Z n ≃ {f : Z → Fin (n + 1) // ∑ z : Z, (f z).val = n} :=
    { toFun := fun k ↦
        ⟨fun z ↦ ⟨k.count z, Nat.lt_succ_of_le <| by
          have := Finset.single_le_sum (f := k.count) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ z)
          have hk := k.sum_eq
          omega⟩, k.sum_eq⟩
      invFun := fun f ↦ ⟨fun z ↦ (f.1 z).val, f.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Polynomial upper bound on the number of $n$-types:
$|\Delta_n(\mathcal{Z})| \le (n + 1)^{|\mathcal{Z}|}$. -/
theorem card_empType_le [Fintype Z] (n : ℕ) :
    Fintype.card (EmpType Z n) ≤ (n + 1) ^ Fintype.card Z := by
  classical
  let inj : EmpType Z n → (Z → Fin (n + 1)) := fun k z ↦ ⟨k.count z, Nat.lt_succ_of_le <| by
    have := Finset.single_le_sum (f := k.count) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ z)
    have hk := k.sum_eq
    omega⟩
  have hinj : Function.Injective inj := fun k₁ k₂ h ↦ by
    ext z
    exact congrArg Fin.val (congrFun h z)
  exact (Fintype.card_le_of_injective inj hinj).trans_eq (by simp)

/-- The empirical type `EmpType Z n` of a sequence $z^n : \mathrm{Fin}\,n \to \mathcal{Z}$. -/
def empTypeOf [Fintype Z] [DecidableEq Z] {n : ℕ} (z : Fin n → Z) : EmpType Z n where
  count a := (Finset.univ.filter fun t : Fin n ↦ z t = a).card
  sum_eq := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_eq_sum_card_fiberwise (f := z) (s := Finset.univ) (t := Finset.univ)
        (fun t _ ↦ Finset.mem_univ (z t))).symm

/-- Pointwise evaluation of `(empTypeOf z).count`. -/
@[simp, grind =] lemma empTypeOf_count [Fintype Z] [DecidableEq Z] {n : ℕ} (z : Fin n → Z)
    (a : Z) : (empTypeOf z).count a = (Finset.univ.filter fun t : Fin n ↦ z t = a).card := rfl

/-- Distribution of the random empirical type $T_{Z^n}$ induced by $Z^n \sim P_{g(Y)}^n$. -/
def typePMF [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y)) (g : Y → Z) (n : ℕ) :
    PMF (EmpType Z n) :=
  (PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd)).map empTypeOf

/-- Definitional unfolding of `typePMF`. -/
lemma typePMF_def [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y)) (g : Y → Z) (n : ℕ) :
    typePMF P_XY g n = (PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd)).map empTypeOf := rfl

private lemma map_snd_nInputPMF [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y)) (g : Y → Z)
    (n : ℕ) :
    (nInputPMF P_XY g n).map (fun v ↦ empTypeOf v.2) = typePMF P_XY g n := by
  rw [typePMF_def]
  have hmar : (nInputPMF P_XY g n).map Prod.snd =
      PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd) := by
    have hcomp : (Prod.snd : (Fin n → X) × (Fin n → Z) → Fin n → Z) =
        Sigma.fst ∘ charGraphSigmaEquiv n X Z := rfl
    rw [hcomp, ← PMF.map_comp, map_charGraphSigmaEquiv_nInputPMF, PMF.map_fst_sigmaMix]
  have hcomp2 : (empTypeOf ∘ Prod.snd : (Fin n → X) × (Fin n → Z) → EmpType Z n) =
      fun v ↦ empTypeOf v.2 := rfl
  rw [← hcomp2, ← PMF.map_comp, hmar]

/-- Exact linearity of empirical type counts:
$\sum_{k \in \Delta_n(\mathcal{Z})} P_{T_{Z^n}}(k) k(a) = n P_{g(Y)}(a)$. -/
theorem sum_typePMF_mul_count [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y)) (g : Y → Z)
    (n : ℕ) (a : Z) :
    ∑ k : EmpType Z n, (typePMF P_XY g n k).toReal * (k.count a : ℝ) =
      (n : ℝ) * (P_XY.map (g ∘ Prod.snd) a).toReal := by
  classical
  let q : PMF Z := P_XY.map (g ∘ Prod.snd)
  let qn : PMF (Fin n → Z) := PMF.pi fun _ : Fin n ↦ q
  have h1 : ∑ k : EmpType Z n, (typePMF P_XY g n k).toReal * (k.count a : ℝ) =
      ∑ z : Fin n → Z, (qn z).toReal * ((empTypeOf z).count a : ℝ) := by
    have hq_toReal : ∀ k : EmpType Z n, (typePMF P_XY g n k).toReal =
        ∑ z : Fin n → Z, if k = empTypeOf z then (qn z).toReal else 0 := fun k ↦ by
      have hk : typePMF P_XY g n k = ∑ z : Fin n → Z, if k = empTypeOf z then qn z else 0 := by
        rw [typePMF_def, PMF.map_apply, tsum_fintype]
        exact Finset.sum_congr rfl fun z _ ↦ by
          by_cases h : k = empTypeOf z <;> simp only [h, ↓reduceIte]; rfl
      rw [hk, ENNReal.toReal_sum fun z _ ↦ by split_ifs <;> simp [qn.apply_ne_top _]]
      exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
    simp_rw [hq_toReal, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single (empTypeOf z)]
    · simp
    · intro k _ hk; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ (empTypeOf z)) hmem
  have h2 : ∑ z : Fin n → Z, (qn z).toReal * ((empTypeOf z).count a : ℝ) =
      ∑ t : Fin n, ∑ z : Fin n → Z, if z t = a then (qn z).toReal else 0 := by
    have hterm : ∀ z : Fin n → Z, (qn z).toReal * ((empTypeOf z).count a : ℝ) =
        ∑ t : Fin n, if z t = a then (qn z).toReal else 0 := fun z ↦ by
      rw [empTypeOf_count, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by by_cases hz : z t = a <;> simp [hz]
    simp_rw [hterm]
    exact Finset.sum_comm
  have h3 : ∀ t : Fin n, ∑ z : Fin n → Z, (if z t = a then (qn z).toReal else 0) =
      (q a).toReal := fun t ↦ by
    let heqv : (Z × ∀ j : {j // j ≠ t}, Z) ≃ (Fin n → Z) :=
      (Equiv.piSplitAt t (fun _ : Fin n ↦ Z)).symm
    rw [← heqv.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · have hrow : ∀ r : ∀ j : {j // j ≠ t}, Z,
          (if heqv (a, r) t = a then (qn (heqv (a, r))).toReal else 0) =
            (q a).toReal * ∏ j : {j // j ≠ t}, (q (r j)).toReal := fun r ↦ by
        have ht_eq : heqv (a, r) t = a := by simp [heqv]
        rw [ite_eq_left ht_eq]
        dsimp only [qn]
        rw [PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ t),
          ht_eq, mul_comm]
        congr 1
        rw [← Finset.prod_coe_sort (Finset.univ.erase t)]
        let esub : ↥(Finset.univ.erase t) ≃ {j : Fin n // j ≠ t} :=
          { toFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
            invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← esub.symm.prod_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [heqv, esub, j.2]
      simp_rw [hrow, ← Finset.mul_sum]
      have hprod_sum : (∑ r : ∀ j : {j // j ≠ t}, Z, ∏ j : {j // j ≠ t}, (q (r j)).toReal) = 1 := by
        rw [← Fintype.prod_sum fun (j : {j // j ≠ t}) (z : Z) ↦ (q z).toReal]
        simp [q.sum_toReal_eq_one]
      rw [hprod_sum, mul_one]
    · intro b _ hb
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have ht_eq : heqv (b, r) t = b := by simp [heqv]
      simp [ht_eq, hb]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  rw [h1, h2]
  simp_rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

/-- A coloring $c$ of $G_{[n]}$ belongs to $\mathcal{S}_n$ if its first coordinate equals the
empirical type $T_{z^n}$. -/
def IsPrefixTypeColoring [Fintype Z] [DecidableEq Z] {P_XY : PMF (X × Y)} {f : X × Y → U}
    {g : Y → Z} {n : ℕ} {α : Type*} (c : (charGraph P_XY f g n).Coloring (EmpType Z n × α)) :
    Prop :=
  ∀ v : (Fin n → X) × (Fin n → Z), (c v).1 = empTypeOf v.2

/-- Definitional unfolding of `IsPrefixTypeColoring`. -/
lemma isPrefixTypeColoring_def [Fintype Z] [DecidableEq Z] {P_XY : PMF (X × Y)} {f : X × Y → U}
    {g : Y → Z} {n : ℕ} {α : Type*} (c : (charGraph P_XY f g n).Coloring (EmpType Z n × α)) :
    IsPrefixTypeColoring c = (∀ v : (Fin n → X) × (Fin n → Z), (c v).1 = empTypeOf v.2) := rfl

/-- Unfolding equivalence for `IsPrefixTypeColoring`. -/
@[simp, grind =] lemma isPrefixTypeColoring_iff [Fintype Z] [DecidableEq Z] {P_XY : PMF (X × Y)}
    {f : X × Y → U} {g : Y → Z} {n : ℕ} {α : Type*}
    {c : (charGraph P_XY f g n).Coloring (EmpType Z n × α)} :
    IsPrefixTypeColoring c ↔ ∀ v : (Fin n → X) × (Fin n → Z), (c v).1 = empTypeOf v.2 := Iff.rfl

/-- Minimum entropy $\inf_{c \in \mathcal{S}_n} H(c(X^n, Z^n))$ over empirical-type-prefixed
colorings of $G_{[n]}$. -/
def prefixTypeEntropy [Fintype X] [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y))
    (f : X × Y → U) (g : Y → Z) (n : ℕ) : ℝ :=
  sInf (Set.range fun c :
      {c : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))) //
        IsPrefixTypeColoring c} ↦ pmfEntropyBase 2 ((nInputPMF P_XY g n).map c.1))

/-- Definitional unfolding of `prefixTypeEntropy`. -/
lemma prefixTypeEntropy_def [Fintype X] [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y))
    (f : X × Y → U) (g : Y → Z) (n : ℕ) :
    prefixTypeEntropy P_XY f g n = sInf (Set.range fun c :
      {c : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))) //
        IsPrefixTypeColoring c} ↦ pmfEntropyBase 2 ((nInputPMF P_XY g n).map c.1)) := rfl

private noncomputable def compressPrefixTypeColoring [Fintype X] [Fintype Z] [DecidableEq Z]
    {P_XY : PMF (X × Y)} {f : X × Y → U} {g : Y → Z} {n : ℕ} {α : Type*}
    (v₀ : (Fin n → X) × (Fin n → Z))
    (c : (charGraph P_XY f g n).Coloring (EmpType Z n × α)) :
    {c' : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))) //
      IsPrefixTypeColoring c'} :=
  ⟨SimpleGraph.Coloring.mk
      (fun v ↦ (empTypeOf v.2,
        by classical exact if h : ∃ u, c u = c v then h.choose else v₀))
      fun {u v} huv ↦ by
        classical
        have hu : ∃ w, c w = c u := ⟨u, rfl⟩
        have hv : ∃ w, c w = c v := ⟨v, rfl⟩
        intro heq
        simp only [Prod.mk.injEq, dite_eq_left hu, dite_eq_left hv] at heq
        have heq_c : c u = c v := by rw [← hu.choose_spec, ← hv.choose_spec, heq.2]
        exact c.valid huv heq_c,
    fun _ ↦ rfl⟩

/-- An optimal prefix-type coloring attaining `prefixTypeEntropy` always exists. -/
theorem exists_coloring_eq_prefixTypeEntropy [Fintype X] [Fintype Z] [DecidableEq Z]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (n : ℕ) :
    ∃ c : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))),
      IsPrefixTypeColoring c ∧
        pmfEntropyBase 2 ((nInputPMF P_XY g n).map c) = prefixTypeEntropy P_XY f g n := by
  classical
  let s : Finset ℝ := Finset.univ.image fun c :
      {c : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))) //
        IsPrefixTypeColoring c} ↦ pmfEntropyBase 2 ((nInputPMF P_XY g n).map c.1)
  let c₀ : {c : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))) //
      IsPrefixTypeColoring c} :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ (empTypeOf v.2, v)) fun huv heq ↦
        (charGraph P_XY f g n).ne_of_adj huv (congrArg Prod.snd heq),
      fun _ ↦ rfl⟩
  have hs_ne : s.Nonempty := ⟨pmfEntropyBase 2 ((nInputPMF P_XY g n).map c₀.1),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hs_coe : (s : Set ℝ) = Set.range fun c :
      {c : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))) //
        IsPrefixTypeColoring c} ↦ pmfEntropyBase 2 ((nInputPMF P_XY g n).map c.1) := by
    ext r; simp [s]
  have hmin_mem : s.min' hs_ne ∈ s := Finset.min'_mem s hs_ne
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmin_mem
  have hleast : IsLeast (Set.range fun c :
      {c : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))) //
        IsPrefixTypeColoring c} ↦ pmfEntropyBase 2 ((nInputPMF P_XY g n).map c.1))
      (s.min' hs_ne) := by
    rw [← hs_coe]
    exact ⟨hmin_mem, fun r hr ↦ Finset.min'_le s r hr⟩
  exact ⟨c.1, c.2, hc.trans hleast.csInf_eq.symm⟩

/-- Every prefix-type coloring $c \in \mathcal{S}_n$ satisfies
`prefixTypeEntropy P_XY f g n ≤ pmfEntropyBase 2 ((nInputPMF P_XY g n).map c)`. -/
theorem prefixTypeEntropy_le [Fintype X] [Fintype Z] [DecidableEq Z] {α : Type*} [Fintype α]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (n : ℕ)
    (c : (charGraph P_XY f g n).Coloring (EmpType Z n × α)) (hc : IsPrefixTypeColoring c) :
    prefixTypeEntropy P_XY f g n ≤ pmfEntropyBase 2 ((nInputPMF P_XY g n).map c) := by
  classical
  let p := nInputPMF P_XY g n
  obtain ⟨v₀, _⟩ := p.support_nonempty
  let c' := compressPrefixTypeColoring v₀ c
  let rep : EmpType Z n × α → EmpType Z n × ((Fin n → X) × (Fin n → Z)) := fun ka ↦
    (ka.1, if h : ∃ u, c u = ka then h.choose else v₀)
  have hcomp : (c'.1 : _ → _) = rep ∘ c := by
    funext v
    dsimp [rep, c', compressPrefixTypeColoring]
    ext1
    · exact (hc v).symm
    · rfl
  have hmap : p.map c'.1 = (p.map c).map rep := by rw [hcomp, ← PMF.map_comp]
  have hinj : Set.InjOn rep (p.map c).support := by
    intro ka₁ h1 ka₂ h2 heq
    rw [PMF.mem_support_map_iff] at h1 h2
    obtain ⟨u₁, _, rfl⟩ := h1
    obtain ⟨u₂, _, rfl⟩ := h2
    have hu₁ : ∃ w, c w = c u₁ := ⟨u₁, rfl⟩
    have hu₂ : ∃ w, c w = c u₂ := ⟨u₂, rfl⟩
    have hrep : (if h : ∃ w, c w = c u₁ then h.choose else v₀) =
        if h : ∃ w, c w = c u₂ then h.choose else v₀ := congrArg Prod.snd heq
    rw [dite_eq_left hu₁, dite_eq_left hu₂] at hrep
    rw [← hu₁.choose_spec, ← hu₂.choose_spec, hrep]
  have hent : pmfEntropyBase 2 (p.map c'.1) = pmfEntropyBase 2 (p.map c) := by
    rw [hmap]
    exact (pmfEntropyBase_map_eq_iff (by norm_num) (p.map c) rep).mpr hinj
  rw [← hent, prefixTypeEntropy_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact pmfEntropyBase_nonneg 2 _⟩ ⟨c', rfl⟩

/-- `chromaticEntropy` of $G_{[n]}$ never exceeds `prefixTypeEntropy`. -/
theorem chromaticEntropy_le_prefixTypeEntropy [Fintype X] [Fintype Z] [DecidableEq Z]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (n : ℕ) :
    chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n) ≤
      prefixTypeEntropy P_XY f g n := by
  obtain ⟨c, _, hc⟩ := exists_coloring_eq_prefixTypeEntropy P_XY f g n
  rw [← hc]
  exact chromaticEntropy_le (nInputPMF P_XY g n) c

private lemma pmfEntropyBase_pair_le {α β γ : Type*} [Fintype β] [Fintype γ]
    (p : PMF α) (u : α → β) (v : α → γ) :
    pmfEntropyBase 2 (p.map fun a ↦ (u a, v a)) ≤
      pmfEntropyBase 2 (p.map u) + pmfEntropyBase 2 (p.map v) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass γ := ⟨fun _ ↦ trivial⟩
  have hsub := shannonEntropyRVReal_prod_le_add (P := p.toMeasure)
    (U := u) (V := v) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    PMF.toMeasure_map _ _ Measurable.of_discrete,
    PMF.toMeasure_map _ _ Measurable.of_discrete,
    PMF.toMeasure_map _ _ Measurable.of_discrete,
    shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure] at hsub
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [pmfEntropyBase_two_eq, pmfEntropyBase_two_eq, pmfEntropyBase_two_eq, ← add_div]
  exact div_le_div_of_nonneg_right hsub hlog2.le

/-- Non-asymptotic prefix-type coloring overhead: restricting to empirical-type-prefixed colorings
$\mathcal{S}_n$ increases minimum entropy over $H_\chi(G_{[n]}, P_{X, g(Y)}^n)$ by at most
$|\mathcal{Z}| \log_2(n + 1)$. -/
theorem lemma_proofA1_bound [Fintype X] [Fintype Z] [DecidableEq Z]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (n : ℕ) :
    prefixTypeEntropy P_XY f g n ≤
      chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n) +
        (Fintype.card Z : ℝ) * Real.logb 2 (n + 1) := by
  obtain ⟨cstar, hcstar⟩ :=
    exists_coloring_eq_chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n)
  let c : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))) :=
    SimpleGraph.Coloring.mk (fun v ↦ (empTypeOf v.2, cstar v)) fun {v w} hvw heq ↦
      cstar.valid hvw (congrArg Prod.snd heq)
  have hc : IsPrefixTypeColoring c := fun _ ↦ rfl
  have h1 : prefixTypeEntropy P_XY f g n ≤ pmfEntropyBase 2 ((nInputPMF P_XY g n).map c) :=
    prefixTypeEntropy_le P_XY f g n c hc
  have h2 : pmfEntropyBase 2 ((nInputPMF P_XY g n).map c) ≤
      pmfEntropyBase 2 (typePMF P_XY g n) + pmfEntropyBase 2 ((nInputPMF P_XY g n).map cstar) := by
    rw [← map_snd_nInputPMF P_XY g n]
    exact pmfEntropyBase_pair_le (nInputPMF P_XY g n) (fun v ↦ empTypeOf v.2) cstar
  have h3 : pmfEntropyBase 2 (typePMF P_XY g n) ≤ (Fintype.card Z : ℝ) * Real.logb 2 (n + 1) := by
    have hcard_le : (Fintype.card (EmpType Z n) : ℝ) ≤ ((n + 1 : ℝ)) ^ Fintype.card Z := by
      exact_mod_cast card_empType_le (Z := Z) n
    have hpos : (0 : ℝ) < Fintype.card (EmpType Z n) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (typePMF P_XY g n).support_nonempty.nonempty)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hcard_le
    rw [Real.logb_pow] at hlog
    exact (pmfEntropyBase_le_logb_card (typePMF P_XY g n)).trans hlog
  linarith

private lemma tendsto_card_mul_logb_succ_div_zero (d : ℕ) :
    Tendsto (fun n : ℕ ↦ ((d : ℝ) * Real.logb 2 (n + 1)) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.logb 2 (x + 1) / x) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    refine h0.congr fun x ↦ ?_
    simp [pow_one]
  have hnat := (h1.comp tendsto_natCast_atTop_atTop).const_mul (d : ℝ)
  rw [mul_zero] at hnat
  refine hnat.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [mul_div_assoc]

/-- Asymptotic equivalence between general and empirical-type-prefixed chromatic entropy of
$G_{[n]}$: $\frac{1}{n}(H_{\mathcal{S}_n}(G_{[n]}) - H_\chi(G_{[n]})) \to 0$ as $n \to \infty$,
with explicit $O(\log n)$ gap $|\mathcal{Z}| \log_2(n + 1)$. -/
theorem lemma_proofA1 [Fintype X] [Fintype Z] [DecidableEq Z]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) :
    (∀ n : ℕ, 0 ≤ prefixTypeEntropy P_XY f g n -
        chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n) ∧
      prefixTypeEntropy P_XY f g n -
        chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n) ≤
          (Fintype.card Z : ℝ) * Real.logb 2 (n + 1)) ∧
    Tendsto (fun n : ℕ ↦ (prefixTypeEntropy P_XY f g n -
        chromaticEntropy (charGraph P_XY f g n) (nInputPMF P_XY g n)) / (n : ℝ))
      atTop (𝓝 0) := by
  refine ⟨fun n ↦ ⟨sub_nonneg.mpr (chromaticEntropy_le_prefixTypeEntropy P_XY f g n),
    sub_le_iff_le_add'.mpr (lemma_proofA1_bound P_XY f g n)⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_card_mul_logb_succ_div_zero (Fintype.card Z))
    (fun n ↦ div_nonneg (sub_nonneg.mpr (chromaticEntropy_le_prefixTypeEntropy P_XY f g n))
      (Nat.cast_nonneg n))
    fun n ↦ div_le_div_of_nonneg_right
      (sub_le_iff_le_add'.mpr (lemma_proofA1_bound P_XY f g n)) (Nat.cast_nonneg n)

/-- Chromatic entropy of a disjoint union of graphs indexed by `ι` with distinguished component
`i₀`, each probabilistically isomorphic to `(G i₀, p i₀)`, equals `chromaticEntropy (G i₀) (p i₀)`.
-/
theorem lemma_proofA2 {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, Fintype (W i)]
    (G : ∀ i, SimpleGraph (W i)) (q : PMF ι) (p : ∀ i, PMF (W i)) (i₀ : ι)
    (hiso : ∀ i : ι, (G i).IsProbIso (p i) (G i₀) (p i₀)) :
    chromaticEntropy (SimpleGraph.disjointUnion G) (PMF.sigmaMix q p) =
      chromaticEntropy (G i₀) (p i₀) :=
  chromaticEntropy_disjointUnion_of_isProbIso G q p (G i₀) (p i₀) fun i _ ↦ hiso i

private def zFiberEquiv [Fintype Z] [DecidableEq Z] {n : ℕ} (z : Fin n → Z) :
    (Σ a : Z, Fin ((empTypeOf z).count a)) ≃ Fin n :=
  let s (a : Z) : Finset (Fin n) := Finset.univ.filter fun t ↦ z t = a
  let e₁ : (Σ a : Z, Fin (s a).card) ≃ Σ a : Z, ↥(s a) :=
    Equiv.sigmaCongrRight fun a ↦ (Finset.equivFin (s a)).symm
  let e₂ : (Σ a : Z, ↥(s a)) ≃ Fin n :=
    { toFun := fun ⟨_, t⟩ ↦ t.1
      invFun := fun t ↦ ⟨z t, ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩⟩
      left_inv := fun ⟨_, ⟨_, ht⟩⟩ ↦ by
        obtain ⟨_, rfl⟩ := Finset.mem_filter.mp ht
        rfl
      right_inv := fun _ ↦ rfl }
  e₁.trans e₂

private lemma piOrProd_auxGraph_isProbIso_orPow [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y))
    (f : X × Y → U) (g : Y → Z) {n : ℕ} (z : Fin n → Z) (k : EmpType Z n)
    (hk : empTypeOf z = k) :
    (SimpleGraph.piOrProd fun t : Fin n ↦ auxGraph P_XY f g (z t)).IsProbIso
      (PMF.pi fun t : Fin n ↦ auxGraphPMF P_XY g (z t))
      (SimpleGraph.piOrProd fun a : Z ↦ (auxGraph P_XY f g a).orPow (k.count a))
      (PMF.pi fun a : Z ↦ PMF.pi fun _ : Fin (k.count a) ↦ auxGraphPMF P_XY g a) := by
  classical
  subst hk
  let eIdx := zFiberEquiv z
  let eIso₁ : (SimpleGraph.piOrProd fun t ↦ auxGraph P_XY f g (z t)) ≃g
      (SimpleGraph.piOrProd fun p : Σ a : Z, Fin ((empTypeOf z).count a) ↦
        auxGraph P_XY f g (z (eIdx p))) :=
    (SimpleGraph.Iso.piOrProdCongr eIdx fun _ ↦ SimpleGraph.Iso.refl).symm
  have hz_eq : ∀ p : Σ a : Z, Fin ((empTypeOf z).count a), z (eIdx p) = p.1 := fun ⟨a, i⟩ ↦
    (Finset.mem_filter.mp
      ((Finset.equivFin (Finset.univ.filter fun t : Fin n ↦ z t = a)).symm i).2).2
  let isoArg : (SimpleGraph.piOrProd fun p : Σ a : Z, Fin ((empTypeOf z).count a) ↦
      auxGraph P_XY f g (z (eIdx p))) ≃g
      SimpleGraph.piOrProd fun p : Σ a : Z, Fin ((empTypeOf z).count a) ↦
        auxGraph P_XY f g p.1 :=
    SimpleGraph.Iso.piOrProdCongr (Equiv.refl _) fun p ↦
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_rel_iff' := by rw [hz_eq p]; exact Iff.rfl }
  let eIso₂ : (SimpleGraph.piOrProd fun p : Σ a : Z, Fin ((empTypeOf z).count a) ↦
      auxGraph P_XY f g (z (eIdx p))) ≃g
      SimpleGraph.piOrProd (fun a : Z ↦
        SimpleGraph.piOrProd fun _ : Fin ((empTypeOf z).count a) ↦ auxGraph P_XY f g a) :=
    isoArg.trans
      (SimpleGraph.Iso.piOrProdSigma fun a (_ : Fin ((empTypeOf z).count a)) ↦
        auxGraph P_XY f g a)
  let eIso : (SimpleGraph.piOrProd fun t : Fin n ↦ auxGraph P_XY f g (z t)) ≃g
      SimpleGraph.piOrProd fun a : Z ↦ (auxGraph P_XY f g a).orPow ((empTypeOf z).count a) :=
    eIso₁.trans eIso₂
  refine ⟨eIso, fun x ↦ ?_⟩
  change (∏ a : Z, ∏ i : Fin ((empTypeOf z).count a),
      auxGraphPMF P_XY g a (eIso x a i)) = ∏ t : Fin n, auxGraphPMF P_XY g (z t) (x t)
  have heIso_val : ∀ a i, eIso x a i = x (eIdx ⟨a, i⟩) := fun a i ↦ by
    have h2 : eIso x a i = isoArg (eIso₁ x) ⟨a, i⟩ := rfl
    have h1 : isoArg (eIso₁ x) ⟨a, i⟩ = eIso₁ x ⟨a, i⟩ := by
      dsimp only [isoArg]
      exact SimpleGraph.Iso.piOrProdCongr_apply_apply (Equiv.refl _) _ _
        (⟨a, i⟩ : Σ b : Z, Fin ((empTypeOf z).count b))
    rw [h2, h1]
    exact SimpleGraph.Iso.piOrProdCongr_symm_apply eIdx _ x ⟨a, i⟩
  simp_rw [heIso_val]
  rw [← Fintype.prod_sigma']
  have hterm : (∏ p : Σ a : Z, Fin ((empTypeOf z).count a),
      auxGraphPMF P_XY g p.1 (x (eIdx p))) =
      ∏ p : Σ a : Z, Fin ((empTypeOf z).count a),
        auxGraphPMF P_XY g (z (eIdx p)) (x (eIdx p)) :=
    Finset.prod_congr rfl fun p _ ↦ by rw [hz_eq p]
  rw [hterm]
  exact eIdx.prod_comp fun t ↦ auxGraphPMF P_XY g (z t) (x t)

private noncomputable def typeFiberPMF [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y))
    (g : Y → Z) (n : ℕ) (k : EmpType Z n) (hk : typePMF P_XY g n k ≠ 0) :
    PMF {z : Fin n → Z // empTypeOf z = k} :=
  PMF.ofFintype (fun z ↦ (PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd)) z.1 *
      (typePMF P_XY g n k)⁻¹) (by
    rw [← Finset.sum_mul, ← Finset.sum_subtype (Finset.univ.filter fun z ↦ empTypeOf z = k)
      (fun _ ↦ by simp) (fun z ↦ (PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd)) z)]
    have hsum_T : ∑ z ∈ Finset.univ.filter (fun z : Fin n → Z ↦ empTypeOf z = k),
        (PMF.pi fun _ : Fin n ↦ P_XY.map (g ∘ Prod.snd)) z = typePMF P_XY g n k := by
      classical
      rw [typePMF_def, PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ ↦ by
        by_cases hzk : k = empTypeOf z
        · simp only [hzk, ↓reduceIte]
        · simp only [hzk, ↓reduceIte, eq_comm]
    rw [hsum_T, ENNReal.mul_inv_cancel hk ((typePMF P_XY g n).apply_ne_top k)])

private def typeFiberGraph [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y)) (f : X × Y → U)
    (g : Y → Z) (n : ℕ) (k : EmpType Z n) :
    SimpleGraph (Σ _ : {z : Fin n → Z // empTypeOf z = k}, Fin n → X) :=
  SimpleGraph.disjointUnion fun z : {z : Fin n → Z // empTypeOf z = k} ↦
    SimpleGraph.piOrProd fun t : Fin n ↦ auxGraph P_XY f g (z.1 t)

private noncomputable def typeFiberJointPMF [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y))
    (g : Y → Z) (n : ℕ) (k : EmpType Z n) (hk : typePMF P_XY g n k ≠ 0) :
    PMF (Σ _ : {z : Fin n → Z // empTypeOf z = k}, Fin n → X) :=
  PMF.sigmaMix (typeFiberPMF P_XY g n k hk) fun z ↦ PMF.pi fun t ↦ auxGraphPMF P_XY g (z.1 t)

private lemma typeFiberJointPMF_apply [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y))
    (g : Y → Z) (n : ℕ) (k : EmpType Z n) (hk : typePMF P_XY g n k ≠ 0)
    (z : {z : Fin n → Z // empTypeOf z = k}) (x : Fin n → X) :
    typeFiberJointPMF P_XY g n k hk ⟨z, x⟩ =
      nInputPMF P_XY g n (x, z.1) * (typePMF P_XY g n k)⁻¹ := by
  dsimp only [typeFiberJointPMF, typeFiberPMF]
  rw [PMF.sigmaMix_apply, PMF.ofFintype_apply, nInputPMF_apply_eq_prod_aux, PMF.pi_apply,
    PMF.pi_apply]
  ring

private lemma typeFiber_pos [Fintype Z] [DecidableEq Z] (P_XY : PMF (X × Y)) (g : Y → Z)
    {n : ℕ} {k : EmpType Z n} (hk : typePMF P_XY g n k ≠ 0)
    (z : {z : Fin n → Z // empTypeOf z = k}) (t : Fin n) :
    P_XY.map (g ∘ Prod.snd) (z.1 t) ≠ 0 := fun hzt0 ↦ by
  obtain ⟨z', hz', hz'k⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (((typePMF P_XY g n).mem_support_iff k).mpr hk)
  rcases z with ⟨z, hzk⟩
  dsimp only at *
  have hcnt : 0 < k.count (z t) := by
    rw [← hzk, empTypeOf_count]
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩⟩
  rw [← hz'k, empTypeOf_count] at hcnt
  obtain ⟨t', ht'⟩ := Finset.card_pos.mp hcnt
  have ht'_eq : z' t' = z t := (Finset.mem_filter.mp ht').2
  apply hz'
  rw [PMF.pi_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ t') (ht'_eq.symm ▸ hzt0)

private lemma chromaticEntropy_typeFiber [Fintype X] [Fintype Z] [DecidableEq Z]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) {n : ℕ} {k : EmpType Z n}
    (hk : typePMF P_XY g n k ≠ 0) :
    chromaticEntropy (typeFiberGraph P_XY f g n k) (typeFiberJointPMF P_XY g n k hk) =
      chromaticEntropy
        (SimpleGraph.piOrProd fun a : Z ↦ (auxGraph P_XY f g a).orPow (k.count a))
        (PMF.pi fun a : Z ↦ PMF.pi fun _ : Fin (k.count a) ↦ auxGraphPMF P_XY g a) := by
  obtain ⟨z', _, hz'⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (((typePMF P_XY g n).mem_support_iff k).mpr hk)
  let _ : Nonempty {z : Fin n → Z // empTypeOf z = k} := ⟨⟨z', hz'⟩⟩
  exact chromaticEntropy_disjointUnion_of_isProbIso _ (typeFiberPMF P_XY g n k hk) _ _ _
    fun z _ ↦ piOrProd_auxGraph_isProbIso_orPow P_XY f g z.1 k z.2

private lemma map_fst_isPrefixTypeColoring [Fintype Z] [DecidableEq Z] {α : Type*}
    {P_XY : PMF (X × Y)} {f : X × Y → U} {g : Y → Z} {n : ℕ}
    (c : (charGraph P_XY f g n).Coloring (EmpType Z n × α)) (hc : IsPrefixTypeColoring c) :
    ((nInputPMF P_XY g n).map c).map Prod.fst = typePMF P_XY g n := by
  rw [PMF.map_comp]
  have hcomp : (Prod.fst ∘ c : (Fin n → X) × (Fin n → Z) → EmpType Z n) =
      fun v ↦ empTypeOf v.2 := funext fun v ↦ hc v
  rw [hcomp, map_snd_nInputPMF]

private lemma fiberCond_map_isPrefixTypeColoring [Finite X] [Fintype Z] [DecidableEq Z]
    {α : Type*} {P_XY : PMF (X × Y)} {f : X × Y → U} {g : Y → Z} {n : ℕ}
    (c : (charGraph P_XY f g n).Coloring (EmpType Z n × α)) (hc : IsPrefixTypeColoring c)
    (k : EmpType Z n) (hk : typePMF P_XY g n k ≠ 0)
    (c_k : (Σ _ : {z : Fin n → Z // empTypeOf z = k}, Fin n → X) → EmpType Z n × α)
    (hc_eq : ∀ (z : {z : Fin n → Z // empTypeOf z = k}) (x : Fin n → X), c (x, z.1) = c_k ⟨z, x⟩) :
    ((nInputPMF P_XY g n).map c).fiberCond Prod.fst k
        (map_fst_isPrefixTypeColoring c hc ▸ hk) =
      (typeFiberJointPMF P_XY g n k hk).map c_k := by
  classical
  let _ := Fintype.ofFinite X
  ext ⟨k', a⟩
  rw [PMF.fiberCond_apply, map_fst_isPrefixTypeColoring c hc]
  by_cases hk' : k' = k
  · subst hk'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem]
    rw [PMF.map_apply, tsum_fintype, Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm]
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_sigma]
    have hterm : ∀ z : Fin n → Z,
        (∑ x : Fin n → X, if (k', a) = c (x, z) then
            nInputPMF P_XY g n (x, z) * (typePMF P_XY g n k')⁻¹ else 0) =
          if hz : empTypeOf z = k' then
            ∑ x : Fin n → X, if (k', a) = c_k ⟨⟨z, hz⟩, x⟩ then
              typeFiberJointPMF P_XY g n k' hk ⟨⟨z, hz⟩, x⟩ else 0
          else 0 := fun z ↦ by
      by_cases hz : empTypeOf z = k'
      · rw [dite_eq_left hz]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← hc_eq ⟨z, hz⟩ x, typeFiberJointPMF_apply]
      · rw [dite_eq_right hz]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hne : (k', a) ≠ c (x, z) := fun h ↦
          hz ((hc (x, z)).symm.trans (congrArg Prod.fst h.symm))
        simp [hne]
    trans (∑ z : Fin n → Z, if hz : empTypeOf z = k' then
        ∑ x : Fin n → X, if (k', a) = c_k ⟨⟨z, hz⟩, x⟩ then
          typeFiberJointPMF P_XY g n k' hk ⟨⟨z, hz⟩, x⟩ else 0 else 0)
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← hterm z]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases heq : (k', a) = c (x, z) <;> simp [heq]
    · symm
      let F : (Fin n → Z) → ℝ≥0∞ := fun z ↦ if hz : empTypeOf z = k' then
        ∑ x : Fin n → X, if (k', a) = c_k ⟨⟨z, hz⟩, x⟩ then
          typeFiberJointPMF P_XY g n k' hk ⟨⟨z, hz⟩, x⟩ else 0 else 0
      trans ∑ z : {z : Fin n → Z // empTypeOf z = k'}, F z.1
      · refine Fintype.sum_congr _ _ fun z ↦ ?_
        dsimp only [F]
        rw [dite_eq_left z.2]
        congr!
      · rw [← Finset.sum_subtype (Finset.univ.filter fun z : Fin n → Z ↦ empTypeOf z = k')
          (fun _ ↦ by simp) F, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : empTypeOf z = k' <;> simp [F, hz]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hk', not_false_eq_true,
      Set.indicator_of_notMem, zero_mul, PMF.map_apply]
    symm
    refine tsum_eq_zero_iff.mpr fun ⟨z, x⟩ ↦ ?_
    have hne : (k', a) ≠ c_k ⟨z, x⟩ := fun h ↦ by
      rw [← hc_eq z x] at h
      have h1 : k' = (c (x, z.1)).1 := congrArg Prod.fst h
      rw [hc (x, z.1), z.2] at h1
      exact hk' h1
    simp [hne]

private lemma prefixTypeEntropy_eq_sum [Fintype X] [Fintype Z] [DecidableEq Z]
    (P_XY : PMF (X × Y)) (f : X × Y → U) (g : Y → Z) (n : ℕ)
    (hpos : PairwiseSharedSIOnPos P_XY g) :
    prefixTypeEntropy P_XY f g n = pmfEntropyBase 2 (typePMF P_XY g n) +
      ∑ k : EmpType Z n, if typePMF P_XY g n k ≠ 0 then
        (typePMF P_XY g n k).toReal * chromaticEntropy
          (SimpleGraph.piOrProd fun a : Z ↦ (auxGraph P_XY f g a).orPow (k.count a))
          (PMF.pi fun a : Z ↦ PMF.pi fun _ : Fin (k.count a) ↦ auxGraphPMF P_XY g a)
      else 0 := by
  classical
  let qZ : PMF Z := P_XY.map (g ∘ Prod.snd)
  let pZ : PMF (Fin n → Z) := PMF.pi fun _ : Fin n ↦ qZ
  let T : PMF (EmpType Z n) := typePMF P_XY g n
  let G_k (k : EmpType Z n) :=
    SimpleGraph.piOrProd fun a : Z ↦ (auxGraph P_XY f g a).orPow (k.count a)
  let p_k (k : EmpType Z n) : PMF (∀ a : Z, Fin (k.count a) → X) :=
    PMF.pi fun a : Z ↦ PMF.pi fun _ : Fin (k.count a) ↦ auxGraphPMF P_XY g a
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine le_antisymm ?_ ?_
  · have hex_k : ∀ k : EmpType Z n, ∃ c :
        (typeFiberGraph P_XY f g n k).Coloring
          (Σ _ : {z : Fin n → Z // empTypeOf z = k}, Fin n → X),
        ∀ hk : T k ≠ 0,
          pmfEntropyBase 2 ((typeFiberJointPMF P_XY g n k hk).map c) =
            chromaticEntropy (typeFiberGraph P_XY f g n k)
              (typeFiberJointPMF P_XY g n k hk) := fun k ↦ by
      by_cases hk : T k ≠ 0
      · obtain ⟨c, hc⟩ := exists_coloring_eq_chromaticEntropy
          (typeFiberGraph P_XY f g n k) (typeFiberJointPMF P_XY g n k hk)
        exact ⟨c, fun _ ↦ hc⟩
      · exact ⟨(typeFiberGraph P_XY f g n k).selfColoring, fun hne ↦ absurd hne hk⟩
    choose c_k hc_k using hex_k
    let c : (charGraph P_XY f g n).Coloring (EmpType Z n × ((Fin n → X) × (Fin n → Z))) :=
      SimpleGraph.Coloring.mk
        (fun v ↦ if T (empTypeOf v.2) ≠ 0 then
            let p := c_k (empTypeOf v.2) ⟨⟨v.2, rfl⟩, v.1⟩
            (empTypeOf v.2, (p.2, p.1.1))
          else (empTypeOf v.2, v))
        fun {v w} hvw ↦ by
          rcases v with ⟨x, z⟩
          rcases w with ⟨x', z'⟩
          obtain ⟨hz, y, hy, hp, t₀, ht₀⟩ := charGraph_adj.mp hvw
          dsimp only at hz hy hp ht₀
          subst hz
          have hpos_z : ∀ t : Fin n, qZ (z t) ≠ 0 := fun t ↦
            (qZ.mem_support_iff (z t)).mp <|
              (PMF.mem_support_map_iff _ P_XY (z t)).mpr ⟨(x t, y t), (hp t).1, hy t⟩
          have hpZ_ne : pZ z ≠ 0 := by
            dsimp only [pZ]
            rw [PMF.pi_apply]
            exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ hpos_z t
          have hTk : T (empTypeOf z) ≠ 0 := (T.mem_support_iff (empTypeOf z)).mp <|
            (PMF.mem_support_map_iff _ pZ (empTypeOf z)).mpr ⟨z, hpZ_ne, rfl⟩
          simp only [ite_eq_left hTk, ne_eq, Prod.mk.injEq, true_and]
          intro heq
          have hadj_fib : (typeFiberGraph P_XY f g n (empTypeOf z)).Adj
              ⟨⟨z, rfl⟩, x⟩ ⟨⟨z, rfl⟩, x'⟩ := by
            dsimp only [typeFiberGraph]
            rw [SimpleGraph.disjointUnion_adj_mk_mk, SimpleGraph.piOrProd_adj]
            exact ⟨t₀, y t₀, hy t₀, (hp t₀).1, (hp t₀).2, ht₀⟩
          have heq_p : c_k (empTypeOf z) ⟨⟨z, rfl⟩, x⟩ =
              c_k (empTypeOf z) ⟨⟨z, rfl⟩, x'⟩ :=
            Sigma.ext (Subtype.ext heq.2) (heq_of_eq heq.1)
          exact (c_k (empTypeOf z)).valid hadj_fib heq_p
    have hc_pref : IsPrefixTypeColoring c := fun v ↦ by
      change (if T (empTypeOf v.2) ≠ 0 then
          let p := c_k (empTypeOf v.2) ⟨⟨v.2, rfl⟩, v.1⟩
          (empTypeOf v.2, (p.2, p.1.1))
        else (empTypeOf v.2, v)).1 = empTypeOf v.2
      split_ifs <;> rfl
    have hμ_fst := map_fst_isPrefixTypeColoring c hc_pref
    have hgrp := pmfShannonEntropyReal_grouping ((nInputPMF P_XY g n).map c) Prod.fst
    have hfst_ent : pmfShannonEntropyReal (((nInputPMF P_XY g n).map c).map Prod.fst) =
        pmfShannonEntropyReal T := by rw [hμ_fst]
    have hfib_ent : ∀ (k : EmpType Z n) (hk : T k ≠ 0)
        (hk' : (((nInputPMF P_XY g n).map c).map Prod.fst) k ≠ 0),
        pmfShannonEntropyReal (((nInputPMF P_XY g n).map c).fiberCond Prod.fst k hk') =
          Real.log 2 * chromaticEntropy (G_k k) (p_k k) := fun k hk _ ↦ by
      let emb : (Σ _ : {z : Fin n → Z // empTypeOf z = k}, Fin n → X) →
          EmpType Z n × ((Fin n → X) × (Fin n → Z)) := fun p ↦ (k, (p.2, p.1.1))
      have hemb_inj : Function.Injective emb := fun ⟨z₁, x₁⟩ ⟨z₂, x₂⟩ h ↦ by
        simp only [emb, Prod.mk.injEq] at h
        have hx : x₁ = x₂ := h.2.1
        have hz : z₁ = z₂ := Subtype.ext h.2.2
        subst hx; subst hz; rfl
      have hc_eq : ∀ (z : {z : Fin n → Z // empTypeOf z = k}) (x : Fin n → X),
          c (x, z.1) = emb (c_k k ⟨z, x⟩) := fun ⟨z, hzk⟩ x ↦ by
        subst hzk
        change (if T (empTypeOf z) ≠ 0 then
            let p := c_k (empTypeOf z) ⟨⟨z, rfl⟩, x⟩
            (empTypeOf z, (p.2, p.1.1))
          else (empTypeOf z, (x, z))) = emb (c_k (empTypeOf z) ⟨⟨z, rfl⟩, x⟩)
        rw [ite_eq_left hk]
      rw [fiberCond_map_isPrefixTypeColoring c hc_pref k hk (emb ∘ c_k k) hc_eq,
        ← PMF.map_comp, pmfShannonEntropyReal_map_of_injective _ hemb_inj]
      have hmin := hc_k k hk
      have hbase := pmfEntropyBase_two_eq ((typeFiberJointPMF P_XY g n k hk).map (c_k k))
      rw [hmin, chromaticEntropy_typeFiber P_XY f g hk] at hbase
      rw [hbase, mul_div_cancel₀ _ hlog2.ne']
    have hsum_fib : (∑ k : EmpType Z n, if hk' : (((nInputPMF P_XY g n).map c).map Prod.fst) k ≠ 0
          then (((nInputPMF P_XY g n).map c).map Prod.fst k).toReal *
            pmfShannonEntropyReal (((nInputPMF P_XY g n).map c).fiberCond Prod.fst k hk')
          else 0) / Real.log 2 =
        ∑ k : EmpType Z n, if T k ≠ 0 then
          (T k).toReal * chromaticEntropy (G_k k) (p_k k) else 0 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : T k = 0
      · have hk' : ¬ (((nInputPMF P_XY g n).map c).map Prod.fst) k ≠ 0 := by
          rw [hμ_fst]
          exact not_not.mpr hk
        rw [dite_eq_right hk', ite_eq_right (not_not.mpr hk), zero_div]
      · have hk' : (((nInputPMF P_XY g n).map c).map Prod.fst) k ≠ 0 := by rwa [hμ_fst]
        rw [dite_eq_left hk', ite_eq_left hk, hfib_ent k hk hk', show
          (((nInputPMF P_XY g n).map c).map Prod.fst k).toReal = (T k).toReal by rw [hμ_fst]]
        field_simp [hlog2.ne']
    have hent_c : pmfEntropyBase 2 ((nInputPMF P_XY g n).map c) =
        pmfEntropyBase 2 T + ∑ k : EmpType Z n, if T k ≠ 0 then
          (T k).toReal * chromaticEntropy (G_k k) (p_k k) else 0 := by
      rw [pmfEntropyBase_two_eq, pmfEntropyBase_two_eq, hgrp, add_div, hfst_ent, hsum_fib]
    exact hent_c ▸ prefixTypeEntropy_le P_XY f g n c hc_pref
  · obtain ⟨c₀, hc₀, _⟩ := exists_coloring_eq_prefixTypeEntropy P_XY f g n
    refine le_csInf ⟨pmfEntropyBase 2 ((nInputPMF P_XY g n).map c₀), ⟨⟨c₀, hc₀⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    dsimp only
    have hμ_fst := map_fst_isPrefixTypeColoring c hc
    have hgrp := pmfShannonEntropyReal_grouping ((nInputPMF P_XY g n).map c) Prod.fst
    have hfst_ent : pmfShannonEntropyReal (((nInputPMF P_XY g n).map c).map Prod.fst) =
        pmfShannonEntropyReal T := by rw [hμ_fst]
    have hterm_le : ∀ k : EmpType Z n,
        (if T k ≠ 0 then (T k).toReal * chromaticEntropy (G_k k) (p_k k) else 0) ≤
          (if hk : ((nInputPMF P_XY g n).map c).map Prod.fst k ≠ 0 then
            (((nInputPMF P_XY g n).map c).map Prod.fst k).toReal *
              pmfShannonEntropyReal (((nInputPMF P_XY g n).map c).fiberCond Prod.fst k hk)
          else 0) / Real.log 2 := fun k ↦ by
      by_cases hk : T k = 0
      · have hk' : ¬ ((nInputPMF P_XY g n).map c).map Prod.fst k ≠ 0 := by
          rw [hμ_fst]
          exact not_not.mpr hk
        rw [ite_eq_right (not_not.mpr hk), dite_eq_right hk', zero_div]
      · have hk' : ((nInputPMF P_XY g n).map c).map Prod.fst k ≠ 0 := by rwa [hμ_fst]
        rw [ite_eq_left hk, dite_eq_left hk']
        let c_fib : (typeFiberGraph P_XY f g n k).Coloring
            (EmpType Z n × ((Fin n → X) × (Fin n → Z))) :=
          SimpleGraph.Coloring.mk (fun p ↦ c (p.2, p.1.1)) fun {p₁ p₂} hp₁₂ ↦ by
            rcases p₁ with ⟨z₁, x₁⟩
            rcases p₂ with ⟨z₂, x₂⟩
            dsimp only [typeFiberGraph] at hp₁₂
            rw [SimpleGraph.disjointUnion_adj] at hp₁₂
            obtain ⟨hz_eq, hadj⟩ := hp₁₂
            dsimp only at hz_eq hadj
            subst hz_eq
            rw [SimpleGraph.piOrProd_adj] at hadj
            obtain ⟨t₀, y₀, hy₀, hp1, hp2, hf⟩ := hadj
            have hshare : ∀ t : Fin n, ∃ y : Y,
                g y = z₁.1 t ∧ P_XY (x₁ t, y) ≠ 0 ∧ P_XY (x₂ t, y) ≠ 0 :=
              fun t ↦ hpos (z₁.1 t) (typeFiber_pos P_XY g hk z₁ t) (x₁ t) (x₂ t)
            choose y_share hy_g hy_p1 hy_p2 using hshare
            have hadj_char : (charGraph P_XY f g n).Adj (x₁, z₁.1) (x₂, z₁.1) := by
              refine charGraph_adj.mpr ⟨rfl, fun t ↦ if t = t₀ then y₀ else y_share t,
                fun t ↦ ?_, fun t ↦ ?_, t₀, ?_⟩
              · by_cases ht : t = t₀ <;> simp [ht, hy₀, hy_g]
              · by_cases ht : t = t₀ <;> simp [ht, hp1, hp2, hy_p1, hy_p2]
              · simpa using hf
            exact c.valid hadj_char
        have hfib_le := chromaticEntropy_le (typeFiberJointPMF P_XY g n k hk) c_fib
        rw [chromaticEntropy_typeFiber P_XY f g hk,
          ← fiberCond_map_isPrefixTypeColoring c hc k hk c_fib (fun _ _ ↦ rfl),
          pmfEntropyBase_two_eq] at hfib_le
        rw [mul_div_assoc, show (((nInputPMF P_XY g n).map c).map Prod.fst k).toReal =
          (T k).toReal by rw [hμ_fst]]
        exact mul_le_mul_of_nonneg_left hfib_le ENNReal.toReal_nonneg
    rw [pmfEntropyBase_two_eq, pmfEntropyBase_two_eq, hgrp, add_div, hfst_ent, Finset.sum_div]
    exact add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ hterm_le k)

/-- Asymptotic normalized prefix-type chromatic entropy limit under `PairwiseSharedSIOnPos`:
$\frac{1}{n} \inf_{c \in \mathcal{S}_n} H(c(X^n, Z^n)) \to \sum_z P_{g(Y)}(z) H_\kappa(G^f_z)$
as $n \to \infty$. -/
theorem tendsto_prefixTypeEntropy_div [Fintype X] [Fintype Z] [DecidableEq Z]
    {P_XY : PMF (X × Y)} {g : Y → Z} (h : PairwiseSharedSIOnPos P_XY g) (f : X × Y → U) :
    Tendsto (fun n : ℕ ↦ prefixTypeEntropy P_XY f g n / (n : ℝ)) atTop
      (𝓝 (∑ z : Z, (P_XY.map (g ∘ Prod.snd) z).toReal *
        kornerEntropy (auxGraph P_XY f g z) (auxGraphPMF P_XY g z))) := by
  let qZ : PMF Z := P_XY.map (g ∘ Prod.snd)
  let L : ℝ := ∑ z : Z, (qZ z).toReal *
    kornerEntropy (auxGraph P_XY f g z) (auxGraphPMF P_XY g z)
  have hsum_L : ∀ n : ℕ,
      (∑ k : EmpType Z n, (typePMF P_XY g n k).toReal *
        ∑ a : Z, (k.count a : ℝ) *
          kornerEntropy (auxGraph P_XY f g a) (auxGraphPMF P_XY g a)) = (n : ℝ) * L := fun n ↦ by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow : ∀ a : Z, (∑ k : EmpType Z n, (typePMF P_XY g n k).toReal *
        ((k.count a : ℝ) * kornerEntropy (auxGraph P_XY f g a) (auxGraphPMF P_XY g a))) =
        ((n : ℝ) * (qZ a).toReal) *
          kornerEntropy (auxGraph P_XY f g a) (auxGraphPMF P_XY g a) := fun a ↦ by
      dsimp only [qZ]
      simp_rw [← mul_assoc, ← Finset.sum_mul, sum_typePMF_mul_count]
    dsimp only [L]
    simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
  have hlower : ∀ n : ℕ, (n : ℝ) * L ≤ prefixTypeEntropy P_XY f g n := fun n ↦ by
    rw [prefixTypeEntropy_eq_sum P_XY f g n h]
    have hT_nn : 0 ≤ pmfEntropyBase 2 (typePMF P_XY g n) := pmfEntropyBase_nonneg 2 _
    have hterm : ∀ k : EmpType Z n,
        (typePMF P_XY g n k).toReal * ∑ a : Z, (k.count a : ℝ) *
          kornerEntropy (auxGraph P_XY f g a) (auxGraphPMF P_XY g a) ≤
        if typePMF P_XY g n k ≠ 0 then
          (typePMF P_XY g n k).toReal * chromaticEntropy
            (SimpleGraph.piOrProd fun a : Z ↦ (auxGraph P_XY f g a).orPow (k.count a))
            (PMF.pi fun a : Z ↦ PMF.pi fun _ : Fin (k.count a) ↦ auxGraphPMF P_XY g a)
        else 0 := fun k ↦ by
      by_cases hk : typePMF P_XY g n k = 0
      · simp [hk]
      · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hkor : (∑ a : Z, (k.count a : ℝ) *
            kornerEntropy (auxGraph P_XY f g a) (auxGraphPMF P_XY g a)) =
            kornerEntropy
              (SimpleGraph.piOrProd fun a : Z ↦ (auxGraph P_XY f g a).orPow (k.count a))
              (PMF.pi fun a : Z ↦
                PMF.pi fun _ : Fin (k.count a) ↦ auxGraphPMF P_XY g a) := by
          rw [kornerEntropy_piOrProd]
          exact Finset.sum_congr rfl fun a _ ↦ (kornerEntropy_orPow _ _ _).symm
        rw [hkor]
        exact kornerEntropy_le_chromaticEntropy _ _
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hterm k
    rw [hsum_L n] at hsum_le
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁, huni⟩ := exists_forall_sum_eq_chromaticEntropy_piOrProd_orPow_le
    (fun a : Z ↦ auxGraph P_XY f g a) (fun a : Z ↦ auxGraphPMF P_XY g a) (by positivity : 0 < ε / 2)
  have hlim_log := tendsto_card_mul_logb_succ_div_zero (Fintype.card Z)
  rw [Metric.tendsto_atTop] at hlim_log
  obtain ⟨N₂, hN₂⟩ := hlim_log (ε / 2) (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlo : L ≤ prefixTypeEntropy P_XY f g n / (n : ℝ) :=
    (le_div_iff₀ hn_pos).mpr ((mul_comm (n : ℝ) L) ▸ hlower n)
  have hT_le : pmfEntropyBase 2 (typePMF P_XY g n) ≤
      (Fintype.card Z : ℝ) * Real.logb 2 (n + 1) := by
    have hcard_le : (Fintype.card (EmpType Z n) : ℝ) ≤ ((n + 1 : ℝ)) ^ Fintype.card Z := by
      exact_mod_cast card_empType_le (Z := Z) n
    have hpos : (0 : ℝ) < Fintype.card (EmpType Z n) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (typePMF P_XY g n).support_nonempty.nonempty)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hcard_le
    rw [Real.logb_pow] at hlog
    exact (pmfEntropyBase_le_logb_card (typePMF P_XY g n)).trans hlog
  have hhi_sum : prefixTypeEntropy P_XY f g n ≤
      (n : ℝ) * L + (n : ℝ) * (ε / 2) + (Fintype.card Z : ℝ) * Real.logb 2 (n + 1) := by
    rw [prefixTypeEntropy_eq_sum P_XY f g n h]
    have hterm : ∀ k : EmpType Z n,
        (if typePMF P_XY g n k ≠ 0 then
          (typePMF P_XY g n k).toReal * chromaticEntropy
            (SimpleGraph.piOrProd fun a : Z ↦ (auxGraph P_XY f g a).orPow (k.count a))
            (PMF.pi fun a : Z ↦ PMF.pi fun _ : Fin (k.count a) ↦ auxGraphPMF P_XY g a)
        else 0) ≤
          (typePMF P_XY g n k).toReal *
            ((∑ a : Z, (k.count a : ℝ) *
              kornerEntropy (auxGraph P_XY f g a) (auxGraphPMF P_XY g a)) +
              (n : ℝ) * (ε / 2)) := fun k ↦ by
      by_cases hk : typePMF P_XY g n k = 0
      · simp [hk]
      · simp only [hk, ne_eq, not_false_eq_true, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (huni n hn₁ k.count k.sum_eq) ENNReal.toReal_nonneg
    have hsum_le : (∑ k : EmpType Z n, if typePMF P_XY g n k ≠ 0 then
          (typePMF P_XY g n k).toReal * chromaticEntropy
            (SimpleGraph.piOrProd fun a : Z ↦ (auxGraph P_XY f g a).orPow (k.count a))
            (PMF.pi fun a : Z ↦ PMF.pi fun _ : Fin (k.count a) ↦ auxGraphPMF P_XY g a)
        else 0) ≤ (n : ℝ) * L + (n : ℝ) * (ε / 2) := by
      have hrhs : (∑ k : EmpType Z n, (typePMF P_XY g n k).toReal *
          ((∑ a : Z, (k.count a : ℝ) *
            kornerEntropy (auxGraph P_XY f g a) (auxGraphPMF P_XY g a)) +
            (n : ℝ) * (ε / 2))) = (n : ℝ) * L + (n : ℝ) * (ε / 2) := by
        simp_rw [mul_add, Finset.sum_add_distrib, hsum_L, ← Finset.sum_mul,
          (typePMF P_XY g n).sum_toReal_eq_one, one_mul]
      exact (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq hrhs
    linarith
  have hlog_lt : ((Fintype.card Z : ℝ) * Real.logb 2 (n + 1)) / (n : ℝ) < ε / 2 := by
    have h2 := hN₂ n hn₂
    rw [Real.dist_eq, sub_zero, abs_lt] at h2
    exact h2.2
  have hhi_div : prefixTypeEntropy P_XY f g n / (n : ℝ) ≤
      L + ε / 2 + ((Fintype.card Z : ℝ) * Real.logb 2 (n + 1)) / (n : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hhi_sum hn_pos.le
    refine hdiv.trans_eq ?_
    rw [add_div, add_div, mul_div_cancel_left₀ _ hn_pos.ne', mul_div_cancel_left₀ _ hn_pos.ne']
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Sublinear remainder formulation of the prefix-type rate limit under `PairwiseSharedSIOnPos`:
$\frac{1}{n}\bigl(\inf_{c \in \mathcal{S}_n} H(c(X^n, Z^n)) -
n \sum_z P_{g(Y)}(z) H_\kappa(G^f_z)\bigr) \to 0$ as $n \to \infty$. -/
theorem lemma_proofA3 [Fintype X] [Fintype Z] [DecidableEq Z]
    {P_XY : PMF (X × Y)} {g : Y → Z} (h : PairwiseSharedSIOnPos P_XY g) (f : X × Y → U) :
    Tendsto (fun n : ℕ ↦
        (prefixTypeEntropy P_XY f g n -
          (n : ℝ) * ∑ z : Z, (P_XY.map (g ∘ Prod.snd) z).toReal *
            kornerEntropy (auxGraph P_XY f g z) (auxGraphPMF P_XY g z)) / (n : ℝ))
      atTop (𝓝 0) := by
  let L : ℝ := ∑ z : Z, (P_XY.map (g ∘ Prod.snd) z).toReal *
    kornerEntropy (auxGraph P_XY f g z) (auxGraphPMF P_XY g z)
  have hlim := (tendsto_prefixTypeEntropy_div h f).sub_const L
  rw [sub_self] at hlim
  refine hlim.congr' <| (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [L]
  rw [sub_div, mul_div_cancel_left₀ _ hn_pos]

/-- Single-letter optimal rate formula under `PairwiseSharedSIOnPos`:
$R^* = \sum_{z \in \mathcal{Z}} P_{g(Y)}(z) H_\kappa(G^f_z)$. -/
theorem optimalRate_of_pairwiseSharedSIOnPos [Fintype X] [Fintype Z]
    {P_XY : PMF (X × Y)} {g : Y → Z} (h : PairwiseSharedSIOnPos P_XY g) (f : X × Y → U) :
    optimalRate P_XY f g =
      ∑ z : Z, (P_XY.map (g ∘ Prod.snd) z).toReal *
        kornerEntropy (auxGraph P_XY f g z) (auxGraphPMF P_XY g z) := by
  classical
  have hlim_chi := tendsto_chromaticEntropy_charGraph_div_optimalRate P_XY f g
  have hlim_gap := (lemma_proofA1 P_XY f g).2
  have hlim_pref := tendsto_prefixTypeEntropy_div h f
  have hlim_sum : Tendsto (fun n : ℕ ↦ prefixTypeEntropy P_XY f g n / (n : ℝ)) atTop
      (𝓝 (optimalRate P_XY f g)) := by
    have hadd := hlim_chi.add hlim_gap
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    ring
  exact tendsto_nhds_unique hlim_sum hlim_pref

/-- Single-letter optimal rate under `PairwiseSharedSI`:
$R^* = \sum_{z \in \mathcal{Z}} P_{g(Y)}(z) H_\kappa(G^f_z)$. -/
theorem optimalRate_of_pairwiseSharedSI [Fintype X] [Fintype Z]
    {P_XY : PMF (X × Y)} {g : Y → Z} (h : PairwiseSharedSI P_XY g) (f : X × Y → U) :
    optimalRate P_XY f g =
      ∑ z : Z, (P_XY.map (g ∘ Prod.snd) z).toReal *
        kornerEntropy (auxGraph P_XY f g z) (auxGraphPMF P_XY g z) :=
  optimalRate_of_pairwiseSharedSIOnPos h.onPos f

end PrefixTypeProof

/-! ### 4. Concrete Disjoint-Union Witnesses -/

section Witnesses

/-- Concrete disjoint-union witness
$(C_4, \mathrm{Unif}(\{0, \dots, 3\})) \sqcup (K_4, \mathrm{Unif}(\{0, \dots, 3\}))$ with component
weights $1/5$ and $4/5$, producing vertex weights $1/20$ and $1/5$ and verifying adjacent vs.
non-adjacent vertex pairs. -/
theorem figDisjoint_witness :
    let G : Bool → SimpleGraph (Fin 4) := fun b ↦ if b then ⊤ else cycleGraph 4
    let q : PMF Bool := PMF.ofFintype
      (fun b : Bool ↦ ((if b then (4 / 5 : ℝ≥0) else 1 / 5 : ℝ≥0) : ℝ≥0∞))
      (by rw [Fintype.sum_bool, ← ENNReal.coe_add]; norm_cast; norm_num)
    let p : Bool → PMF (Fin 4) := fun _ ↦ PMF.uniformFintype (Fin 4)
    (∀ i : Fin 4, PMF.sigmaMix q p ⟨false, i⟩ = 1 / 20 ∧
        PMF.sigmaMix q p ⟨true, i⟩ = 1 / 5) ∧
      (¬ (SimpleGraph.disjointUnion G).Adj ⟨false, 0⟩ ⟨true, 0⟩ ∧
        ¬ (SimpleGraph.disjointUnion G).Adj ⟨false, 0⟩ ⟨false, 2⟩ ∧
        (SimpleGraph.disjointUnion G).Adj ⟨false, 0⟩ ⟨false, 1⟩ ∧
        (SimpleGraph.disjointUnion G).Adj ⟨true, 0⟩ ⟨true, 2⟩) := by
  intro G q p
  have h4 : ((4 : ℕ) : ℝ≥0∞)⁻¹ = (((4 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, Nat.cast_ofNat]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [PMF.sigmaMix_apply, PMF.ofFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin]
    rw [ite_eq_right Bool.false_ne_true, h4, ← ENNReal.coe_mul]
    norm_cast
    norm_num
  · rw [PMF.sigmaMix_apply, PMF.ofFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin]
    rw [ite_eq_left rfl, h4, ← ENNReal.coe_mul]
    norm_cast
    norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp
    · rw [SimpleGraph.disjointUnion_adj_mk_mk]
      dsimp [G]
      decide
    · rw [SimpleGraph.disjointUnion_adj_mk_mk]
      dsimp [G]
      decide
    · rw [SimpleGraph.disjointUnion_adj_mk_mk]
      dsimp [G]
      decide

/-- Exact chromatic entropy evaluation for `(cycleGraph 4, PMF.uniformFintype (Fin 4))` and a
disjoint union of two copies with unequal component weights $1/5$ and $4/5$, illustrating
`lemma_proofA2`. -/
theorem lemma_proofA2_cycleGraph_witness :
    let G : Bool → SimpleGraph (Fin 4) := fun _ ↦ cycleGraph 4
    let q : PMF Bool := PMF.ofFintype
      (fun b : Bool ↦ ((if b then (4 / 5 : ℝ≥0) else 1 / 5 : ℝ≥0) : ℝ≥0∞))
      (by rw [Fintype.sum_bool, ← ENNReal.coe_add]; norm_cast; norm_num)
    let p : Bool → PMF (Fin 4) := fun _ ↦ PMF.uniformFintype (Fin 4)
    chromaticEntropy (cycleGraph 4) (PMF.uniformFintype (Fin 4)) = 1 ∧
      chromaticEntropy (SimpleGraph.disjointUnion G) (PMF.sigmaMix q p) = 1 := by
  intro G q p
  have hiso : cycleGraph 4 = SimpleGraph.comap (fun i : Fin 4 ↦ decide (i = 0 ∨ i = 2)) ⊤ := by
    ext i j
    revert i j
    decide
  have hmap : (PMF.uniformFintype (Fin 4)).map (fun i : Fin 4 ↦ decide (i = 0 ∨ i = 2)) =
      PMF.uniformFintype Bool := by
    ext b
    rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply, Fintype.card_bool]
    have h4 : ((4 : ℕ) : ℝ≥0∞)⁻¹ = (((4 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, Nat.cast_ofNat]
    have h2 : ((2 : ℕ) : ℝ≥0∞)⁻¹ = (((2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, Nat.cast_ofNat]
    cases b
    · simp only [PMF.uniformFintype_apply, Fintype.card_fin, Fin.sum_univ_four, Fin.isValue]
      rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
        ite_eq_left (by decide), zero_add, add_zero, h4, h2, ← ENNReal.coe_add]
      norm_cast
      norm_num
    · simp only [PMF.uniformFintype_apply, Fintype.card_fin, Fin.sum_univ_four, Fin.isValue]
      rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
        ite_eq_right (by decide), add_zero, add_zero, h4, h2, ← ENNReal.coe_add]
      norm_cast
      norm_num
  have hchi : chromaticEntropy (cycleGraph 4) (PMF.uniformFintype (Fin 4)) = 1 := by
    rw [hiso, chromaticEntropy_comap_top, hmap, pmfEntropyBase_two_eq,
      (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl, Fintype.card_bool, Nat.cast_ofNat,
      div_self (Real.log_pos (by norm_num)).ne']
  refine ⟨hchi, ?_⟩
  rw [lemma_proofA2 G q p false fun _ ↦ SimpleGraph.IsProbIso.refl _ _, hchi]

end Witnesses

end Papers.arxiv_2211_03649

end


