module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingli Ran, Yaoyao Zhang, Zhao Zhang, "A
   parallel algorithm for minimum weight set cover with small neighborhood property",
   arXiv:2202.03872, https://arxiv.org/abs/2202.03872. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03872.DeletionProb
public import Papers.arxiv_2202_03872.ForwardPhase
public import Papers.arxiv_2202_03872.LayeredMIS
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deletion Phase (Algorithm 2), Full Algorithm 1, and Lemmas 3.1–3.2

Formalizes Algorithm 2 (`Delete`, `main.tex:288-326`) with the sharp `L(e)` Line-9 repair (see
`Line9Counterexample.lean` for the refutation of literal Line 9, `main.tex:303`) and the full
Algorithm 1 (`ParaMinSC-SNC`, `main.tex:232-261`), together with:

* **Lemma 3.1 (`lemma_lem1105_isCover`, `main.tex:348-361`)**: The output `A'` of Algorithm 1
  is deterministically a feasible set cover of `G`.
* **Lemma 3.2 Claim 1 (`baseGroupUnion_freq_le_sq`, `main.tex:381-398`)**: After Line 10,
  `|N_{B_k}(e)| ≤ τ` for `e ∈ I` and `|N_{B_k}(e)| ≤ τ²` for all `e ∈ F^k`.
* **Lemma 3.2(i) & (ii) (`lemma_lem11_primal_slackness`, `lemma_lem11_dual_bounds`,
  `main.tex:365-527`)**: With probability at least `1 - 1 / n`, every `e ∈ ⋃_{j=1}^L F^j` is
  covered by at most `τ` sets of `A'`, and every `S ∈ A'` satisfies
  `(1 - ε) w(S) ≤ ∑_{e ∈ S ∩ X} y(e) ≤ w(S)`.
* **End-to-end Luby-MIS instantiation (`paraMinSCLuby`, `paraMinSCLuby_spec`)**: replaces the
  abstract MIS step with `Cslib.Algorithms.Lean.LubyMIS.lubyMIS` (`O(log n)` rounds on `O(n)`
  machines), establishing feasibility, dual bounds, and primal slackness jointly with
  probability at least `1 - 1 / n`.

## Main definitions

* `Papers.arxiv_2202_03872.chooseBaseGroup`, `baseGroupUnion`: repaired Line 9–10 base-group
  selection (`main.tex:303-304`).
* `Papers.arxiv_2202_03872.deletePMF`, `paraMinSC`, `deleteLubyPMF`, `paraMinSCLuby`:
  Algorithm 2 (`Delete`) and Algorithm 1 (`ParaMinSC-SNC`).

## Main results

* `Papers.arxiv_2202_03872.lemma_lem1105_isCover`: Lemma 3.1 (`lem1105`).
* `Papers.arxiv_2202_03872.lemma_lem11_primal_slackness`: Lemma 3.2(i) (`lem11`).
* `Papers.arxiv_2202_03872.lemma_lem11_dual_bounds`: Lemma 3.2(ii) (`lem11`).
* `Papers.arxiv_2202_03872.paraMinSCLuby_spec`: end-to-end Algorithm 1 with parallel Luby MIS.
-/

public section

namespace Papers.arxiv_2202_03872

open scoped BigOperators ENNReal

section BaseGroupSelection

variable {α : Type*} [DecidableEq α]

/-- Selects a `τ`-base group set `B(e)` for `e` restricted to
`(⋃_{j ≥ L(e)} Z_j, N_B(e))` (sharp repair of Algorithm 2 Line 9, `main.tex:303`). -/
noncomputable def chooseBaseGroup (τ : ℕ) (layers : List (Finset α))
    (B : Finset (Finset α)) (e : α) : Finset (Finset α) := by
  classical
  exact if h : IsTauCollapsible τ e (upperUnion layers (layerLevel layers e)) (neighborhood B e)
    then (isTauCollapsible_iff.mp h).choose
    else ∅

/-- Union `⋃_{e ∈ I} B(e)` constructed in Algorithm 2 Line 10 (`main.tex:304`). -/
noncomputable def baseGroupUnion (τ : ℕ) (layers : List (Finset α))
    (B : Finset (Finset α)) (I : Finset α) : Finset (Finset α) :=
  I.biUnion (chooseBaseGroup τ layers B)

/-- Specification of `chooseBaseGroup` for any element `e ∈ upperUnion (layerDecomp G τ) 0`
when `G.HasTauSNC τ` and `B ⊆ G.sets`. -/
theorem chooseBaseGroup_spec {G : SetSystem α} {τ : ℕ} (hsnc : G.HasTauSNC τ)
    {B : Finset (Finset α)} (hBG : B ⊆ G.sets) {e : α}
    (he : e ∈ upperUnion (layerDecomp G τ) 0) :
    IsBaseGroupSet τ e
      (upperUnion (layerDecomp G τ) (layerLevel (layerDecomp G τ) e))
      (neighborhood B e)
      (chooseBaseGroup τ (layerDecomp G τ) B e) := by
  have hld := isLayerDecomp_layerDecomp hsnc
  obtain ⟨hlt, _, heLayer⟩ := layerLevel_spec_of_mem_upperUnion hld.pairwise_disjoint he
  have heSNC : IsTauSNCElement G.sets τ
      (upperUnion (layerDecomp G τ) (layerLevel (layerDecomp G τ) e)) e :=
    isTauSNCElement_of_mem_layerDecomp hsnc hlt heLayer
  have hcol : IsTauCollapsible τ e
      (upperUnion (layerDecomp G τ) (layerLevel (layerDecomp G τ) e)) (neighborhood B e) :=
    heSNC.collapsible_of_subset ((neighborhood_subset B e).trans hBG)
  unfold chooseBaseGroup
  simp only [hcol, ↓reduceDIte]
  exact (isTauCollapsible_iff.mp hcol).choose_spec

/-- Every set in `chooseBaseGroup` belongs to `neighborhood B e`. -/
theorem chooseBaseGroup_subset_neighborhood (τ : ℕ)
    (layers : List (Finset α)) (B : Finset (Finset α)) (e : α) :
    chooseBaseGroup τ layers B e ⊆ neighborhood B e := by
  unfold chooseBaseGroup
  split_ifs with h
  · have hspec := (isBaseGroupSet_iff.mp (isTauCollapsible_iff.mp h).choose_spec).1
    exact hspec.trans (neighborhood_subset _ e)
  · exact Finset.empty_subset _

/-- Every set in `chooseBaseGroup` has cardinality at most `τ`. -/
theorem card_chooseBaseGroup_le (τ : ℕ)
    (layers : List (Finset α)) (B : Finset (Finset α)) (e : α) :
    (chooseBaseGroup τ layers B e).card ≤ τ := by
  unfold chooseBaseGroup
  split_ifs with h
  · exact (isBaseGroupSet_iff.mp (isTauCollapsible_iff.mp h).choose_spec).2.1
  · simp

/-- `baseGroupUnion` is a subcollection of `B`. -/
theorem baseGroupUnion_subset (τ : ℕ)
    (layers : List (Finset α)) (B : Finset (Finset α)) (I : Finset α) :
    baseGroupUnion τ layers B I ⊆ B := by
  intro S hS
  obtain ⟨e, _, hSe⟩ := Finset.mem_biUnion.mp hS
  exact neighborhood_subset B e (chooseBaseGroup_subset_neighborhood τ layers B e hSe)

/-- Every set in `baseGroupUnion` contains some element of `I` (`main.tex:409`). -/
theorem baseGroupUnion_covered_by_I (τ : ℕ)
    (layers : List (Finset α)) (B : Finset (Finset α)) (I : Finset α)
    {S : Finset α} (hS : S ∈ baseGroupUnion τ layers B I) :
    ∃ e' ∈ I, e' ∈ S := by
  obtain ⟨e', he'I, hSe'⟩ := Finset.mem_biUnion.mp hS
  exact ⟨e', he'I, (mem_neighborhood_iff.mp
    (chooseBaseGroup_subset_neighborhood τ layers B e' hSe')).2⟩

/-- **Equation (`eq1228-1`, `main.tex:383-386`)**: for every `e ∈ I` in an independent set `I`,
`N_{B_base}(e) = B(e)`, hence `|N_{B_base}(e)| ≤ τ`. -/
theorem baseGroupUnion_neighborhood_of_mem_I {τ : ℕ}
    {layers : List (Finset α)} {B : Finset (Finset α)} {I : Finset α}
    (hIndep : (neighborGraph B).IsIndepSet (I : Set α)) {e : α} (heI : e ∈ I) :
    neighborhood (baseGroupUnion τ layers B I) e = chooseBaseGroup τ layers B e := by
  ext S
  simp only [mem_neighborhood_iff, baseGroupUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨e', he'I, hSe'⟩, heS⟩
    have hSe'N := chooseBaseGroup_subset_neighborhood τ layers B e' hSe'
    have hSB := neighborhood_subset B e' hSe'N
    have he'S := (mem_neighborhood_iff.mp hSe'N).2
    by_cases hEq : e' = e
    · subst hEq; exact hSe'
    · exfalso
      exact hIndep he'I heI hEq (neighborGraph_adj_iff.mpr ⟨hEq, S, hSB, he'S, heS⟩)
  · intro hSe
    have hSeN := chooseBaseGroup_subset_neighborhood τ layers B e hSe
    exact ⟨⟨e, heI, hSe⟩, (mem_neighborhood_iff.mp hSeN).2⟩

/-- For every `e ∈ I`, `|N_{B_base}(e)| ≤ τ` (`eq1228-1`, `main.tex:385`). -/
theorem baseGroupUnion_freq_le_of_mem_I {τ : ℕ}
    {layers : List (Finset α)} {B : Finset (Finset α)} {I : Finset α}
    (hIndep : (neighborGraph B).IsIndepSet (I : Set α)) {e : α} (heI : e ∈ I) :
    (neighborhood (baseGroupUnion τ layers B I) e).card ≤ τ := by
  rw [baseGroupUnion_neighborhood_of_mem_I hIndep heI]
  exact card_chooseBaseGroup_le τ layers B e

/-- **Claim 1 of Lemma 3.2 (`main.tex:381-398`)**: for `B_base = ⋃_{e' ∈ I} B(e')` constructed
at Algorithm 2 Line 10, every element `e ∈ layers[k]` satisfies `|N_{B_base}(e)| ≤ τ²`. -/
theorem baseGroupUnion_freq_le_sq {G : SetSystem α} {τ : ℕ} (hsnc : G.HasTauSNC τ)
    {k : ℕ} (hk : k < (layerDecomp G τ).length) {B : Finset (Finset α)} (hBG : B ⊆ G.sets)
    {I : Finset α} (hI : IsLayeredMIS (layerDecomp G τ) k B I)
    {e : α} (he : e ∈ (layerDecomp G τ)[k]) :
    (neighborhood (baseGroupUnion τ (layerDecomp G τ) B I) e).card ≤ τ ^ 2 := by
  classical
  set layers := layerDecomp G τ
  set Bbase := baseGroupUnion τ layers B I
  have hBbaseSub : Bbase ⊆ B := baseGroupUnion_subset τ layers B I
  have heSNC : IsTauSNCElement G.sets τ (upperUnion layers k) e :=
    isTauSNCElement_of_mem_layerDecomp hsnc hk he
  have hIndepBase : (neighborGraph Bbase).IsIndepSet (I : Set α) :=
    isIndepSet_neighborGraph_anti hBbaseSub hI.isIndepSet
  set E' := I.filter fun e' => AreNeighbors Bbase e e'
  have hE'card : E'.card ≤ τ :=
    card_indep_neighbors_le_tau (hBbaseSub.trans hBG) hI.subset_upperUnion hIndepBase heSNC
      (Finset.filter_subset _ _) fun _ h => (Finset.mem_filter.mp h).2
  have hsubUnion : neighborhood Bbase e ⊆ E'.biUnion (chooseBaseGroup τ layers B) := by
    intro S hS
    obtain ⟨hSBbase, heS⟩ := mem_neighborhood_iff.mp hS
    obtain ⟨e', he'I, hSe'⟩ := Finset.mem_biUnion.mp hSBbase
    have he'S : e' ∈ S :=
      (mem_neighborhood_iff.mp (chooseBaseGroup_subset_neighborhood τ layers B e' hSe')).2
    have he'E' : e' ∈ E' :=
      Finset.mem_filter.mpr ⟨he'I, areNeighbors_iff.mpr ⟨S, hSBbase, heS, he'S⟩⟩
    exact Finset.mem_biUnion.mpr ⟨e', he'E', hSe'⟩
  calc (neighborhood Bbase e).card
      ≤ (E'.biUnion (chooseBaseGroup τ layers B)).card := Finset.card_le_card hsubUnion
    _ ≤ ∑ e' ∈ E', (chooseBaseGroup τ layers B e').card := Finset.card_biUnion_le
    _ ≤ ∑ _e' ∈ E', τ := Finset.sum_le_sum fun e' _ => card_chooseBaseGroup_le τ layers B e'
    _ = E'.card * τ := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ τ * τ := Nat.mul_le_mul_right τ hE'card
    _ = τ ^ 2 := (sq τ).symm

/-- Coverage preservation at Algorithm 2 Line 10 (`main.tex:358-360`): if `Q ⊆ upperUnion layers k`
is covered by `B`, then `Q` remains covered by `baseGroupUnion τ layers B I` under the sharp
`L(e)` repair. -/
theorem baseGroupUnion_covers_target {G : SetSystem α} {τ : ℕ} (hsnc : G.HasTauSNC τ)
    {k : ℕ} {B : Finset (Finset α)} (hBG : B ⊆ G.sets)
    {I : Finset α} (hI : IsLayeredMIS (layerDecomp G τ) k B I)
    {Q : Finset α} (hQU : Q ⊆ upperUnion (layerDecomp G τ) k) (hQcov : Q ⊆ coverUnion B) :
    Q ⊆ coverUnion (baseGroupUnion τ (layerDecomp G τ) B I) := by
  set layers := layerDecomp G τ
  have hld := isLayerDecomp_layerDecomp hsnc
  intro u hu
  obtain ⟨j, hkj, huj⟩ := mem_upperUnion_iff.mp (hQU hu)
  obtain ⟨S₀, hS₀B, huS₀⟩ := mem_coverUnion_iff.mp (hQcov hu)
  rcases hI.dominated_from_lower_layer hld.pairwise_disjoint hkj j.2 huj with
    huI | ⟨v, hvI, _, hvj, hadj⟩
  · have huU0 : u ∈ upperUnion layers 0 := upperUnion_anti (Nat.zero_le k) (hQU hu)
    have hspec := chooseBaseGroup_spec hsnc hBG huU0
    have hlev : layerLevel layers u = j.1 := layerLevel_eq_of_mem hld.pairwise_disjoint j.2 huj
    have huRN : u ∈ restrictedNeighborhood u (upperUnion layers (layerLevel layers u))
        (neighborhood B u) := by
      rw [mem_restrictedNeighborhood_iff]
      exact ⟨mem_upperUnion_iff.mpr ⟨j, hlev.le, huj⟩,
        S₀, mem_neighborhood_iff.mpr ⟨hS₀B, huS₀⟩, huS₀, huS₀⟩
    have huCov := (isBaseGroupSet_iff.mp hspec).2.2 huRN
    exact coverUnion_mono (Finset.subset_biUnion_of_mem _ huI) huCov
  · have hvU0 : v ∈ upperUnion layers 0 :=
      upperUnion_anti (Nat.zero_le k) (hI.subset_upperUnion hvI)
    have hspec := chooseBaseGroup_spec hsnc hBG hvU0
    obtain ⟨_, S₁, hS₁B, huS₁, hvS₁⟩ := neighborGraph_adj_iff.mp hadj
    have huRN : u ∈ restrictedNeighborhood v (upperUnion layers (layerLevel layers v))
        (neighborhood B v) := by
      rw [mem_restrictedNeighborhood_iff]
      exact ⟨mem_upperUnion_iff.mpr ⟨j, hvj, huj⟩,
        S₁, mem_neighborhood_iff.mpr ⟨hS₁B, hvS₁⟩, hvS₁, huS₁⟩
    have huCov := (isBaseGroupSet_iff.mp hspec).2.2 huRN
    exact coverUnion_mono (Finset.subset_biUnion_of_mem _ hvI) huCov

/-- Parallel machine count for Algorithm 2 Line 9 (`main.tex:590`): for each `e ∈ I` (`|I| ≤ n`)
and `B ⊆ G.sets` (`|G.sets| = m`), the candidate base group sets of size `≤ τ` from `N_B(e)`
number at most `∑_{r=0}^τ m.choose r ≤ (m + 1) ^ τ`, so total parallel tasks across `I` are at
most `n * (m + 1) ^ τ` (`O(n m^τ)` machines). -/
def baseGroupSearchTasks (I : Finset α) (B : Finset (Finset α)) (τ : ℕ) :
    Finset (α × Finset (Finset α)) :=
  I.biUnion fun e =>
    ((neighborhood B e).powerset.filter fun C => C.card ≤ τ).image fun C => (e, C)

/-- Upper bound `|baseGroupSearchTasks I B τ| ≤ |I| * (|B| + 1) ^ τ`. -/
theorem card_baseGroupSearchTasks_le (I : Finset α) (B : Finset (Finset α)) (τ : ℕ) :
    (baseGroupSearchTasks I B τ).card ≤ I.card * (B.card + 1) ^ τ := by
  have hsingle : ∀ A : Finset (Finset α),
      (A.powerset.filter fun C => C.card ≤ τ).card ≤ (A.card + 1) ^ τ := by
    intro A
    have hsplit : (A.powerset.filter fun C => C.card ≤ τ) =
        (Finset.range (τ + 1)).biUnion fun r => A.powersetCard r := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hCA, hcard⟩
        exact ⟨C.card, by omega, hCA, rfl⟩
      · rintro ⟨r, hr, hCA, rfl⟩
        exact ⟨hCA, by omega⟩
    rw [hsplit]
    calc ((Finset.range (τ + 1)).biUnion fun r => A.powersetCard r).card
        ≤ ∑ r ∈ Finset.range (τ + 1), (A.powersetCard r).card := Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.range (τ + 1), A.card.choose r := by
          refine Finset.sum_congr rfl fun r _ => Finset.card_powersetCard r A
      _ ≤ ∑ r ∈ Finset.range (τ + 1), A.card ^ r * (τ.choose r) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrle : r ≤ τ := by
            rw [Finset.mem_range] at hr
            omega
          have hch : A.card.choose r ≤ A.card ^ r := Nat.choose_le_pow A.card r
          have h1 : 1 ≤ τ.choose r := Nat.choose_pos hrle
          nlinarith
      _ = (A.card + 1) ^ τ := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun r _ => by simp
  calc (baseGroupSearchTasks I B τ).card
      ≤ ∑ e ∈ I, (((neighborhood B e).powerset.filter fun C => C.card ≤ τ).image
          fun C => (e, C)).card := Finset.card_biUnion_le
    _ ≤ ∑ e ∈ I, ((neighborhood B e).powerset.filter fun C => C.card ≤ τ).card :=
        Finset.sum_le_sum fun e _ => Finset.card_image_le
    _ ≤ ∑ e ∈ I, ((neighborhood B e).card + 1) ^ τ :=
        Finset.sum_le_sum fun e _ => hsingle (neighborhood B e)
    _ ≤ ∑ _e ∈ I, (B.card + 1) ^ τ := by
        refine Finset.sum_le_sum fun e _ => Nat.pow_le_pow_left ?_ τ
        exact Nat.add_le_add_right (Finset.card_le_card (neighborhood_subset B e)) 1
    _ = I.card * (B.card + 1) ^ τ := by rw [Finset.sum_const, smul_eq_mul]

end BaseGroupSelection

section FullDeleteAndAlgo1

variable {α : Type*} [DecidableEq α]

/-- One epoch of Algorithm 2 (`Delete`, Lines 3–29, `main.tex:297-323`) using the deterministic
canonical layered MIS `findLayeredMIS`. -/
noncomputable def deleteEpochPMF (τ nBound : ℕ) (layers : List (Finset α))
    (C : List (Finset (Finset α))) (k : ℕ) (A' : Finset (Finset α)) :
    PMF (Finset (Finset α)) :=
  let Binit := A' ∪ C.getD k ∅
  let I := findLayeredMIS layers k Binit
  let Bbase := baseGroupUnion τ layers Binit I
  deleteLoopPMF I (upperUnion layers k) (deleteRounds τ nBound) Bbase

/-- Executes the bottom `m` epochs of Algorithm 2 (`k = L - 1` down to `L - m`). -/
noncomputable def deleteUpToPMF (τ nBound : ℕ) (layers : List (Finset α))
    (C : List (Finset (Finset α))) : ℕ → PMF (Finset (Finset α))
  | 0 => PMF.pure ∅
  | m + 1 =>
    (deleteUpToPMF τ nBound layers C m).bind
      (deleteEpochPMF τ nBound layers C (layers.length - 1 - m))

/-- Full Algorithm 2 (`Delete`, `main.tex:288-326`) processing all layers `L - 1` down to `0`. -/
noncomputable def deletePMF (τ nBound : ℕ) (layers : List (Finset α))
    (C : List (Finset (Finset α))) : PMF (Finset (Finset α)) :=
  deleteUpToPMF τ nBound layers C layers.length

/-- Full Algorithm 1 (`ParaMinSC-SNC`, `main.tex:232-261`): runs the forward phase followed by
Algorithm 2 (`Delete`). -/
noncomputable def paraMinSC (G : WeightedSetSystem α) (τ : ℕ) (ε : ℝ)
    (nBound : ℕ := G.ground.card) : PMF (Finset (Finset α)) :=
  let layers := layerDecomp G.toSetSystem τ
  let tr := runForward G τ ε
  deletePMF τ nBound layers tr.epochSets

/-- One epoch of Algorithm 2 using parallel `Cslib.Algorithms.Lean.LubyMIS` (`lubyLayeredMISPMF`)
with `c = 4` (`6 ⌈log₂ nBound⌉ + 1` phases per layer). -/
noncomputable def deleteEpochLubyPMF (τ nBound : ℕ) (layers : List (Finset α))
    (C : List (Finset (Finset α))) (k : ℕ) (A' : Finset (Finset α)) :
    PMF (Finset (Finset α)) :=
  let Binit := A' ∪ C.getD k ∅
  (lubyLayeredMISPMF layers k Binit (lubyMISRounds 4 nBound)).bind fun I =>
    let Bbase := baseGroupUnion τ layers Binit I
    deleteLoopPMF I (upperUnion layers k) (deleteRounds τ nBound) Bbase

/-- Bottom `m` epochs of Algorithm 2 using parallel Luby MIS. -/
noncomputable def deleteUpToLubyPMF (τ nBound : ℕ) (layers : List (Finset α))
    (C : List (Finset (Finset α))) : ℕ → PMF (Finset (Finset α))
  | 0 => PMF.pure ∅
  | m + 1 =>
    (deleteUpToLubyPMF τ nBound layers C m).bind
      (deleteEpochLubyPMF τ nBound layers C (layers.length - 1 - m))

/-- Full Algorithm 2 using parallel Luby MIS. -/
noncomputable def deleteLubyPMF (τ nBound : ℕ) (layers : List (Finset α))
    (C : List (Finset (Finset α))) : PMF (Finset (Finset α)) :=
  deleteUpToLubyPMF τ nBound layers C layers.length

/-- Full Algorithm 1 (`ParaMinSC-SNC`) instantiated end-to-end with parallel Luby MIS. -/
noncomputable def paraMinSCLuby (G : WeightedSetSystem α) (τ : ℕ) (ε : ℝ)
    (nBound : ℕ := G.ground.card) : PMF (Finset (Finset α)) :=
  let layers := layerDecomp G.toSetSystem τ
  let tr := runForward G τ ε
  deleteLubyPMF τ nBound layers tr.epochSets

private theorem toOuterMeasure_biUnion_finset_le {ι β : Type*} (μ : PMF β)
    (s : Finset ι) (f : ι → Set β) :
    μ.toOuterMeasure (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.toOuterMeasure (f i) := by
  classical
  have hunion2 : ∀ A B : Set β,
      μ.toOuterMeasure (A ∪ B) ≤ μ.toOuterMeasure A + μ.toOuterMeasure B := by
    intro A B
    rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
      Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ B <;> simp [h1, h2]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (hunion2 _ _).trans (add_le_add_right ih _)

private theorem layerCoverTarget_subset_upperUnion (layers : List (Finset α))
    (C : List (Finset (Finset α))) (k : ℕ) :
    layerCoverTarget layers C k ⊆ upperUnion layers k := by
  intro e he
  obtain ⟨j, hkj, _, heU⟩ := mem_layerCoverTarget_iff.mp he
  exact upperUnion_anti hkj heU

private theorem layerCoverTarget_step (layers : List (Finset α))
    (C : List (Finset (Finset α))) (hlen : C.length = layers.length) {k : ℕ}
    (hk : k < layers.length) :
    layerCoverTarget layers C k ⊆
      layerCoverTarget layers C (k + 1) ∪ coverUnion (C.getD k ∅) := by
  intro e he
  obtain ⟨j, hkj, heC, heU⟩ := mem_layerCoverTarget_iff.mp he
  rw [Finset.mem_union]
  by_cases hEq : j.1 = k
  · right
    have hkC : k < C.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkC, Option.getD_some]
    simpa [hEq] using heC
  · left
    exact mem_layerCoverTarget_iff.mpr ⟨j, by omega, heC, heU⟩

/-- Reverse-induction coverage & subset invariant for `deleteUpToPMF` (`eq1220-1`,
`main.tex:352-361`). -/
private theorem deleteUpToPMF_support_inv {G : SetSystem α} {τ nBound : ℕ}
    (hsnc : G.HasTauSNC τ) {C : List (Finset (Finset α))}
    (hlen : C.length = (layerDecomp G τ).length)
    (hCsub : ∀ k (hk : k < C.length), C[k] ⊆ G.sets)
    (hCfold : ∀ k (hk : k < C.length), C[k] ⊆ C.foldr (· ∪ ·) ∅) :
    ∀ m, m ≤ (layerDecomp G τ).length → ∀ A' : Finset (Finset α),
      A' ∈ (deleteUpToPMF τ nBound (layerDecomp G τ) C m).support →
      A' ⊆ C.foldr (· ∪ ·) ∅ ∧
      A' ⊆ G.sets ∧
      layerCoverTarget (layerDecomp G τ) C ((layerDecomp G τ).length - m) ⊆ coverUnion A' := by
  set layers := layerDecomp G τ
  intro m
  induction m with
  | zero =>
    intro _ A' hA'
    unfold deleteUpToPMF at hA'
    rw [PMF.mem_support_pure_iff] at hA'
    subst hA'
    refine ⟨Finset.empty_subset _, Finset.empty_subset _, ?_⟩
    intro e he
    obtain ⟨j, hj, _, _⟩ := mem_layerCoverTarget_iff.mp he
    have := j.2
    omega
  | succ m ih =>
    intro hm A' hA'
    unfold deleteUpToPMF at hA'
    rw [PMF.mem_support_bind_iff] at hA'
    obtain ⟨Aprev, hAprev, hStep⟩ := hA'
    obtain ⟨hAprevFold, hAprevG, hAprevCov⟩ := ih (by omega) Aprev hAprev
    set k := layers.length - 1 - m
    have hk : k < layers.length := by omega
    have hkC : k < C.length := by omega
    have hkeq : layers.length - (m + 1) = k := by omega
    have hksucc : k + 1 = layers.length - m := by omega
    set Binit := Aprev ∪ C.getD k ∅
    have hCkEq : C.getD k ∅ = C[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkC, Option.getD_some]
    have hBinitFold : Binit ⊆ C.foldr (· ∪ ·) ∅ :=
      Finset.union_subset hAprevFold (hCkEq ▸ hCfold k hkC)
    have hBinitG : Binit ⊆ G.sets :=
      Finset.union_subset hAprevG (hCkEq ▸ hCsub k hkC)
    have hBbaseSub : baseGroupUnion τ layers Binit (findLayeredMIS layers k Binit) ⊆ Binit :=
      baseGroupUnion_subset τ layers Binit _
    have hA'subBase : A' ⊆ baseGroupUnion τ layers Binit (findLayeredMIS layers k Binit) :=
      deleteLoopPMF_support_subset hStep
    have hBinitCov : layerCoverTarget layers C k ⊆ coverUnion Binit := by
      refine (layerCoverTarget_step layers C hlen hk).trans ?_
      rw [coverUnion_union, hksucc]
      exact Finset.union_subset_union hAprevCov Finset.Subset.rfl
    have hBaseCov : layerCoverTarget layers C k ⊆
        coverUnion (baseGroupUnion τ layers Binit (findLayeredMIS layers k Binit)) :=
      baseGroupUnion_covers_target hsnc hBinitG (findLayeredMIS_isLayeredMIS layers k Binit)
        (layerCoverTarget_subset_upperUnion layers C k) hBinitCov
    have hA'cov : layerCoverTarget layers C k ⊆ coverUnion A' :=
      deleteLoopPMF_support_preserves_cover (layerCoverTarget_subset_upperUnion layers C k)
        hBaseCov hStep
    rw [hkeq]
    exact ⟨hA'subBase.trans (hBbaseSub.trans hBinitFold),
      hA'subBase.trans (hBbaseSub.trans hBinitG), hA'cov⟩

private theorem getElem_subset_foldr_union {C : List (Finset (Finset α))} :
    ∀ k (hk : k < C.length), C[k] ⊆ C.foldr (· ∪ ·) ∅ := by
  induction C with
  | nil => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  | cons A rest ih =>
    intro k hk
    cases k with
    | zero => exact Finset.subset_union_left
    | succ k' => exact (ih k' (Nat.lt_of_succ_lt_succ hk)).trans Finset.subset_union_right

/-- **Lemma 3.1 (`lem1105`, `main.tex:348-361`)**: Every collection `A'` in the support of
Algorithm 1 (`paraMinSC G τ ε nBound`) is a feasible set cover of `G` and is a subcollection of
the forward-phase cover `A`. -/
theorem lemma_lem1105_isCover {G : WeightedSetSystem α} {τ nBound : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hw : (∀ S ∈ G.sets, 0 < G.weight S) ∨ (∀ S ∈ G.sets, G.weight S = 0))
    {A' : Finset (Finset α)} (hA' : A' ∈ (paraMinSC G τ ε nBound).support) :
    G.IsCover A' ∧ A' ⊆ (runForward G τ ε).finalState.picked := by
  have hfs := forward_spec hcov hsnc hε0 hε1 hw
  obtain ⟨hfinInv, hlenC, _, _, _, hpickEq, _, _, _, _, hQ0⟩ := hfs
  have hCsub : ∀ k (hk : k < (runForward G τ ε).epochSets.length),
      (runForward G τ ε).epochSets[k] ⊆ G.sets := fun k hk =>
    (getElem_subset_foldr_union k hk).trans (hpickEq ▸ hfinInv.picked_subset)
  have hinv := deleteUpToPMF_support_inv hsnc hlenC hCsub getElem_subset_foldr_union
    (layerDecomp G.toSetSystem τ).length le_rfl A' hA'
  rw [Nat.sub_self, hQ0] at hinv
  exact ⟨G.toSetSystem.isCover_of_subset_coverUnion hinv.2.1 hinv.2.2, hpickEq ▸ hinv.1⟩

/-- **Lemma 3.2(ii) (`lem11`, `main.tex:370, 491-527`)**: For every `A'` in the support of
Algorithm 1 (`paraMinSC`), every `S ∈ A'` satisfies
`(1 - ε) w(S) ≤ ∑_{e ∈ S ∩ X} y(e) ≤ w(S)`, and `y` is dual feasible for `G`. -/
theorem lemma_lem11_dual_bounds {G : WeightedSetSystem α} {τ nBound : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hw : (∀ S ∈ G.sets, 0 < G.weight S) ∨ (∀ S ∈ G.sets, G.weight S = 0))
    {A' : Finset (Finset α)} (hA' : A' ∈ (paraMinSC G τ ε nBound).support) :
    let y := (runForward G τ ε).finalState.dual
    G.IsDualFeasible y ∧
    ∀ S ∈ A', (1 - ε) * G.weight S ≤ ∑ e ∈ S ∩ G.ground, y e ∧
      ∑ e ∈ S ∩ G.ground, y e ≤ G.weight S := by
  have hfs := forward_spec hcov hsnc hε0 hε1 hw
  have hsub := (lemma_lem1105_isCover hcov hsnc hε0 hε1 hw hA').2
  exact ⟨hfs.2.2.2.2.2.2.1, fun S hS => hfs.2.2.2.2.2.2.2.1 S (hsub hS)⟩

/-- Union bound over all `e ∈ F_k` inside a single deletion epoch (`main.tex:484-487`). -/
private theorem deleteLoop_union_bound_epoch {G : SetSystem α} {τ nBound : ℕ}
    (hsnc : G.HasTauSNC τ) {k : ℕ} (hk : k < (layerDecomp G τ).length)
    {Binit : Finset (Finset α)} (hBinitG : Binit ⊆ G.sets)
    {I : Finset α} (hI : IsLayeredMIS (layerDecomp G τ) k Binit I)
    {Fk : Finset α} (hFkSub : Fk ⊆ (layerDecomp G τ)[k])
    (hnBound : 1 ≤ nBound) (hGcard : G.ground.card ≤ nBound) :
    let layers := layerDecomp G τ
    let Bbase := baseGroupUnion τ layers Binit I
    ((deleteLoopPMF I (upperUnion layers k) (deleteRounds τ nBound) Bbase).toOuterMeasure
        {B' | ∃ e ∈ Fk, τ < (neighborhood B' e).card}).toReal ≤
      (Fk.card : ℝ) / (if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2) := by
  set layers := layerDecomp G τ
  set Bbase := baseGroupUnion τ layers Binit I
  set μ := deleteLoopPMF I (upperUnion layers k) (deleteRounds τ nBound) Bbase
  have hBbaseSub : Bbase ⊆ Binit := baseGroupUnion_subset τ layers Binit I
  have hIndepBase : (neighborGraph Bbase).IsIndepSet (I : Set α) :=
    isIndepSet_neighborGraph_anti hBbaseSub hI.isIndepSet
  have hunion : (μ.toOuterMeasure {B' | ∃ e ∈ Fk, τ < (neighborhood B' e).card}).toReal ≤
      ∑ e ∈ Fk, (μ.toOuterMeasure {B' | τ < (neighborhood B' e).card}).toReal := by
    have hset : {B' | ∃ e ∈ Fk, τ < (neighborhood B' e).card} =
        ⋃ e ∈ Fk, {B' | τ < (neighborhood B' e).card} := by
      ext B'; simp
    rw [hset]
    have hle := toOuterMeasure_biUnion_finset_le μ Fk fun e => {B' | τ < (neighborhood B' e).card}
    have hfin : ∑ e ∈ Fk, μ.toOuterMeasure {B' | τ < (neighborhood B' e).card} ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun e _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    calc (μ.toOuterMeasure (⋃ e ∈ Fk, {B' | τ < (neighborhood B' e).card})).toReal
        ≤ (∑ e ∈ Fk, μ.toOuterMeasure {B' | τ < (neighborhood B' e).card}).toReal :=
          ENNReal.toReal_mono hfin hle
      _ = ∑ e ∈ Fk, (μ.toOuterMeasure {B' | τ < (neighborhood B' e).card}).toReal :=
          ENNReal.toReal_sum fun e _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  refine hunion.trans ?_
  have hterm : ∀ e ∈ Fk,
      (μ.toOuterMeasure {B' | τ < (neighborhood B' e).card}).toReal ≤
        1 / (if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2) := by
    intro e heFk
    have heLayer : e ∈ layers[k] := hFkSub heFk
    have heSNC : IsTauSNCElement G.sets τ (upperUnion layers k) e :=
      isTauSNCElement_of_mem_layerDecomp hsnc hk heLayer
    have hstart : (neighborhood Bbase e).card ≤ τ ^ 2 :=
      baseGroupUnion_freq_le_sq hsnc hk hBinitG hI heLayer
    have hBcovI : ∀ S ∈ Bbase, ∃ e' ∈ I, e' ∈ S := fun S hS =>
      baseGroupUnion_covered_by_I τ layers Binit I hS
    have hIcard : ∀ e' ∈ I, (neighborhood Bbase e').card ≤ τ := fun e' he' =>
      baseGroupUnion_freq_le_of_mem_I hI.isIndepSet he'
    by_cases hn2 : 2 ≤ nBound
    · simp only [hn2, ↓reduceIte]
      exact deleteLoop_tail_le_half_inv_sq (hBbaseSub.trans hBinitG) hI.subset_upperUnion
        hIndepBase hBcovI hIcard heSNC hstart hn2 (le_deleteRounds τ nBound)
    · simp only [hn2, ↓reduceIte]
      have hn1 : nBound = 1 := by omega
      have hsingle : nBound = 1 → (neighborhood Bbase e).card ≤ τ := by
        intro _
        have heI : e ∈ I := by
          have hld := isLayerDecomp_layerDecomp hsnc
          rcases hI.dominated_from_lower_layer hld.pairwise_disjoint le_rfl hk heLayer with
            hmem | ⟨v, hvI, _, _, hadj⟩
          · exact hmem
          · exfalso
            have hvG : v ∈ G.ground := by
              rw [← hld.union_eq]
              exact upperUnion_anti (Nat.zero_le k) (hI.subset_upperUnion hvI)
            have heG : e ∈ G.ground := by
              rw [← hld.union_eq]
              exact mem_upperUnion_iff.mpr ⟨⟨k, hk⟩, Nat.zero_le _, heLayer⟩
            have h2card : 2 ≤ G.ground.card := by
              calc 2 = ({e, v} : Finset α).card :=
                    (Finset.card_pair (neighborGraph_adj_iff.mp hadj).1).symm
                _ ≤ G.ground.card := Finset.card_le_card (by
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx
                    · exact heG
                    · rwa [Finset.mem_singleton.mp hx])
            omega
        exact baseGroupUnion_freq_le_of_mem_I hI.isIndepSet heI
      exact deleteLoop_tail_le_inv_sq (hBbaseSub.trans hBinitG) hI.subset_upperUnion
        hIndepBase hBcovI hIcard heSNC hstart hnBound hsingle
  calc ∑ e ∈ Fk, (μ.toOuterMeasure {B' | τ < (neighborhood B' e).card}).toReal
      ≤ ∑ _e ∈ Fk, (1 / (if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (Fk.card : ℝ) / (if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Failure probability across the bottom `m` epochs of `deleteUpToPMF`. -/
private theorem deleteUpToPMF_bad_prob_le {G : SetSystem α} {τ nBound : ℕ}
    (hsnc : G.HasTauSNC τ) {C : List (Finset (Finset α))} {F : List (Finset α)}
    (hlenC : C.length = (layerDecomp G τ).length)
    (hlenF : F.length = (layerDecomp G τ).length)
    (hCsub : ∀ k (hk : k < C.length), C[k] ⊆ G.sets)
    (hCfold : ∀ k (hk : k < C.length), C[k] ⊆ C.foldr (· ∪ ·) ∅)
    (hFsub : ∀ k (hk : k < (layerDecomp G τ).length), F[k]'(by omega) ⊆ (layerDecomp G τ)[k])
    (hFdisj : ∀ k (hk : k < (layerDecomp G τ).length),
      ∀ j (hj : j < k), ∀ S ∈ C[j]'(by omega), ∀ e ∈ F[k]'(by omega), e ∉ S)
    (hnBound : 1 ≤ nBound) (hGcard : G.ground.card ≤ nBound) :
    ∀ m, m ≤ (layerDecomp G τ).length →
      ((deleteUpToPMF τ nBound (layerDecomp G τ) C m).toOuterMeasure
        {A' | ∃ j : Fin (layerDecomp G τ).length, (layerDecomp G τ).length - m ≤ j.1 ∧
          ∃ e ∈ F[j.1]'(hlenF.symm ▸ j.2), τ < (neighborhood A' e).card}).toReal ≤
        (∑ j ∈ (Finset.univ : Finset (Fin (layerDecomp G τ).length)).filter
            (fun j => (layerDecomp G τ).length - m ≤ j.1),
            ((F[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) /
          (if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2) := by
  set layers := layerDecomp G τ
  set denom : ℝ := if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2
  have hdenomPos : 0 < denom := by
    dsimp only [denom]
    split_ifs <;> positivity
  intro m
  induction m with
  | zero =>
    intro _
    have hzero : (deleteUpToPMF τ nBound layers C 0).toOuterMeasure
        {A' | ∃ j : Fin layers.length, layers.length - 0 ≤ j.1 ∧
          ∃ e ∈ F[j.1]'(hlenF.symm ▸ j.2), τ < (neighborhood A' e).card} = 0 := by
      have hempty : {A' : Finset (Finset α) | ∃ j : Fin layers.length, layers.length - 0 ≤ j.1 ∧
          ∃ e ∈ F[j.1]'(hlenF.symm ▸ j.2), τ < (neighborhood A' e).card} = ∅ := by
        ext A'
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro j hj
        have := j.2
        omega
      rw [hempty]
      simp
    rw [hzero, ENNReal.toReal_zero]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hdenomPos.le
  | succ m ih =>
    intro hm
    set k := layers.length - 1 - m
    have hk : k < layers.length := by omega
    have hkeq : layers.length - (m + 1) = k := by omega
    have hksucc : k + 1 = layers.length - m := by omega
    let Pre : Set (Finset (Finset α)) :=
      {A' | ∀ j : Fin layers.length, layers.length - m ≤ j.1 →
        ∀ e ∈ F[j.1]'(hlenF.symm ▸ j.2), (neighborhood A' e).card ≤ τ}
    let Fail : Set (Finset (Finset α)) :=
      {A' | ∃ j : Fin layers.length, layers.length - (m + 1) ≤ j.1 ∧
        ∃ e ∈ F[j.1]'(hlenF.symm ▸ j.2), τ < (neighborhood A' e).card}
    have hstep : ∀ Aprev ∈ (deleteUpToPMF τ nBound layers C m).support, Aprev ∈ Pre →
        ((deleteEpochPMF τ nBound layers C k Aprev).toOuterMeasure Fail).toReal ≤
          ((F[k]'(hlenF.symm ▸ hk)).card : ℝ) / denom := by
      intro Aprev hAprevSupp hAprevPre
      have hAprevInv := deleteUpToPMF_support_inv hsnc hlenC hCsub hCfold m (by omega)
        Aprev hAprevSupp
      have hkC : k < C.length := by omega
      have hCkEq : C.getD k ∅ = C[k] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkC, Option.getD_some]
      set Binit := Aprev ∪ C.getD k ∅
      have hBinitG : Binit ⊆ G.sets := Finset.union_subset hAprevInv.2.1 (hCkEq ▸ hCsub k hkC)
      have hepoch := deleteLoop_union_bound_epoch hsnc hk hBinitG
        (findLayeredMIS_isLayeredMIS layers k Binit) (hFsub k hk) hnBound hGcard
      refine le_trans ?_ hepoch
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
        Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine tsum_le_tsum fun B' => ?_
      by_cases hB'supp : B' ∈ (deleteEpochPMF τ nBound layers C k Aprev).support
      · by_cases hFail : B' ∈ Fail
        · obtain ⟨j, hjk, e, heFj, hgt⟩ := hFail
          have hB'subInit : B' ⊆ Binit :=
            (deleteLoopPMF_support_subset hB'supp).trans (baseGroupUnion_subset τ layers Binit _)
          have hjeq : j.1 = k := by
            by_contra hne
            have hjgt : k < j.1 := by omega
            have hlePrev : (neighborhood Aprev e).card ≤ τ := hAprevPre j (by omega) e heFj
            have hsubPrev : neighborhood B' e ⊆ neighborhood Aprev e := by
              intro S hS
              obtain ⟨hSB', heS⟩ := mem_neighborhood_iff.mp hS
              have hSinit := hB'subInit hSB'
              rcases Finset.mem_union.mp hSinit with hSAprev | hSCk
              · exact mem_neighborhood_iff.mpr ⟨hSAprev, heS⟩
              · rw [hCkEq] at hSCk
                exact absurd heS (hFdisj j.1 j.2 k hjgt S hSCk e heFj)
            have hleB' : (neighborhood B' e).card ≤ τ :=
              (Finset.card_le_card hsubPrev).trans hlePrev
            omega
          have hmemK : B' ∈ {B' | ∃ e ∈ F[k]'(hlenF.symm ▸ hk), τ < (neighborhood B' e).card} :=
            ⟨e, by simpa [hjeq] using heFj, hgt⟩
          rw [Set.indicator_of_mem hmemK, Pi.one_apply, mul_one]
          exact mul_le_of_le_one_right zero_le (Set.indicator_apply_le fun _ => le_rfl)
        · simp [Set.indicator_of_notMem hFail]
      · rw [PMF.mem_support_iff, not_not] at hB'supp
        simp [hB'supp]
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (deleteUpToPMF τ nBound layers C m)
      (deleteEpochPMF τ nBound layers C k)
      Pre Fail
      (error := ((F[k]'(hlenF.symm ▸ hk)).card : ℝ) / denom)
      (div_nonneg (Nat.cast_nonneg _) hdenomPos.le) hstep
    have hcompl : Preᶜ = {A' | ∃ j : Fin layers.length, layers.length - m ≤ j.1 ∧
        ∃ e ∈ F[j.1]'(hlenF.symm ▸ j.2), τ < (neighborhood A' e).card} := by
      ext A'
      simp only [Pre, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, exists_prop]
    rw [hcompl] at hbind
    have hih := ih (by omega)
    have hsumSplit : (∑ j ∈ (Finset.univ : Finset (Fin layers.length)).filter
          (fun j => layers.length - (m + 1) ≤ j.1), ((F[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) =
        (∑ j ∈ (Finset.univ : Finset (Fin layers.length)).filter
          (fun j => layers.length - m ≤ j.1), ((F[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) +
          ((F[k]'(hlenF.symm ▸ hk)).card : ℝ) := by
      have hfiltEq : (Finset.univ : Finset (Fin layers.length)).filter
            (fun j => layers.length - (m + 1) ≤ j.1) =
          insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin layers.length)).filter
            (fun j => layers.length - m ≤ j.1)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotMem : (⟨k, hk⟩ : Fin layers.length) ∉
          (Finset.univ : Finset (Fin layers.length)).filter (fun j => layers.length - m ≤ j.1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hfiltEq, Finset.sum_insert hnotMem, add_comm]
    change ((deleteUpToPMF τ nBound layers C m).bind
        (deleteEpochPMF τ nBound layers C k) |>.toOuterMeasure Fail).toReal ≤ _
    refine hbind.trans ?_
    rw [hsumSplit, add_div]
    linarith

/-- **Lemma 3.2(i) (`lem11`, `main.tex:368, 373-489`)**: With probability at least `1 - 1 / nBound`
(for `nBound ≥ |G.ground|` and `nBound ≥ 1`), every element `e ∈ ⋃_{j=1}^L F^j` is covered by at
most `τ` sets of the collection `A'` returned by Algorithm 1 (`paraMinSC G τ ε nBound`). -/
theorem lemma_lem11_primal_slackness {G : WeightedSetSystem α} {τ nBound : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hw : (∀ S ∈ G.sets, 0 < G.weight S) ∨ (∀ S ∈ G.sets, G.weight S = 0))
    (hnBound : 1 ≤ nBound) (hGcard : G.ground.card ≤ nBound) :
    let tr := runForward G τ ε
    1 - 1 / (nBound : ℝ) ≤
      ((paraMinSC G τ ε nBound).toOuterMeasure
        {A' | ∀ k : Fin tr.frontiers.length, ∀ e ∈ tr.frontiers[k],
          (neighborhood A' e).card ≤ τ}).toReal := by
  have hfs := forward_spec hcov hsnc hε0 hε1 hw
  obtain ⟨hfinInv, hlenC, hlenF, _, _, hpickEq, _, _, hfront, _, _⟩ := hfs
  have hCsub : ∀ k (hk : k < (runForward G τ ε).epochSets.length),
      (runForward G τ ε).epochSets[k] ⊆ G.sets := fun k hk =>
    (getElem_subset_foldr_union k hk).trans (hpickEq ▸ hfinInv.picked_subset)
  set layers := layerDecomp G.toSetSystem τ
  set tr := runForward G τ ε
  have hbad := deleteUpToPMF_bad_prob_le (nBound := nBound) hsnc hlenC hlenF hCsub
    getElem_subset_foldr_union
    (fun k hk => (hfront k hk).1)
    (fun k hk j hj S hS e he => (hfront k hk).2 j hj S hS e he)
    hnBound hGcard layers.length le_rfl
  have hld := isLayerDecomp_layerDecomp hsnc
  have hsumF : (∑ j : Fin layers.length, (tr.frontiers[j.1]'(hlenF.symm ▸ j.2)).card) ≤
      G.ground.card := by
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin layers.length)) :
        Set (Fin layers.length)) (fun j : Fin layers.length =>
        tr.frontiers[j.1]'(hlenF.symm ▸ j.2)) := by
      intro i _ j _ hij
      have hpw := List.pairwise_iff_getElem.mp hld.pairwise_disjoint
      have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have hdisjL : Disjoint layers[i.1] layers[j.1] := by
        rcases lt_or_gt_of_ne hij' with hlt | hgt
        · exact hpw i.1 j.1 i.2 j.2 hlt
        · exact (hpw j.1 i.1 j.2 i.2 hgt).symm
      exact hdisjL.mono (hfront i.1 i.2).1 (hfront j.1 j.2).1
    rw [← Finset.card_biUnion hdisj]
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
    rw [← hld.union_eq]
    exact mem_upperUnion_iff.mpr ⟨j, Nat.zero_le _, (hfront j.1 j.2).1 hej⟩
  have hbadLe : ((paraMinSC G τ ε nBound).toOuterMeasure
      {A' | ∀ k : Fin tr.frontiers.length, ∀ e ∈ tr.frontiers[k],
        (neighborhood A' e).card ≤ τ}ᶜ).toReal ≤ 1 / (nBound : ℝ) := by
    have hcompl : {A' | ∀ k : Fin tr.frontiers.length, ∀ e ∈ tr.frontiers[k],
        (neighborhood A' e).card ≤ τ}ᶜ =
        {A' | ∃ j : Fin layers.length, layers.length - layers.length ≤ j.1 ∧
          ∃ e ∈ tr.frontiers[j.1]'(hlenF.symm ▸ j.2), τ < (neighborhood A' e).card} := by
      ext A'
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.sub_self, Nat.zero_le, true_and,
        not_forall, not_le]
      constructor
      · rintro ⟨k, e, he, hgt⟩
        exact ⟨⟨k.1, by omega⟩, e, he, hgt⟩
      · rintro ⟨j, e, he, hgt⟩
        exact ⟨⟨j.1, by omega⟩, e, he, hgt⟩
    rw [hcompl]
    refine hbad.trans ?_
    have hfiltAll : (Finset.univ : Finset (Fin layers.length)).filter
        (fun j => layers.length - layers.length ≤ j.1) = Finset.univ := by
      ext j; simp
    rw [hfiltAll]
    have hsumLe : (∑ j : Fin layers.length, ((tr.frontiers[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) ≤
        (nBound : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hsumF.trans hGcard
    have hdenomGe : (nBound : ℝ) ^ 2 ≤
        (if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2) := by
      split_ifs <;> nlinarith [sq_nonneg (nBound : ℝ)]
    have hnPos : (0 : ℝ) < (nBound : ℝ) := by positivity
    calc (∑ j : Fin layers.length, ((tr.frontiers[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) /
          (if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2)
        ≤ (nBound : ℝ) / (nBound : ℝ) ^ 2 :=
          div_le_div₀ (by positivity) hsumLe (by positivity) hdenomGe
      _ = 1 / (nBound : ℝ) := by field_simp
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (paraMinSC G τ ε nBound)
    {A' | ∀ k : Fin tr.frontiers.length, ∀ e ∈ tr.frontiers[k], (neighborhood A' e).card ≤ τ}
  linarith

/-- Joint high-probability failure bound for the bottom `m` epochs of `deleteUpToLubyPMF`
(combining Luby parallel MIS failure `≤ (L - k) / nBound^4` and deletion loop failure
`≤ |F_k| / (2 nBound^2)`). -/
private theorem deleteUpToLubyPMF_bad_prob_le {G : SetSystem α} {τ nBound : ℕ}
    (hsnc : G.HasTauSNC τ) {C : List (Finset (Finset α))} {F : List (Finset α)}
    (hlenC : C.length = (layerDecomp G τ).length)
    (hlenF : F.length = (layerDecomp G τ).length)
    (hCsub : ∀ k (hk : k < C.length), C[k] ⊆ G.sets)
    (hCfold : ∀ k (hk : k < C.length), C[k] ⊆ C.foldr (· ∪ ·) ∅)
    (hFsub : ∀ k (hk : k < (layerDecomp G τ).length), F[k]'(by omega) ⊆ (layerDecomp G τ)[k])
    (hFdisj : ∀ k (hk : k < (layerDecomp G τ).length),
      ∀ j (hj : j < k), ∀ S ∈ C[j]'(by omega), ∀ e ∈ F[k]'(by omega), e ∉ S)
    (hnBound : 1 ≤ nBound) (hGcard : G.ground.card ≤ nBound) :
    ∀ m, m ≤ (layerDecomp G τ).length →
      ((deleteUpToLubyPMF τ nBound (layerDecomp G τ) C m).toOuterMeasure
        {A' | ¬ (A' ⊆ C.foldr (· ∪ ·) ∅ ∧ A' ⊆ G.sets ∧
          layerCoverTarget (layerDecomp G τ) C ((layerDecomp G τ).length - m) ⊆ coverUnion A' ∧
          ∀ j : Fin (layerDecomp G τ).length, (layerDecomp G τ).length - m ≤ j.1 →
            ∀ e ∈ F[j.1]'(hlenF.symm ▸ j.2), (neighborhood A' e).card ≤ τ)}).toReal ≤
        (∑ j ∈ (Finset.univ : Finset (Fin (layerDecomp G τ).length)).filter
            (fun j => (layerDecomp G τ).length - m ≤ j.1),
            ((F[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) /
          (if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2) +
          (∑ j ∈ (Finset.univ : Finset (Fin (layerDecomp G τ).length)).filter
            (fun j => (layerDecomp G τ).length - m ≤ j.1),
            ((layerDecomp G τ).length - j.1 : ℝ)) / (nBound : ℝ) ^ 4 := by
  set layers := layerDecomp G τ
  set denom : ℝ := if 2 ≤ nBound then 2 * (nBound : ℝ) ^ 2 else (nBound : ℝ) ^ 2
  have hdenomPos : 0 < denom := by
    dsimp only [denom]
    split_ifs <;> positivity
  have hn4Pos : (0 : ℝ) < (nBound : ℝ) ^ 4 := by positivity
  have hld := isLayerDecomp_layerDecomp hsnc
  have hlayerCard : ∀ Z ∈ layers, Z.card ≤ nBound := by
    intro Z hZ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hZ
    have hsub : layers[j] ⊆ G.ground := by
      intro e he
      rw [← hld.union_eq]
      exact mem_upperUnion_iff.mpr ⟨⟨j, hj⟩, Nat.zero_le _, he⟩
    exact (Finset.card_le_card hsub).trans hGcard
  intro m
  induction m with
  | zero =>
    intro _
    have hzero : (deleteUpToLubyPMF τ nBound layers C 0).toOuterMeasure
        {A' | ¬ (A' ⊆ C.foldr (· ∪ ·) ∅ ∧ A' ⊆ G.sets ∧
          layerCoverTarget layers C (layers.length - 0) ⊆ coverUnion A' ∧
          ∀ j : Fin layers.length, layers.length - 0 ≤ j.1 →
            ∀ e ∈ F[j.1]'(hlenF.symm ▸ j.2), (neighborhood A' e).card ≤ τ)} = 0 := by
      unfold deleteUpToLubyPMF
      rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
      refine (tsum_congr fun A' => ?_).trans tsum_zero
      by_cases hA' : A' = ∅
      · subst hA'
        have hok : (∅ : Finset (Finset α)) ⊆ C.foldr (· ∪ ·) ∅ ∧
            (∅ : Finset (Finset α)) ⊆ G.sets ∧
            layerCoverTarget layers C (layers.length - 0) ⊆ coverUnion ∅ ∧
            ∀ j : Fin layers.length, layers.length - 0 ≤ j.1 →
              ∀ e ∈ F[j.1]'(hlenF.symm ▸ j.2), (neighborhood ∅ e).card ≤ τ := by
          refine ⟨Finset.empty_subset _, Finset.empty_subset _, ?_, fun j hj => by omega⟩
          intro e he
          obtain ⟨j, hj, _, _⟩ := mem_layerCoverTarget_iff.mp he
          have := j.2
          omega
        have hnot : (∅ : Finset (Finset α)) ∉
            {A' | ¬ (A' ⊆ C.foldr (· ∪ ·) ∅ ∧ A' ⊆ G.sets ∧
              layerCoverTarget layers C (layers.length - 0) ⊆ coverUnion A' ∧
              ∀ j : Fin layers.length, layers.length - 0 ≤ j.1 →
                ∀ e ∈ F[j.1]'(hlenF.symm ▸ j.2), (neighborhood A' e).card ≤ τ)} :=
          not_not.mpr hok
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · simp only [PMF.pure_apply, hA', ↓reduceIte, zero_mul]
    rw [hzero, ENNReal.toReal_zero]
    exact add_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hdenomPos.le)
      (div_nonneg (Finset.sum_nonneg fun j _ =>
        sub_nonneg.mpr (by exact_mod_cast j.2.le)) hn4Pos.le)
  | succ m ih =>
    intro hm
    set k := layers.length - 1 - m
    have hk : k < layers.length := by omega
    have hkC : k < C.length := by omega
    have hCkEq : C.getD k ∅ = C[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkC, Option.getD_some]
    let GoodPrev : Set (Finset (Finset α)) :=
      {A' | A' ⊆ C.foldr (· ∪ ·) ∅ ∧ A' ⊆ G.sets ∧
        layerCoverTarget layers C (layers.length - m) ⊆ coverUnion A' ∧
        ∀ j : Fin layers.length, layers.length - m ≤ j.1 →
          ∀ e ∈ F[j.1]'(hlenF.symm ▸ j.2), (neighborhood A' e).card ≤ τ}
    let BadNext : Set (Finset (Finset α)) :=
      {A' | ¬ (A' ⊆ C.foldr (· ∪ ·) ∅ ∧ A' ⊆ G.sets ∧
        layerCoverTarget layers C (layers.length - (m + 1)) ⊆ coverUnion A' ∧
        ∀ j : Fin layers.length, layers.length - (m + 1) ≤ j.1 →
          ∀ e ∈ F[j.1]'(hlenF.symm ▸ j.2), (neighborhood A' e).card ≤ τ)}
    have hstep : ∀ Aprev ∈ (deleteUpToLubyPMF τ nBound layers C m).support, Aprev ∈ GoodPrev →
        ((deleteEpochLubyPMF τ nBound layers C k Aprev).toOuterMeasure BadNext).toReal ≤
          ((F[k]'(hlenF.symm ▸ hk)).card : ℝ) / denom +
            ((layers.length - k : ℕ) : ℝ) / (nBound : ℝ) ^ 4 := by
      intro Aprev _ ⟨hFold, hSubG, hCovPrev, hFreqPrev⟩
      set Binit := Aprev ∪ C.getD k ∅
      have hBinitFold : Binit ⊆ C.foldr (· ∪ ·) ∅ :=
        Finset.union_subset hFold (hCkEq ▸ hCfold k hkC)
      have hBinitG : Binit ⊆ G.sets :=
        Finset.union_subset hSubG (hCkEq ▸ hCsub k hkC)
      have hBinitCov : layerCoverTarget layers C k ⊆ coverUnion Binit := by
        refine (layerCoverTarget_step layers C hlenC hk).trans ?_
        rw [coverUnion_union, show k + 1 = layers.length - m by omega]
        exact Finset.union_subset_union hCovPrev Finset.Subset.rfl
      have hmisFail := lubyLayeredMISPMF_not_isLayeredMIS_le (B := Binit) (k := k) (c := 4)
        hlayerCard hnBound
      have hinner : ∀ I ∈ (lubyLayeredMISPMF layers k Binit (lubyMISRounds 4 nBound)).support,
          IsLayeredMIS layers k Binit I →
          ((deleteLoopPMF I (upperUnion layers k) (deleteRounds τ nBound)
              (baseGroupUnion τ layers Binit I)).toOuterMeasure BadNext).toReal ≤
            ((F[k]'(hlenF.symm ▸ hk)).card : ℝ) / denom := by
        intro I _ hILay
        have hBaseSub : baseGroupUnion τ layers Binit I ⊆ Binit :=
          baseGroupUnion_subset τ layers Binit I
        have hBaseCov : layerCoverTarget layers C k ⊆
            coverUnion (baseGroupUnion τ layers Binit I) :=
          baseGroupUnion_covers_target hsnc hBinitG hILay
            (layerCoverTarget_subset_upperUnion layers C k) hBinitCov
        have hepoch := deleteLoop_union_bound_epoch hsnc hk hBinitG hILay (hFsub k hk)
          hnBound hGcard
        refine le_trans ?_ hepoch
        refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
        rw [Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator,
          Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
        refine tsum_le_tsum fun B' => ?_
        by_cases hB'supp : B' ∈ (deleteLoopPMF I (upperUnion layers k) (deleteRounds τ nBound)
            (baseGroupUnion τ layers Binit I)).support
        · by_cases hBad : B' ∈ BadNext
          · have hB'subInit : B' ⊆ Binit := (deleteLoopPMF_support_subset hB'supp).trans hBaseSub
            have hB'cov : layerCoverTarget layers C (layers.length - (m + 1)) ⊆ coverUnion B' := by
              rw [show layers.length - (m + 1) = k by omega]
              exact deleteLoopPMF_support_preserves_cover
                (layerCoverTarget_subset_upperUnion layers C k) hBaseCov hB'supp
            have hfailFreq : ¬ ∀ j : Fin layers.length, layers.length - (m + 1) ≤ j.1 →
                ∀ e ∈ F[j.1]'(hlenF.symm ▸ j.2), (neighborhood B' e).card ≤ τ := fun hAll =>
              hBad ⟨hB'subInit.trans hBinitFold, hB'subInit.trans hBinitG, hB'cov, hAll⟩
            push Not at hfailFreq
            obtain ⟨j, hjk, e, heFj, hgt⟩ := hfailFreq
            have hjeq : j.1 = k := by
              by_contra hne
              have hjgt : k < j.1 := by omega
              have hlePrev : (neighborhood Aprev e).card ≤ τ := hFreqPrev j (by omega) e heFj
              have hsubPrev : neighborhood B' e ⊆ neighborhood Aprev e := by
                intro S hS
                obtain ⟨hSB', heS⟩ := mem_neighborhood_iff.mp hS
                rcases Finset.mem_union.mp (hB'subInit hSB') with hSAprev | hSCk
                · exact mem_neighborhood_iff.mpr ⟨hSAprev, heS⟩
                · rw [hCkEq] at hSCk
                  exact absurd heS (hFdisj j.1 j.2 k hjgt S hSCk e heFj)
              have hleB' : (neighborhood B' e).card ≤ τ :=
                (Finset.card_le_card hsubPrev).trans hlePrev
              omega
            have hmemK : B' ∈ {B' | ∃ e ∈ F[k]'(hlenF.symm ▸ hk), τ < (neighborhood B' e).card} :=
              ⟨e, by simpa [hjeq] using heFj, hgt⟩
            rw [Set.indicator_of_mem hBad, Set.indicator_of_mem hmemK, Pi.one_apply, mul_one]
          · simp [Set.indicator_of_notMem hBad]
        · rw [PMF.mem_support_iff, not_not] at hB'supp
          simp [hB'supp]
      have hbindInner := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (lubyLayeredMISPMF layers k Binit (lubyMISRounds 4 nBound))
        (fun I => deleteLoopPMF I (upperUnion layers k) (deleteRounds τ nBound)
          (baseGroupUnion τ layers Binit I))
        {I | IsLayeredMIS layers k Binit I} BadNext
        (error := ((F[k]'(hlenF.symm ▸ hk)).card : ℝ) / denom)
        (div_nonneg (Nat.cast_nonneg _) hdenomPos.le)
        hinner
      have hcomplI : {I | IsLayeredMIS layers k Binit I}ᶜ = {I | ¬ IsLayeredMIS layers k Binit I} :=
        rfl
      rw [hcomplI] at hbindInner
      change ((lubyLayeredMISPMF layers k Binit (lubyMISRounds 4 nBound)).bind _ |>.toOuterMeasure
        BadNext).toReal ≤ _
      linarith
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (deleteUpToLubyPMF τ nBound layers C m)
      (deleteEpochLubyPMF τ nBound layers C k)
      GoodPrev BadNext
      (error := ((F[k]'(hlenF.symm ▸ hk)).card : ℝ) / denom +
        ((layers.length - k : ℕ) : ℝ) / (nBound : ℝ) ^ 4)
      (add_nonneg (div_nonneg (Nat.cast_nonneg _) hdenomPos.le)
        (div_nonneg (Nat.cast_nonneg _) hn4Pos.le))
      hstep
    have hih := ih (by omega)
    have hfiltEq : (Finset.univ : Finset (Fin layers.length)).filter
          (fun j => layers.length - (m + 1) ≤ j.1) =
        insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin layers.length)).filter
          (fun j => layers.length - m ≤ j.1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotMem : (⟨k, hk⟩ : Fin layers.length) ∉
        (Finset.univ : Finset (Fin layers.length)).filter (fun j => layers.length - m ≤ j.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hsum1 : (∑ j ∈ (Finset.univ : Finset (Fin layers.length)).filter
          (fun j => layers.length - (m + 1) ≤ j.1), ((F[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) =
        (∑ j ∈ (Finset.univ : Finset (Fin layers.length)).filter
          (fun j => layers.length - m ≤ j.1), ((F[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) +
          ((F[k]'(hlenF.symm ▸ hk)).card : ℝ) := by
      rw [hfiltEq, Finset.sum_insert hnotMem, add_comm]
    have hsum2 : (∑ j ∈ (Finset.univ : Finset (Fin layers.length)).filter
          (fun j => layers.length - (m + 1) ≤ j.1), (layers.length - j.1 : ℝ)) =
        (∑ j ∈ (Finset.univ : Finset (Fin layers.length)).filter
          (fun j => layers.length - m ≤ j.1), (layers.length - j.1 : ℝ)) +
          ((layers.length - k : ℕ) : ℝ) := by
      rw [hfiltEq, Finset.sum_insert hnotMem, add_comm]
      congr 1
      rw [Nat.cast_sub hk.le]
    have hcomplPrev : GoodPrevᶜ =
        {A' | ¬ (A' ⊆ C.foldr (· ∪ ·) ∅ ∧ A' ⊆ G.sets ∧
          layerCoverTarget layers C (layers.length - m) ⊆ coverUnion A' ∧
          ∀ j : Fin layers.length, layers.length - m ≤ j.1 →
            ∀ e ∈ F[j.1]'(hlenF.symm ▸ j.2), (neighborhood A' e).card ≤ τ)} := rfl
    rw [hcomplPrev] at hbind
    change ((deleteUpToLubyPMF τ nBound layers C m).bind
        (deleteEpochLubyPMF τ nBound layers C k) |>.toOuterMeasure BadNext).toReal ≤ _
    refine hbind.trans ?_
    rw [hsum1, hsum2, add_div, add_div]
    linarith

/-- **End-to-end Algorithm 1 with parallel Luby MIS (`paraMinSCLuby`)**: with probability at least
`1 - 1 / nBound` (for `nBound ≥ |G.ground|` and `nBound ≥ 1`), the returned collection `A'` is
simultaneously a feasible set cover of `G`, a subcollection of the forward-phase cover `A`
(hence satisfying Lemma 3.2(ii)), and satisfies Lemma 3.2(i) (`|N_{A'}(e)| ≤ τ` for every
`e ∈ ⋃_k F^k`). -/
theorem paraMinSCLuby_spec {G : WeightedSetSystem α} {τ nBound : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hw : (∀ S ∈ G.sets, 0 < G.weight S) ∨ (∀ S ∈ G.sets, G.weight S = 0))
    (hnBound : 1 ≤ nBound) (hGcard : G.ground.card ≤ nBound) :
    let tr := runForward G τ ε
    1 - 1 / (nBound : ℝ) ≤
      ((paraMinSCLuby G τ ε nBound).toOuterMeasure
        {A' | G.IsCover A' ∧ A' ⊆ tr.finalState.picked ∧
          ∀ k : Fin tr.frontiers.length, ∀ e ∈ tr.frontiers[k],
            (neighborhood A' e).card ≤ τ}).toReal := by
  have hfs := forward_spec hcov hsnc hε0 hε1 hw
  obtain ⟨hfinInv, hlenC, hlenF, _, _, hpickEq, _, _, hfront, _, hQ0⟩ := hfs
  have hCsub : ∀ k (hk : k < (runForward G τ ε).epochSets.length),
      (runForward G τ ε).epochSets[k] ⊆ G.sets := fun k hk =>
    (getElem_subset_foldr_union k hk).trans (hpickEq ▸ hfinInv.picked_subset)
  set layers := layerDecomp G.toSetSystem τ
  set tr := runForward G τ ε
  have hld := isLayerDecomp_layerDecomp hsnc
  by_cases hn1 : nBound = 1
  · subst hn1
    have h0 : (1 : ℝ) - 1 / (1 : ℝ) = 0 := by norm_num
    rw [Nat.cast_one, h0]
    exact ENNReal.toReal_nonneg
  · have hn2 : 2 ≤ nBound := by omega
    have hbad := deleteUpToLubyPMF_bad_prob_le (nBound := nBound) hsnc hlenC hlenF hCsub
      getElem_subset_foldr_union
      (fun k hk => (hfront k hk).1)
      (fun k hk j hj S hS e he => (hfront k hk).2 j hj S hS e he)
      hnBound hGcard layers.length le_rfl
    have hsumF :
        (∑ j : Fin layers.length, (tr.frontiers[j.1]'(hlenF.symm ▸ j.2)).card) ≤ G.ground.card := by
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin layers.length)) :
          Set (Fin layers.length)) (fun j : Fin layers.length =>
          tr.frontiers[j.1]'(hlenF.symm ▸ j.2)) := by
        intro i _ j _ hij
        have hpw := List.pairwise_iff_getElem.mp hld.pairwise_disjoint
        have hij' : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        have hdisjL : Disjoint layers[i.1] layers[j.1] := by
          rcases lt_or_gt_of_ne hij' with hlt | hgt
          · exact hpw i.1 j.1 i.2 j.2 hlt
          · exact (hpw j.1 i.1 j.2 i.2 hgt).symm
        exact hdisjL.mono (hfront i.1 i.2).1 (hfront j.1 j.2).1
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp he
      rw [← hld.union_eq]
      exact mem_upperUnion_iff.mpr ⟨j, Nat.zero_le _, (hfront j.1 j.2).1 hej⟩
    have hLle : layers.length ≤ nBound := by
      have h1 : layerDepth G.toSetSystem τ ≤ G.ground.card := layerDepth_le_card hsnc
      rw [layerDepth_eq_length] at h1
      exact h1.trans hGcard
    have hsumL : (∑ j : Fin layers.length, (layers.length - j.1 : ℝ)) ≤ (nBound : ℝ) ^ 2 := by
      calc (∑ j : Fin layers.length, (layers.length - j.1 : ℝ))
          ≤ ∑ _j : Fin layers.length, (layers.length : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
            linarith
        _ = (layers.length : ℝ) * (layers.length : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (nBound : ℝ) * (nBound : ℝ) := by
            have hLr : (layers.length : ℝ) ≤ (nBound : ℝ) := by exact_mod_cast hLle
            nlinarith [Nat.cast_nonneg (α := ℝ) layers.length]
        _ = (nBound : ℝ) ^ 2 := (sq _).symm
    have hbadEvent : ((paraMinSCLuby G τ ε nBound).toOuterMeasure
        {A' | G.IsCover A' ∧ A' ⊆ tr.finalState.picked ∧
          ∀ k : Fin tr.frontiers.length, ∀ e ∈ tr.frontiers[k],
            (neighborhood A' e).card ≤ τ}ᶜ).toReal ≤ 1 / (nBound : ℝ) := by
      have hsubSet : {A' | G.IsCover A' ∧ A' ⊆ tr.finalState.picked ∧
            ∀ k : Fin tr.frontiers.length, ∀ e ∈ tr.frontiers[k],
              (neighborhood A' e).card ≤ τ}ᶜ ⊆
          {A' | ¬ (A' ⊆ tr.epochSets.foldr (· ∪ ·) ∅ ∧ A' ⊆ G.sets ∧
            layerCoverTarget layers tr.epochSets (layers.length - layers.length) ⊆ coverUnion A' ∧
            ∀ j : Fin layers.length, layers.length - layers.length ≤ j.1 →
              ∀ e ∈ tr.frontiers[j.1]'(hlenF.symm ▸ j.2), (neighborhood A' e).card ≤ τ)} := by
        intro A' hnot hgood
        apply hnot
        obtain ⟨hFold, hSubG, hCov0, hFreq⟩ := hgood
        rw [Nat.sub_self, hQ0] at hCov0
        refine ⟨G.toSetSystem.isCover_of_subset_coverUnion hSubG hCov0, hpickEq ▸ hFold, ?_⟩
        intro k e he
        exact hFreq ⟨k.1, by omega⟩ (by simp) e he
      refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.OuterMeasure.mono _ hsubSet)).trans (hbad.trans ?_)
      have hfiltAll : (Finset.univ : Finset (Fin layers.length)).filter
          (fun j => layers.length - layers.length ≤ j.1) = Finset.univ := by
        ext j; simp
      rw [hfiltAll]
      simp only [hn2, ↓reduceIte]
      have hterm1 : (∑ j : Fin layers.length, ((tr.frontiers[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) /
          (2 * (nBound : ℝ) ^ 2) ≤ 1 / (2 * (nBound : ℝ)) := by
        have hsumLe : (∑ j : Fin layers.length, ((tr.frontiers[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) ≤
            (nBound : ℝ) := by
          rw [← Nat.cast_sum]
          exact_mod_cast hsumF.trans hGcard
        have hnPos : (0 : ℝ) < (nBound : ℝ) := by positivity
        calc (∑ j : Fin layers.length, ((tr.frontiers[j.1]'(hlenF.symm ▸ j.2)).card : ℝ)) /
              (2 * (nBound : ℝ) ^ 2)
            ≤ (nBound : ℝ) / (2 * (nBound : ℝ) ^ 2) :=
              div_le_div_of_nonneg_right hsumLe (by positivity)
          _ = 1 / (2 * (nBound : ℝ)) := by field_simp
      have hterm2 : (∑ j : Fin layers.length, (layers.length - j.1 : ℝ)) / (nBound : ℝ) ^ 4 ≤
          1 / (2 * (nBound : ℝ)) := by
        have hn2r : (2 : ℝ) ≤ (nBound : ℝ) := by exact_mod_cast hn2
        calc (∑ j : Fin layers.length, (layers.length - j.1 : ℝ)) / (nBound : ℝ) ^ 4
            ≤ (nBound : ℝ) ^ 2 / (nBound : ℝ) ^ 4 :=
              div_le_div_of_nonneg_right hsumL (by positivity)
          _ = 1 / (nBound : ℝ) ^ 2 := by field_simp
          _ ≤ 1 / (2 * (nBound : ℝ)) :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have hhalf : 1 / (2 * (nBound : ℝ)) + 1 / (2 * (nBound : ℝ)) = 1 / (nBound : ℝ) := by
        have hnPos : (nBound : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
        ring
      linarith
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (paraMinSCLuby G τ ε nBound)
      {A' | G.IsCover A' ∧ A' ⊆ tr.finalState.picked ∧
        ∀ k : Fin tr.frontiers.length, ∀ e ∈ tr.frontiers[k], (neighborhood A' e).card ≤ τ}
    linarith

end FullDeleteAndAlgo1

end Papers.arxiv_2202_03872
