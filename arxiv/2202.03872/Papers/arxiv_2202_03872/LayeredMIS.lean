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

public import CslibFrontier.Algorithms.Lean.LubyMIS
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2202_03872.LayerDecomp
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layered Maximal Independent Sets and Parallel Luby MIS Bridge

Formalizes the layered maximal independent set construction of Algorithm 2 (`Delete`, Lines 5–8,
`main.tex:271-281, 299-302`) and bridges `CslibFrontier.Algorithms.Lean.LubyMIS` to execute each
layer's MIS subroutine in `O(log n)` parallel rounds on `O(n)` machines with inverse-polynomial
failure probability.

## Main definitions

* `Papers.arxiv_2202_03872.IsMaximalIndepIn`: maximal independent set of `neighborGraph B`
  restricted to a finite vertex subset `V`.
* `Papers.arxiv_2202_03872.residualVertices`, `IsLayeredMIS`: auxiliary graphs `G_j`
  (`eq1216`, `main.tex:271-276`) and layered MIS `I = ⋃_{j=k}^L I_j`.
* `Papers.arxiv_2202_03872.findMIS`, `findLayeredMIS`: deterministic canonical layered MIS.
* `Papers.arxiv_2202_03872.lubyMISOnFinset`, `lubyLayeredMISPMF`: randomized parallel layered
  MIS instantiated via `Cslib.Algorithms.Lean.LubyMIS.lubyMIS`.

## Main results

* `Papers.arxiv_2202_03872.IsLayeredMIS.isIndepSet`,
  `IsLayeredMIS.disjoint_neighborhood`, `IsLayeredMIS.dominated_from_lower_layer`:
  independence (`eq0114-2`), neighborhood disjointness (`eq0114-3`), and layer-monotonic
  domination.
* `Papers.arxiv_2202_03872.lubyLayeredMISPMF_not_isLayeredMIS_le`: failure probability bound
  `(L - k) / n ^ c` after `(L - k) * ((c + 2) * ⌈log₂ n⌉ + 1)` parallel rounds on `≤ n` machines.
-/

public section

namespace Papers.arxiv_2202_03872

open scoped ENNReal

section LayeredMISCore

variable {α : Type*}

/-- `I` is a maximal independent set of `neighborGraph B` induced on vertex set `V`. -/
def IsMaximalIndepIn (B : Finset (Finset α)) (V I : Finset α) : Prop :=
  I ⊆ V ∧ (neighborGraph B).IsIndepSet (I : Set α) ∧
    ∀ u ∈ V, u ∉ I → ∃ v ∈ I, (neighborGraph B).Adj u v

/-- Characterization of `IsMaximalIndepIn`. -/
theorem isMaximalIndepIn_iff {B : Finset (Finset α)} {V I : Finset α} :
    IsMaximalIndepIn B V I ↔
      I ⊆ V ∧ (neighborGraph B).IsIndepSet (I : Set α) ∧
        ∀ u ∈ V, u ∉ I → ∃ v ∈ I, (neighborGraph B).Adj u v :=
  Iff.rfl

/-- Vertices of `G_j`: elements in `Z` not adjacent in `neighborGraph B` to any element of
`prevI` (`main.tex:271-273`). -/
noncomputable def residualVertices (B : Finset (Finset α)) (Z prevI : Finset α) : Finset α := by
  classical
  exact Z.filter fun u => ∀ v ∈ prevI, ¬ (neighborGraph B).Adj u v

/-- Membership characterization for `residualVertices`. -/
theorem mem_residualVertices_iff {B : Finset (Finset α)} {Z prevI : Finset α} {u : α} :
    u ∈ residualVertices B Z prevI ↔ u ∈ Z ∧ ∀ v ∈ prevI, ¬ (neighborGraph B).Adj u v := by
  classical
  simp [residualVertices]

/-- `residualVertices B Z prevI` is a subset of `Z`. -/
theorem residualVertices_subset (B : Finset (Finset α)) (Z prevI : Finset α) :
    residualVertices B Z prevI ⊆ Z := by
  intro u hu
  exact (mem_residualVertices_iff.mp hu).1

variable [DecidableEq α]

/-- Recursive specification of building `I = ⋃_{j=k}^{L-1} I_j` across remaining layers
(`main.tex:299-302`). -/
def IsLayeredMISAux (B : Finset (Finset α)) : List (Finset α) → Finset α → Finset α → Prop
  | [], acc, I => I = acc
  | Z :: rest, acc, I =>
    ∃ Ij : Finset α,
      IsMaximalIndepIn B (residualVertices B Z acc) Ij ∧
      IsLayeredMISAux B rest (acc ∪ Ij) I

/-- `I` is a valid layered MIS output of Algorithm 2 Lines 5–8 starting from layer `k`
(`main.tex:299-302`). -/
def IsLayeredMIS (layers : List (Finset α)) (k : ℕ) (B : Finset (Finset α)) (I : Finset α) :
    Prop :=
  IsLayeredMISAux B (layers.drop k) ∅ I

/-- Characterization of `IsLayeredMIS` via `IsLayeredMISAux`. -/
theorem isLayeredMIS_iff {layers : List (Finset α)} {k : ℕ} {B : Finset (Finset α)} {I : Finset α} :
    IsLayeredMIS layers k B I ↔ IsLayeredMISAux B (layers.drop k) ∅ I :=
  Iff.rfl

/-- Base case characterization of `IsLayeredMISAux`. -/
theorem isLayeredMISAux_nil_iff {B : Finset (Finset α)} {acc I : Finset α} :
    IsLayeredMISAux B [] acc I ↔ I = acc :=
  Iff.rfl

/-- Cons step characterization of `IsLayeredMISAux`. -/
theorem isLayeredMISAux_cons_iff {B : Finset (Finset α)} {Z : Finset α} {rest : List (Finset α)}
    {acc I : Finset α} :
    IsLayeredMISAux B (Z :: rest) acc I ↔
      ∃ Ij : Finset α,
        IsMaximalIndepIn B (residualVertices B Z acc) Ij ∧
        IsLayeredMISAux B rest (acc ∪ Ij) I :=
  Iff.rfl

private theorem isLayeredMISAux_props {B : Finset (Finset α)} :
    ∀ (ls : List (Finset α)) (acc I : Finset α),
      (neighborGraph B).IsIndepSet (acc : Set α) →
      IsLayeredMISAux B ls acc I →
      acc ⊆ I ∧
      I ⊆ acc ∪ upperUnion ls 0 ∧
      (neighborGraph B).IsIndepSet (I : Set α) ∧
      ∀ j (hj : j < ls.length), ∀ u ∈ ls[j],
        u ∈ I ∨ (∃ v ∈ acc, (neighborGraph B).Adj u v) ∨
          ∃ r, r ≤ j ∧ ∃ hr : r < ls.length, ∃ v ∈ ls[r], v ∈ I ∧ (neighborGraph B).Adj u v := by
  intro ls
  induction ls with
  | nil =>
    intro acc I hacc haux
    unfold IsLayeredMISAux at haux
    subst haux
    exact ⟨Finset.Subset.rfl, Finset.subset_union_left, hacc,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons Z rest ih =>
    intro acc I hacc haux
    obtain ⟨Ij, hIjMax, hrest⟩ := haux
    obtain ⟨hIjSub, hIjIndep, hIjDom⟩ := isMaximalIndepIn_iff.mp hIjMax
    have hUnionIndep : (neighborGraph B).IsIndepSet ((acc ∪ Ij : Finset α) : Set α) := by
      intro u hu v hv huv hadj
      rw [Finset.coe_union, Set.mem_union] at hu hv
      rcases hu with huA | huI <;> rcases hv with hvA | hvI
      · exact hacc huA hvA huv hadj
      · exact (mem_residualVertices_iff.mp (hIjSub hvI)).2 u huA hadj.symm
      · exact (mem_residualVertices_iff.mp (hIjSub huI)).2 v hvA hadj
      · exact hIjIndep huI hvI huv hadj
    obtain ⟨haccSub, hIsub, hIindep, hdom⟩ := ih (acc ∪ Ij) I hUnionIndep hrest
    refine ⟨Finset.subset_union_left.trans haccSub, ?_, hIindep, ?_⟩
    · intro x hx
      have hx' := hIsub hx
      rw [upperUnion_zero_cons]
      simp only [Finset.mem_union] at hx' ⊢
      rcases hx' with (hA | hI) | hR
      · exact Or.inl hA
      · exact Or.inr (Or.inl (mem_residualVertices_iff.mp (hIjSub hI)).1)
      · exact Or.inr (Or.inr hR)
    · intro j hj u hu
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero] at hu
        by_cases huI : u ∈ I
        · exact Or.inl huI
        · by_cases hadjAcc : ∃ v ∈ acc, (neighborGraph B).Adj u v
          · exact Or.inr (Or.inl hadjAcc)
          · push Not at hadjAcc
            have huRes : u ∈ residualVertices B Z acc :=
              mem_residualVertices_iff.mpr ⟨hu, hadjAcc⟩
            have huNotIj : u ∉ Ij := fun h => huI (haccSub (Finset.mem_union_right _ h))
            obtain ⟨v, hvIj, hadj⟩ := hIjDom u huRes huNotIj
            have hvZ : v ∈ Z := (mem_residualVertices_iff.mp (hIjSub hvIj)).1
            have hvI : v ∈ I := haccSub (Finset.mem_union_right _ hvIj)
            exact Or.inr (Or.inr ⟨0, le_rfl, Nat.zero_lt_succ _, v, hvZ, hvI, hadj⟩)
      | succ j' =>
        simp only [List.getElem_cons_succ] at hu
        rcases hdom j' (Nat.lt_of_succ_lt_succ hj) u hu with
          huI | ⟨v, hvUnion, hadj⟩ | ⟨r, hrle, hrlt, v, hvr, hvI, hadj⟩
        · exact Or.inl huI
        · rcases Finset.mem_union.mp hvUnion with hvA | hvIj
          · exact Or.inr (Or.inl ⟨v, hvA, hadj⟩)
          · have hvZ : v ∈ Z := (mem_residualVertices_iff.mp (hIjSub hvIj)).1
            have hvI : v ∈ I := haccSub (Finset.mem_union_right _ hvIj)
            exact Or.inr (Or.inr ⟨0, Nat.zero_le _, Nat.zero_lt_succ _, v, hvZ, hvI, hadj⟩)
        · exact Or.inr (Or.inr ⟨r + 1, Nat.succ_le_succ hrle, Nat.succ_lt_succ hrlt,
            v, hvr, hvI, hadj⟩)

/-- Every layered MIS `I` starting at layer `k` is contained in `upperUnion layers k`. -/
theorem IsLayeredMIS.subset_upperUnion {layers : List (Finset α)} {k : ℕ} {B : Finset (Finset α)}
    {I : Finset α} (hI : IsLayeredMIS layers k B I) :
    I ⊆ upperUnion layers k := by
  have h := (isLayeredMISAux_props (layers.drop k) ∅ I (by simp) hI).2.1
  simpa [upperUnion_drop] using h

/-- Every layered MIS `I` is an independent set in `neighborGraph B`
(`eq0114-2`, `main.tex:276`). -/
theorem IsLayeredMIS.isIndepSet {layers : List (Finset α)} {k : ℕ} {B : Finset (Finset α)}
    {I : Finset α} (hI : IsLayeredMIS layers k B I) :
    (neighborGraph B).IsIndepSet (I : Set α) :=
  (isLayeredMISAux_props (layers.drop k) ∅ I (by simp) hI).2.2.1

/-- Distinct elements of a layered MIS `I` have disjoint neighborhoods in `B` (`eq0114-3`,
`main.tex:280`). -/
theorem IsLayeredMIS.disjoint_neighborhood {layers : List (Finset α)} {k : ℕ}
    {B : Finset (Finset α)} {I : Finset α} (hI : IsLayeredMIS layers k B I)
    {u v : α} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≠ v) :
    Disjoint (neighborhood B u) (neighborhood B v) :=
  disjoint_neighborhood_of_isIndepSet hI.isIndepSet hu hv huv

/-- Layer-monotonic domination: every element `u ∈ layers[j]` (`k ≤ j`) either lies in `I` or is
adjacent in `neighborGraph B` to some `v ∈ I` with `k ≤ layerLevel layers v ≤ j`. -/
theorem IsLayeredMIS.dominated_from_lower_layer {layers : List (Finset α)}
    (hpw : layers.Pairwise Disjoint) {k : ℕ} {B : Finset (Finset α)} {I : Finset α}
    (hI : IsLayeredMIS layers k B I) {j : ℕ} (hkj : k ≤ j) (hj : j < layers.length)
    {u : α} (hu : u ∈ layers[j]) :
    u ∈ I ∨ ∃ v ∈ I, k ≤ layerLevel layers v ∧ layerLevel layers v ≤ j ∧
      (neighborGraph B).Adj u v := by
  have hdom := (isLayeredMISAux_props (layers.drop k) ∅ I (by simp) hI).2.2.2
  have hidx : j - k < (layers.drop k).length := by
    rw [List.length_drop]
    omega
  have hu' : u ∈ (layers.drop k)[j - k] := by
    rw [List.getElem_drop]
    simpa [Nat.add_sub_of_le hkj] using hu
  rcases hdom (j - k) hidx u hu' with huI | ⟨v, hvEmpty, _⟩ | ⟨r, hrle, hrlt, v, hvr, hvI, hadj⟩
  · exact Or.inl huI
  · exact absurd hvEmpty (Finset.notMem_empty v)
  · rw [List.getElem_drop] at hvr
    have hkrlt : k + r < layers.length := by
      rw [List.length_drop] at hrlt
      omega
    have hlev : layerLevel layers v = k + r := layerLevel_eq_of_mem hpw hkrlt hvr
    exact Or.inr ⟨v, hvI, by omega, by omega, hadj⟩

end LayeredMISCore

section DeterministicMIS

variable {α : Type*} [DecidableEq α]

private noncomputable def misRest (B : Finset (Finset α)) (V : Finset α) (v : α) : Finset α := by
  classical
  exact V.filter fun u => u ≠ v ∧ ¬ (neighborGraph B).Adj u v

private theorem mem_misRest_iff {B : Finset (Finset α)} {V : Finset α} {v u : α} :
    u ∈ misRest B V v ↔ u ∈ V ∧ u ≠ v ∧ ¬ (neighborGraph B).Adj u v := by
  classical
  simp [misRest]

/-- Canonical deterministic maximal independent set of `neighborGraph B` on finite vertex set `V`
by strong recursion on `|V|`. -/
noncomputable def findMIS (B : Finset (Finset α)) (V : Finset α) : Finset α :=
  if hne : V.Nonempty then
    let v := hne.choose
    insert v (findMIS B (misRest B V v))
  else ∅
termination_by V.card
decreasing_by
  classical
  have hvV : hne.choose ∈ V := hne.choose_spec
  have hsub : misRest B V hne.choose ⊆ V.erase hne.choose := by
    intro u hu
    obtain ⟨huV, hne', _⟩ := mem_misRest_iff.mp hu
    exact Finset.mem_erase.mpr ⟨hne', huV⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hvV)

/-- `findMIS B V` is always a maximal independent set of `neighborGraph B` in `V`. -/
theorem findMIS_isMaximalIndepIn (B : Finset (Finset α)) (V : Finset α) :
    IsMaximalIndepIn B V (findMIS B V) := by
  induction hn : V.card using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rw [findMIS]
    by_cases hne : V.Nonempty
    · simp only [hne, ↓reduceDIte]
      set v := hne.choose
      have hvV : v ∈ V := hne.choose_spec
      set rest := misRest B V v
      have hrestSub : rest ⊆ V.erase v := by
        intro u hu
        obtain ⟨huV, hne', _⟩ := mem_misRest_iff.mp hu
        exact Finset.mem_erase.mpr ⟨hne', huV⟩
      have hlt : rest.card < n := by
        rw [← hn]
        exact lt_of_le_of_lt (Finset.card_le_card hrestSub) (Finset.card_erase_lt_of_mem hvV)
      obtain ⟨hsub, hindep, hdom⟩ := isMaximalIndepIn_iff.mp (ih rest.card hlt rest rfl)
      rw [isMaximalIndepIn_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hurest
        · exact hvV
        · exact Finset.erase_subset v V (hrestSub (hsub hurest))
      · intro u hu w hw huw hadj
        rw [Finset.coe_insert, Set.mem_insert_iff] at hu hw
        rcases hu with rfl | hu' <;> rcases hw with rfl | hw'
        · exact huw rfl
        · exact (mem_misRest_iff.mp (hsub hw')).2.2 hadj.symm
        · exact (mem_misRest_iff.mp (hsub hu')).2.2 hadj
        · exact hindep hu' hw' huw hadj
      · intro u huV huNot
        have huv : u ≠ v := fun h => huNot (Finset.mem_insert.mpr (Or.inl h))
        by_cases hadjv : (neighborGraph B).Adj u v
        · exact ⟨v, Finset.mem_insert_self v _, hadjv⟩
        · have huRest : u ∈ rest := mem_misRest_iff.mpr ⟨huV, huv, hadjv⟩
          have huNotRec : u ∉ findMIS B rest := fun h =>
            huNot (Finset.mem_insert_of_mem h)
          obtain ⟨w, hwRec, hadj⟩ := hdom u huRest huNotRec
          exact ⟨w, Finset.mem_insert_of_mem hwRec, hadj⟩
    · simp only [hne, ↓reduceDIte]
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      rw [isMaximalIndepIn_iff]
      exact ⟨Finset.Subset.rfl, by simp, fun u hu => absurd hu (Finset.notMem_empty u)⟩

/-- Deterministic canonical layered MIS across `layers.drop k`. -/
noncomputable def findLayeredMISAux (B : Finset (Finset α)) :
    List (Finset α) → Finset α → Finset α
  | [], acc => acc
  | Z :: rest, acc =>
    let Ij := findMIS B (residualVertices B Z acc)
    findLayeredMISAux B rest (acc ∪ Ij)

/-- Canonical deterministic layered MIS for Algorithm 2 Lines 5–8 (`main.tex:299-302`). -/
noncomputable def findLayeredMIS (layers : List (Finset α)) (k : ℕ) (B : Finset (Finset α)) :
    Finset α :=
  findLayeredMISAux B (layers.drop k) ∅

/-- `findLayeredMIS layers k B` satisfies `IsLayeredMIS layers k B`. -/
theorem findLayeredMIS_isLayeredMIS (layers : List (Finset α)) (k : ℕ) (B : Finset (Finset α)) :
    IsLayeredMIS layers k B (findLayeredMIS layers k B) := by
  unfold IsLayeredMIS findLayeredMIS
  have haux : ∀ (ls : List (Finset α)) (acc : Finset α),
      IsLayeredMISAux B ls acc (findLayeredMISAux B ls acc) := by
    intro ls
    induction ls with
    | nil => intro acc; rfl
    | cons Z rest ih =>
      intro acc
      exact ⟨findMIS B (residualVertices B Z acc),
        findMIS_isMaximalIndepIn B (residualVertices B Z acc),
        ih (acc ∪ findMIS B (residualVertices B Z acc))⟩
  exact haux (layers.drop k) ∅

end DeterministicMIS

section ParallelLubyMISBridge

variable {α : Type*} [DecidableEq α]

/-- Induced `SimpleGraph` on `Fin V.card` via `V.equivFin`, enabling universe-polymorphic
invocation of `Cslib.Algorithms.Lean.LubyMIS.lubyMIS`. -/
noncomputable def inducedFinGraph (B : Finset (Finset α)) (V : Finset α) :
    SimpleGraph (Fin V.card) where
  Adj i j := (neighborGraph B).Adj (V.equivFin.symm i).1 (V.equivFin.symm j).1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => (neighborGraph B).loopless.irrefl _ h⟩

/-- Randomized parallel MIS on `V ⊆ α` executing `rounds` synchronous phases of
`Cslib.Algorithms.Lean.LubyMIS.lubyMIS` on `V.card` vertex processors. -/
noncomputable def lubyMISOnFinset (B : Finset (Finset α)) (V : Finset α) (rounds : ℕ) :
    PMF (Finset α) := by
  classical
  exact (Cslib.ProbComp.eval
    (Cslib.Algorithms.Lean.LubyMIS.lubyMIS (inducedFinGraph B V) rounds)).map
      fun S => S.image fun i => (V.equivFin.symm i).1

/-- Number of Luby MIS parallel phases per graph call: `(c + 2) * ⌈log₂ n⌉ + 1 = O(log n)`. -/
def lubyMISRounds (c n : ℕ) : ℕ :=
  (c + 2) * Nat.clog 2 n + 1

/-- Explicit formula for `lubyMISRounds`. -/
theorem lubyMISRounds_eq (c n : ℕ) : lubyMISRounds c n = (c + 2) * Nat.clog 2 n + 1 := by
  unfold lubyMISRounds
  rfl

/-- Any maximal independent set of `inducedFinGraph B V` maps to `IsMaximalIndepIn B V`. -/
private theorem isMaximalIndepIn_image_of_maximal {B : Finset (Finset α)} {V : Finset α}
    {S : Finset (Fin V.card)}
    (hmax : Maximal (inducedFinGraph B V).IsIndepSet (S : Set (Fin V.card))) :
    IsMaximalIndepIn B V (S.image fun i => (V.equivFin.symm i).1) := by
  rw [SimpleGraph.isMaximalIndepSet_iff] at hmax
  obtain ⟨hindep, hmax'⟩ := hmax
  rw [isMaximalIndepIn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (V.equivFin.symm i).2
  · intro u hu v hv huv hadj
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h => huv (by rw [h])
    exact hindep hiS hjS hij hadj
  · intro u huV huNot
    let i₀ : Fin V.card := V.equivFin ⟨u, huV⟩
    have hi₀Not : i₀ ∉ S := by
      intro hmem
      apply huNot
      refine Finset.mem_image.mpr ⟨i₀, hmem, ?_⟩
      simp [i₀]
    by_contra hnoAdj
    push Not at hnoAdj
    have hInsIndep : (inducedFinGraph B V).IsIndepSet (insert i₀ (S : Set (Fin V.card))) := by
      intro a ha b hb hab hadj
      rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbS
      · exact hab rfl
      · have hsym : (neighborGraph B).Adj u (V.equivFin.symm b).1 := by
          simpa [inducedFinGraph, i₀] using hadj
        exact hnoAdj (V.equivFin.symm b).1 (Finset.mem_image_of_mem _ hbS) hsym
      · have hsym : (neighborGraph B).Adj u (V.equivFin.symm a).1 := by
          simpa [inducedFinGraph, i₀] using hadj.symm
        exact hnoAdj (V.equivFin.symm a).1 (Finset.mem_image_of_mem _ haS) hsym
      · exact hindep haS hbS hab hadj
    have hsub : insert i₀ (S : Set (Fin V.card)) ⊆ (S : Set (Fin V.card)) :=
      hmax' _ hInsIndep (Set.subset_insert _ _)
    exact hi₀Not (hsub (Set.mem_insert i₀ _))

/-- High-probability correctness of `lubyMISOnFinset`: after `(c + 2) * ⌈log₂ n⌉ + 1` parallel
phases on `|V| ≤ n` vertex processors (`n ≥ 1`), the output fails to be a maximal independent
set with probability at most `1 / n ^ c`. -/
theorem lubyMISOnFinset_not_maximal_le {B : Finset (Finset α)} {V : Finset α} {c n : ℕ}
    (hVn : V.card ≤ n) (hn : 1 ≤ n) :
    ((lubyMISOnFinset B V (lubyMISRounds c n)).toOuterMeasure
        {I | ¬ IsMaximalIndepIn B V I}).toReal ≤ 1 / (n : ℝ) ^ c := by
  classical
  have hedge : (inducedFinGraph B V).edgeFinset.card ≤ 2 ^ (2 * Nat.clog 2 n) := by
    calc (inducedFinGraph B V).edgeFinset.card
        ≤ 2 ^ (2 * Nat.clog 2 (Fintype.card (Fin V.card))) :=
          Cslib.Algorithms.Lean.LubyMIS.card_edgeFinset_le_two_pow_two_mul_clog _
      _ ≤ 2 ^ (2 * Nat.clog 2 n) := by
          rw [Fintype.card_fin]
          exact Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hVn))
  have hrounds : lubyMISRounds c n = 2 * Nat.clog 2 n + c * Nat.clog 2 n + 1 := by
    unfold lubyMISRounds
    ring
  have hluby := Cslib.Algorithms.Lean.LubyMIS.toOuterMeasure_not_maximal_lubyMIS_le
    (inducedFinGraph B V) hedge (c * Nat.clog 2 n)
  rw [← hrounds] at hluby
  have hinv_le : ((2 : ℝ≥0∞) ^ (c * Nat.clog 2 n))⁻¹ ≤ ((n : ℝ≥0∞) ^ c)⁻¹ := by
    refine ENNReal.inv_le_inv.mpr ?_
    rw [mul_comm, pow_mul]
    gcongr
    exact_mod_cast Nat.le_pow_clog one_lt_two n
  have hmap : (lubyMISOnFinset B V (lubyMISRounds c n)).toOuterMeasure
      {I | ¬ IsMaximalIndepIn B V I} ≤ ((n : ℝ≥0∞) ^ c)⁻¹ := by
    unfold lubyMISOnFinset
    rw [PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.OuterMeasure.mono _ ?_).trans (hluby.trans hinv_le)
    intro S hS hmax
    exact hS (isMaximalIndepIn_image_of_maximal hmax)
  have hneTop : ((n : ℝ≥0∞) ^ c)⁻¹ ≠ ⊤ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact ENNReal.inv_ne_top.mpr (pow_ne_zero c hn0)
  have hreal := ENNReal.toReal_mono hneTop hmap
  refine hreal.trans (le_of_eq ?_)
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, one_div]

/-- Randomized parallel layered MIS across `ls` using `lubyMISOnFinset` at each layer. -/
noncomputable def lubyLayeredMISAux (B : Finset (Finset α)) (rounds : ℕ) :
    List (Finset α) → Finset α → PMF (Finset α)
  | [], acc => PMF.pure acc
  | Z :: rest, acc =>
    (lubyMISOnFinset B (residualVertices B Z acc) rounds).bind fun Ij =>
      lubyLayeredMISAux B rounds rest (acc ∪ Ij)

/-- Randomized parallel layered MIS for Algorithm 2 Lines 5–8 (`main.tex:299-302`), executing
`layers.length - k` sequential calls to `lubyMISOnFinset` (`(layers.length - k) * rounds`
parallel rounds total on at most `n` machines). -/
noncomputable def lubyLayeredMISPMF (layers : List (Finset α)) (k : ℕ)
    (B : Finset (Finset α)) (rounds : ℕ) : PMF (Finset α) :=
  lubyLayeredMISAux B rounds (layers.drop k) ∅

/-- Failure probability bound for `lubyLayeredMISPMF`: when each layer has size `≤ n` (`n ≥ 1`),
running `lubyMISRounds c n` phases per layer fails to produce a valid `IsLayeredMIS` with
probability at most `(L - k) / n ^ c`. -/
theorem lubyLayeredMISPMF_not_isLayeredMIS_le {layers : List (Finset α)} {k c n : ℕ}
    {B : Finset (Finset α)} (hcard : ∀ Z ∈ layers, Z.card ≤ n) (hn : 1 ≤ n) :
    ((lubyLayeredMISPMF layers k B (lubyMISRounds c n)).toOuterMeasure
        {I | ¬ IsLayeredMIS layers k B I}).toReal ≤
      ((layers.length - k : ℕ) : ℝ) / (n : ℝ) ^ c := by
  have haux : ∀ (ls : List (Finset α)) (acc : Finset α),
      (∀ Z ∈ ls, Z.card ≤ n) →
      ((lubyLayeredMISAux B (lubyMISRounds c n) ls acc).toOuterMeasure
          {I | ¬ IsLayeredMISAux B ls acc I}).toReal ≤
        (ls.length : ℝ) / (n : ℝ) ^ c := by
    intro ls
    induction ls with
    | nil =>
      intro acc _
      simp [lubyLayeredMISAux, IsLayeredMISAux]
    | cons Z rest ih =>
      intro acc hls
      have hZ : Z.card ≤ n := hls Z (List.mem_cons_self ..)
      have hresCard : (residualVertices B Z acc).card ≤ n :=
        (Finset.card_le_card (residualVertices_subset B Z acc)).trans hZ
      have hstep := lubyMISOnFinset_not_maximal_le (B := B) (c := c) hresCard hn
      have htail : ∀ Ij : Finset α,
          ((lubyLayeredMISAux B (lubyMISRounds c n) rest (acc ∪ Ij)).toOuterMeasure
              {I | ¬ IsLayeredMISAux B rest (acc ∪ Ij) I}).toReal ≤
            (rest.length : ℝ) / (n : ℝ) ^ c :=
        fun Ij => ih (acc ∪ Ij) (fun W hW => hls W (List.mem_cons_of_mem Z hW))
      have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (lubyMISOnFinset B (residualVertices B Z acc) (lubyMISRounds c n))
        (fun Ij => lubyLayeredMISAux B (lubyMISRounds c n) rest (acc ∪ Ij))
        {Ij | IsMaximalIndepIn B (residualVertices B Z acc) Ij}
        {I | ¬ IsLayeredMISAux B (Z :: rest) acc I}
        (error := (rest.length : ℝ) / (n : ℝ) ^ c)
        (by positivity)
        (fun Ij _ hIjMax => by
          refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.OuterMeasure.mono _ ?_)).trans (htail Ij)
          intro I hnot hrest
          exact hnot ⟨Ij, hIjMax, hrest⟩)
      refine hbind.trans ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hcompl : {Ij | IsMaximalIndepIn B (residualVertices B Z acc) Ij}ᶜ =
          {Ij | ¬ IsMaximalIndepIn B (residualVertices B Z acc) Ij} := rfl
      rw [hcompl]
      linarith [hstep, add_div (rest.length : ℝ) 1 ((n : ℝ) ^ c)]
  have hdrop := haux (layers.drop k) ∅ fun Z hZ => hcard Z (List.mem_of_mem_drop hZ)
  simpa [lubyLayeredMISPMF, IsLayeredMIS, List.length_drop] using hdrop

end ParallelLubyMISBridge

end Papers.arxiv_2202_03872
