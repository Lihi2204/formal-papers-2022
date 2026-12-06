module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Boštjan Brešar, Sandi Klavžar,
   "Geodesic packing in graphs", arXiv:2210.15325v3, https://arxiv.org/abs/2210.15325. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Computability.Complexity.InducedPathPacking.Reduction
public import PaperLib.Computability.Complexity.Partition
public import Papers.arxiv_2210_15325.Defs
public import Papers.arxiv_2210_15325.SourceRepairs

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Geodesic Packing in Graphs: NP-Membership and NP-Completeness (Section 2)

Formalizes the computational complexity of the **Geodesic Packing Problem** (Lemma 2.1 and
Theorem 2.2, Section 2) of *Geodesic packing in graphs* (Manuel, Brešar, Klavžar,
`arXiv:2210.15325v3`) under standard Lean axioms:

1. **Decision problem & non-vacuity**: `GeodesicPackingInstance`, `encodeGeodesicPacking`,
   `geodesicPackingLanguage` (`1 ≤ k ∧ k ≤ G.geodesicPackingNum`), exact-size finset
   characterization `mem_geodesicPackingLanguage_iff_exists_finset`, and concrete yes/no witnesses
   `yesWitnessGeodesicPacking` ($P_3$, $k = 1$) and `noWitnessGeodesicPacking` ($P_4$, $k = 2$).
2. **`InNP` membership (`geodesicPackingLanguage_inNP`)**: verifies certificates encoding `k`
   pairwise vertex-disjoint walks of length `< n` against a deterministic polynomial-time all-pairs
   bounded-distance table `bfsTable` via `Walk.isMaximalGeodesic_iff_forall_adj`.
3. **Derived graph packing corollaries**: reuses `SourceRepairs.lean`
   (`geodesicPackingNum_derivedGraph_eq`, `bipartite_noK2_derivedGraph_repair`) and lifts
   `derivedGraph` onto `SimpleGraph.FinGraph` via `finSumFinEquiv` (`derivedGraphFinGraph`),
   proving polynomial-time computability.
4. **Polynomial-time reduction and $\mathrm{NP}$-completeness**: constructs the Karp reduction
   `p3PackingToGeodesicPacking` from `subcubicBipartiteNoK2P3PackingLanguage`, establishing
   `geodesicPackingLanguage_isNPHard`, `geodesicPackingLanguage_isNPComplete`, and
   `inP_geodesicPackingLanguage_iff_eq`, as well as binary-target `k` counterparts
   `encodeGeodesicPackingBinary`, `geodesicPackingLanguage_isNPComplete_binary`, and
   `inP_geodesicPackingLanguage_binary_iff_eq`.
-/

public section

namespace Papers.arxiv_2210_15325

open SimpleGraph Computability

/-! ### 1. Geodesic Packing Decision Problem and Non-Vacuity Witnesses -/

section ProblemDef

/-- Canonical carrier for the Geodesic Packing decision problem: a finite simple graph
`⟨n, G⟩ : SimpleGraph.FinGraph` paired with a target packing size `k : ℕ`. -/
abbrev GeodesicPackingInstance : Type := Computability.InducedP3PackingInstance

/-- Canonical bit-and-unary encoding of `(G, k) : GeodesicPackingInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `unaryUnit k`. -/
noncomputable def encodeGeodesicPacking : GeodesicPackingInstance → List (Bool ⊕ Unit) :=
  Computability.encodeInducedP3Packing

/-- Definitional unfolding of `encodeGeodesicPacking`. -/
theorem encodeGeodesicPacking_def (I : GeodesicPackingInstance) :
    encodeGeodesicPacking I = encodeInducedP3Packing I := by rfl

/-- Evaluation of `encodeGeodesicPacking` on `(G, k)`. -/
@[simp]
theorem encodeGeodesicPacking_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeGeodesicPacking (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit k).map Sum.inr :=
  encodeInducedP3Packing_apply G k

/-- Encoding length of `encodeGeodesicPacking (⟨n, G⟩, k)`. -/
@[simp]
theorem length_encodeGeodesicPacking (I : GeodesicPackingInstance) :
    (encodeGeodesicPacking I).length = I.1.1 * I.1.1 + I.2 :=
  length_encodeInducedP3Packing I

/-- `encodeGeodesicPacking` is injective on `GeodesicPackingInstance`. -/
theorem encodeGeodesicPacking_injective : Function.Injective encodeGeodesicPacking :=
  encodeInducedP3Packing_injective

/-- The **Geodesic Packing Problem** decision language: pairs `(⟨n, G⟩, k)` with `1 ≤ k` and
`k ≤ G.geodesicPackingNum`. -/
def geodesicPackingLanguage : Set GeodesicPackingInstance :=
  {I | 1 ≤ I.2 ∧ I.2 ≤ I.1.2.geodesicPackingNum}

/-- Definitional unfolding of `geodesicPackingLanguage`. -/
theorem geodesicPackingLanguage_def :
    geodesicPackingLanguage =
      {I : GeodesicPackingInstance | 1 ≤ I.2 ∧ I.2 ≤ I.1.2.geodesicPackingNum} := by rfl

/-- Membership characterization for `geodesicPackingLanguage`. -/
theorem mem_geodesicPackingLanguage_iff {I : GeodesicPackingInstance} :
    I ∈ geodesicPackingLanguage ↔ 1 ≤ I.2 ∧ I.2 ≤ I.1.2.geodesicPackingNum := Iff.rfl

private lemma isGeodesicPacking_mono {V : Type*} {G : SimpleGraph V}
    {ℱ ℱ' : Set (Σ u v : V, G.Walk u v)} (hℱ : G.IsGeodesicPacking ℱ) (hsub : ℱ' ⊆ ℱ) :
    G.IsGeodesicPacking ℱ' :=
  ⟨fun p hp ↦ hℱ.1 p (hsub hp), hℱ.2.mono hsub⟩

/-- Exact-size finite packing characterization of `geodesicPackingLanguage`. -/
theorem mem_geodesicPackingLanguage_iff_exists_finset (I : GeodesicPackingInstance) :
    I ∈ geodesicPackingLanguage ↔
      1 ≤ I.2 ∧ ∃ ℱ : Finset (Σ u v : Fin I.1.1, I.1.2.Walk u v),
        ℱ.card = I.2 ∧ I.1.2.IsGeodesicPacking (ℱ : Set _) := by
  rw [mem_geodesicPackingLanguage_iff]
  refine and_congr_right fun _ ↦ ⟨fun hle ↦ ?_, fun ⟨ℱ, hcard, hℱ⟩ ↦ ?_⟩
  · obtain ⟨ℱ, hcard, hℱ⟩ := I.1.2.exists_finset_card_eq_geodesicPackingNum
    obtain ⟨ℱ', hsub, hcard'⟩ := Finset.exists_subset_card_eq (hle.trans_eq hcard.symm)
    exact ⟨ℱ', hcard', isGeodesicPacking_mono hℱ (Finset.coe_subset.mpr hsub)⟩
  · exact hcard ▸ SimpleGraph.card_le_geodesicPackingNum hℱ

/-- Concrete positive witness for `geodesicPackingLanguage`: `(⟨3, P_3⟩, 1)`. -/
def yesWitnessGeodesicPacking : GeodesicPackingInstance := (⟨3, SimpleGraph.pathGraph 3⟩, 1)

/-- Definitional unfolding of `yesWitnessGeodesicPacking`. -/
theorem yesWitnessGeodesicPacking_def :
    yesWitnessGeodesicPacking = (⟨3, SimpleGraph.pathGraph 3⟩, 1) := by rfl

/-- Concrete negative witness for `geodesicPackingLanguage`: `(⟨4, P_4⟩, 2)`. -/
def noWitnessGeodesicPacking : GeodesicPackingInstance := (⟨4, SimpleGraph.pathGraph 4⟩, 2)

/-- Definitional unfolding of `noWitnessGeodesicPacking`. -/
theorem noWitnessGeodesicPacking_def :
    noWitnessGeodesicPacking = (⟨4, SimpleGraph.pathGraph 4⟩, 2) := by rfl

/-- `yesWitnessGeodesicPacking` belongs to `geodesicPackingLanguage`. -/
theorem yesWitnessGeodesicPacking_mem : yesWitnessGeodesicPacking ∈ geodesicPackingLanguage := by
  rw [yesWitnessGeodesicPacking_def, mem_geodesicPackingLanguage_iff]
  dsimp only; rw [geodesicPackingNum_pathGraph (n := 3) (by omega)]; exact ⟨le_rfl, le_rfl⟩

/-- `noWitnessGeodesicPacking` does not belong to `geodesicPackingLanguage`. -/
theorem noWitnessGeodesicPacking_not_mem : noWitnessGeodesicPacking ∉ geodesicPackingLanguage := by
  rw [noWitnessGeodesicPacking_def, mem_geodesicPackingLanguage_iff]
  dsimp only; rw [geodesicPackingNum_pathGraph (n := 4) (by omega)]; omega

/-- Non-vacuity: `geodesicPackingLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_geodesicPackingLanguage :
    ∃ I₁ I₂ : GeodesicPackingInstance,
      I₁ ∈ geodesicPackingLanguage ∧ I₂ ∉ geodesicPackingLanguage :=
  ⟨yesWitnessGeodesicPacking, noWitnessGeodesicPacking,
    yesWitnessGeodesicPacking_mem, noWitnessGeodesicPacking_not_mem⟩

end ProblemDef

/-! ### 2. Polynomial-Time Combinators, All-Pairs BFS Table, and `InNP` Membership -/

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

section ListAndGraphHelpers

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.1 * I.1 + j.1) false =
      (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j)) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma getD_append_left {α : Type*} {L₁ L₂ : List α} {i : ℕ} {d : α}
    (hi : i < L₁.length) : (L₁ ++ L₂).getD i d = L₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]
private lemma getD_append_right {α : Type*} {L₁ L₂ : List α} {i : ℕ} {d : α}
    (hi : L₁.length ≤ i) : (L₁ ++ L₂).getD i d = L₂.getD (i - L₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hi, List.getD_eq_getElem?_getD]
private lemma getD_map_range {α : Type*} {n idx : ℕ} {f : ℕ → α} {d : α} (hidx : idx < n) :
    ((List.range n).map f).getD idx d = f idx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx])]; simp
private lemma div_mod_stride {B N b i : ℕ} (hb : b < B) (hi : i < N) :
    b * N + i < B * N ∧ (b * N + i) / N = b ∧ (b * N + i) % N = i := by
  have hN : 0 < N := by omega
  exact ⟨by nlinarith,
    by rw [Nat.add_comm, Nat.add_mul_div_right i b hN, Nat.div_eq_of_lt hi, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]⟩
private lemma computableInPolyTime_finGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
private lemma computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
private noncomputable def gfAdj (I : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false
private lemma gfAdj_eq_true_iff {I : SimpleGraph.FinGraph} {u v : ℕ}
    (hu : u < I.1) (hv : v < I.1) :
    gfAdj I u v = true ↔ I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp only [gfAdj, encodeFinGraph_getD_entry I ⟨u, hu⟩ ⟨v, hv⟩, decide_eq_true_eq]

private lemma pGfAdj {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ gfAdj (fI x) (fu x) (fv x)) :=
  pgetD (hI.comp computableInPolyTime_finGraph_bits)
    (padd (pmul hu (hI.comp computableInPolyTime_numVertices_finGraph)) hv)

end ListAndGraphHelpers

section BFSTable

private noncomputable def bfsInit (I : SimpleGraph.FinGraph) : List Bool :=
  (List.range (I.1 * I.1)).map fun idx ↦ decide (idx / I.1 = idx % I.1)

private noncomputable def bfsStep (p : (SimpleGraph.FinGraph × ℕ) × List Bool) : List Bool :=
  let I := p.1.1; let d := p.1.2; let st := p.2; let n := I.1; let n2 := n * n
  let nextSlice : List Bool := (List.range n2).map fun idx ↦
    let a := idx / n; let b := idx % n
    st.getD (d * n2 + a * n + b) false ||
      (List.range n).any fun w ↦ st.getD (d * n2 + a * n + w) false && gfAdj I w b
  st ++ nextSlice

private noncomputable def bfsRun (I : SimpleGraph.FinGraph) (k : ℕ) : List Bool :=
  iterUnary bfsStep bfsInit I k
private noncomputable def bfsTable (I : SimpleGraph.FinGraph) : List Bool := bfsRun I I.1
private lemma length_bfsInit (I : SimpleGraph.FinGraph) : (bfsInit I).length = I.1 * I.1 := by
  simp [bfsInit]

private lemma length_bfsRun (I : SimpleGraph.FinGraph) (j : ℕ) :
    (bfsRun I j).length = (j + 1) * (I.1 * I.1) := by
  induction j with
  | zero => simp [bfsRun, length_bfsInit]
  | succ j ih =>
    rw [bfsRun, iterUnary_succ, bfsStep, List.length_append, List.length_map, List.length_range]
    change (bfsRun I j).length + I.1 * I.1 = _
    rw [ih, ← Nat.add_one_mul]

private lemma getD_bfsRun_le (I : SimpleGraph.FinGraph) {m d idx : ℕ} (hm : m ≤ d)
    (hidx : idx < (m + 1) * (I.1 * I.1)) :
    (bfsRun I d).getD idx false = (bfsRun I m).getD idx false := by
  induction d with
  | zero =>
    obtain rfl : m = 0 := by omega
    rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hm' : m ≤ k := by omega
      have hlt : idx < (bfsRun I k).length := by
        rw [length_bfsRun]
        exact lt_of_lt_of_le hidx (Nat.mul_le_mul_right _ (by omega))
      rw [bfsRun, iterUnary_succ, bfsStep]
      change (bfsRun I k ++ _).getD idx false = _
      rw [getD_append_left hlt]
      exact ih hm'

private lemma getD_bfsRun_iff (I : SimpleGraph.FinGraph) (d : ℕ) (a b : Fin I.1) :
    (bfsRun I d).getD (d * (I.1 * I.1) + a.1 * I.1 + b.1) false = true ↔
      I.2.Reachable a b ∧ I.2.dist a b ≤ d := by
  induction d generalizing a b with
  | zero =>
    have hdm := div_mod_stride a.2 b.2
    simp only [bfsRun, iterUnary_zero, Nat.zero_mul, Nat.zero_add]
    rw [bfsInit, getD_map_range hdm.1, hdm.2.1, hdm.2.2, decide_eq_true_eq]
    refine ⟨fun heq ↦ ?_, fun ⟨hr, hd⟩ ↦ ?_⟩
    · obtain rfl : a = b := Fin.ext heq
      exact ⟨SimpleGraph.Reachable.refl a, by simp⟩
    · obtain ⟨p, hp⟩ := hr.exists_path_of_dist
      have hp0 : p.length = 0 := by omega
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp0
  | succ d ih =>
    have hdm := div_mod_stride a.2 b.2
    rw [bfsRun, iterUnary_succ, bfsStep]
    change (bfsRun I d ++ _).getD ((d + 1) * (I.1 * I.1) + a.1 * I.1 + b.1) false = true ↔ _
    rw [getD_append_right (by rw [length_bfsRun]; nlinarith)]
    have hsub : (d + 1) * (I.1 * I.1) + a.1 * I.1 + b.1 - (bfsRun I d).length =
        a.1 * I.1 + b.1 := by
      rw [length_bfsRun, Nat.add_one_mul]; omega
    rw [hsub, getD_map_range hdm.1, hdm.2.1, hdm.2.2, Bool.or_eq_true, List.any_eq_true]
    simp only [List.mem_range, Bool.and_eq_true]
    change (bfsRun I d).getD (d * (I.1 * I.1) + a.1 * I.1 + b.1) false = true ∨ _ ↔ _
    rw [ih a b]
    constructor
    · rintro (⟨hr, hd⟩ | ⟨w, hw, hreachw, hadj⟩)
      · exact ⟨hr, by omega⟩
      · have hw1 : (bfsRun I d).getD (d * (I.1 * I.1) + a.1 * I.1 + w) false = true := hreachw
        rw [ih a ⟨w, hw⟩] at hw1
        have hadjw : I.2.Adj ⟨w, hw⟩ b := (gfAdj_eq_true_iff hw b.2).mp hadj
        obtain ⟨p, hp⟩ := hw1.1.exists_path_of_dist
        refine ⟨⟨p.concat hadjw⟩, (SimpleGraph.dist_le (p.concat hadjw)).trans ?_⟩
        rw [SimpleGraph.Walk.length_concat, hp.2]
        exact Nat.succ_le_succ hw1.2
    · rintro ⟨hr, hd⟩
      by_cases hdle : I.2.dist a b ≤ d
      · exact Or.inl ⟨hr, hdle⟩
      · right
        obtain ⟨p, hp⟩ := hr.exists_path_of_dist
        have hplen : p.length = d + 1 := by omega
        let w : Fin I.1 := p.getVert d
        have hadjw : I.2.Adj w b := by
          have h1 := p.adj_getVert_succ (i := d) (by omega)
          have h2 : p.getVert (d + 1) = b := by rw [← hplen, SimpleGraph.Walk.getVert_length]
          rwa [h2] at h1
        let q : I.2.Walk a w := p.take d
        have hqlen : q.length = d := by
          change (p.take d).length = d
          rw [SimpleGraph.Walk.take_length, hplen]
          exact min_eq_left (Nat.le_succ d)
        refine ⟨w.1, w.2, (ih a w).mpr ⟨⟨q⟩, hqlen ▸ SimpleGraph.dist_le q⟩,
          (gfAdj_eq_true_iff w.2 b.2).mpr hadjw⟩

private lemma getD_bfsTable_iff (I : SimpleGraph.FinGraph) {d : ℕ} (hd : d ≤ I.1)
    (a b : Fin I.1) :
    (bfsTable I).getD (d * (I.1 * I.1) + a.1 * I.1 + b.1) false = true ↔
      I.2.Reachable a b ∧ I.2.dist a b ≤ d := by
  have hlt : d * (I.1 * I.1) + a.1 * I.1 + b.1 < (d + 1) * (I.1 * I.1) := by
    have hdm := div_mod_stride a.2 b.2
    nlinarith
  rw [bfsTable, getD_bfsRun_le I hd hlt, getD_bfsRun_iff I d a b]

private lemma computableInPolyTime_bfsInit :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool) bfsInit := by
  have hn0 := computableInPolyTime_numVertices_finGraph
  have hfn : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      unaryUnit (fun q ↦ q.1.1) := pfst.comp hn0
  exact ((pmul hn0 hn0).build_bool_list (peq (pdiv psnd hfn) (pmod psnd hfn))).of_eq
    fun _ ↦ rfl

private lemma computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) bfsStep := by
  let enc := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
    (id : List Bool → List Bool)
  have hI0 : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun p ↦ p.1.1) := pfst.comp pfst
  have hd0 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) := pfst.comp psnd
  have hst0 : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hn0 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    hI0.comp computableInPolyTime_numVertices_finGraph
  have hn20 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1 * p.1.1.1) := pmul hn0 hn0
  let encIdx := encodeProdList enc unaryUnit
  have ha1 : ComputableInPolyTime encIdx unaryUnit (fun q ↦ q.2 / q.1.1.1.1) :=
    pdiv psnd (pfst.comp hn0)
  have hb1 : ComputableInPolyTime encIdx unaryUnit (fun q ↦ q.2 % q.1.1.1.1) :=
    pmod psnd (pfst.comp hn0)
  have hd21 : ComputableInPolyTime encIdx unaryUnit
      (fun q ↦ q.1.1.2 * (q.1.1.1.1 * q.1.1.1.1)) :=
    pmul (pfst.comp hd0) (pfst.comp hn20)
  have hstay := pgetD (pfst.comp hst0)
    (padd (padd hd21 (pmul ha1 (pfst.comp hn0))) hb1)
  have hstepW := pgetD ((pfst.comp pfst).comp hst0)
      (padd (padd (pfst.comp hd21) (pmul (pfst.comp ha1) (pfst.comp (pfst.comp hn0)))) psnd)
    |>.and (pGfAdj ((pfst.comp pfst).comp hI0) psnd (pfst.comp hb1))
  have hany := (pfst.comp hn0).exists_lt hstepW
  have hnext := hn20.build_bool_list (hstay.or hany)
  exact ((hst0.prodMk hnext).comp computableInPolyTime_list_append).of_eq fun _ ↦ rfl

private lemma computableInPolyTime_bfsTable :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool) bfsTable := by
  have hn0 := computableInPolyTime_numVertices_finGraph
  have hiter := hn0.iterate_unary computableInPolyTime_bfsInit computableInPolyTime_bfsStep
    ((Polynomial.X + Polynomial.C 1) * Polynomial.X) fun I j hj ↦ by
      change (bfsRun I j).length ≤ _
      rw [length_bfsRun, SimpleGraph.length_encodeFinGraph]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have hj1 : j + 1 ≤ I.1 * I.1 + 1 := by
        have hsq : I.1 ≤ I.1 * I.1 := Nat.le_mul_self I.1
        omega
      exact Nat.mul_le_mul_right _ hj1
  exact hiter.of_eq fun _ ↦ rfl

end BFSTable

section Verifier

private noncomputable def certBit (w : List Bool) (n i t v : ℕ) : Bool :=
  w.getD ((i * n + t) * n + v) false

private noncomputable def certCountAt (w : List Bool) (n i t : ℕ) : ℕ :=
  ((List.range n).filter fun v ↦ certBit w n i t v).length

private noncomputable def certStepActive (w : List Bool) (n i t : ℕ) : Bool :=
  (List.range n).any fun v ↦ certBit w n i t v

private noncomputable def certWalkLen (w : List Bool) (n i : ℕ) : ℕ :=
  ((List.range n).filter fun t ↦ certStepActive w n i t).length - 1

private noncomputable def verifyWalkShape (n k : ℕ) (w : List Bool) : Bool :=
  decide (1 ≤ k) && decide (k ≤ n) &&
    ((List.range k).all fun i ↦ decide (certCountAt w n i 0 = 1)) &&
    ((List.range k).all fun i ↦ (List.range n).all fun t ↦
      decide (certCountAt w n i t ≤ 1)) &&
    ((List.range k).all fun i ↦ (List.range (n - 1)).all fun t ↦
      decide (certCountAt w n i (t + 1) ≤ certCountAt w n i t)) &&
    ((List.range n).all fun v ↦
      decide (((List.range (k * n)).filter fun slot ↦ w.getD (slot * n + v) false).length ≤ 1))

private noncomputable def verifyWalkAdj (I : SimpleGraph.FinGraph) (k : ℕ) (w : List Bool) : Bool :=
  let n := I.1
  (List.range k).all fun i ↦ (List.range (n - 1)).all fun t ↦
    (List.range n).all fun u ↦ (List.range n).all fun v ↦
      !(certBit w n i t u && certBit w n i (t + 1) v) || gfAdj I u v

private noncomputable def verifyWalkMaxGeod (I : SimpleGraph.FinGraph) (k : ℕ)
    (w : List Bool) : Bool :=
  let n := I.1
  let n2 := n * n
  let T := bfsTable I
  (List.range k).all fun i ↦
    let L := certWalkLen w n i
    (List.range n).all fun u ↦ (List.range n).all fun v ↦
      !(certBit w n i 0 u && certBit w n i L v) ||
        ((decide (L = 0) || !(T.getD ((L - 1) * n2 + u * n + v) false)) &&
          ((List.range n).all fun u' ↦ !(gfAdj I u' u) || T.getD (L * n2 + u' * n + v) false) &&
          ((List.range n).all fun v' ↦ !(gfAdj I v v') || T.getD (L * n2 + u * n + v') false))

private noncomputable def verifyGeodesicPacking
    (p : GeodesicPackingInstance × List Bool) : Bool :=
  verifyWalkShape p.1.1.1 p.1.2 p.2 &&
    verifyWalkAdj p.1.1 p.1.2 p.2 &&
    verifyWalkMaxGeod p.1.1 p.1.2 p.2

private lemma pCertBit {α αΓ : Type} {ea : α → List αΓ}
    {fw : α → List Bool} {fn fi ft fv : α → ℕ}
    (hw : ComputableInPolyTime ea id fw) (hn : ComputableInPolyTime ea unaryUnit fn)
    (hi : ComputableInPolyTime ea unaryUnit fi) (ht : ComputableInPolyTime ea unaryUnit ft)
    (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ certBit (fw x) (fn x) (fi x) (ft x) (fv x)) :=
  pgetD hw (padd (pmul (padd (pmul hi hn) ht) hn) hv)

private lemma pCertCountAt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fw : α → List Bool} {fn fi ft : α → ℕ}
    (hw : ComputableInPolyTime ea id fw) (hn : ComputableInPolyTime ea unaryUnit fn)
    (hi : ComputableInPolyTime ea unaryUnit fi) (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ certCountAt (fw x) (fn x) (fi x) (ft x)) :=
  hn.count_lt (pCertBit (pfst.comp hw) (pfst.comp hn) (pfst.comp hi) (pfst.comp ht) psnd)

private lemma pCertStepActive {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fw : α → List Bool} {fn fi ft : α → ℕ}
    (hw : ComputableInPolyTime ea id fw) (hn : ComputableInPolyTime ea unaryUnit fn)
    (hi : ComputableInPolyTime ea unaryUnit fi) (ht : ComputableInPolyTime ea unaryUnit ft) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ certStepActive (fw x) (fn x) (fi x) (ft x)) :=
  hn.exists_lt (pCertBit (pfst.comp hw) (pfst.comp hn) (pfst.comp hi) (pfst.comp ht) psnd)

private lemma pCertWalkLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fw : α → List Bool} {fn fi : α → ℕ}
    (hw : ComputableInPolyTime ea id fw) (hn : ComputableInPolyTime ea unaryUnit fn)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ certWalkLen (fw x) (fn x) (fi x)) :=
  psub (hn.count_lt (pCertStepActive (pfst.comp hw) (pfst.comp hn) (pfst.comp hi) psnd))
    (pconst 1)

private lemma pCertGraph :
    ComputableInPolyTime (encodeProdList encodeGeodesicPacking (id : List Bool → List Bool))
      SimpleGraph.encodeFinGraph (fun p ↦ p.1.1) :=
  pfst.comp (by
    rw [show encodeGeodesicPacking = _ from funext encodeGeodesicPacking_def]
    exact computableInPolyTime_graph_inducedP3Packing)

private lemma pCertN :
    ComputableInPolyTime (encodeProdList encodeGeodesicPacking (id : List Bool → List Bool))
      unaryUnit (fun p ↦ p.1.1.1) :=
  pCertGraph.comp computableInPolyTime_numVertices_finGraph

private lemma pCertK :
    ComputableInPolyTime (encodeProdList encodeGeodesicPacking (id : List Bool → List Bool))
      unaryUnit (fun p ↦ p.1.2) :=
  pfst.comp (by
    rw [show encodeGeodesicPacking = _ from funext encodeGeodesicPacking_def]
    exact computableInPolyTime_target_inducedP3Packing)

private lemma computableInPolyTime_verifyWalkShape :
    ComputableInPolyTime (encodeProdList encodeGeodesicPacking id) encodeBool
      (fun p ↦ verifyWalkShape p.1.1.1 p.1.2 p.2) := by
  let enc := encodeProdList encodeGeodesicPacking (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hc1 := ple (pconst 1) pCertK
  have hc2 := ple pCertK pCertN
  have hc3 := pCertK.forall_lt
    (peq (pCertCountAt (pfst.comp hw) (pfst.comp pCertN) psnd (pconst 0)) (pconst 1))
  have hc4 := pCertK.forall_lt ((pfst.comp pCertN).forall_lt
    (ple (pCertCountAt ((pfst.comp pfst).comp hw) ((pfst.comp pfst).comp pCertN)
      (pfst.comp psnd) psnd) (pconst 1)))
  have hnm1 := psub pCertN (pconst 1)
  have hc5 := pCertK.forall_lt ((pfst.comp hnm1).forall_lt
    (ple (pCertCountAt ((pfst.comp pfst).comp hw) ((pfst.comp pfst).comp pCertN)
        (pfst.comp psnd) (padd psnd (pconst 1)))
      (pCertCountAt ((pfst.comp pfst).comp hw) ((pfst.comp pfst).comp pCertN)
        (pfst.comp psnd) psnd)))
  have hslot := (pfst.comp (pmul pCertK pCertN)).count_lt
    (pgetD ((pfst.comp pfst).comp hw)
      (padd (pmul psnd ((pfst.comp pfst).comp pCertN)) (pfst.comp psnd)))
  have hc6 := pCertN.forall_lt (ple hslot (pconst 1))
  exact ((((hc1.and hc2).and hc3).and hc4).and hc5).and hc6

private lemma computableInPolyTime_verifyWalkAdj :
    ComputableInPolyTime (encodeProdList encodeGeodesicPacking id) encodeBool
      (fun p ↦ verifyWalkAdj p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList encodeGeodesicPacking (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hnm1 := psub pCertN (pconst 1)
  let encITUV :=
    encodeProdList (encodeProdList (encodeProdList (encodeProdList enc unaryUnit) unaryUnit)
      unaryUnit) unaryUnit
  have hI4 : ComputableInPolyTime encITUV SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1.1.1) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp pCertGraph
  have hn4 : ComputableInPolyTime encITUV unaryUnit (fun q ↦ q.1.1.1.1.1.1.1) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp pCertN
  have hw4 : ComputableInPolyTime encITUV (id : List Bool → List Bool) (fun q ↦ q.1.1.1.1.2) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp hw
  have hi4 : ComputableInPolyTime encITUV unaryUnit (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have ht4 : ComputableInPolyTime encITUV unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hu4 : ComputableInPolyTime encITUV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv4 : ComputableInPolyTime encITUV unaryUnit (fun q ↦ q.2) := psnd
  have hbody := ((pCertBit hw4 hn4 hi4 ht4 hu4).and
    (pCertBit hw4 hn4 hi4 (padd ht4 (pconst 1)) hv4)).not.or (pGfAdj hI4 hu4 hv4)
  exact pCertK.forall_lt ((pfst.comp hnm1).forall_lt (((pfst.comp pfst).comp pCertN).forall_lt
    ((((pfst.comp pfst).comp pfst).comp pCertN).forall_lt hbody)))

private lemma computableInPolyTime_verifyWalkMaxGeod :
    ComputableInPolyTime (encodeProdList encodeGeodesicPacking id) encodeBool
      (fun p ↦ verifyWalkMaxGeod p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList encodeGeodesicPacking (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hT : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ bfsTable p.1.1) :=
    pCertGraph.comp computableInPolyTime_bfsTable
  let encI := encodeProdList enc unaryUnit
  let encIUV := encodeProdList (encodeProdList encI unaryUnit) unaryUnit
  have hL1 : ComputableInPolyTime encI unaryUnit (fun q ↦ certWalkLen q.1.2 q.1.1.1.1 q.2) :=
    pCertWalkLen (pfst.comp hw) (pfst.comp pCertN) psnd
  have hI3 : ComputableInPolyTime encIUV SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pCertGraph
  have hn3 : ComputableInPolyTime encIUV unaryUnit (fun q ↦ q.1.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pCertN
  have hn23 := pmul hn3 hn3
  have hw3 : ComputableInPolyTime encIUV (id : List Bool → List Bool) (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp hw
  have hT3 : ComputableInPolyTime encIUV (id : List Bool → List Bool)
      (fun q ↦ bfsTable q.1.1.1.1.1) := ((pfst.comp pfst).comp pfst).comp hT
  have hi3 : ComputableInPolyTime encIUV unaryUnit (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  have hL3 : ComputableInPolyTime encIUV unaryUnit
      (fun q ↦ certWalkLen q.1.1.1.2 q.1.1.1.1.1.1 q.1.1.2) := (pfst.comp pfst).comp hL1
  have hu3 : ComputableInPolyTime encIUV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv3 : ComputableInPolyTime encIUV unaryUnit (fun q ↦ q.2) := psnd
  have hend := (pCertBit hw3 hn3 hi3 (pconst 0) hu3).and (pCertBit hw3 hn3 hi3 hL3 hv3)
  have hgeo := (peq hL3 (pconst 0)).or
    (pgetD hT3 (padd (padd (pmul (psub hL3 (pconst 1)) hn23) (pmul hu3 hn3)) hv3)).not
  have hleft := hn3.forall_lt
    ((pGfAdj (pfst.comp hI3) psnd (pfst.comp hu3)).not.or
      (pgetD (pfst.comp hT3)
        (padd (padd (pmul (pfst.comp hL3) (pfst.comp hn23)) (pmul psnd (pfst.comp hn3)))
          (pfst.comp hv3))))
  have hright := hn3.forall_lt
    ((pGfAdj (pfst.comp hI3) (pfst.comp hv3) psnd).not.or
      (pgetD (pfst.comp hT3)
        (padd (padd (pmul (pfst.comp hL3) (pfst.comp hn23)) (pmul (pfst.comp hu3) (pfst.comp hn3)))
          psnd)))
  exact pCertK.forall_lt ((pfst.comp pCertN).forall_lt (((pfst.comp pfst).comp pCertN).forall_lt
    (hend.not.or ((hgeo.and hleft).and hright))))

private lemma computableInPolyTime_verifyGeodesicPacking :
    ComputableInPolyTime (encodeProdList encodeGeodesicPacking id) encodeBool
      verifyGeodesicPacking :=
  ((computableInPolyTime_verifyWalkShape.and computableInPolyTime_verifyWalkAdj).and
    computableInPolyTime_verifyWalkMaxGeod).of_eq fun _ ↦ rfl

end Verifier

section InNPProof

private lemma antitone_range_filter_iff {n : ℕ} {P : ℕ → Bool}
    (hanti : ∀ t, t + 1 < n → P (t + 1) = true → P t = true) :
    ∀ t < n, P t = true ↔ t < ((List.range n).filter fun s ↦ P s).length := by
  have hdown : ∀ b, b < n → ∀ a, a ≤ b → P b = true → P a = true := by
    intro b hb a hab hPb
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact hPb
    | succ k ih =>
      by_cases hak : a = k + 1
      · rwa [hak]
      · exact ih (by omega) (by omega) (hanti k hb hPb)
  have hcard : ((List.range n).filter fun s ↦ P s).length =
      ((Finset.range n).filter fun s ↦ P s = true).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext x; simp
  intro t ht
  rw [hcard]
  constructor
  · intro hPt
    have hsub : Finset.range (t + 1) ⊆ (Finset.range n).filter fun s ↦ P s = true := by
      intro x hx
      rw [Finset.mem_range] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdown t ht x (by omega) hPt⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    omega
  · intro hlt
    by_contra hPf
    have hsub : (Finset.range n).filter (fun s ↦ P s = true) ⊆ Finset.range t := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_range] at hx
      rw [Finset.mem_range]
      by_contra hge
      exact hPf (hdown x hx.1 t (by omega) hx.2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_range] at hc
    omega

private lemma range_filter_le_length {n L : ℕ} (hLn : L < n) :
    ((List.range n).filter fun t ↦ decide (t ≤ L)).length = L + 1 := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hset : ((List.range n).filter fun t ↦ decide (t ≤ L)).toFinset = Finset.range (L + 1) := by
    ext t; simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Finset.mem_range]; omega
  rw [hset, Finset.card_range]

private lemma certStepActive_eq_true_iff {w : List Bool} {n i t : ℕ} :
    certStepActive w n i t = true ↔ ∃ v < n, certBit w n i t v = true := by
  simp [certStepActive, List.any_eq_true, List.mem_range]

private lemma certStepActive_of_certCountAt_pos {w : List Bool} {n i t : ℕ}
    (hpos : 0 < certCountAt w n i t) : certStepActive w n i t = true := by
  have hne : ((List.range n).filter fun v ↦ certBit w n i t v) ≠ [] :=
    List.ne_nil_of_length_pos hpos
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter, List.mem_range] at hv
  exact certStepActive_eq_true_iff.mpr ⟨v, hv⟩

private lemma certCountAt_pos_of_certStepActive {w : List Bool} {n i t : ℕ}
    (hact : certStepActive w n i t = true) : 0 < certCountAt w n i t := by
  obtain ⟨v, hv, hbit⟩ := certStepActive_eq_true_iff.mp hact
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hv, hbit⟩)

private lemma exists_unique_of_certCountAt_eq_one {w : List Bool} {n i t : ℕ}
    (h1 : certCountAt w n i t = 1) :
    ∃ v : Fin n, certBit w n i t v.1 = true ∧
      ∀ x : Fin n, certBit w n i t x.1 = true → x = v := by
  have hne : ((List.range n).filter fun v ↦ certBit w n i t v) ≠ [] :=
    List.ne_nil_of_length_pos (by change 0 < certCountAt w n i t; omega)
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  rw [List.mem_filter, List.mem_range] at hv
  refine ⟨⟨v, hv.1⟩, hv.2, fun x hx ↦ ?_⟩
  by_contra hne_xv
  have hsub : ({v, x.1} : Finset ℕ) ⊆
      ((List.range n).filter fun y ↦ certBit w n i t y).toFinset := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hv.1, hv.2⟩)
    · obtain rfl := Finset.mem_singleton.mp hy
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr x.2, hx⟩)
  have hcard : 2 ≤ certCountAt w n i t := by
    rw [certCountAt, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    exact (Finset.card_pair (fun h ↦ hne_xv (Fin.ext h.symm))) ▸ Finset.card_le_card hsub
  omega

/-- The **Geodesic Packing Problem** belongs to `InNP encodeGeodesicPacking`. -/
theorem geodesicPackingLanguage_inNP :
    InNP encodeGeodesicPacking geodesicPackingLanguage := by
  classical
  refine inNP_iff.mpr
    ⟨Polynomial.X * Polynomial.X, verifyGeodesicPacking,
      computableInPolyTime_verifyGeodesicPacking, fun ⟨⟨n, G⟩, k⟩ ↦ ?_⟩
  simp only [mem_geodesicPackingLanguage_iff_exists_finset, Polynomial.eval_mul, Polynomial.eval_X,
    length_encodeGeodesicPacking, verifyGeodesicPacking, Bool.and_eq_true]
  constructor
  · rintro ⟨hk1, ℱ, hcard, hℱ⟩
    have hkn : k ≤ n := by
      have hle := card_le_card_of_isGeodesicPacking_isGeodesicTransversal hℱ
        (S := Finset.univ) (by simpa using G.isGeodesicTransversal_univ)
      simpa [hcard] using hle
    let e : Fin k ≃ ℱ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    have hplen_lt : ∀ i : Fin k, (e i).1.2.2.length < n := fun i ↦ by
      have hlt := (hℱ.1 _ (e i).2).isPath.length_lt
      simpa using hlt
    let w : List Bool := (List.range (k * n * n)).map fun idx ↦
      let slot := idx / n
      let v := idx % n
      let i := slot / n
      let t := slot % n
      if hi : i < k then
        let p := (e ⟨i, hi⟩).1.2.2
        decide (t ≤ p.length) && decide (v = (p.getVert t).1)
      else false
    have hw_len : w.length ≤ (n * n + k) * (n * n + k) := by
      simp only [w, List.length_map, List.length_range]
      have h1 : k * n * n ≤ n * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hkn)
      have h2 : n ≤ n * n := Nat.le_mul_self n
      have h3 : n * n * n ≤ (n * n) * (n * n) := Nat.mul_le_mul_left (n * n) h2
      have h4 : (n * n) * (n * n) ≤ (n * n + k) * (n * n + k) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      omega
    have hw_slot : ∀ (slot : ℕ) (hslot : slot < k * n) (v : ℕ) (hv : v < n),
        w.getD (slot * n + v) false =
          let i := slot / n
          let t := slot % n
          if hi : i < k then
            let p := (e ⟨i, hi⟩).1.2.2
            decide (t ≤ p.length) && decide (v = (p.getVert t).1)
          else false := fun slot hslot v hv ↦ by
      have hdm := div_mod_stride hslot hv
      dsimp only [w]
      rw [getD_map_range hdm.1, hdm.2.1, hdm.2.2]
    have hw_bit : ∀ {i t v : ℕ} (hi : i < k) (ht : t < n) (hv : v < n),
        certBit w n i t v =
          (decide (t ≤ (e ⟨i, hi⟩).1.2.2.length) &&
            decide (v = ((e ⟨i, hi⟩).1.2.2.getVert t).1)) := fun {i t v} hi ht hv ↦ by
      have hdm := div_mod_stride hi ht
      rw [certBit, hw_slot (i * n + t) hdm.1 v hv, hdm.2.1, hdm.2.2]
      simp [hi]
    have hcnt_eq : ∀ {i t : ℕ} (hi : i < k) (ht : t < n),
        certCountAt w n i t = if t ≤ (e ⟨i, hi⟩).1.2.2.length then 1 else 0 :=
      fun {i t} hi ht ↦ by
      by_cases htl : t ≤ (e ⟨i, hi⟩).1.2.2.length
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd htl h, certCountAt,
          ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        have hset : ((List.range n).filter fun v ↦ certBit w n i t v).toFinset =
            {((e ⟨i, hi⟩).1.2.2.getVert t).1} := by
          ext v
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, hbit⟩
            rw [hw_bit hi ht hv, decide_eq_true htl, Bool.true_and, decide_eq_true_eq] at hbit
            exact hbit
          · rintro rfl
            have hv := ((e ⟨i, hi⟩).1.2.2.getVert t).2
            refine ⟨hv, ?_⟩
            rw [hw_bit hi ht hv, decide_eq_true htl, Bool.true_and, decide_eq_true_eq]
        rw [hset, Finset.card_singleton]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htl, certCountAt, List.filter_eq_nil_iff.mpr]
        · rfl
        · intro v hv
          rw [hw_bit hi ht (List.mem_range.mp hv), decide_eq_false htl, Bool.false_and]
          exact Bool.false_ne_true
    refine ⟨w, hw_len, ⟨?_, ?_⟩, ?_⟩
    · simp only [verifyWalkShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range]
      refine ⟨⟨⟨⟨⟨hk1, hkn⟩, fun i hi ↦ ?_⟩, fun i hi t ht ↦ ?_⟩, fun i hi t ht ↦ ?_⟩,
        fun v hv ↦ ?_⟩
      · have hn0 : 0 < n := by omega
        rw [hcnt_eq hi hn0, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le _) h]
      · rw [hcnt_eq hi ht]; split_ifs <;> omega
      · rw [hcnt_eq hi (by omega), hcnt_eq hi (by omega)]
        split_ifs <;> omega
      · rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), Finset.card_le_one]
        intro s₁ hs₁ s₂ hs₂
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hs₁ hs₂
        rw [hw_slot s₁ hs₁.1 v hv] at hs₁
        rw [hw_slot s₂ hs₂.1 v hv] at hs₂
        have hq₁ : s₁ / n < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr hs₁.1
        have hq₂ : s₂ / n < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr hs₂.1
        simp only [hq₁, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hs₁
        simp only [hq₂, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hs₂
        have hv₁ : (⟨v, hv⟩ : Fin n) = (e ⟨s₁ / n, hq₁⟩).1.2.2.getVert (s₁ % n) :=
          Fin.ext hs₁.2.2
        have hv₂ : (⟨v, hv⟩ : Fin n) = (e ⟨s₂ / n, hq₂⟩).1.2.2.getVert (s₂ % n) :=
          Fin.ext hs₂.2.2
        have hi_eq : (⟨s₁ / n, hq₁⟩ : Fin k) = ⟨s₂ / n, hq₂⟩ := by
          by_contra hne
          have hmem₁ : (⟨v, hv⟩ : Fin n) ∈ (e ⟨s₁ / n, hq₁⟩).1.2.2.support :=
            hv₁ ▸ SimpleGraph.Walk.getVert_mem_support _ _
          have hmem₂ : (⟨v, hv⟩ : Fin n) ∈ (e ⟨s₂ / n, hq₂⟩).1.2.2.support :=
            hv₂ ▸ SimpleGraph.Walk.getVert_mem_support _ _
          exact hℱ.2 (e ⟨s₁ / n, hq₁⟩).2 (e ⟨s₂ / n, hq₂⟩).2
            (fun h ↦ hne (e.injective (Subtype.ext h))) ⟨v, hv⟩ hmem₁ hmem₂
        have hq_eq : s₁ / n = s₂ / n := congrArg Fin.val hi_eq
        have hp := (hℱ.1 _ (e ⟨s₁ / n, hq₁⟩).2).isPath
        have hget_eq : (e ⟨s₁ / n, hq₁⟩).1.2.2.getVert (s₁ % n) =
            (e ⟨s₁ / n, hq₁⟩).1.2.2.getVert (s₂ % n) := by
          have he := congrArg (fun j : Fin k ↦ (e j).1.2.2.getVert (s₂ % n)) hi_eq
          exact hv₁.symm.trans (hv₂.trans he.symm)
        have hlen_eq : (e ⟨s₁ / n, hq₁⟩).1.2.2.length =
            (e ⟨s₂ / n, hq₂⟩).1.2.2.length :=
          congrArg (fun j : Fin k ↦ (e j).1.2.2.length) hi_eq
        have hr_eq : s₁ % n = s₂ % n :=
          hp.getVert_injOn hs₁.2.1 (hs₂.2.1.trans_eq hlen_eq.symm) hget_eq
        calc s₁ = n * (s₁ / n) + s₁ % n := (Nat.div_add_mod s₁ n).symm
          _ = n * (s₂ / n) + s₂ % n := by rw [hq_eq, hr_eq]
          _ = s₂ := Nat.div_add_mod s₂ n
    · simp only [verifyWalkAdj, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_false_iff]
      intro i hi t ht u hu v hv
      by_cases hbu : certBit w n i t u = true
      · by_cases hbv : certBit w n i (t + 1) v = true
        · right
          rw [hw_bit hi (by omega) hu, Bool.and_eq_true, decide_eq_true_eq,
            decide_eq_true_eq] at hbu
          rw [hw_bit hi (by omega) hv, Bool.and_eq_true, decide_eq_true_eq,
            decide_eq_true_eq] at hbv
          have hadj := (e ⟨i, hi⟩).1.2.2.adj_getVert_succ (i := t) (by omega)
          rw [gfAdj_eq_true_iff hu hv]
          rwa [show (⟨u, hu⟩ : Fin n) = (e ⟨i, hi⟩).1.2.2.getVert t from Fin.ext hbu.2,
            show (⟨v, hv⟩ : Fin n) = (e ⟨i, hi⟩).1.2.2.getVert (t + 1) from Fin.ext hbv.2]
        · left; right; exact Bool.eq_false_iff.mpr hbv
      · left; left; exact Bool.eq_false_iff.mpr hbu
    · simp only [verifyWalkMaxGeod, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true, decide_eq_true_eq]
      intro i hi u hu v hv
      have hLi_lt : (e ⟨i, hi⟩).1.2.2.length < n := hplen_lt ⟨i, hi⟩
      have hL_eq : certWalkLen w n i = (e ⟨i, hi⟩).1.2.2.length := by
        rw [certWalkLen]
        have hflt : (List.range n).filter (fun t ↦ certStepActive w n i t) =
            (List.range n).filter (fun t ↦ decide (t ≤ (e ⟨i, hi⟩).1.2.2.length)) := by
          refine List.filter_congr fun t ht ↦ ?_
          have ht' := List.mem_range.mp ht
          by_cases htl : t ≤ (e ⟨i, hi⟩).1.2.2.length
          · rw [decide_eq_true htl]
            exact certStepActive_of_certCountAt_pos
              (by rw [hcnt_eq hi ht', ite_eq_left_iff.mpr fun h ↦ absurd htl h]; omega)
          · rw [decide_eq_false htl]
            by_contra hact
            have hact' : certStepActive w n i t = true := Bool.eq_true_of_not_eq_false hact
            have hpos := certCountAt_pos_of_certStepActive hact'
            rw [hcnt_eq hi ht', ite_eq_right_iff.mpr fun h ↦ absurd h htl] at hpos; omega
        rw [hflt, range_filter_le_length hLi_lt]; omega
      rw [hL_eq]
      by_cases hbu : certBit w n i 0 u = true
      · by_cases hbv : certBit w n i (e ⟨i, hi⟩).1.2.2.length v = true
        · right
          rw [hw_bit hi (by omega) hu, Bool.and_eq_true, decide_eq_true_eq,
            decide_eq_true_eq] at hbu
          rw [hw_bit hi hLi_lt hv, Bool.and_eq_true, decide_eq_true_eq,
            decide_eq_true_eq] at hbv
          have hu_eq : (⟨u, hu⟩ : Fin n) = (e ⟨i, hi⟩).1.1 := by
            have := hbu.2
            rw [SimpleGraph.Walk.getVert_zero] at this
            exact Fin.ext this
          have hv_eq : (⟨v, hv⟩ : Fin n) = (e ⟨i, hi⟩).1.2.1 := by
            have := hbv.2
            rw [SimpleGraph.Walk.getVert_length] at this
            exact Fin.ext this
          have hfa := (SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj (e ⟨i, hi⟩).1.2.2).mp
            (hℱ.1 _ (e ⟨i, hi⟩).2)
          have hdist_eq : G.dist ⟨u, hu⟩ ⟨v, hv⟩ = (e ⟨i, hi⟩).1.2.2.length := by
            rw [hu_eq, hv_eq, SimpleGraph.Walk.isGeodesic_iff.mp hfa.1]
          refine ⟨⟨?_, fun u' hu' ↦ ?_⟩, fun v' hv' ↦ ?_⟩
          · by_cases hlen0 : (e ⟨i, hi⟩).1.2.2.length = 0
            · exact Or.inl hlen0
            · right
              rw [Bool.eq_false_iff]
              intro hmem
              rw [getD_bfsTable_iff ⟨n, G⟩
                (le_trans (Nat.sub_le _ 1) (le_of_lt hLi_lt)) ⟨u, hu⟩ ⟨v, hv⟩] at hmem
              dsimp only at hmem
              omega
          · by_cases hadj : gfAdj ⟨n, G⟩ u' u = true
            · right
              have hadj' : G.Adj ⟨u', hu'⟩ ⟨u, hu⟩ := (gfAdj_eq_true_iff hu' hu).mp hadj
              have hle := hfa.2.1 ⟨u', hu'⟩ (hu_eq ▸ hadj')
              rw [getD_bfsTable_iff ⟨n, G⟩ (le_of_lt hLi_lt) ⟨u', hu'⟩ ⟨v, hv⟩]
              refine ⟨⟨SimpleGraph.Walk.cons hadj'
                (SimpleGraph.Walk.copy (e ⟨i, hi⟩).1.2.2 hu_eq.symm hv_eq.symm)⟩, ?_⟩
              rw [← SimpleGraph.Walk.isGeodesic_iff.mp hfa.1] at hle
              rw [hv_eq]
              exact hle
            · left; exact Bool.eq_false_iff.mpr hadj
          · by_cases hadj : gfAdj ⟨n, G⟩ v v' = true
            · right
              have hadj' : G.Adj ⟨v, hv⟩ ⟨v', hv'⟩ := (gfAdj_eq_true_iff hv hv').mp hadj
              have hle := hfa.2.2 ⟨v', hv'⟩ (hv_eq ▸ hadj')
              rw [getD_bfsTable_iff ⟨n, G⟩ (le_of_lt hLi_lt) ⟨u, hu⟩ ⟨v', hv'⟩]
              refine ⟨⟨(SimpleGraph.Walk.copy (e ⟨i, hi⟩).1.2.2
                hu_eq.symm hv_eq.symm).concat hadj'⟩, ?_⟩
              rw [← SimpleGraph.Walk.isGeodesic_iff.mp hfa.1] at hle
              rw [hu_eq]
              exact hle
            · left; exact Bool.eq_false_iff.mpr hadj
        · left; right; exact Bool.eq_false_iff.mpr hbv
      · left; left; exact Bool.eq_false_iff.mpr hbu
  · rintro ⟨w, _, ⟨⟨hshape, hadjAll⟩, hmaxAll⟩⟩
    simp only [verifyWalkShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hshape
    rcases hshape with ⟨⟨⟨⟨⟨hk1, hkn⟩, hc0⟩, hcle1⟩, hanti⟩, hdisj⟩
    simp only [verifyWalkAdj, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff] at hadjAll
    simp only [verifyWalkMaxGeod, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_true, decide_eq_true_eq] at hmaxAll
    have hn0 : 0 < n := by omega
    have hact_anti : ∀ i : Fin k, ∀ t, t + 1 < n →
        certStepActive w n i.1 (t + 1) = true → certStepActive w n i.1 t = true := by
      intro i t ht hact1
      have hpos1 := certCountAt_pos_of_certStepActive hact1
      have hle := hanti i.1 i.2 t (by omega)
      exact certStepActive_of_certCountAt_pos (by omega)
    have hact_iff : ∀ (i : Fin k) {t : ℕ} (ht : t < n),
        certStepActive w n i.1 t = true ↔ t ≤ certWalkLen w n i.1 := by
      intro i t ht
      let len := ((List.range n).filter fun t ↦ certStepActive w n i.1 t).length
      have hiff := antitone_range_filter_iff (hact_anti i) t ht
      have h0 : certStepActive w n i.1 0 = true :=
        certStepActive_of_certCountAt_pos (by rw [hc0 i.1 i.2]; omega)
      have h0_lt : 0 < len := (antitone_range_filter_iff (hact_anti i) 0 hn0).mp h0
      have hlen_def : certWalkLen w n i.1 = len - 1 := rfl
      rw [hlen_def]
      change certStepActive w n i.1 t = true ↔ t ≤ len - 1
      change certStepActive w n i.1 t = true ↔ t < len at hiff
      rw [hiff]
      exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    have hlen_lt : ∀ i : Fin k, certWalkLen w n i.1 < n := fun i ↦ by
      let len := ((List.range n).filter fun t ↦ certStepActive w n i.1 t).length
      have hle : len ≤ n := by
        simpa [len] using List.length_filter_le (fun t ↦ certStepActive w n i.1 t) (List.range n)
      have h0 : certStepActive w n i.1 0 = true :=
        certStepActive_of_certCountAt_pos (by rw [hc0 i.1 i.2]; omega)
      have h0_lt : 0 < len := (antitone_range_filter_iff (hact_anti i) 0 hn0).mp h0
      have hlen_def : certWalkLen w n i.1 = len - 1 := rfl
      rw [hlen_def]; omega
    have hcnt_one : ∀ (i : Fin k) {t : ℕ} (ht : t ≤ certWalkLen w n i.1),
        certCountAt w n i.1 t = 1 := fun i {t} ht ↦ by
      have htn : t < n := lt_of_le_of_lt ht (hlen_lt i)
      have hact : certStepActive w n i.1 t = true := (hact_iff i htn).mpr ht
      have hpos := certCountAt_pos_of_certStepActive hact
      have hle := hcle1 i.1 i.2 t htn
      omega
    have hex_vtx : ∀ (i : Fin k) (t : Fin (certWalkLen w n i.1 + 1)),
        ∃ v : Fin n, certBit w n i.1 t.1 v.1 = true := fun i t ↦ by
      obtain ⟨v, hv, _⟩ :=
        exists_unique_of_certCountAt_eq_one (hcnt_one i (t := t.1) (Nat.le_of_lt_succ t.2))
      exact ⟨v, hv⟩
    let vtx (i : Fin k) (t : Fin (certWalkLen w n i.1 + 1)) : Fin n :=
      Classical.choose (hex_vtx i t)
    have hvtx_bit : ∀ (i : Fin k) (t : Fin (certWalkLen w n i.1 + 1)),
        certBit w n i.1 t.1 (vtx i t).1 = true :=
      fun i t ↦ Classical.choose_spec (hex_vtx i t)
    have hvtx_inj : ∀ {i₁ i₂ : Fin k} {t₁ : Fin (certWalkLen w n i₁.1 + 1)}
        {t₂ : Fin (certWalkLen w n i₂.1 + 1)},
        vtx i₁ t₁ = vtx i₂ t₂ → i₁ = i₂ ∧ t₁.1 = t₂.1 := fun {i₁ i₂ t₁ t₂} heq ↦ by
      have h1 : t₁.1 < n := lt_of_le_of_lt (Nat.le_of_lt_succ t₁.2) (hlen_lt i₁)
      have h2 : t₂.1 < n := lt_of_le_of_lt (Nat.le_of_lt_succ t₂.2) (hlen_lt i₂)
      have hdm₁ := div_mod_stride i₁.2 h1
      have hdm₂ := div_mod_stride i₂.2 h2
      let L := (List.range (k * n)).filter fun slot ↦ w.getD (slot * n + (vtx i₁ t₁).1) false
      have hb₁ : w.getD ((i₁.1 * n + t₁.1) * n + (vtx i₁ t₁).1) false = true := hvtx_bit i₁ t₁
      have hb₂ : w.getD ((i₂.1 * n + t₂.1) * n + (vtx i₁ t₁).1) false = true :=
        heq ▸ hvtx_bit i₂ t₂
      have hslot_eq : i₁.1 * n + t₁.1 = i₂.1 * n + t₂.1 := by
        by_contra hne
        have hsub : ({i₁.1 * n + t₁.1, i₂.1 * n + t₂.1} : Finset ℕ) ⊆ L.toFinset := by
          intro s hs
          rcases Finset.mem_insert.mp hs with rfl | hs
          · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hdm₁.1, hb₁⟩)
          · obtain rfl := Finset.mem_singleton.mp hs
            exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hdm₂.1, hb₂⟩)
        have h2le : 2 ≤ L.length := by
          rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
          exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
        have h1le : L.length ≤ 1 := hdisj (vtx i₁ t₁).1 (vtx i₁ t₁).2
        omega
      have hi_eq : i₁.1 = i₂.1 := by
        rw [← hdm₁.2.1, ← hdm₂.2.1, hslot_eq]
      have ht_eq : t₁.1 = t₂.1 := by
        rw [← hdm₁.2.2, ← hdm₂.2.2, hslot_eq]
      exact ⟨Fin.ext hi_eq, ht_eq⟩
    have hadj_seq : ∀ (i : Fin k) (r : Fin (certWalkLen w n i.1)),
        G.Adj (vtx i r.castSucc) (vtx i r.succ) := fun i r ↦ by
      have hrn : r.1 < n - 1 := by have := hlen_lt i; have := r.2; omega
      have hb1 := hvtx_bit i r.castSucc
      have hb2 := hvtx_bit i r.succ
      rcases hadjAll i.1 i.2 r.1 hrn (vtx i r.castSucc).1 (vtx i r.castSucc).2
          (vtx i r.succ).1 (vtx i r.succ).2 with (h | h) | h
      · exact False.elim (Bool.noConfusion (h.symm.trans hb1))
      · exact False.elim (Bool.noConfusion (h.symm.trans hb2))
      · exact (gfAdj_eq_true_iff (vtx i r.castSucc).2 (vtx i r.succ).2).mp h
    let walkOf (i : Fin k) : G.Walk (vtx i 0) (vtx i (Fin.last (certWalkLen w n i.1))) :=
      SimpleGraph.walkOfStepSeq (vtx i) (hadj_seq i)
    let mkWalk (i : Fin k) : Σ u v : Fin n, G.Walk u v :=
      ⟨vtx i 0, vtx i (Fin.last (certWalkLen w n i.1)), walkOf i⟩
    have hmk_inj : Function.Injective mkWalk := fun i₁ i₂ heq ↦
      (hvtx_inj (congrArg Sigma.fst heq)).1
    refine ⟨hk1, Finset.univ.image mkWalk,
      by rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fin], ?_⟩
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hq
      obtain ⟨i, rfl⟩ := hq
      let u₀ := vtx i 0
      let v₀ := vtx i (Fin.last (certWalkLen w n i.1))
      have hbu : certBit w n i.1 0 u₀.1 = true := hvtx_bit i 0
      have hbv : certBit w n i.1 (certWalkLen w n i.1) v₀.1 = true := hvtx_bit i (Fin.last _)
      have hres := (hmaxAll i.1 i.2 u₀.1 u₀.2 v₀.1 v₀.2).resolve_left fun h ↦ by
        rcases h with h | h
        · exact Bool.noConfusion (h.symm.trans hbu)
        · exact Bool.noConfusion (h.symm.trans hbv)
      have hwalk_len : (walkOf i).length = certWalkLen w n i.1 :=
        SimpleGraph.length_walkOfStepSeq _ _
      have hdist_le : G.dist u₀ v₀ ≤ certWalkLen w n i.1 :=
        (SimpleGraph.dist_le (walkOf i)).trans_eq hwalk_len
      have hdist_eq : G.dist u₀ v₀ = certWalkLen w n i.1 := by
        rcases hres.1.1 with hl0 | hfalse
        · omega
        · have hnot : ¬ (G.Reachable u₀ v₀ ∧ G.dist u₀ v₀ ≤ certWalkLen w n i.1 - 1) := by
            rw [← getD_bfsTable_iff ⟨n, G⟩
              (le_trans (Nat.sub_le _ 1) (le_of_lt (hlen_lt i))) u₀ v₀]
            exact fun htrue ↦ Bool.noConfusion (hfalse.symm.trans htrue)
          have hreach : G.Reachable u₀ v₀ := ⟨walkOf i⟩
          have hge : certWalkLen w n i.1 ≤ G.dist u₀ v₀ := by
            by_contra hlt
            have hle : G.dist u₀ v₀ ≤ certWalkLen w n i.1 - 1 := by omega
            exact hnot ⟨hreach, hle⟩
          omega
      rw [SimpleGraph.Walk.isMaximalGeodesic_iff_forall_adj]
      refine ⟨SimpleGraph.Walk.isGeodesic_iff.mpr (hwalk_len.trans hdist_eq.symm),
        fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
      · have hadj' : gfAdj ⟨n, G⟩ u'.1 u₀.1 = true :=
          (gfAdj_eq_true_iff u'.2 u₀.2).mpr hu'
        have hd := (hres.1.2 u'.1 u'.2).resolve_left fun hf ↦
          Bool.noConfusion (hf.symm.trans hadj')
        rw [getD_bfsTable_iff ⟨n, G⟩ (le_of_lt (hlen_lt i)) u' v₀] at hd
        change G.dist u' v₀ ≤ G.dist u₀ v₀
        rw [hdist_eq]
        exact hd.2
      · have hadj' : gfAdj ⟨n, G⟩ v₀.1 v'.1 = true :=
          (gfAdj_eq_true_iff v₀.2 v'.2).mpr hv'
        have hd := (hres.2 v'.1 v'.2).resolve_left fun hf ↦
          Bool.noConfusion (hf.symm.trans hadj')
        rw [getD_bfsTable_iff ⟨n, G⟩ (le_of_lt (hlen_lt i)) u₀ v'] at hd
        change G.dist u₀ v' ≤ G.dist u₀ v₀
        rw [hdist_eq]
        exact hd.2
    · intro q₁ hq₁ q₂ hq₂ hne x hx₁ hx₂
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hq₁ hq₂
      obtain ⟨i₁, rfl⟩ := hq₁
      obtain ⟨i₂, rfl⟩ := hq₂
      have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg mkWalk h)
      obtain ⟨t₁, ht₁_eq, ht₁_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx₁
      obtain ⟨t₂, ht₂_eq, ht₂_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx₂
      rw [SimpleGraph.length_walkOfStepSeq] at ht₁_le ht₂_le
      have hx₁' : vtx i₁ ⟨t₁, Nat.lt_succ_of_le ht₁_le⟩ = x := by
        rw [← SimpleGraph.getVert_walkOfStepSeq (vtx i₁) (hadj_seq i₁) t₁ ht₁_le, ht₁_eq]
      have hx₂' : vtx i₂ ⟨t₂, Nat.lt_succ_of_le ht₂_le⟩ = x := by
        rw [← SimpleGraph.getVert_walkOfStepSeq (vtx i₂) (hadj_seq i₂) t₂ ht₂_le, ht₂_eq]
      exact hi_ne (hvtx_inj (hx₁'.trans hx₂'.symm)).1

end InNPProof

/-! ### 3. Derived Graph Packing Corollaries and `FinGraph` Embedding -/

section DerivedGraphFinGraph

/-- For any finite bipartite graph `G` without $K_2$ components,
`(derivedGraph G).geodesicPackingNum = 1 + G.inducedP3PackingNum` (immediate corollary of
`bipartite_noK2_derivedGraph_repair` from `SourceRepairs.lean`). -/
theorem geodesicPackingNum_derivedGraph_of_bipartite_noK2 {V : Type*} [Finite V]
    {G : SimpleGraph V} (hbip : G.IsBipartite)
    (hdeg : ∀ u v : V, G.Adj u v → (∃ w, G.Adj u w ∧ w ≠ v) ∨ (∃ w, G.Adj v w ∧ w ≠ u)) :
    (derivedGraph G).geodesicPackingNum = 1 + G.inducedP3PackingNum :=
  (bipartite_noK2_derivedGraph_repair hbip hdeg).2

/-- Concrete `SimpleGraph.FinGraph` realization of `derivedGraph G.2` on `Fin (G.1 + 3)` via
the canonical `Fin G.1 ⊕ Fin 3 ≃ Fin (G.1 + 3)` equivalence (`finSumFinEquiv`, using
`Fin.addCases`). -/
def derivedGraphFinGraph (G : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  ⟨G.1 + 3, (derivedGraph G.2).comap finSumFinEquiv.symm⟩

/-- Definitional expansion of `derivedGraphFinGraph`. -/
theorem derivedGraphFinGraph_def (G : SimpleGraph.FinGraph) :
    derivedGraphFinGraph G = ⟨G.1 + 3, (derivedGraph G.2).comap finSumFinEquiv.symm⟩ := by rfl

/-- The vertex count of `derivedGraphFinGraph G` is `G.1 + 3`. -/
@[simp]
theorem derivedGraphFinGraph_fst (G : SimpleGraph.FinGraph) :
    (derivedGraphFinGraph G).1 = G.1 + 3 := by rfl

/-- Canonical graph isomorphism between `(derivedGraphFinGraph G).2` and `derivedGraph G.2`. -/
def derivedGraphFinGraphIso (G : SimpleGraph.FinGraph) :
    (derivedGraphFinGraph G).2 ≃g derivedGraph G.2 :=
  SimpleGraph.Iso.comap finSumFinEquiv.symm (derivedGraph G.2)

/-- When `G.2.HasNoAdjacentTrueTwins`, `(derivedGraphFinGraph G).2` has geodesic packing number
`1 + G.2.inducedP3PackingNum`. -/
theorem geodesicPackingNum_derivedGraphFinGraph_eq {G : SimpleGraph.FinGraph}
    (htwin : G.2.HasNoAdjacentTrueTwins) :
    (derivedGraphFinGraph G).2.geodesicPackingNum = 1 + G.2.inducedP3PackingNum :=
  (derivedGraphFinGraphIso G).geodesicPackingNum_eq.trans (geodesicPackingNum_derivedGraph_eq htwin)

private lemma pathGraph_three_adj_iff (i j : Fin 3) :
    (SimpleGraph.pathGraph 3).Adj i j ↔
      (i.1 = 1 ∧ j.1 ≠ 1) ∨ (j.1 = 1 ∧ i.1 ≠ 1) := by
  fin_cases i <;> fin_cases j <;> simp [SimpleGraph.pathGraph_adj]

private lemma finSumFinEquiv_symm_of_lt {n x : ℕ} (hx : x < n + 3) (hxn : x < n) :
    finSumFinEquiv.symm (⟨x, hx⟩ : Fin (n + 3)) = Sum.inl ⟨x, hxn⟩ := by
  rw [show (⟨x, hx⟩ : Fin (n + 3)) = Fin.castAdd 3 ⟨x, hxn⟩ from Fin.ext rfl,
    finSumFinEquiv_symm_apply_castAdd]

private lemma finSumFinEquiv_symm_of_ge {n x : ℕ} (hx : x < n + 3) (hxn : n ≤ x) :
    finSumFinEquiv.symm (⟨x, hx⟩ : Fin (n + 3)) = Sum.inr ⟨x - n, by omega⟩ := by
  rw [show (⟨x, hx⟩ : Fin (n + 3)) = Fin.natAdd n ⟨x - n, by omega⟩ from Fin.ext (by dsimp; omega),
    finSumFinEquiv_symm_apply_natAdd]

private lemma derivedGraphFinGraph_adj_iff (G : SimpleGraph.FinGraph) {a b : ℕ}
    (ha : a < G.1 + 3) (hb : b < G.1 + 3) :
    (derivedGraphFinGraph G).2.Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔
      if ha' : a < G.1 then
        if hb' : b < G.1 then G.2.Adj ⟨a, ha'⟩ ⟨b, hb'⟩
        else b = G.1 + 1
      else
        if _ : b < G.1 then a = G.1 + 1
        else (a = G.1 + 1 ∧ b ≠ G.1 + 1) ∨ (b = G.1 + 1 ∧ a ≠ G.1 + 1) := by
  change ((derivedGraph G.2).comap finSumFinEquiv.symm).Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔ _
  rw [SimpleGraph.comap_adj]
  by_cases ha' : a < G.1 <;> by_cases hb' : b < G.1
  · simp [ha', hb', finSumFinEquiv_symm_of_lt ha ha', finSumFinEquiv_symm_of_lt hb hb']
  · simp only [ha', ↓reduceDIte, hb']
    rw [finSumFinEquiv_symm_of_lt ha ha', finSumFinEquiv_symm_of_ge hb (by omega),
      derivedGraph_adj_inl_inr, Fin.ext_iff, Fin.val_one]
    dsimp; omega
  · simp only [ha', ↓reduceDIte, hb']
    rw [finSumFinEquiv_symm_of_ge ha (by omega), finSumFinEquiv_symm_of_lt hb hb',
      derivedGraph_adj_inr_inl, Fin.ext_iff, Fin.val_one]
    dsimp; omega
  · simp only [ha', ↓reduceDIte, hb']
    rw [finSumFinEquiv_symm_of_ge ha (by omega), finSumFinEquiv_symm_of_ge hb (by omega),
      derivedGraph_adj_inr_inr, pathGraph_three_adj_iff]
    dsimp; omega

/-- Constructing `derivedGraphFinGraph G` is computable in deterministic polynomial time under
`SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_derivedGraphFinGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      derivedGraphFinGraph := by
  let derivedBit (G : SimpleGraph.FinGraph) (idx : ℕ) : Bool :=
    let n := G.1; let m := n + 3; let a := idx / m; let b := idx % m
    if decide (a < n) && decide (b < n) then gfAdj G a b
    else (decide (a = n + 1) && !(decide (b = n + 1))) ||
      (decide (b = n + 1) && !(decide (a = n + 1)))
  have hbits : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      (fun G ↦ (List.range ((G.1 + 3) * (G.1 + 3))).map (derivedBit G)) := by
    have hn0 := computableInPolyTime_numVertices_finGraph
    have hm0 := padd hn0 (pconst 3)
    have hbound := pmul hm0 hm0
    let enc := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
    have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun q ↦ q.1) := pfst
    have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) := pfst.comp hn0
    have hm : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1 + 3) := pfst.comp hm0
    have ha := pdiv psnd hm
    have hb := pmod psnd hm
    have hn1 := padd hn (pconst 1)
    have hcond := (plt ha hn).and (plt hb hn)
    have hthen := pGfAdj hG ha hb
    have helse := ((peq ha hn1).and (peq hb hn1).not).or ((peq hb hn1).and (peq ha hn1).not)
    exact hbound.build_bool_list (ComputableInPolyTime.ite hcond hthen helse)
  refine hbits.of_encode_eq fun G ↦ ?_
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  have h1' : idx < (G.1 + 3) * (G.1 + 3) := by
    simpa [SimpleGraph.length_encodeFinGraph, derivedGraphFinGraph_fst] using h1
  let n := G.1; let m := n + 3; let a := idx / m; let b := idx % m
  have ha : a < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr h1'
  have hb : b < m := Nat.mod_lt idx (by omega)
  have hidx_eq : a * m + b = idx := by
    have hdiv := Nat.div_add_mod idx m; dsimp only [a, b]; rw [mul_comm] at hdiv; exact hdiv
  have hL : (SimpleGraph.encodeFinGraph (derivedGraphFinGraph G))[idx]'h1 =
      (SimpleGraph.encodeFinGraph (derivedGraphFinGraph G)).getD
        (a * (derivedGraphFinGraph G).1 + b) false := by
    have hidx_eq' : a * (derivedGraphFinGraph G).1 + b = idx := by
      rw [derivedGraphFinGraph_fst]; exact hidx_eq
    simp only [List.getD_eq_getElem?_getD, hidx_eq', List.getElem?_eq_getElem h1,
      Option.getD_some]
  have ha' : a < (derivedGraphFinGraph G).1 := by rw [derivedGraphFinGraph_fst]; exact ha
  have hb' : b < (derivedGraphFinGraph G).1 := by rw [derivedGraphFinGraph_fst]; exact hb
  rw [hL, encodeFinGraph_getD_entry (derivedGraphFinGraph G) ⟨a, ha'⟩ ⟨b, hb'⟩,
    List.getElem_map, List.getElem_range]
  classical
  rw [show derivedBit G idx = decide (derivedBit G idx = true) from Bool.decide_eq_true.symm,
    decide_eq_decide]
  dsimp only [derivedBit, n, m]
  rw [show idx / (G.1 + 3) = a from rfl, show idx % (G.1 + 3) = b from rfl,
    derivedGraphFinGraph_adj_iff G ha' hb']
  by_cases han : a < G.1 <;> by_cases hbn : b < G.1
  · simp [han, hbn, gfAdj_eq_true_iff]
  · simp [han, hbn]; omega
  · simp [han, hbn]; omega
  · simp [han, hbn]

end DerivedGraphFinGraph

/-! ### 4. Polynomial-Time Reduction and NP-Completeness (`thm:NP-complete`) -/

section NPCompleteness

/-- Polynomial-time Karp reduction from `subcubicBipartiteNoK2P3PackingLanguage` to
`geodesicPackingLanguage`: maps subcubic bipartite twin-free instances `(G, k)` to
`(derivedGraphFinGraph G, k + 1)` and invalid structural instances to `noWitnessGeodesicPacking`.
-/
noncomputable def p3PackingToGeodesicPacking
    (I : InducedP3PackingInstance) : GeodesicPackingInstance :=
  let _ := Classical.propDecidable
  if I.1.2.IsBipartite ∧ I.1 ∈ maxDegLeFinGraphLanguage 3 ∧ I.1.2.HasNoAdjacentTrueTwins then
    (derivedGraphFinGraph I.1, I.2 + 1)
  else noWitnessGeodesicPacking

/-- Definitional expansion of `p3PackingToGeodesicPacking`. -/
theorem p3PackingToGeodesicPacking_def (I : InducedP3PackingInstance) :
    p3PackingToGeodesicPacking I =
      let _ := Classical.propDecidable
      if I.1.2.IsBipartite ∧ I.1 ∈ maxDegLeFinGraphLanguage 3 ∧ I.1.2.HasNoAdjacentTrueTwins then
        (derivedGraphFinGraph I.1, I.2 + 1)
      else noWitnessGeodesicPacking := by rfl

/-- Semantic faithfulness of `p3PackingToGeodesicPacking`. -/
theorem p3PackingToGeodesicPacking_mem_iff (I : InducedP3PackingInstance) :
    p3PackingToGeodesicPacking I ∈ geodesicPackingLanguage ↔
      I ∈ subcubicBipartiteNoK2P3PackingLanguage := by
  classical
  rw [p3PackingToGeodesicPacking_def, mem_subcubicBipartiteNoK2P3PackingLanguage_iff]
  split_ifs with hcond
  · rw [mem_geodesicPackingLanguage_iff, mem_inducedP3PackingLanguage_iff]
    dsimp only
    rw [geodesicPackingNum_derivedGraphFinGraph_eq hcond.2.2]
    exact ⟨fun ⟨_, hk⟩ ↦ ⟨hcond.1, hcond.2.1, hcond.2.2, by omega⟩,
      fun h ↦ ⟨by omega, by have := h.2.2.2; omega⟩⟩
  · exact ⟨fun h ↦ absurd h noWitnessGeodesicPacking_not_mem,
      fun ⟨hb, hd, ht, _⟩ ↦ absurd ⟨hb, hd, ht⟩ hcond⟩

/-- `p3PackingToGeodesicPacking` is computable in deterministic polynomial time under
`(encodeInducedP3Packing, encodeGeodesicPacking)`. -/
theorem computableInPolyTime_p3PackingToGeodesicPacking :
    ComputableInPolyTime encodeInducedP3Packing encodeGeodesicPacking
      p3PackingToGeodesicPacking := by
  obtain ⟨dDeg, hdDegL, hdDegP⟩ := inP_iff.mp (inP_maxDegLeFinGraphLanguage 3)
  obtain ⟨dTwin, hdTwinL, hdTwinP⟩ := inP_iff.mp inP_hasNoAdjacentTrueTwinsFinGraphLanguage
  have hBip : ComputableInPolyTime encodeInducedP3Packing encodeBool
      (fun I ↦ isBipartiteFinGraphDecider I.1) :=
    computableInPolyTime_graph_inducedP3Packing.comp computableInPolyTime_isBipartiteFinGraph
  have hDeg : ComputableInPolyTime encodeInducedP3Packing encodeBool (fun I ↦ dDeg I.1) :=
    computableInPolyTime_graph_inducedP3Packing.comp hdDegP
  have hTwin : ComputableInPolyTime encodeInducedP3Packing encodeBool (fun I ↦ dTwin I.1) :=
    computableInPolyTime_graph_inducedP3Packing.comp hdTwinP
  have hcond := (hBip.and hDeg).and hTwin
  have hOutGraph := computableInPolyTime_graph_inducedP3Packing.comp
    computableInPolyTime_derivedGraphFinGraph
  have hOutK := computableInPolyTime_target_inducedP3Packing.comp computableInPolyTime_succ_unary
  rw [show encodeGeodesicPacking = encodeProdList SimpleGraph.encodeFinGraph unaryUnit from
    funext fun I ↦ (encodeGeodesicPacking_def I).trans (encodeInducedP3Packing_def I)]
  refine (ComputableInPolyTime.ite hcond (hOutGraph.prodMk hOutK)
    (pconst noWitnessGeodesicPacking)).of_eq fun I ↦ ?_
  classical
  rw [p3PackingToGeodesicPacking_def]
  dsimp only
  have hiff : (isBipartiteFinGraphDecider I.1 && dDeg I.1 && dTwin I.1) = true ↔
      (I.1.2.IsBipartite ∧ I.1 ∈ maxDegLeFinGraphLanguage 3 ∧
        I.1.2.HasNoAdjacentTrueTwins) := by
    simp only [Bool.and_eq_true, isBipartiteFinGraphDecider_eq_true_iff, ← hdDegL I.1,
      ← hdTwinL I.1, mem_hasNoAdjacentTrueTwinsFinGraphLanguage_iff, and_assoc]
  by_cases h1 : (isBipartiteFinGraphDecider I.1 && dDeg I.1 && dTwin I.1) = true
  · have h2 := hiff.mp h1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]; symm
    exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h2 h
  · have h2 : ¬ (I.1.2.IsBipartite ∧ I.1 ∈ maxDegLeFinGraphLanguage 3 ∧
        I.1.2.HasNoAdjacentTrueTwins) := fun h ↦ h1 (hiff.mpr h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]; symm
    exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h h2

/-- `subcubicBipartiteNoK2P3PackingLanguage` is polynomial-time many-one reducible to
`geodesicPackingLanguage`. -/
theorem polyTimeManyOneReducible_subcubicNoK2P3_geodesicPacking :
    PolyTimeManyOneReducible encodeInducedP3Packing encodeGeodesicPacking
      subcubicBipartiteNoK2P3PackingLanguage geodesicPackingLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨p3PackingToGeodesicPacking, computableInPolyTime_p3PackingToGeodesicPacking,
      fun I ↦ (p3PackingToGeodesicPacking_mem_iff I).symm⟩

/-- **Theorem (`thm:NP-complete`)**: `geodesicPackingLanguage` is unconditionally
$\mathrm{NP}$-hard under `encodeGeodesicPacking`. -/
theorem geodesicPackingLanguage_isNPHard :
    IsNPHard encodeGeodesicPacking geodesicPackingLanguage := by
  have henc : encodeGeodesicPacking = encodeInducedP3Packing := funext encodeGeodesicPacking_def
  rw [henc]
  exact subcubicBipartiteNoK2P3PackingLanguage_isNPHard.of_manyOneReducible
    (henc ▸ polyTimeManyOneReducible_subcubicNoK2P3_geodesicPacking)

/-- **Theorem (`thm:NP-complete`)**: `geodesicPackingLanguage` is unconditionally
$\mathrm{NP}$-complete under `encodeGeodesicPacking`. -/
theorem geodesicPackingLanguage_isNPComplete :
    IsNPComplete encodeGeodesicPacking geodesicPackingLanguage :=
  isNPComplete_iff.mpr ⟨geodesicPackingLanguage_inNP, geodesicPackingLanguage_isNPHard⟩

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion**: `geodesicPackingLanguage` belongs to `InP`
if and only if `InP` and `InNP` coincide on `GeodesicPackingInstance`. -/
theorem inP_geodesicPackingLanguage_iff_eq :
    InP encodeGeodesicPacking geodesicPackingLanguage ↔
      {S : Set GeodesicPackingInstance | InP encodeGeodesicPacking S} =
        {S : Set GeodesicPackingInstance | InNP encodeGeodesicPacking S} :=
  geodesicPackingLanguage_isNPComplete.inP_iff_eq

end NPCompleteness

/-! ### 5. Standard Binary-Target Encoding (`encodeGeodesicPackingBinary`) -/

section BinaryEncoding

/-- Binary-target encoding of `(G, k) : GeodesicPackingInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `encodeBinaryNat k`. -/
noncomputable def encodeGeodesicPackingBinary : GeodesicPackingInstance → List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNat

/-- Definitional unfolding of `encodeGeodesicPackingBinary`. -/
theorem encodeGeodesicPackingBinary_def (I : GeodesicPackingInstance) :
    encodeGeodesicPackingBinary I =
      encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNat I := by rfl

/-- Evaluation of `encodeGeodesicPackingBinary` on `(G, k)`. -/
@[simp]
theorem encodeGeodesicPackingBinary_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeGeodesicPackingBinary (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (encodeBinaryNat k).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph encodeBinaryNat G k

/-- Encoding length of `encodeGeodesicPackingBinary (⟨n, G⟩, k)`. -/
@[simp]
theorem length_encodeGeodesicPackingBinary (I : GeodesicPackingInstance) :
    (encodeGeodesicPackingBinary I).length = I.1.1 * I.1.1 + (encodeBinaryNat I.2).length := by
  simp [encodeGeodesicPackingBinary_def, length_encodeProdList, SimpleGraph.length_encodeFinGraph]

/-- `encodeGeodesicPackingBinary` is injective on `GeodesicPackingInstance`. -/
theorem encodeGeodesicPackingBinary_injective : Function.Injective encodeGeodesicPackingBinary := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    simpa [encodeGeodesicPackingBinary_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h
  have hk : encodeBinaryNat k₁ = encodeBinaryNat k₂ := by
    simpa [encodeGeodesicPackingBinary_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) (encodeBinaryNat_injective hk)

private lemma computableInPolyTime_evalBits :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits :=
  computableInPolyTime_of_raw computableInPolyTime_normBits normBits_eq_encodeBinaryNat

private lemma computableInPolyTime_unary_to_binary :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (evalBits p.2 + 1)
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) id)
      (id : List Bool → List Bool) step :=
    (((psnd.comp computableInPolyTime_evalBits).prodMk (pconst 1)).comp
      computableInPolyTime_add_binNat).comp computableInPolyTime_encodeBinaryNat_raw
  have heq : ∀ k m : ℕ, iterUnary step (fun _ ↦ []) k m = encodeBinaryNat m := fun k m ↦ by
    induction m with
    | zero => simp [iterUnary_zero]
    | succ m ih => simp [iterUnary_succ, step, ih]
  have hiter : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun k ↦ iterUnary step (fun _ ↦ []) k k) :=
    (computableInPolyTime_id unaryUnit).iterate_unary (pconst []) hstep Polynomial.X
      fun k j hj ↦ by
      rw [heq k j, length_unaryUnit, Polynomial.eval_X]
      exact (length_encodeBinaryNat_le_of_lt_two_pow j j Nat.lt_two_pow_self).trans hj
  exact computableInPolyTime_of_raw hiter (fun k ↦ heq k k)

private def clampBinaryInstance (I : GeodesicPackingInstance) : GeodesicPackingInstance :=
  (I.1, ((List.range (I.1.1 + 1)).filter fun j ↦ decide (j < I.2)).length)

private lemma clampBinaryInstance_snd (I : GeodesicPackingInstance) :
    (clampBinaryInstance I).2 = min I.2 (I.1.1 + 1) := by
  dsimp only [clampBinaryInstance]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← List.length_range (n := min I.2 (I.1.1 + 1)), ← List.toFinset_card_of_nodup List.nodup_range]
  congr 1; ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]; omega
private lemma clampBinaryInstance_mem_iff (I : GeodesicPackingInstance) :
    clampBinaryInstance I ∈ geodesicPackingLanguage ↔ I ∈ geodesicPackingLanguage := by
  have hgp : I.1.2.geodesicPackingNum ≤ I.1.1 := by
    have hle := geodesicPackingNum_le_card_div_minMaximalGeodesicLength I.1.2
    rw [Fintype.card_fin] at hle; exact hle.trans (Nat.div_le_self _ _)
  rw [mem_geodesicPackingLanguage_iff, mem_geodesicPackingLanguage_iff, clampBinaryInstance_snd]
  dsimp only [clampBinaryInstance]; omega

private lemma computableInPolyTime_clampBinaryInstance :
    ComputableInPolyTime encodeGeodesicPackingBinary encodeGeodesicPacking clampBinaryInstance := by
  rw [show encodeGeodesicPackingBinary =
      encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNat from
        funext encodeGeodesicPackingBinary_def,
    show encodeGeodesicPacking = encodeProdList SimpleGraph.encodeFinGraph unaryUnit from
      funext fun I ↦ (encodeGeodesicPacking_def I).trans (encodeInducedP3Packing_def I)]
  have hN1 : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNat)
      unaryUnit (fun I ↦ I.1.1 + 1) :=
    (pfst.comp computableInPolyTime_numVertices_finGraph).comp computableInPolyTime_succ_unary
  have hP : ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNat) unaryUnit)
      encodeBool (fun p ↦ decide (p.2 < p.1.2)) :=
    ((psnd.comp computableInPolyTime_unary_to_binary).prodMk
      (pfst.comp psnd)).comp computableInPolyTime_lt_binNat
  exact (pfst.prodMk (hN1.count_lt hP)).of_eq fun _ ↦ rfl

/-- The **Geodesic Packing Problem** belongs to `InNP encodeGeodesicPackingBinary` (with binary
target parameter `k`). -/
theorem geodesicPackingLanguage_inNP_binary :
    InNP encodeGeodesicPackingBinary geodesicPackingLanguage :=
  InNP.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨clampBinaryInstance, computableInPolyTime_clampBinaryInstance,
        fun I ↦ (clampBinaryInstance_mem_iff I).symm⟩)
    geodesicPackingLanguage_inNP

/-- **Theorem (`thm:NP-complete`)**: `geodesicPackingLanguage` is unconditionally
$\mathrm{NP}$-hard under the binary-target encoding `encodeGeodesicPackingBinary`. -/
theorem geodesicPackingLanguage_isNPHard_binary :
    IsNPHard encodeGeodesicPackingBinary geodesicPackingLanguage := by
  have hid : ComputableInPolyTime encodeGeodesicPacking encodeGeodesicPackingBinary id := by
    rw [show encodeGeodesicPacking = encodeProdList SimpleGraph.encodeFinGraph unaryUnit from
        funext fun I ↦ (encodeGeodesicPacking_def I).trans (encodeInducedP3Packing_def I),
      show encodeGeodesicPackingBinary =
        encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNat from
          funext encodeGeodesicPackingBinary_def]
    exact (pfst.prodMk (psnd.comp computableInPolyTime_unary_to_binary)).of_eq fun _ ↦ rfl
  exact IsNPHard.of_threeSAT_reducible <|
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_subcubicBipartiteNoK2P3Packing).trans
      (polyTimeManyOneReducible_subcubicNoK2P3_geodesicPacking.trans
        (polyTimeManyOneReducible_iff.mpr ⟨id, hid, fun _ ↦ Iff.rfl⟩))

/-- **Theorem (`thm:NP-complete`)**: `geodesicPackingLanguage` is unconditionally
$\mathrm{NP}$-complete under the binary-target encoding `encodeGeodesicPackingBinary`. -/
theorem geodesicPackingLanguage_isNPComplete_binary :
    IsNPComplete encodeGeodesicPackingBinary geodesicPackingLanguage :=
  isNPComplete_iff.mpr
    ⟨geodesicPackingLanguage_inNP_binary, geodesicPackingLanguage_isNPHard_binary⟩

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion (binary target `k`)**:
`geodesicPackingLanguage` belongs to `InP encodeGeodesicPackingBinary` if and only if
`InP encodeGeodesicPackingBinary` and `InNP encodeGeodesicPackingBinary` coincide. -/
theorem inP_geodesicPackingLanguage_binary_iff_eq :
    InP encodeGeodesicPackingBinary geodesicPackingLanguage ↔
      {S : Set GeodesicPackingInstance | InP encodeGeodesicPackingBinary S} =
        {S : Set GeodesicPackingInstance | InNP encodeGeodesicPackingBinary S} :=
  geodesicPackingLanguage_isNPComplete_binary.inP_iff_eq

end BinaryEncoding

end Papers.arxiv_2210_15325
