module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Reem Mahmoud,
   "5‐Coloring reconfiguration of planar graphs with no short odd cycles", arXiv:2208.02228,
   https://arxiv.org/abs/2208.02228, DOI: https://doi.org/10.1002/jgt.23064. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02228.Defs
public import Mathlib.Data.Rat.Defs
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarFace
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Discharging Rules, Euler Charge Sum, Non-Boundary Bounds, and Outer 7-Face Arcs

Formalizes the rational discharging framework, Euler charge sum identities, non-boundary final
charge bounds, and outer `7`-face degree-`2` arc traversal from Cranston and Mahmoud,
*5-Coloring Reconfiguration of Planar Graphs with No Short Odd Cycles* (`arXiv:2208.02228`),
proved under standard Lean axioms:

- **Discharging quantities**: `initialVertexCharge`, `initialFaceCharge`, `faceToVertexCharge`,
  `vertexToVertexCharge`, `finalFaceCharge`, and `finalVertexCharge` over `ℚ`.
- **Euler charge sum and conservation**: `sum_initialCharge_eq_neg_eight` and
  `sum_finalCharge_eq_neg_eight`.
- **Face and non-boundary vertex bounds**: `finalFaceCharge_eq_zero` and
  `finalVertexCharge_nonneg_of_notMem`.
- **Outer `7`-face cyclic indexing and degree-`2` arcs**: `sevenFaceDart`, `sevenFaceBackDart`,
  `sevenFaceVertex`, `sevenFace_adj_iff`, `sevenFace_deg2_arc_props`, and
  `exists_non_deg2_on_sevenFace`.

## Source correspondence

Corresponds to `main7.tex` lines 239–306 (,
rules (R1) and (R2) with Footnote 1, Type 1 / non-$T$ bounds, $n_2 \le 6$, and the facial
traversal underlying ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02228

open SimpleGraph

section DischargingDefs

variable {V : Type*}

/-- Initial charge $d_G(v) - 4$ assigned to a vertex `v`. -/
noncomputable def initialVertexCharge (G : SimpleGraph V) (v : V) : ℚ :=
  ((G.neighborSet v).ncard : ℚ) - 4

/-- Evaluation of `initialVertexCharge`. -/
@[simp] theorem initialVertexCharge_apply (G : SimpleGraph V) (v : V) :
    initialVertexCharge G v = ((G.neighborSet v).ncard : ℚ) - 4 := by rfl

/-- Initial charge $d(f) - 4$ assigned to a face `f`. -/
noncomputable def initialFaceCharge {G : SimpleGraph V} (R : G.RotationScheme) (f : Face R) : ℚ :=
  (faceLength R f : ℚ) - 4

/-- Evaluation of `initialFaceCharge`. -/
@[simp] theorem initialFaceCharge_apply {G : SimpleGraph V} (R : G.RotationScheme) (f : Face R) :
    initialFaceCharge R f = (faceLength R f : ℚ) - 4 := by rfl

/-- Charge sent from a face `f` to a vertex `v`: each face of length at least `6` sends
$(d(f) - 4) / d(f)$ per boundary incidence of `v` along `f`. -/
noncomputable def faceToVertexCharge {G : SimpleGraph V} (R : G.RotationScheme)
    (f : Face R) (v : V) : ℚ :=
  if 6 ≤ faceLength R f then
    (faceIncidenceCount R f v : ℚ) * ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ)
  else 0

/-- Evaluation of `faceToVertexCharge`. -/
theorem faceToVertexCharge_apply {G : SimpleGraph V} (R : G.RotationScheme)
    (f : Face R) (v : V) :
    faceToVertexCharge R f v =
      if 6 ≤ faceLength R f then
        (faceIncidenceCount R f v : ℚ) * ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ)
      else 0 := by rfl

/-- Evaluation of `faceToVertexCharge` on a `6⁺`-face. -/
theorem faceToVertexCharge_of_six_le {G : SimpleGraph V} (R : G.RotationScheme)
    {f : Face R} (v : V) (h6 : 6 ≤ faceLength R f) :
    faceToVertexCharge R f v =
      (faceIncidenceCount R f v : ℚ) * ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ) := by
  rw [faceToVertexCharge_apply, ite_eq_left_iff.mpr fun hnot ↦ (hnot h6).elim]

/-- Evaluation of `faceToVertexCharge` on a face of length less than `6`. -/
theorem faceToVertexCharge_of_lt_six {G : SimpleGraph V} (R : G.RotationScheme)
    {f : Face R} (v : V) (hlt : ¬ 6 ≤ faceLength R f) :
    faceToVertexCharge R f v = 0 := by
  rw [faceToVertexCharge_apply, ite_eq_right_iff.mpr fun h6 ↦ (hlt h6).elim]

/-- Charge sent from vertex `u` to vertex `v` relative to boundary set `T`: each `3`-vertex
outside `T` receives $1/3$ from each adjacent vertex of level at least `3`. -/
noncomputable def vertexToVertexCharge (G : SimpleGraph V) (T : Set V) (u v : V) : ℚ := by
  classical
  exact if G.Adj u v ∧ u ∉ levelLeTwoSet G T ∧ v ∉ T ∧ (G.neighborSet v).ncard = 3 then
    (1 / 3 : ℚ) else 0

/-- Positive evaluation of `vertexToVertexCharge`. -/
theorem vertexToVertexCharge_eq_one_third {G : SimpleGraph V} {T : Set V} {u v : V}
    (h : G.Adj u v ∧ u ∉ levelLeTwoSet G T ∧ v ∉ T ∧ (G.neighborSet v).ncard = 3) :
    vertexToVertexCharge G T u v = 1 / 3 := by
  classical unfold vertexToVertexCharge; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

/-- Zero evaluation of `vertexToVertexCharge`. -/
theorem vertexToVertexCharge_eq_zero {G : SimpleGraph V} {T : Set V} {u v : V}
    (h : ¬ (G.Adj u v ∧ u ∉ levelLeTwoSet G T ∧ v ∉ T ∧ (G.neighborSet v).ncard = 3)) :
    vertexToVertexCharge G T u v = 0 := by
  classical unfold vertexToVertexCharge; exact ite_eq_right_iff.mpr fun hpos ↦ (h hpos).elim

/-- Upper bound `vertexToVertexCharge G T u v ≤ 1 / 3`. -/
theorem vertexToVertexCharge_le_one_third (G : SimpleGraph V) (T : Set V) (u v : V) :
    vertexToVertexCharge G T u v ≤ 1 / 3 := by
  classical unfold vertexToVertexCharge; split_ifs <;> norm_num

/-- Final charge of face `f` after distributing charge to all vertices. -/
noncomputable def finalFaceCharge [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme)
    (f : Face R) : ℚ :=
  initialFaceCharge R f - ∑ v : V, faceToVertexCharge R f v

/-- Evaluation of `finalFaceCharge`. -/
theorem finalFaceCharge_apply [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme) (f : Face R) :
    finalFaceCharge R f = initialFaceCharge R f - ∑ v : V, faceToVertexCharge R f v := by rfl

/-- Final charge of vertex `v` after face-to-vertex and vertex-to-vertex redistribution. -/
noncomputable def finalVertexCharge [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme)
    [Fintype (Face R)] (T : Set V) (v : V) : ℚ :=
  initialVertexCharge G v + (∑ f : Face R, faceToVertexCharge R f v) +
    (∑ u : V, vertexToVertexCharge G T u v) - (∑ w : V, vertexToVertexCharge G T v w)

/-- Evaluation of `finalVertexCharge`. -/
theorem finalVertexCharge_apply [Fintype V] {G : SimpleGraph V} (R : G.RotationScheme)
    [Fintype (Face R)] (T : Set V) (v : V) :
    finalVertexCharge R T v =
      initialVertexCharge G v + (∑ f : Face R, faceToVertexCharge R f v) +
        (∑ u : V, vertexToVertexCharge G T u v) -
          (∑ w : V, vertexToVertexCharge G T v w) := by rfl

/-- Every face-to-vertex charge transfer is nonnegative. -/
theorem faceToVertexCharge_nonneg {G : SimpleGraph V} (R : G.RotationScheme)
    (f : Face R) (v : V) : 0 ≤ faceToVertexCharge R f v := by
  rw [faceToVertexCharge_apply]; split_ifs with h
  · have h4 : (4 : ℚ) ≤ (faceLength R f : ℚ) := by exact_mod_cast (by omega : 4 ≤ faceLength R f)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h4)) (Nat.cast_nonneg _)
  · rfl

/-- Every vertex-to-vertex charge transfer is nonnegative. -/
theorem vertexToVertexCharge_nonneg (G : SimpleGraph V) (T : Set V) (u v : V) :
    0 ≤ vertexToVertexCharge G T u v := by
  classical unfold vertexToVertexCharge; split_ifs <;> norm_num

end DischargingDefs

section EulerChargeSum

variable {V : Type*}

private lemma sum_ncard_neighborSet_eq_twice_card_edgeSet [Fintype V] (G : SimpleGraph V) :
    ∑ v : V, (G.neighborSet v).ncard = 2 * Nat.card G.edgeSet := by
  classical
  have hdeg : ∀ v : V, (G.neighborSet v).ncard = G.degree v := fun v ↦
    (Nat.card_coe_set_eq _).symm.trans
      (Nat.card_eq_fintype_card.trans (G.card_neighborSet_eq_degree v))
  have hedge : G.edgeFinset.card = Nat.card G.edgeSet := by
    rw [← Set.ncard_coe_finset, G.coe_edgeFinset, ← Nat.card_coe_set_eq]
  simp_rw [hdeg, G.sum_degrees_eq_twice_card_edges, hedge]

/-- In a connected finite nonempty plane graph with minimum degree at least `2`, the sum of initial
charges over all vertices and faces equals `-8`. -/
theorem sum_initialCharge_eq_neg_eight [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) [Fintype (Face R)] (hconn : G.Connected) (hP : IsPlanarMap R)
    (hmin : 2 ≤ minDeg G) :
    (∑ v : V, initialVertexCharge G v) + (∑ f : Face R, initialFaceCharge R f) = -8 := by
  have hcomp : compCount G = 1 := by
    have _ : Subsingleton G.ConnectedComponent :=
      ⟨ConnectedComponent.ind₂ fun u v ↦ ConnectedComponent.eq.mpr (hconn.preconnected u v)⟩
    have _ : Nonempty G.ConnectedComponent := Nonempty.map G.connectedComponentMk ‹Nonempty V›
    let _ : Unique G.ConnectedComponent := uniqueOfSubsingleton (Classical.arbitrary _)
    exact Nat.card_unique
  have hiso : isoCount G = 0 := by
    have _ : IsEmpty {v : V // ∀ w, ¬ G.Adj v w} := ⟨fun ⟨v, hv⟩ ↦ by
      have hdeg := (le_minDeg_iff G 2).mp hmin v
      obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (s := G.neighborSet v) (by omega)
      exact hv w hw⟩
    exact Nat.card_of_isEmpty
  have hface_card : R.faceCount = Fintype.card (Face R) := by
    change permOrbitCount R.facePerm + isoCount G = Fintype.card (Face R)
    rw [hiso, add_zero, permOrbitCount_def, Nat.card_eq_fintype_card]
  have heuler_rat :
      (Fintype.card V : ℚ) - (Nat.card G.edgeSet : ℚ) + (Fintype.card (Face R) : ℚ) = 2 := by
    have h := (isPlanarMap_iff R).mp hP; rw [hcomp] at h
    change (Nat.card V : ℤ) - (Nat.card G.edgeSet : ℤ) + (R.faceCount : ℤ) = 2 * 1 at h
    rw [Nat.card_eq_fintype_card, hface_card] at h
    exact_mod_cast (show (Fintype.card V : ℤ) - (Nat.card G.edgeSet : ℤ) +
      (Fintype.card (Face R) : ℤ) = 2 by omega)
  have hdeg_sum : ∑ v : V, ((G.neighborSet v).ncard : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) := by
    exact_mod_cast sum_ncard_neighborSet_eq_twice_card_edgeSet G
  have hface_sum_nat : ∑ f : Face R, faceLength R f = ∑ v : V, (G.neighborSet v).ncard := by
    calc ∑ f : Face R, faceLength R f
        = ∑ f : Face R, ∑ v : V, faceIncidenceCount R f v :=
          Finset.sum_congr rfl fun f _ ↦ (sum_faceIncidenceCount_eq_faceLength R f).symm
      _ = ∑ v : V, ∑ f : Face R, faceIncidenceCount R f v := Finset.sum_comm
      _ = ∑ v : V, (G.neighborSet v).ncard :=
          Finset.sum_congr rfl fun v _ ↦ sum_faceIncidenceCount_over_faces_eq_ncard_neighborSet R v
  have hface_sum : ∑ f : Face R, (faceLength R f : ℚ) = 2 * (Nat.card G.edgeSet : ℚ) :=
    (by exact_mod_cast hface_sum_nat :
      ∑ f : Face R, (faceLength R f : ℚ) = ∑ v : V, ((G.neighborSet v).ncard : ℚ)).trans hdeg_sum
  simp only [initialVertexCharge_apply, initialFaceCharge_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- Total charge is conserved by the discharging rules, so the sum of final charges over all
vertices and faces of a connected finite nonempty plane graph with minimum degree at least `2`
equals `-8`. -/
theorem sum_finalCharge_eq_neg_eight [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) [Fintype (Face R)] (T : Set V) (hconn : G.Connected)
    (hP : IsPlanarMap R) (hmin : 2 ≤ minDeg G) :
    (∑ v : V, finalVertexCharge R T v) + (∑ f : Face R, finalFaceCharge R f) = -8 := by
  have hinit := sum_initialCharge_eq_neg_eight R hconn hP hmin
  simp only [finalVertexCharge_apply, finalFaceCharge_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have h1 : (∑ x : V, ∑ y : Face R, faceToVertexCharge R y x) =
      ∑ y : Face R, ∑ x : V, faceToVertexCharge R y x := Finset.sum_comm
  have h2 : (∑ x : V, ∑ y : V, vertexToVertexCharge G T y x) =
      ∑ x : V, ∑ y : V, vertexToVertexCharge G T x y := Finset.sum_comm
  linarith

end EulerChargeSum

section NonBoundaryChargeBounds

variable {V : Type*}

/-- Every vertex in `levelLeTwoSet G T` lies outside `T`. -/
theorem notMem_of_mem_levelLeTwoSet {G : SimpleGraph V} {T : Set V} {v : V}
    (hv : v ∈ levelLeTwoSet G T) : v ∉ T :=
  ((mem_levelLeTwoSet_iff G T v).mp hv).elim
    (fun h ↦ ((mem_levelOneSet_iff G T v).mp h).1)
    (fun h ↦ ((mem_levelTwoSet_iff G T v).mp h).1)

/-- In a short-odd-cycle-free plane graph with minimum degree at least `2`, every face ends with
final charge `0`. -/
theorem finalFaceCharge_eq_zero [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (hodd : NoShortOddCycles G) (f : Face R) :
    finalFaceCharge R f = 0 := by
  rw [finalFaceCharge_apply, initialFaceCharge_apply]
  rcases (faceLength_ne_five_of_noShortOddCycles R hmin hodd f).2 with h4 | h6
  · have hzero : ∀ v : V, faceToVertexCharge R f v = 0 :=
      fun v ↦ faceToVertexCharge_of_lt_six R v (by omega)
    simp [h4, hzero]
  · have hsum_inc : (∑ v : V, (faceIncidenceCount R f v : ℚ)) = (faceLength R f : ℚ) := by
      exact_mod_cast sum_faceIncidenceCount_eq_faceLength R f
    have hrew : (∑ v : V, faceToVertexCharge R f v) =
        (∑ v : V, (faceIncidenceCount R f v : ℚ)) *
          (((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [faceToVertexCharge_of_six_le R v h6, mul_div_assoc]
    have hpos : (faceLength R f : ℚ) ≠ 0 := by exact_mod_cast (show faceLength R f ≠ 0 by omega)
    rw [hrew, hsum_inc, mul_div_cancel₀ _ hpos, sub_self]

private lemma four_le_step_of_fst_eq [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G)
    (d : G.Dart) {k : ℕ} (hk1 : 1 ≤ k) (hfst : ((R.facePerm ^ k) d).fst = d.fst) : 4 ≤ k := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  by_contra hlt; have hk_le : k ≤ 3 := by omega
  interval_cases k
  · rw [pow_one, R.fst_facePerm] at hfst; exact d.adj.ne hfst.symm
  · have h2 : (R.facePerm (R.facePerm d)).fst = d.fst := by
      simpa [pow_two, Equiv.Perm.mul_apply] using hfst
    rw [R.fst_facePerm (R.facePerm d)] at h2
    have hrot_fix : R.rot d.symm = d.symm := Dart.ext _ _ (Prod.ext (R.fst_facePerm d) h2)
    have hsub : G.neighborSet d.snd ⊆ {d.fst} := fun u hu ↦ by
      obtain ⟨m, hm⟩ :=
        (R.sameCycle_of_fst_eq (d₁ := d.symm) (d₂ := ⟨(d.snd, u), hu⟩) rfl).exists_nat_pow_eq
      have hpow : ∀ t : ℕ, (R.rot ^ t) d.symm = d.symm := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hrot_fix]
      rw [hpow m] at hm
      exact Set.mem_singleton_iff.mpr (congrArg (fun z : G.Dart ↦ z.snd) hm).symm
    have hcard_le := (Set.ncard_le_ncard hsub).trans (by rw [Set.ncard_singleton])
    have := (le_minDeg_iff G 2).mp hmin d.snd; omega
  · let d₁ := R.facePerm d; let d₂ := R.facePerm d₁
    have hadj01 : G.Adj d.fst d₁.fst := by
      rw [show d₁.fst = d.snd from R.fst_facePerm d]; exact d.adj
    have hadj12 : G.Adj d₁.fst d₂.fst := by
      rw [show d₂.fst = d₁.snd from R.fst_facePerm d₁]; exact d₁.adj
    have h3_fst : (R.facePerm d₂).fst = d.fst := by
      simpa [d₂, d₁, pow_succ', Equiv.Perm.mul_apply] using hfst
    have hadj20 : G.Adj d₂.fst d.fst := by
      rw [← h3_fst, show (R.facePerm d₂).fst = d₂.snd from R.fst_facePerm d₂]; exact d₂.adj
    exact (noThreeCycle_iff_not_exists_adj G).mp h3
      ⟨d.fst, d₁.fst, d₂.fst, hadj01, hadj12, hadj20.symm⟩

private lemma exists_eight_le_face_of_not_hasThreeDistinctFaces [Finite V] [Nonempty V]
    {G : SimpleGraph V} (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G)
    {v : V} (hnot : ¬ HasThreeDistinctFaces R v) :
    ∃ f : Face R, 8 ≤ faceLength R f ∧ 2 ≤ faceIncidenceCount R f v := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  rw [hasThreeDistinctFaces_iff] at hnot; push Not at hnot
  obtain ⟨d₁, d₂, hd1, hd2, hsc, hne⟩ := hnot
  have hfin : R.HasFiniteFace d₁ := R.hasFiniteFace_of_finite d₁
  let L := R.faceLen d₁
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  let k := n % L
  have hk_lt : k < L := Nat.mod_lt n (R.faceLen_pos hfin)
  have hk_eq : (R.facePerm ^ k) d₁ = d₂ := (R.pow_facePerm_mod_faceLen hfin n).trans hn
  have hk_ne0 : k ≠ 0 := fun hk0 ↦ by
    rw [hk0, pow_zero, Equiv.Perm.one_apply] at hk_eq; exact hne hk_eq
  have hk_ge4 := four_le_step_of_fst_eq R hmin h3 d₁ (k := k) (Nat.pos_of_ne_zero hk_ne0)
    (by rw [hk_eq, hd2, hd1])
  have hlk_eq : (R.facePerm ^ (L - k)) d₂ = d₁ := by
    rw [← hk_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
    exact R.pow_faceLen_facePerm hfin
  have hlk_ge4 := four_le_step_of_fst_eq R hmin h3 d₂ (k := L - k) (Nat.sub_pos_of_lt hk_lt)
    (by rw [hlk_eq, hd1, hd2])
  refine ⟨⟦d₁⟧, by rw [faceLength_mk]; omega, ?_⟩
  rw [faceIncidenceCount_def]
  have hsub : ({d₁, d₂} : Set G.Dart) ⊆ {d : G.Dart | (⟦d⟧ : Face R) = ⟦d₁⟧ ∧ d.fst = v} := by
    rintro d (rfl | rfl)
    · exact ⟨rfl, hd1⟩
    · exact ⟨(Quotient.sound hsc).symm, hd2⟩
  exact (Set.ncard_pair hne) ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Lower bound on `faceToVertexCharge` when `6 ≤ faceLength R f` and `v ∈ faceVertexSet R f`. -/
theorem div_le_faceToVertexCharge_of_mem_faceVertexSet [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) {f : Face R} {v : V} (h6 : 6 ≤ faceLength R f)
    (hv : v ∈ faceVertexSet R f) :
    ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ) ≤ faceToVertexCharge R f v := by
  have h1 : (1 : ℚ) ≤ (faceIncidenceCount R f v : ℚ) := by
    exact_mod_cast (faceIncidenceCount_pos_iff_mem_faceVertexSet R f v).mpr hv
  have h4 : (4 : ℚ) ≤ (faceLength R f : ℚ) := by exact_mod_cast (by omega : 4 ≤ faceLength R f)
  rw [faceToVertexCharge_of_six_le R v h6, mul_div_assoc]
  simpa using mul_le_mul_of_nonneg_right h1 (div_nonneg (sub_nonneg.mpr h4) (Nat.cast_nonneg _))

/-- For any `6⁺`-face `f` incident to `v`, `f` sends at least `1/3` to `v`. -/
theorem one_third_le_faceToVertexCharge_of_six_le [Finite V] {G : SimpleGraph V}
    (R : G.RotationScheme) {f : Face R} {v : V} (h6 : 6 ≤ faceLength R f)
    (hv : v ∈ faceVertexSet R f) : (1 / 3 : ℚ) ≤ faceToVertexCharge R f v := by
  refine le_trans ?_ (div_le_faceToVertexCharge_of_mem_faceVertexSet R h6 hv)
  have hL6 : (6 : ℚ) ≤ (faceLength R f : ℚ) := by exact_mod_cast h6
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith

/-- Every vertex outside `T` has nonnegative final charge provided minimum degree is at least `2`,
there are no short odd cycles, every vertex outside `T` has degree at least `3`, and there is no
good vertex-neighbor pair outside `T`. -/
theorem finalVertexCharge_nonneg_of_notMem [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) [Fintype (Face R)] {T : Set V}
    (hmin : 2 ≤ minDeg G) (hodd : NoShortOddCycles G)
    (hdeg3 : ∀ u ∉ T, 3 ≤ (G.neighborSet u).ncard)
    (hnogood : ¬ ∃ u w : V, u ∉ T ∧ w ∉ T ∧ IsGoodNeighbor R T u w)
    {v : V} (hvT : v ∉ T) : 0 ≤ finalVertexCharge R T v := by
  classical
  have hf_sum_nn : 0 ≤ ∑ f : Face R, faceToVertexCharge R f v :=
    Finset.sum_nonneg fun f _ ↦ faceToVertexCharge_nonneg R f v
  have hv_in_nn : 0 ≤ ∑ u : V, vertexToVertexCharge G T u v :=
    Finset.sum_nonneg fun u _ ↦ vertexToVertexCharge_nonneg G T u v
  by_cases hv_le2 : v ∈ levelLeTwoSet G T
  · have hout_zero : ∑ w : V, vertexToVertexCharge G T v w = 0 :=
      Finset.sum_eq_zero fun w _ ↦ vertexToVertexCharge_eq_zero fun ⟨_, hnot, _, _⟩ ↦ hnot hv_le2
    rcases (mem_levelLeTwoSet_iff G T v).mp hv_le2 with hv1 | hv2
    · have hle3 := ((mem_levelOneSet_iff G T v).mp hv1).2
      have hdeg_eq : (G.neighborSet v).ncard = 3 := by have := hdeg3 v hvT; omega
      have hinit : initialVertexCharge G v = -1 := by
        rw [initialVertexCharge_apply, hdeg_eq]; norm_num
      by_cases hv3 : HasThreeDistinctFaces R v
      · let S : Finset V := Finset.univ.filter fun x : V ↦ G.Adj v x
        have hS_card : S.card = 3 := by
          have heq : S = (G.neighborSet v).toFinset := by ext x; simp [S]
          rw [heq, ← Set.ncard_eq_toFinset_card', hdeg_eq]
        let opp : {x : V // x ∈ S} → Face R :=
          fun x ↦ oppositeFace R (Finset.mem_filter.mp x.2).2
        have hopp_inj : Function.Injective opp := by
          rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
          have ha₁ := (Finset.mem_filter.mp hx₁).2; have ha₂ := (Finset.mem_filter.mp hx₂).2
          rw [show opp ⟨x₁, hx₁⟩ = ⟦R.rot (R.rot ⟨(v, x₁), ha₁⟩)⟧ from oppositeFace_def R ha₁,
              show opp ⟨x₂, hx₂⟩ = ⟦R.rot (R.rot ⟨(v, x₂), ha₂⟩)⟧ from oppositeFace_def R ha₂]
            at heq
          have hrot_eq := (hasThreeDistinctFaces_iff R v).mp hv3 _ _
            ((R.fst_rot _).trans (R.fst_rot _)) ((R.fst_rot _).trans (R.fst_rot _))
            (Quotient.exact heq)
          exact Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd)
            (R.rot.injective (R.rot.injective hrot_eq)))
        have hf_ge : (∑ x : {x : V // x ∈ S}, faceToVertexCharge R (opp x) v) ≤
            ∑ f : Face R, faceToVertexCharge R f v := by
          rw [← Finset.sum_image (f := fun f ↦ faceToVertexCharge R f v)
            (fun _ _ _ _ h ↦ hopp_inj h)]
          exact Finset.sum_le_univ_sum_of_nonneg fun f ↦ faceToVertexCharge_nonneg R f v
        have hv_ge : (∑ x : {x : V // x ∈ S}, vertexToVertexCharge G T x.1 v) ≤
            ∑ u : V, vertexToVertexCharge G T u v := by
          rw [Finset.sum_coe_sort S (fun u ↦ vertexToVertexCharge G T u v)]
          exact Finset.sum_le_univ_sum_of_nonneg fun u ↦ vertexToVertexCharge_nonneg G T u v
        have hterm : ∀ x : {x : V // x ∈ S},
            (1 / 3 : ℚ) ≤ faceToVertexCharge R (opp x) v + vertexToVertexCharge G T x.1 v := by
          rintro ⟨x, hx⟩; have hadj : G.Adj v x := (Finset.mem_filter.mp hx).2
          by_cases hx_lv : x ∈ levelLeTwoSet G T
          · have hne4 : faceLength R (oppositeFace R hadj) ≠ 4 := fun h4 ↦
              hnogood ⟨v, x, hvT, notMem_of_mem_levelLeTwoSet hx_lv,
                (isGoodNeighbor_iff R T v x).mpr ⟨hdeg_eq, hv3, hadj, hx_lv, h4⟩⟩
            have h6 := ((faceLength_ne_five_of_noShortOddCycles R hmin hodd _).2).resolve_left hne4
            have h13 := one_third_le_faceToVertexCharge_of_six_le R h6
              (oppositeFace_spec R hdeg_eq hv3 hadj).1
            have hnn := vertexToVertexCharge_nonneg G T x v
            change (1 / 3 : ℚ) ≤ faceToVertexCharge R (oppositeFace R hadj) v +
              vertexToVertexCharge G T x v; linarith
          · have hv_eq := vertexToVertexCharge_eq_one_third ⟨hadj.symm, hx_lv, hvT, hdeg_eq⟩
            have hnn := faceToVertexCharge_nonneg R (opp ⟨x, hx⟩) v; linarith
        have hsum_ge1 : (1 : ℚ) ≤ (∑ x : {x : V // x ∈ S}, faceToVertexCharge R (opp x) v) +
            (∑ x : {x : V // x ∈ S}, vertexToVertexCharge G T x.1 v) := by
          rw [← Finset.sum_add_distrib]
          calc (1 : ℚ) = ∑ _x : {x : V // x ∈ S}, (1 / 3 : ℚ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hS_card,
                  nsmul_eq_mul]; norm_num
            _ ≤ _ := Finset.sum_le_sum fun x _ ↦ hterm x
        rw [finalVertexCharge_apply, hinit, hout_zero]; linarith
      · obtain ⟨f, hf8, hinc2⟩ := exists_eight_le_face_of_not_hasThreeDistinctFaces R hmin
          ((noShortOddCycles_iff G).mp hodd).1 hv3
        have hf_ge1 : (1 : ℚ) ≤ faceToVertexCharge R f v := by
          rw [faceToVertexCharge_of_six_le R v (by omega), mul_div_assoc]
          have hL8 : (8 : ℚ) ≤ (faceLength R f : ℚ) := by exact_mod_cast hf8
          have hinc2' : (2 : ℚ) ≤ (faceIncidenceCount R f v : ℚ) := by exact_mod_cast hinc2
          have hdiv : (1 / 2 : ℚ) ≤ ((faceLength R f : ℚ) - 4) / (faceLength R f : ℚ) := by
            rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
          calc (1 : ℚ) = 2 * (1 / 2) := by norm_num
            _ ≤ _ := mul_le_mul hinc2' hdiv (by norm_num) (Nat.cast_nonneg _)
        have hsum_ge1 := le_trans hf_ge1 (Finset.single_le_sum
          (fun f' _ ↦ faceToVertexCharge_nonneg R f' v) (Finset.mem_univ f))
        rw [finalVertexCharge_apply, hinit, hout_zero]; linarith
    · have hv1_not := ((mem_levelTwoSet_iff G T v).mp hv2).2.1
      rw [mem_levelOneSet_iff] at hv1_not; push Not at hv1_not
      have hd4 : (4 : ℚ) ≤ ((G.neighborSet v).ncard : ℚ) := by
        exact_mod_cast (show 4 ≤ (G.neighborSet v).ncard by have := hv1_not hvT; omega)
      rw [finalVertexCharge_apply, initialVertexCharge_apply, hout_zero]; linarith
  · rw [mem_levelLeTwoSet_iff] at hv_le2; push Not at hv_le2
    rcases hv_le2 with ⟨hv1_not, hv2_not⟩
    have hdeg4 : 4 ≤ (G.neighborSet v).ncard := by
      rw [mem_levelOneSet_iff] at hv1_not; push Not at hv1_not; have := hv1_not hvT; omega
    have hnon1_ge4 : 4 ≤ ({u ∈ G.neighborSet v | u ∉ levelOneSet G T}).ncard := by
      rw [mem_levelTwoSet_iff] at hv2_not; push Not at hv2_not; have := hv2_not hvT hv1_not; omega
    let A : Finset V := ({u ∈ G.neighborSet v | u ∈ levelOneSet G T}).toFinset
    let B : Finset V := ({u ∈ G.neighborSet v | u ∉ levelOneSet G T}).toFinset
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun u huA huB ↦
      (Set.mem_toFinset.mp huB).2 (Set.mem_toFinset.mp huA).2
    have hunion : A ∪ B = (G.neighborSet v).toFinset := by
      ext u; simp only [A, B, Finset.mem_union, Set.mem_toFinset, Set.mem_sep_iff]
      exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
        fun h ↦ if h1 : u ∈ levelOneSet G T then Or.inl ⟨h, h1⟩ else Or.inr ⟨h, h1⟩⟩
    have hcard_sum : A.card + B.card = (G.neighborSet v).ncard := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, ← Set.ncard_eq_toFinset_card']
    have hB_ge4 : 4 ≤ B.card := by dsimp only [B]; rwa [← Set.ncard_eq_toFinset_card']
    have hout_le : (∑ w : V, vertexToVertexCharge G T v w) ≤
        (((G.neighborSet v).ncard : ℚ) - 4) * (1 / 3) := by
      have hsupp : ∑ w : V, vertexToVertexCharge G T v w = ∑ w ∈ A, vertexToVertexCharge G T v w :=
        (Finset.sum_subset (Finset.subset_univ A) fun w _ hwA ↦ vertexToVertexCharge_eq_zero
          fun ⟨hadj, _, hwT, hw3⟩ ↦ hwA (Set.mem_toFinset.mpr
            ⟨hadj, (mem_levelOneSet_iff G T w).mpr ⟨hwT, by omega⟩⟩)).symm
      have hA_rat : (A.card : ℚ) ≤ ((G.neighborSet v).ncard : ℚ) - 4 := by
        have h1 : (A.card : ℚ) ≤ (((G.neighborSet v).ncard - 4 : ℕ) : ℚ) := by
          exact_mod_cast (show A.card ≤ (G.neighborSet v).ncard - 4 by omega)
        rwa [Nat.cast_sub hdeg4] at h1
      calc ∑ w : V, vertexToVertexCharge G T v w
          = ∑ w ∈ A, vertexToVertexCharge G T v w := hsupp
        _ ≤ ∑ _w ∈ A, (1 / 3 : ℚ) :=
            Finset.sum_le_sum fun w _ ↦ vertexToVertexCharge_le_one_third G T v w
        _ = (A.card : ℚ) * (1 / 3) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((G.neighborSet v).ncard : ℚ) - 4) * (1 / 3) :=
            mul_le_mul_of_nonneg_right hA_rat (by norm_num)
    have hd4 : (4 : ℚ) ≤ ((G.neighborSet v).ncard : ℚ) := by exact_mod_cast hdeg4
    rw [finalVertexCharge_apply, initialVertexCharge_apply]; linarith

end NonBoundaryChargeBounds

section OuterSevenFaceBase

variable {V : Type*}

/-- The `k`-th forward boundary dart `(R.facePerm ^ k) d₀` along a face starting at `d₀`. -/
abbrev sevenFaceDart {G : SimpleGraph V} (R : G.RotationScheme) (d₀ : G.Dart) (k : ℕ) : G.Dart :=
  (R.facePerm ^ k) d₀

/-- Reversal of `sevenFaceDart R d₀ k`, traversing the opposite side of the `k`-th boundary edge. -/
abbrev sevenFaceBackDart {G : SimpleGraph V} (R : G.RotationScheme) (d₀ : G.Dart)
    (k : ℕ) : G.Dart :=
  (sevenFaceDart R d₀ k).symm

/-- The `k`-th boundary vertex `((R.facePerm ^ k) d₀).fst` along a face starting at `d₀`. -/
abbrev sevenFaceVertex {G : SimpleGraph V} (R : G.RotationScheme) (d₀ : G.Dart) (k : ℕ) : V :=
  (sevenFaceDart R d₀ k).fst

/-- Periodicity mod `7` of `sevenFaceDart` on a `7`-face. -/
theorem sevenFaceDart_eq_of_mod_eq [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {a b : ℕ} (h : a % 7 = b % 7) :
    sevenFaceDart R d₀ a = sevenFaceDart R d₀ b := by
  have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
  have ha := R.pow_facePerm_mod_faceLen hfin a
  have hb := R.pow_facePerm_mod_faceLen hfin b
  rw [hd0] at ha hb
  exact ha.symm.trans ((congrArg (fun m ↦ (R.facePerm ^ m) d₀) h).trans hb)

/-- Periodicity mod `7` of `sevenFaceVertex` on a `7`-face. -/
theorem sevenFaceVertex_eq_of_mod_eq [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {a b : ℕ} (h : a % 7 = b % 7) :
    sevenFaceVertex R d₀ a = sevenFaceVertex R d₀ b :=
  congrArg (fun d : G.Dart ↦ d.fst) (sevenFaceDart_eq_of_mod_eq R hd0 h)

/-- Head endpoint of `sevenFaceDart R d₀ k` is `sevenFaceVertex R d₀ (k + 1)`. -/
theorem sevenFaceDart_snd {G : SimpleGraph V} (R : G.RotationScheme) (d₀ : G.Dart) (k : ℕ) :
    (sevenFaceDart R d₀ k).snd = sevenFaceVertex R d₀ (k + 1) := by
  rw [← R.fst_facePerm (sevenFaceDart R d₀ k)]
  simp [sevenFaceVertex, sevenFaceDart, pow_succ', Equiv.Perm.mul_apply]

/-- Tail endpoint of `sevenFaceBackDart R d₀ k` is `sevenFaceVertex R d₀ (k + 1)`. -/
theorem sevenFaceBackDart_fst {G : SimpleGraph V} (R : G.RotationScheme) (d₀ : G.Dart) (k : ℕ) :
    (sevenFaceBackDart R d₀ k).fst = sevenFaceVertex R d₀ (k + 1) :=
  sevenFaceDart_snd R d₀ k

/-- Consecutive vertices along `sevenFaceVertex` are adjacent in `G`. -/
theorem sevenFaceVertex_adj_succ {G : SimpleGraph V} (R : G.RotationScheme) (d₀ : G.Dart) (k : ℕ) :
    G.Adj (sevenFaceVertex R d₀ k) (sevenFaceVertex R d₀ (k + 1)) := by
  rw [← sevenFaceDart_snd R d₀ k]; exact (sevenFaceDart R d₀ k).adj

private lemma getElem_faceWalk_seven {G : SimpleGraph V} (R : G.RotationScheme)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {i : ℕ} (hi : i < 7) :
    (R.faceWalk d₀)[i]'(by rw [R.length_faceWalk, hd0]; exact hi) = sevenFaceVertex R d₀ i :=
  R.getElem_faceWalk d₀ (by rw [R.length_faceWalk, hd0]; exact hi)

/-- On a `7`-face of a `3`-cycle-free plane graph with minimum degree at least `2`, two boundary
indices yield the same vertex iff they are congruent modulo `7`. -/
theorem sevenFaceVertex_inj_iff [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {a b : ℕ} :
    sevenFaceVertex R d₀ a = sevenFaceVertex R d₀ b ↔ a % 7 = b % 7 := by
  refine ⟨fun heq ↦ ?_, sevenFaceVertex_eq_of_mod_eq R hd0⟩
  have hnd := faceWalk_nodup_of_faceLength_eq_seven R hmin h3 d₀ hd0
  have ha : a % 7 < 7 := Nat.mod_lt a (by omega)
  have hb : b % 7 < 7 := Nat.mod_lt b (by omega)
  have h1 : (R.faceWalk d₀)[a % 7]'(by rw [R.length_faceWalk, hd0]; exact ha) =
      (R.faceWalk d₀)[b % 7]'(by rw [R.length_faceWalk, hd0]; exact hb) := by
    rw [getElem_faceWalk_seven R hd0 ha, getElem_faceWalk_seven R hd0 hb,
      sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod a 7),
      sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod b 7)]
    exact heq
  exact hnd.getElem_inj_iff.mp h1

/-- Membership in `faceVertexSet R ⟦d₀⟧` for a `7`-face in terms of `sevenFaceVertex`. -/
theorem mem_faceVertexSet_seven_iff [Finite V] {G : SimpleGraph V} (R : G.RotationScheme)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) (v : V) :
    v ∈ faceVertexSet R ⟦d₀⟧ ↔ ∃ i < 7, v = sevenFaceVertex R d₀ i := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  rw [mem_faceVertexSet_iff]
  refine ⟨?_, fun ⟨i, _, hv⟩ ↦ hv ▸ ⟨sevenFaceDart R d₀ i,
    (Quotient.sound (⟨(i : ℤ), by rw [zpow_natCast]⟩ :
      R.facePerm.SameCycle d₀ (sevenFaceDart R d₀ i))).symm, rfl⟩⟩
  rintro ⟨d, hd, rfl⟩
  have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
  obtain ⟨n, hn⟩ := (Quotient.exact hd).symm.exists_nat_pow_eq
  refine ⟨n % 7, Nat.mod_lt n (by omega), ?_⟩
  have hm := R.pow_facePerm_mod_faceLen hfin n
  rw [hd0] at hm
  exact congrArg (fun x : G.Dart ↦ x.fst) (hn.symm.trans hm.symm)

/-- Membership in `R.faceWalk d₀` for a `7`-face in terms of `sevenFaceVertex`. -/
theorem mem_faceWalk_seven_iff {G : SimpleGraph V} (R : G.RotationScheme)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) (v : V) :
    v ∈ R.faceWalk d₀ ↔ ∃ i < 7, v = sevenFaceVertex R d₀ i := by
  refine ⟨fun hv ↦ ?_,
    fun ⟨i, hi7, hv⟩ ↦ hv ▸ getElem_faceWalk_seven R hd0 hi7 ▸ List.getElem_mem _⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hi7 : i < 7 := by rwa [R.length_faceWalk, hd0] at hi
  exact ⟨i, hi7, getElem_faceWalk_seven R hd0 hi7⟩

/-- Chordlessness of a `7`-face in a short-odd-cycle-free graph with minimum degree at least `2`. -/
theorem sevenFace_adj_iff [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (hodd : NoShortOddCycles G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {a b : ℕ} :
    G.Adj (sevenFaceVertex R d₀ a) (sevenFaceVertex R d₀ b) ↔
      (a + 1) % 7 = b % 7 ∨ (b + 1) % 7 = a % 7 := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim
    (fun h1 ↦ sevenFaceVertex_eq_of_mod_eq R hd0 h1 ▸ sevenFaceVertex_adj_succ R d₀ a)
    (fun h2 ↦ sevenFaceVertex_eq_of_mod_eq R hd0 h2 ▸ (sevenFaceVertex_adj_succ R d₀ b).symm)⟩
  have hcl := R.isClosedSeqWalk_faceWalk (R.hasFiniteFace_of_finite d₀)
  have hnd := faceWalk_nodup_of_faceLength_eq_seven R hmin ((noShortOddCycles_iff G).mp hodd).1
    d₀ hd0
  have hlen : (R.faceWalk d₀).length = 7 := (R.length_faceWalk d₀).trans hd0
  have ha7 : a % 7 < 7 := Nat.mod_lt a (by omega)
  have hb7 : b % 7 < 7 := Nat.mod_lt b (by omega)
  have ha_eq : sevenFaceVertex R d₀ a = (R.faceWalk d₀)[a % 7]'(hlen ▸ ha7) :=
    (sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod a 7).symm).trans
      (getElem_faceWalk_seven R hd0 ha7).symm
  have hb_eq : sevenFaceVertex R d₀ b = (R.faceWalk d₀)[b % 7]'(hlen ▸ hb7) :=
    (sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod b 7).symm).trans
      (getElem_faceWalk_seven R hd0 hb7).symm
  rw [ha_eq, hb_eq] at hadj
  have hmem := sevenCycle_no_chord_of_noShortOddCycles hodd hcl hnd hlen
    (List.getElem_mem _) (List.getElem_mem _) hadj
  rw [mem_cycleEdgeSet_getElem_iff hnd (by omega) (hlen ▸ ha7) (hlen ▸ hb7), hlen] at hmem
  exact hmem.imp
    (fun h1 ↦ by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1; exact h1)
    (fun h2 ↦ by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h2; exact h2)

/-- Facial step of `sevenFaceBackDart` across a degree-`2` vertex on a `7`-face. -/
theorem facePerm_sevenFaceBackDart_of_deg2 [Finite V] [Nonempty V] {G : SimpleGraph V}
    (R : G.RotationScheme) (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {k : ℕ}
    (hdeg2 : (G.neighborSet (sevenFaceVertex R d₀ (k + 1))).ncard = 2) :
    R.facePerm (sevenFaceBackDart R d₀ (k + 1)) = sevenFaceBackDart R d₀ k := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  change R.rot (sevenFaceDart R d₀ (k + 1)) = sevenFaceBackDart R d₀ k
  have hne_nb : sevenFaceVertex R d₀ (k + 2) ≠ sevenFaceVertex R d₀ k := fun h ↦ by
    have hm := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp h; omega
  have hsub : ({sevenFaceVertex R d₀ (k + 2), sevenFaceVertex R d₀ k} : Set V) ⊆
      G.neighborSet (sevenFaceVertex R d₀ (k + 1)) := by
    rintro u (rfl | rfl)
    · exact sevenFaceVertex_adj_succ R d₀ (k + 1)
    · exact (sevenFaceVertex_adj_succ R d₀ k).symm
  have hnb_eq : G.neighborSet (sevenFaceVertex R d₀ (k + 1)) =
      {sevenFaceVertex R d₀ (k + 2), sevenFaceVertex R d₀ k} :=
    (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne_nb]; omega)).symm
  have hrot_fst : (R.rot (sevenFaceDart R d₀ (k + 1))).fst = sevenFaceVertex R d₀ (k + 1) :=
    R.fst_rot _
  have hrot_mem : (R.rot (sevenFaceDart R d₀ (k + 1))).snd ∈
      ({sevenFaceVertex R d₀ (k + 2), sevenFaceVertex R d₀ k} : Set V) :=
    hnb_eq ▸ (hrot_fst ▸ (R.rot (sevenFaceDart R d₀ (k + 1))).adj)
  rcases hrot_mem with hs1 | hs2
  · exfalso
    have hfix : R.rot (sevenFaceDart R d₀ (k + 1)) = sevenFaceDart R d₀ (k + 1) :=
      Dart.ext _ _ (Prod.ext hrot_fst (hs1.trans (sevenFaceDart_snd R d₀ (k + 1)).symm))
    obtain ⟨m, hm⟩ := (R.sameCycle_of_fst_eq (d₁ := sevenFaceDart R d₀ (k + 1))
      (d₂ := sevenFaceBackDart R d₀ k) (sevenFaceBackDart_fst R d₀ k).symm).exists_nat_pow_eq
    have hpow : ∀ t : ℕ, (R.rot ^ t) (sevenFaceDart R d₀ (k + 1)) =
        sevenFaceDart R d₀ (k + 1) := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
    rw [hpow m] at hm
    exact hne_nb ((sevenFaceDart_snd R d₀ (k + 1)).symm.trans (congrArg (fun d ↦ d.snd) hm))
  · exact Dart.ext _ _ (Prod.ext (hrot_fst.trans (sevenFaceBackDart_fst R d₀ k).symm) hs2)

private lemma sevenFaceBackDart_face_ne [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) (k : ℕ) :
    (⟦sevenFaceBackDart R d₀ k⟧ : Face R) ≠ ⟦d₀⟧ := by
  intro heq
  let d := sevenFaceDart R d₀ k
  have hsc_d : R.facePerm.SameCycle d₀ d := ⟨(k : ℤ), by rw [zpow_natCast]⟩
  have hd_f0 : (⟦d⟧ : Face R) = ⟦d₀⟧ := (Quotient.sound hsc_d).symm
  have hnot_reach := ((hP.deleteEdgeDart d).2).mp (Quotient.exact (hd_f0.trans heq.symm))
  have hedge_d : d.edge = s(sevenFaceVertex R d₀ k, sevenFaceVertex R d₀ (k + 1)) := by
    change s(d.fst, d.snd) = _
    rw [show d.fst = sevenFaceVertex R d₀ k from rfl,
      show d.snd = sevenFaceVertex R d₀ (k + 1) from sevenFaceDart_snd R d₀ k]
  have hstep : ∀ t : ℕ, 1 ≤ t → t ≤ 6 → (G.deleteEdges {d.edge}).Reachable
      (sevenFaceVertex R d₀ (k + t)) (sevenFaceVertex R d₀ (k + t + 1)) := by
    intro t ht1 ht6
    refine Adj.reachable (deleteEdges_adj.mpr ⟨sevenFaceVertex_adj_succ R d₀ (k + t), ?_⟩)
    rw [Set.mem_singleton_iff, hedge_d, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
    · have hm := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp h1; omega
    · have hm1 := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp h1
      have hm2 := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp h2; omega
  have hr16 := (hstep 1 (by omega) (by omega)).trans <|
    (hstep 2 (by omega) (by omega)).trans <| (hstep 3 (by omega) (by omega)).trans <|
      (hstep 4 (by omega) (by omega)).trans <|
        (hstep 5 (by omega) (by omega)).trans (hstep 6 (by omega) (by omega))
  rw [sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.add_mod_right k 7)] at hr16
  exact hnot_reach (by simpa [d, sevenFaceVertex, sevenFaceDart_snd] using hr16.symm)

/-- A contiguous arc of `1 ≤ m ≤ 6` degree-`2` vertices on a `7`-face `⟦d₀⟧` lies on a second face
`f ≠ ⟦d₀⟧` of length at least `m + 1` (and at least `6` whenever `2 ≤ m`), together with both
adjacent boundary vertices on `⟦d₀⟧`. -/
theorem sevenFace_deg2_arc_props [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hP : IsPlanarMap R) (hmin : 2 ≤ minDeg G) (hodd : NoShortOddCycles G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) {s m : ℕ} (hm1 : 1 ≤ m) (hm6 : m ≤ 6)
    (hdeg : ∀ j < m, (G.neighborSet (sevenFaceVertex R d₀ (s + 1 + j))).ncard = 2) :
    (⟦sevenFaceBackDart R d₀ (s + m)⟧ : Face R) ≠ ⟦d₀⟧ ∧
      m + 1 ≤ faceLength R ⟦sevenFaceBackDart R d₀ (s + m)⟧ ∧
      (2 ≤ m → 6 ≤ faceLength R ⟦sevenFaceBackDart R d₀ (s + m)⟧) ∧
      (∀ t < m + 2,
        sevenFaceVertex R d₀ (s + t) ∈ faceVertexSet R ⟦sevenFaceBackDart R d₀ (s + m)⟧) := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have h3 : NoThreeCycle G := ((noShortOddCycles_iff G).mp hodd).1
  let d_st := sevenFaceBackDart R d₀ (s + m)
  let f : Face R := ⟦d_st⟧
  have hpow : ∀ r ≤ m, (R.facePerm ^ r) d_st = sevenFaceBackDart R d₀ (s + (m - r)) := by
    intro r hr; induction r with
    | zero => simp [d_st]
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hdeg_step :
          (G.neighborSet (sevenFaceVertex R d₀ ((s + (m - 1 - r)) + 1))).ncard = 2 := by
        rw [show (s + (m - 1 - r)) + 1 = s + 1 + (m - 1 - r) by omega]
        exact hdeg (m - 1 - r) (by omega)
      rw [show s + (m - r) = (s + (m - 1 - r)) + 1 by omega,
        facePerm_sevenFaceBackDart_of_deg2 R hmin h3 hd0 hdeg_step]
      congr 1; omega
  have hfin : R.HasFiniteFace d_st := R.hasFiniteFace_of_finite d_st
  have hL_pos : 0 < R.faceLen d_st := R.faceLen_pos hfin
  have hm1_le_L : m + 1 ≤ faceLength R f := by
    rw [show faceLength R f = R.faceLen d_st from faceLength_mk R d_st]
    by_contra hlt
    have heq := (hpow (R.faceLen d_st) (by omega)).symm.trans (R.pow_faceLen_facePerm hfin)
    have hmod := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp (congrArg (fun d ↦ d.snd) heq); omega
  have h6_of_2 : 2 ≤ m → 6 ≤ faceLength R f := by
    intro hm2
    rcases (faceLength_ne_five_of_noShortOddCycles R hmin hodd f).2 with hL4 | hL6
    · exfalso
      rw [show faceLength R f = R.faceLen d_st from faceLength_mk R d_st] at hL4 hm1_le_L
      rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
      · have hp2 : (R.facePerm ^ 2) d_st = sevenFaceBackDart R d₀ s := by simpa using hpow 2 le_rfl
        have hp3_fst : ((R.facePerm ^ 3) d_st).fst = sevenFaceVertex R d₀ s := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ', Equiv.Perm.mul_apply, hp2, R.fst_facePerm]
          rfl
        have hp4 : (R.facePerm ^ 4) d_st = d_st := hL4 ▸ R.pow_faceLen_facePerm hfin
        have ha : G.Adj ((R.facePerm ^ 3) d_st).fst ((R.facePerm ^ 4) d_st).fst := by
          rw [show ((R.facePerm ^ 4) d_st).fst = ((R.facePerm ^ 3) d_st).snd by
            rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ', Equiv.Perm.mul_apply]
            exact R.fst_facePerm _]
          exact ((R.facePerm ^ 3) d_st).adj
        rw [hp3_fst, hp4, show d_st.fst = sevenFaceVertex R d₀ (s + 3) from
          sevenFaceBackDart_fst R d₀ (s + 2)] at ha
        rcases (sevenFace_adj_iff R hmin hodd hd0).mp ha with h1 | h2 <;> omega
      · have hp3 : (R.facePerm ^ 3) d_st = sevenFaceBackDart R d₀ s := by simpa using hpow 3 le_rfl
        have hp4_fst : ((R.facePerm ^ 4) d_st).fst = sevenFaceVertex R d₀ s := by
          rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ', Equiv.Perm.mul_apply, hp3, R.fst_facePerm]
          rfl
        have hp4 : (R.facePerm ^ 4) d_st = d_st := hL4 ▸ R.pow_faceLen_facePerm hfin
        rw [hp4, show d_st.fst = sevenFaceVertex R d₀ (s + 4) from
          sevenFaceBackDart_fst R d₀ (s + 3)] at hp4_fst
        have hm := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp hp4_fst; omega
    · exact hL6
  refine ⟨sevenFaceBackDart_face_ne hP hmin h3 hd0 (s + m), hm1_le_L, h6_of_2, fun t ht ↦ ?_⟩
  rw [mem_faceVertexSet_iff]
  by_cases ht0 : t = 0
  · subst ht0
    have hsc : R.facePerm.SameCycle d_st ((R.facePerm ^ (m + 1)) d_st) :=
      ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    refine ⟨(R.facePerm ^ (m + 1)) d_st, (Quotient.sound hsc).symm, ?_⟩
    rw [pow_succ', Equiv.Perm.mul_apply, hpow m le_rfl, R.fst_facePerm]; simp
  · have hsc : R.facePerm.SameCycle d_st ((R.facePerm ^ (m + 1 - t)) d_st) :=
      ⟨((m + 1 - t : ℕ) : ℤ), by rw [zpow_natCast]⟩
    refine ⟨(R.facePerm ^ (m + 1 - t)) d_st, (Quotient.sound hsc).symm, ?_⟩
    rw [hpow (m + 1 - t) (by omega), sevenFaceBackDart_fst]; congr 1; omega

/-- When a `7`-face `⟦d₀⟧` of a connected `3`-cycle-free plane graph does not span all of `V`, at
least one vertex of `⟦d₀⟧` has degree different from `2`. -/
theorem exists_non_deg2_on_sevenFace [Finite V] [Nonempty V] {G : SimpleGraph V}
    {R : G.RotationScheme} (hconn : G.Connected) (hmin : 2 ≤ minDeg G) (h3 : NoThreeCycle G)
    {d₀ : G.Dart} (hd0 : R.faceLen d₀ = 7) (hssub : faceVertexSet R ⟦d₀⟧ ⊂ Set.univ) :
    ∃ k < 7, (G.neighborSet (sevenFaceVertex R d₀ k)).ncard ≠ 2 := by
  by_contra hall; push Not at hall
  have hclosed : ∀ x ∈ faceVertexSet R ⟦d₀⟧, ∀ y : V, G.Adj x y → y ∈ faceVertexSet R ⟦d₀⟧ := by
    intro x hx y hxy
    obtain ⟨i, hi7, rfl⟩ := (mem_faceVertexSet_seven_iff R hd0 x).mp hx
    have hdeg2 := hall i hi7
    have hne_nb : sevenFaceVertex R d₀ ((i + 6) % 7) ≠ sevenFaceVertex R d₀ ((i + 1) % 7) :=
      fun h ↦ by have hm := (sevenFaceVertex_inj_iff R hmin h3 hd0).mp h; omega
    have hsub : ({sevenFaceVertex R d₀ ((i + 6) % 7), sevenFaceVertex R d₀ ((i + 1) % 7)} : Set V) ⊆
        G.neighborSet (sevenFaceVertex R d₀ i) := by
      rintro u (rfl | rfl)
      · rw [sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod _ 7)]
        have ha := (sevenFaceVertex_adj_succ R d₀ (i + 6)).symm
        rwa [sevenFaceVertex_eq_of_mod_eq R hd0 (show (i + 6 + 1) % 7 = i % 7 by omega)] at ha
      · rw [sevenFaceVertex_eq_of_mod_eq R hd0 (Nat.mod_mod _ 7)]
        exact sevenFaceVertex_adj_succ R d₀ i
    have hnb_eq : G.neighborSet (sevenFaceVertex R d₀ i) =
        {sevenFaceVertex R d₀ ((i + 6) % 7), sevenFaceVertex R d₀ ((i + 1) % 7)} :=
      (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne_nb]; omega)).symm
    have hmem : y ∈ ({sevenFaceVertex R d₀ ((i + 6) % 7),
        sevenFaceVertex R d₀ ((i + 1) % 7)} : Set V) :=
      hnb_eq ▸ (mem_neighborSet G _ _).mpr hxy
    rcases hmem with rfl | rfl
    · exact (mem_faceVertexSet_seven_iff R hd0 _).mpr ⟨(i + 6) % 7, Nat.mod_lt _ (by omega), rfl⟩
    · exact (mem_faceVertexSet_seven_iff R hd0 _).mpr ⟨(i + 1) % 7, Nat.mod_lt _ (by omega), rfl⟩
  have hwalk_closed : ∀ {u z : V}, G.Walk u z →
      u ∈ faceVertexSet R ⟦d₀⟧ → z ∈ faceVertexSet R ⟦d₀⟧ := by
    intro u z p; induction p with
    | nil => exact id
    | cons hadj _ ih => exact fun hu ↦ ih (hclosed _ hu _ hadj)
  obtain ⟨z, -, hz_not⟩ := Set.exists_of_ssubset hssub
  obtain ⟨p⟩ := hconn.preconnected d₀.fst z
  exact hz_not (hwalk_closed p ((mem_faceVertexSet_iff R ⟦d₀⟧ _).mpr ⟨d₀, rfl, rfl⟩))

end OuterSevenFaceBase

end Papers.arxiv_2208_02228
