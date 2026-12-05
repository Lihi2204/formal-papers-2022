module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Blakeslee,
"On the Genus of Random Regular Graphs", arXiv:2210.15162 (v1),
https://arxiv.org/abs/2210.15162. Original paper copyright (c) 2022 Lucas Blakeslee,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Euler Genus-Ratio Identities and Face Double Counting

Deterministic topological graph theory for `arXiv:2210.15162v1` (Section 2):

1. **Face count and short-face count** (`Papers.arxiv_2210_15162.faceCount`,
   `Papers.arxiv_2210_15162.shortFaceCount`): total face count $F$ and count $c(m)$ of faces of
   degree at most $m$ for a permutation `ρ : Equiv.Perm G.Dart` on a finite simple graph `G`,
   built on `SimpleGraph.RotationFace` and `SimpleGraph.rotationFaceDegree`.
2. **Euler genus-ratio identities, bounds, and $2$-regular planarity**:
   connected regular-graph Euler ratios (`Papers.arxiv_2210_15162.euler_genus_ratio_eq`),
   unconditional lower bound for arbitrary (possibly disconnected) $d$-regular graphs
   (`Papers.arxiv_2210_15162.euler_genus_ratio_ge_of_isRegularOfDegree`), connected upper bound
   (`Papers.arxiv_2210_15162.graphGenus_div_le_of_connected`), and planarity of every finite
   $2$-regular simple graph
   (`Papers.arxiv_2210_15162.graphGenus_eq_zero_of_isRegularOfDegree_two`), expressed via
   `SimpleGraph.rotationGenus` and `SimpleGraph.graphGenus`.
3. **Face-length double counting**:
   $2E \ge c(m) + m(F - c(m)) = mF - (m - 1)c(m)$
   (`Papers.arxiv_2210_15162.two_mul_card_edges_ge_shortFaceCount_add`) and the resulting ratio
   bound $F / E \le 2 / m + (1 - 1 / m) c(m) / E$
   (`Papers.arxiv_2210_15162.faceCount_div_card_edges_le`).

## Main declarations

* `Papers.arxiv_2210_15162.faceCount`, `Papers.arxiv_2210_15162.faceCount_def`,
  `Papers.arxiv_2210_15162.faceCount_eq_card`, `Papers.arxiv_2210_15162.shortFaceCount`,
  `Papers.arxiv_2210_15162.shortFaceCount_def`,
  `Papers.arxiv_2210_15162.shortFaceCount_eq_card_filter`,
  `Papers.arxiv_2210_15162.shortFaceCount_zero`,
  `Papers.arxiv_2210_15162.shortFaceCount_le_faceCount`,
  `Papers.arxiv_2210_15162.faceCount_pos`.
* `Papers.arxiv_2210_15162.euler_genus_ratio_eq`,
  `Papers.arxiv_2210_15162.euler_genus_ratio_ge_of_isRegularOfDegree`,
  `Papers.arxiv_2210_15162.graphGenus_div_le_of_connected`,
  `Papers.arxiv_2210_15162.graphGenus_eq_zero_of_isRegularOfDegree_two`.
* `Papers.arxiv_2210_15162.two_mul_card_edges_ge_shortFaceCount_add`,
  `Papers.arxiv_2210_15162.faceCount_div_card_edges_le`.

## Source correspondence

* `arXiv:2210.15162v1`, Section 2:
  * Face count $F$ and short-face count $c(m)$ -> `Papers.arxiv_2210_15162.faceCount`,
    `Papers.arxiv_2210_15162.shortFaceCount`,
    `Papers.arxiv_2210_15162.shortFaceCount_le_faceCount`,
    `Papers.arxiv_2210_15162.faceCount_pos`
  * `\label{eq:one}` and genus bounds -> `Papers.arxiv_2210_15162.euler_genus_ratio_eq`,
    `Papers.arxiv_2210_15162.euler_genus_ratio_ge_of_isRegularOfDegree`,
    `Papers.arxiv_2210_15162.graphGenus_div_le_of_connected`,
    `Papers.arxiv_2210_15162.graphGenus_eq_zero_of_isRegularOfDegree_two`
  * Face-degree handshaking bounds $2E \ge c(m) + m(F - c(m))$ and
    $F / E \le 2 / m + (1 - 1 / m) c(m) / E$ ->
    `Papers.arxiv_2210_15162.two_mul_card_edges_ge_shortFaceCount_add`,
    `Papers.arxiv_2210_15162.faceCount_div_card_edges_le`

## Formalization Notes

* Section 2 (proof of `\label{thm:two}`) invokes Euler's connected formula $V - E + F = 2 - 2g$
  on a general $d$-regular graph without explicitly restricting to connected graphs. For possibly
  disconnected $d$-regular graphs ($d \ge 2$), each connected component contributes $+2$ to
  $2c - 2g$, so the genus-ratio formula holds as a lower bound
  (`Papers.arxiv_2210_15162.euler_genus_ratio_ge_of_isRegularOfDegree`) and as an equality when
  connected (`Papers.arxiv_2210_15162.euler_genus_ratio_eq`).
-/

public section

namespace Papers.arxiv_2210_15162

open SimpleGraph Equiv Equiv.Perm MulAction TauCeti

/-! ### 1. Face Count and Short-Face Count ($F$ and $c(m)$) -/

section FaceCounts

private lemma rotationFaceDegree_eq_natCard {V : Type*} (G : SimpleGraph V) (ρ : Perm G.Dart)
    [Fintype G.Dart] [DecidableEq G.Dart] (f : RotationFace G ρ) :
    rotationFaceDegree G ρ f = Nat.card {d : G.Dart // rotationFaceOf G ρ d = f} := by
  rw [rotationFaceDegree_def, rotationFaceDarts_def, ← Fintype.card_subtype,
    Nat.card_eq_fintype_card]

/-- The number of faces $F$ of a permutation `ρ : Equiv.Perm G.Dart` on a simple graph `G`. -/
noncomputable def faceCount {V : Type*} (G : SimpleGraph V) (ρ : Perm G.Dart) : ℕ :=
  Nat.card (RotationFace G ρ)

/-- Definitional expansion of `Papers.arxiv_2210_15162.faceCount`. -/
lemma faceCount_def {V : Type*} (G : SimpleGraph V) (ρ : Perm G.Dart) :
    faceCount G ρ = Nat.card (RotationFace G ρ) := by rfl

/-- When `G.Dart` carries `Fintype` and `DecidableEq`, `Papers.arxiv_2210_15162.faceCount G ρ`
coincides with `Fintype.card (SimpleGraph.RotationFace G ρ)`. -/
theorem faceCount_eq_card {V : Type*} (G : SimpleGraph V) (ρ : Perm G.Dart)
    [Fintype G.Dart] [DecidableEq G.Dart] :
    faceCount G ρ = Fintype.card (RotationFace G ρ) := by
  rw [faceCount_def, Nat.card_eq_fintype_card]

/-- The number $c(m)$ of faces of `ρ` whose facial boundary walk has length at most `m`. -/
noncomputable def shortFaceCount {V : Type*} [Finite V] (G : SimpleGraph V)
    (ρ : Perm G.Dart) (m : ℕ) : ℕ :=
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : DecidableEq G.Dart := Classical.decEq G.Dart
  Nat.card {f : RotationFace G ρ | rotationFaceDegree G ρ f ≤ m}

/-- Expansion of `Papers.arxiv_2210_15162.shortFaceCount` as the cardinality of
`{f : SimpleGraph.RotationFace G ρ | SimpleGraph.rotationFaceDegree G ρ f ≤ m}`. -/
lemma shortFaceCount_def {V : Type*} [Finite V] (G : SimpleGraph V) (ρ : Perm G.Dart)
    [Fintype G.Dart] [DecidableEq G.Dart] (m : ℕ) :
    shortFaceCount G ρ m = Nat.card {f : RotationFace G ρ | rotationFaceDegree G ρ f ≤ m} := by
  unfold shortFaceCount
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f ↦ ?_)
  simp only [Set.mem_ofPred_eq]
  rw [rotationFaceDegree_eq_natCard, rotationFaceDegree_eq_natCard]

/-- Finset filter characterization of `Papers.arxiv_2210_15162.shortFaceCount`. -/
theorem shortFaceCount_eq_card_filter {V : Type*} [Finite V] (G : SimpleGraph V) (ρ : Perm G.Dart)
    [Fintype G.Dart] [DecidableEq G.Dart] (m : ℕ) :
    shortFaceCount G ρ m =
      (Finset.univ.filter (fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f ≤ m)).card := by
  rw [shortFaceCount_def, Nat.card_eq_fintype_card]
  exact Fintype.card_of_finset' _ fun _ ↦ by simp

@[simp, grind =]
theorem shortFaceCount_zero {V : Type*} [Finite V] (G : SimpleGraph V) (ρ : Perm G.Dart) :
    shortFaceCount G ρ 0 = 0 := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  rw [shortFaceCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _
  have hpos := rotationFaceDegree_pos G ρ f
  omega

/-- The number of faces of length at most `m` never exceeds the total number of faces. -/
theorem shortFaceCount_le_faceCount {V : Type*} [Finite V] (G : SimpleGraph V) (ρ : Perm G.Dart)
    (m : ℕ) : shortFaceCount G ρ m ≤ faceCount G ρ := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  rw [shortFaceCount_eq_card_filter, faceCount_eq_card]
  exact Finset.card_le_univ _

/-- Any graph with at least one dart has at least one face under every dart permutation `ρ`. -/
theorem faceCount_pos {V : Type*} [Finite V] {G : SimpleGraph V} (ρ : Perm G.Dart)
    (hd : Nonempty G.Dart) : 0 < faceCount G ρ := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  obtain ⟨d₀⟩ := hd
  have _ : Nonempty (RotationFace G ρ) := ⟨rotationFaceOf G ρ d₀⟩
  rw [faceCount_eq_card]
  exact Fintype.card_pos

end FaceCounts

/-! ### 2. Euler Genus-Ratio Identities, Bounds, and $2$-Regular Planarity -/

section EulerRatio

private lemma two_mul_card_edges_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    2 * G.edgeFinset.card = d * Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ v : V, G.degree v = Fintype.card V * d := by
    simp [hreg.degree_eq]
  rw [hconst, mul_comm] at hsum
  exact hsum.symm

private lemma exists_dart_fst_of_degree_pos {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hv : 0 < G.degree v) :
    ∃ d : G.Dart, d.fst = v := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hv
  exact ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, rfl⟩

private lemma orbitCount_rotation_eq_card_verts {V : Type*} [Fintype V] {G : SimpleGraph V}
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hsurj : Function.Surjective (fun d : G.Dart ↦ d.fst)) :
    orbitCount ρ = Fintype.card V := by
  let φ : Quotient (SameCycle.setoid ρ) → V :=
    Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ h ↦ (hρ d₁ d₂).mp h
  have hbij : Function.Bijective φ :=
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦
        Quotient.sound ((hρ d₁ d₂).mpr h)) h,
     fun v ↦ let ⟨d, hd⟩ := hsurj v; ⟨Quotient.mk _ d, hd⟩⟩
  rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]

private lemma orbitCount_symm_mul_eq_faceCount {V : Type*} [Finite V] (G : SimpleGraph V)
    (ρ : Perm G.Dart) :
    orbitCount (dartSymmPerm G * ρ) = faceCount G ρ := by
  let ψ : Quotient (SameCycle.setoid (rotationFacePerm G ρ)) → RotationFace G ρ :=
    Quotient.lift (rotationFaceOf G ρ) fun d₁ d₂ h ↦ (rotationFaceOf_eq_iff G ρ).mpr h
  have hbij : Function.Bijective ψ :=
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦
        Quotient.sound ((rotationFaceOf_eq_iff G ρ).mp h)) h,
     fun f ↦ let ⟨d, hd⟩ := rotationFaceOf_surjective G ρ f; ⟨Quotient.mk _ d, hd⟩⟩
  rw [← orbitCount_rotationFacePerm G ρ, orbitCount_def, faceCount_def,
    Nat.card_congr (Equiv.ofBijective ψ hbij)]

private lemma involutionEdgeCount_dartSymmPerm_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [inst : Fintype G.Dart] :
    involutionEdgeCount (dartSymmPerm G) = G.edgeFinset.card := by
  classical
  have h1 := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm G)
  have h2 : @Fintype.card G.Dart inst = 2 * G.edgeFinset.card := by
    convert dart_card_eq_twice_card_edges G
  omega

/-- **Connected Regular-Graph Euler Genus-Ratio Identities**: for a connected nonempty finite
$d$-regular simple graph ($d \ge 1$) equipped with a graph rotation system `ρ`, twice the edge
count is $d |V|$ and the genus-to-vertex ratio $\alpha = g / |V|$ satisfies
$$\frac{g}{|V|} = \frac{d - 2}{4} + \frac{1}{|V|} - \frac{F}{2 |V|}
  = \frac{d - 2}{4} + \frac{1}{|V|} - \frac{d}{4} \cdot \frac{F}{|E|}.$$ -/
theorem euler_genus_ratio_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {ρ : Perm G.Dart} (hconn : G.Connected) (hne : Nonempty V) (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hρ : IsGraphRotation G ρ) :
    2 * G.edgeFinset.card = d * Fintype.card V ∧
    (rotationGenus G ρ : ℝ) / (Fintype.card V : ℝ) =
      ((d : ℝ) - 2) / 4 + 1 / (Fintype.card V : ℝ) -
        (faceCount G ρ : ℝ) / (2 * (Fintype.card V : ℝ)) ∧
    (rotationGenus G ρ : ℝ) / (Fintype.card V : ℝ) =
      ((d : ℝ) - 2) / 4 + 1 / (Fintype.card V : ℝ) -
        ((d : ℝ) / 4) * ((faceCount G ρ : ℝ) / (G.edgeFinset.card : ℝ)) := by
  classical
  have h2E := two_mul_card_edges_of_isRegularOfDegree hreg
  obtain ⟨v₀⟩ := hne
  obtain ⟨d₀, -⟩ := exists_dart_fst_of_degree_pos (G := G) (v := v₀) (by rw [hreg v₀]; omega)
  have hd_ne : Nonempty G.Dart := ⟨d₀⟩
  have heuler := euler_formula_of_isGraphRotation hconn hd_ne hρ
  rw [← faceCount_eq_card G ρ] at heuler
  have heulerR : (Fintype.card V : ℝ) - G.edgeFinset.card + faceCount G ρ =
      2 - 2 * (rotationGenus G ρ : ℝ) := by exact_mod_cast heuler
  have h2ER : 2 * (G.edgeFinset.card : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast h2E
  have hn_pos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hE_pos : (0 : ℝ) < G.edgeFinset.card := by
    have hdart_pos : 0 < Fintype.card G.Dart := Fintype.card_pos_iff.mpr hd_ne
    rw [dart_card_eq_twice_card_edges] at hdart_pos
    exact_mod_cast (by omega : 0 < G.edgeFinset.card)
  have eq1 : (rotationGenus G ρ : ℝ) / (Fintype.card V : ℝ) =
      ((d : ℝ) - 2) / 4 + 1 / (Fintype.card V : ℝ) -
        (faceCount G ρ : ℝ) / (2 * (Fintype.card V : ℝ)) := by
    field_simp
    linarith
  have hmid : ((d : ℝ) / 4) * ((faceCount G ρ : ℝ) / (G.edgeFinset.card : ℝ)) =
      (faceCount G ρ : ℝ) / (2 * (Fintype.card V : ℝ)) := by
    field_simp
    nlinarith
  exact ⟨h2E, eq1, by rw [eq1, hmid]⟩

/-- **Unconditional Regular-Graph Euler Genus-Ratio Lower Bound**: on any nonempty finite
$d$-regular simple graph ($d \ge 2$, not assumed connected) and any graph rotation system `ρ`,
$$\frac{d - 2}{4} + \frac{1}{|V|} - \frac{d}{4} \cdot \frac{F}{|E|} \le \frac{g}{|V|}.$$ -/
theorem euler_genus_ratio_ge_of_isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {ρ : Perm G.Dart} (hne : Nonempty V) (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hρ : IsGraphRotation G ρ) :
    ((d : ℝ) - 2) / 4 + 1 / (Fintype.card V : ℝ) -
        ((d : ℝ) / 4) * ((faceCount G ρ : ℝ) / (G.edgeFinset.card : ℝ)) ≤
      (rotationGenus G ρ : ℝ) / (Fintype.card V : ℝ) := by
  classical
  have hsurj : Function.Surjective (fun d : G.Dart ↦ d.fst) := fun v ↦
    exists_dart_fst_of_degree_pos (by rw [hreg v]; omega)
  obtain ⟨v₀⟩ := hne
  obtain ⟨d₀, -⟩ := hsurj v₀
  have hcomp_pos :
      1 ≤ Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) := by
    have _ : Finite (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) :=
      Finite.of_surjective Quotient.mk'' (fun q ↦ Quotient.inductionOn' q fun x ↦ ⟨x, rfl⟩)
    have _ : Nonempty (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) :=
      ⟨Quotient.mk'' d₀⟩
    exact Nat.card_pos
  have htwo := two_mul_rotationGenus G ρ
  rw [dartEulerChar_def, orbitCount_rotation_eq_card_verts hρ hsurj,
    orbitCount_symm_mul_eq_faceCount G ρ, involutionEdgeCount_dartSymmPerm_eq G] at htwo
  have heuler_le : 2 - (Fintype.card V : ℤ) + G.edgeFinset.card - faceCount G ρ ≤
      2 * (rotationGenus G ρ : ℤ) := by omega
  have heulerR : 2 - (Fintype.card V : ℝ) + G.edgeFinset.card - faceCount G ρ ≤
      2 * (rotationGenus G ρ : ℝ) := by exact_mod_cast heuler_le
  have h2E := two_mul_card_edges_of_isRegularOfDegree hreg
  have h2ER : 2 * (G.edgeFinset.card : ℝ) = (d : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast h2E
  have hn_pos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hE_pos : (0 : ℝ) < G.edgeFinset.card := by
    have hdart_pos : 0 < Fintype.card G.Dart := Fintype.card_pos_iff.mpr ⟨d₀⟩
    rw [dart_card_eq_twice_card_edges] at hdart_pos
    exact_mod_cast (by omega : 0 < G.edgeFinset.card)
  have hmid : ((d : ℝ) / 4) * ((faceCount G ρ : ℝ) / (G.edgeFinset.card : ℝ)) =
      (faceCount G ρ : ℝ) / (2 * (Fintype.card V : ℝ)) := by
    field_simp
    nlinarith
  rw [hmid]
  rw [show ((d : ℝ) - 2) / 4 + 1 / (Fintype.card V : ℝ) -
      (faceCount G ρ : ℝ) / (2 * (Fintype.card V : ℝ)) =
      ((d : ℝ) * Fintype.card V - 2 * Fintype.card V + 4 - 2 * faceCount G ρ) /
        (4 * Fintype.card V) by field_simp; ring]
  rw [div_le_iff₀ (by positivity)]
  have hmul : ((rotationGenus G ρ : ℝ) / (Fintype.card V : ℝ)) * (4 * (Fintype.card V : ℝ)) =
      4 * (rotationGenus G ρ : ℝ) := by field_simp
  linarith

/-- **Connected Regular-Graph Genus Upper Bound**: every connected finite $d$-regular simple graph
($d \ge 2$) satisfies
$$\frac{\gamma(G)}{|V|} \le \frac{d - 2}{4} + \frac{1}{2 |V|}.$$ -/
theorem graphGenus_div_le_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hconn : G.Connected) (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    (G.graphGenus : ℝ) / (Fintype.card V : ℝ) ≤
      ((d : ℝ) - 2) / 4 + 1 / (2 * (Fintype.card V : ℝ)) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨ρ, hρ⟩ := exists_isGraphRotation G
  obtain ⟨d₀, -⟩ := exists_dart_fst_of_degree_pos (G := G) (v := v₀) (by rw [hreg v₀]; omega)
  have hF_pos : (1 : ℝ) ≤ faceCount G ρ := by
    exact_mod_cast faceCount_pos ρ ⟨d₀⟩
  have hg_le : (G.graphGenus : ℝ) ≤ rotationGenus G ρ := by
    exact_mod_cast graphGenus_le_rotationGenus hρ
  have hn_pos : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v₀⟩
  have heq := (euler_genus_ratio_eq hconn ⟨v₀⟩ (by omega) hreg hρ).2.1
  have hstep1 : (G.graphGenus : ℝ) / (Fintype.card V : ℝ) ≤
      (rotationGenus G ρ : ℝ) / (Fintype.card V : ℝ) :=
    div_le_div_of_nonneg_right hg_le hn_pos.le
  have hstep2 : (1 : ℝ) / (2 * (Fintype.card V : ℝ)) ≤
      (faceCount G ρ : ℝ) / (2 * (Fintype.card V : ℝ)) :=
    div_le_div_of_nonneg_right hF_pos (by positivity)
  have hhalf : 1 / (Fintype.card V : ℝ) - 1 / (2 * (Fintype.card V : ℝ)) =
      1 / (2 * (Fintype.card V : ℝ)) := by
    field_simp
    ring
  linarith

/-- Every finite $2$-regular simple graph is planar (`G.graphGenus = 0`). -/
theorem graphGenus_eq_zero_of_isRegularOfDegree_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 2) :
    G.graphGenus = 0 := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_isGraphRotation G
  refine Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus hρ).trans ?_)
  have hminP : ∀ d : G.Dart, Function.minimalPeriod ρ d = 2 := fun d ↦ by
    rw [← degree_eq_minimalPeriod_of_isGraphRotation hρ d rfl, hreg d.fst]
  have hρ_inv : ∀ d : G.Dart, ρ (ρ d) = d := fun d ↦ by
    have h := Function.iterate_minimalPeriod (f := ρ) (x := d)
    rw [hminP d] at h
    exact h
  have hρ_ne : ∀ d : G.Dart, ρ d ≠ d := fun d hd ↦ by
    have hall : ∀ e : G.Dart, e.fst = d.fst → e = d := fun e he ↦ by
      obtain ⟨k, hk⟩ := (hρ d e).mpr he.symm
      have hpow : ∀ m : ℤ, (ρ ^ m) d = d := fun m ↦
        Int.induction_on m rfl
          (fun n ih ↦ by rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, ih, hd])
          (fun n ih ↦ by
            have hinv : ρ⁻¹ d = d := ρ.injective (by simp [hd])
            rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one,
              Perm.mul_apply, ih, hinv])
      exact (hk.symm.trans (hpow k))
    have hsub : Subsingleton (G.neighborSet d.fst) :=
      ⟨fun a b ↦ Subtype.ext (congrArg (fun x : G.Dart ↦ x.snd)
        ((hall ⟨(d.fst, a.1), a.2⟩ rfl).trans (hall ⟨(d.fst, b.1), b.2⟩ rfl).symm))⟩
    have hle : G.degree d.fst ≤ 1 := by
      rw [← card_neighborSet_eq_degree]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hdeg := hreg d.fst
    omega
  have hρ_eq_inv : ρ⁻¹ = ρ := inv_eq_iff_mul_eq_one.mpr (Equiv.ext hρ_inv)
  let φ := rotationFacePerm G ρ
  have hα_inv : ∀ d : G.Dart, dartSymmPerm G (dartSymmPerm G d) = d := involutive_dartSymmPerm G
  have hφ_apply : ∀ d : G.Dart, φ d = ρ (dartSymmPerm G d) := fun d ↦ by
    rw [show φ = rotationFacePerm G ρ from rfl, rotationFacePerm_def, hρ_eq_inv, Perm.mul_apply]
  have hφ_inv_apply : ∀ d : G.Dart, φ⁻¹ d = dartSymmPerm G (ρ d) := fun d ↦ by
    apply φ.injective
    have h1 : φ (φ⁻¹ d) = d := by simp
    rw [h1, hφ_apply, hα_inv, hρ_inv]
  have hα_φ_zpow : ∀ (m : ℤ) (d : G.Dart),
      dartSymmPerm G ((φ ^ m) d) = (φ ^ (-m - 1)) (ρ d) := by
    intro m
    refine Int.induction_on m ?_ ?_ ?_
    · intro d
      simp [hφ_inv_apply, hρ_inv]
    · intro n ih d
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply, hφ_apply]
      have h1 : -(1 + (n : ℤ)) - 1 = (-1 : ℤ) + (-(n : ℤ) - 1) := by ring
      rw [h1, zpow_add, zpow_neg_one, Perm.mul_apply, hφ_inv_apply, ← ih]
    · intro n ih d
      rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, Perm.mul_apply,
        hφ_inv_apply, hα_inv]
      have h2 : -((-1 : ℤ) + -(n : ℤ)) - 1 = (1 : ℤ) + (-(-(n : ℤ)) - 1) := by ring
      rw [h2, zpow_add, zpow_one, Perm.mul_apply, hφ_apply, ← ih, hα_inv]
  have hnot_sc : ∀ d : G.Dart, ¬ φ.SameCycle d (ρ d) := by
    rintro d ⟨k, hk⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · let y := dartSymmPerm G ((φ ^ (m - 1)) d)
      have hy1 : y = (φ ^ m) d := by
        rw [show y = dartSymmPerm G ((φ ^ (m - 1)) d) from rfl, hα_φ_zpow,
          show -(m - 1) - 1 = -m by ring, ← hk, ← Perm.mul_apply, ← zpow_add,
          show -m + (m + m) = m by ring]
      have hy2 : (φ ^ m) d = ρ y := by
        conv_lhs =>
          rw [show m = 1 + (m - 1) by ring, zpow_add, zpow_one, Perm.mul_apply, hφ_apply]
      exact hρ_ne y (hy1.trans hy2).symm
    · let x := (φ ^ m) d
      have hx : dartSymmPerm G x = x := by
        rw [show x = (φ ^ m) d from rfl, hα_φ_zpow, ← hk, ← Perm.mul_apply, ← zpow_add,
          show -m - 1 + (2 * m + 1) = m by ring]
      exact dartSymmPerm_ne G x hx
  have hρ_φ_zpow : ∀ (k : ℤ) (d : G.Dart), ρ ((φ ^ k) d) = (φ ^ (-k)) (ρ d) := fun k d ↦ by
    have h := congrArg ρ (hα_φ_zpow (k - 1) d)
    rw [← hφ_apply, show φ ((φ ^ (k - 1)) d) = (φ ^ k) d by
      conv_rhs => rw [show k = 1 + (k - 1) by ring, zpow_add, zpow_one, Perm.mul_apply],
      show -(k - 1) - 1 = -k by ring] at h
    have h2 := congrArg ρ h
    rwa [hρ_inv] at h2
  let H := Subgroup.closure ({ρ, dartSymmPerm G} : Set (Perm G.Dart))
  have hρ_mem : ρ ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hα_mem : dartSymmPerm G ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hφ_mem : φ ∈ H := by
    have h : φ = ρ * dartSymmPerm G := Equiv.ext hφ_apply
    rw [h]
    exact H.mul_mem hρ_mem hα_mem
  let R (x y : G.Dart) : Prop := φ.SameCycle x y ∨ φ.SameCycle (ρ x) y
  have hR_ρ_imp : ∀ x y : G.Dart, R x y → R x (ρ y) := by
    rintro x y (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact Or.inr ⟨-k, by rw [← hk, hρ_φ_zpow]⟩
    · exact Or.inl ⟨-k, by rw [← hk, hρ_φ_zpow, hρ_inv]⟩
  have hR_ρ_iff : ∀ x y : G.Dart, R x y ↔ R x (ρ y) := fun x y ↦
    ⟨hR_ρ_imp x y, fun h ↦ by simpa [hρ_inv] using hR_ρ_imp x (ρ y) h⟩
  have hR_α_imp : ∀ x y : G.Dart, R x y → R x (dartSymmPerm G y) := fun x y h ↦ by
    have hφy : R x (φ y) :=
      h.imp (fun h1 ↦ sameCycle_apply_right.mpr h1) (fun h2 ↦ sameCycle_apply_right.mpr h2)
    have h1 := hR_ρ_imp x (φ y) hφy
    rwa [hφ_apply, hρ_inv] at h1
  have hR_α_iff : ∀ x y : G.Dart, R x y ↔ R x (dartSymmPerm G y) := fun x y ↦
    ⟨hR_α_imp x y, fun h ↦ by simpa [hα_inv] using hR_α_imp x (dartSymmPerm G y) h⟩
  have hR_closure : ∀ g ∈ H, ∀ x y : G.Dart, R x y ↔ R x (g y) := fun g hg ↦ by
    refine Subgroup.closure_induction ?_ (fun _ _ ↦ Iff.rfl)
      (fun a b _ _ ha hb x y ↦ (hb x y).trans (ha x (b y)))
      (fun a _ ha x y ↦ by
        have h := ha x (a⁻¹ y)
        have h1 : a (a⁻¹ y) = y := by simp
        rw [h1] at h
        exact h.symm) hg
    rintro t (rfl | ht)
    · exact hR_ρ_iff
    · rw [Set.mem_singleton_iff.mp ht]
      exact hR_α_iff
  have horb_iff : ∀ x y : G.Dart, orbitRel H G.Dart x y ↔ R y x := fun x y ↦ by
    constructor
    · intro horb
      obtain ⟨⟨g, hg⟩, hgy⟩ := horb
      have hgy' : g y = x := hgy
      rw [← hgy']
      exact (hR_closure g hg y y).mp (Or.inl (SameCycle.refl φ y))
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · exact ⟨⟨φ ^ k, zpow_mem hφ_mem k⟩, hk⟩
      · exact ⟨⟨φ ^ k * ρ, H.mul_mem (zpow_mem hφ_mem k) hρ_mem⟩, by simp [Perm.mul_apply, hk]⟩
  let ψ : orbitRel.Quotient H G.Dart × Bool → Quotient (SameCycle.setoid φ) :=
    fun p ↦ Quotient.mk (SameCycle.setoid φ) (if p.2 then ρ p.1.out else p.1.out)
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨c₁, b₁⟩ ⟨c₂, b₂⟩ h
      have hsc : φ.SameCycle (if b₁ then ρ c₁.out else c₁.out)
          (if b₂ then ρ c₂.out else c₂.out) := Quotient.exact h
      have hmk_out : ∀ (c : orbitRel.Quotient H G.Dart) (b : Bool),
          (Quotient.mk'' (if b then ρ c.out else c.out) : orbitRel.Quotient H G.Dart) = c := by
        intro c b
        cases b
        · exact Quotient.out_eq c
        · exact (@Quotient.sound _ (orbitRel H G.Dart) _ _ ⟨⟨ρ, hρ_mem⟩, rfl⟩).trans
            (Quotient.out_eq c)
      obtain ⟨k, hk⟩ := hsc
      have hc_eq : c₁ = c₂ := by
        rw [← hmk_out c₁ b₁, ← hmk_out c₂ b₂]
        exact @Quotient.sound _ (orbitRel H G.Dart) _ _ ⟨⟨φ ^ (-k), zpow_mem hφ_mem (-k)⟩, by
          change (φ ^ (-k)) _ = _
          rw [← hk, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]⟩
      subst hc_eq
      refine Prod.ext rfl ?_
      cases b₁ <;> cases b₂
      · rfl
      · exact (hnot_sc c₁.out ⟨k, hk⟩).elim
      · exact (hnot_sc c₁.out (SameCycle.symm ⟨k, hk⟩)).elim
      · rfl
    · intro q
      let y := q.out
      let c : orbitRel.Quotient H G.Dart := Quotient.mk'' y
      have horb : orbitRel H G.Dart y c.out := Quotient.exact' (Quotient.out_eq c).symm
      rcases (horb_iff y c.out).mp horb with hsc | hsc
      · exact ⟨(c, false), (Quotient.sound hsc).trans (Quotient.out_eq q)⟩
      · exact ⟨(c, true), (Quotient.sound hsc).trans (Quotient.out_eq q)⟩
  have hF_two : orbitCount (dartSymmPerm G * ρ) =
      2 * Nat.card (orbitRel.Quotient
        (Subgroup.closure ({ρ, dartSymmPerm G} : Set (Perm G.Dart))) G.Dart) := by
    have hcard_bool : Nat.card Bool = 2 := by simp
    rw [← orbitCount_rotationFacePerm G ρ, orbitCount_def,
      ← Nat.card_congr (Equiv.ofBijective ψ hψ_bij), Nat.card_prod, hcard_bool, mul_comm]
  have hsurj : Function.Surjective (fun d : G.Dart ↦ d.fst) := fun v ↦
    exists_dart_fst_of_degree_pos (by rw [hreg v]; omega)
  have hVE : G.edgeFinset.card = Fintype.card V := by
    have h := two_mul_card_edges_of_isRegularOfDegree hreg
    omega
  have htwo := two_mul_rotationGenus G ρ
  rw [dartEulerChar_def, orbitCount_rotation_eq_card_verts hρ hsurj,
    involutionEdgeCount_dartSymmPerm_eq G, hVE, hF_two] at htwo
  omega

end EulerRatio

/-! ### 3. Face-Length Double Counting -/

section FaceDoubleCounting

/-- **Face-Length Double Counting**: on any finite simple graph `G` and dart permutation `ρ`,
splitting faces into those of degree `≤ m` (each of degree `≥ 1`) and those of degree `> m`
(each of degree `≥ m + 1 ≥ m`) yields
$c(m) + m (F - c(m)) \le 2 |E|$ together with the integer rearrangement
$c(m) + m (F - c(m)) = m F - (m - 1) c(m)$. -/
theorem two_mul_card_edges_ge_shortFaceCount_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ρ : Perm G.Dart) (m : ℕ) :
    shortFaceCount G ρ m + m * (faceCount G ρ - shortFaceCount G ρ m) ≤
      2 * G.edgeFinset.card ∧
    (shortFaceCount G ρ m : ℤ) + (m : ℤ) * ((faceCount G ρ : ℤ) - shortFaceCount G ρ m) =
      (m : ℤ) * faceCount G ρ - ((m : ℤ) - 1) * shortFaceCount G ρ m := by
  refine ⟨?_, by ring⟩
  classical
  let S : Finset (RotationFace G ρ) :=
    Finset.univ.filter (fun f ↦ rotationFaceDegree G ρ f ≤ m)
  let L : Finset (RotationFace G ρ) :=
    Finset.univ.filter (fun f ↦ ¬ rotationFaceDegree G ρ f ≤ m)
  have hS_card : S.card = shortFaceCount G ρ m :=
    (shortFaceCount_eq_card_filter G ρ m).symm
  have hSL_card : S.card + L.card = faceCount G ρ := by
    rw [faceCount_eq_card]
    simpa [S, L] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f ≤ m)
  have hL_card : L.card = faceCount G ρ - shortFaceCount G ρ m := by omega
  have hsum_split :
      ∑ f ∈ S, rotationFaceDegree G ρ f + ∑ f ∈ L, rotationFaceDegree G ρ f =
        2 * G.edgeFinset.card := by
    rw [← sum_rotationFaceDegree_eq_two_mul_card_edges G ρ]
    simpa [S, L] using
      Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun f : RotationFace G ρ ↦ rotationFaceDegree G ρ f ≤ m)
        (f := rotationFaceDegree G ρ)
  have hS_le : shortFaceCount G ρ m ≤ ∑ f ∈ S, rotationFaceDegree G ρ f := by
    rw [← hS_card]
    calc S.card = ∑ _f ∈ S, 1 := by simp
      _ ≤ ∑ f ∈ S, rotationFaceDegree G ρ f :=
        Finset.sum_le_sum fun f _ ↦ rotationFaceDegree_pos G ρ f
  have hL_le : m * (faceCount G ρ - shortFaceCount G ρ m) ≤
      ∑ f ∈ L, rotationFaceDegree G ρ f := by
    rw [← hL_card]
    calc m * L.card = ∑ _f ∈ L, m := by simp [mul_comm]
      _ ≤ ∑ f ∈ L, rotationFaceDegree G ρ f :=
        Finset.sum_le_sum fun f hf ↦ by
          have hf' : ¬ rotationFaceDegree G ρ f ≤ m := (Finset.mem_filter.mp hf).2
          omega
  omega

/-- **Face-to-Edge Ratio Bound**: for any finite simple graph `G` with `0 < G.edgeFinset.card`,
dart permutation `ρ`, and threshold `1 ≤ m`,
$$\frac{F}{|E|} \le \frac{2}{m} + \left(1 - \frac{1}{m}\right) \frac{c(m)}{|E|}.$$ -/
theorem faceCount_div_card_edges_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ρ : Perm G.Dart) {m : ℕ} (hm : 1 ≤ m) (hE : 0 < G.edgeFinset.card) :
    (faceCount G ρ : ℝ) / (G.edgeFinset.card : ℝ) ≤
      2 / (m : ℝ) + (1 - 1 / (m : ℝ)) * ((shortFaceCount G ρ m : ℝ) / (G.edgeFinset.card : ℝ)) := by
  have hcount := (two_mul_card_edges_ge_shortFaceCount_add G ρ m).1
  have hsub := shortFaceCount_le_faceCount G ρ m
  have hcountR : (shortFaceCount G ρ m : ℝ) +
      (m : ℝ) * ((faceCount G ρ - shortFaceCount G ρ m : ℕ) : ℝ) ≤
      2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hcount
  rw [Nat.cast_sub hsub] at hcountR
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hE_pos : (0 : ℝ) < G.edgeFinset.card := by exact_mod_cast hE
  have hrhs : 2 / (m : ℝ) +
        (1 - 1 / (m : ℝ)) * ((shortFaceCount G ρ m : ℝ) / (G.edgeFinset.card : ℝ)) =
      (2 * (G.edgeFinset.card : ℝ) + ((m : ℝ) - 1) * shortFaceCount G ρ m) /
        ((m : ℝ) * G.edgeFinset.card) := by
    field_simp
  rw [hrhs, div_le_div_iff₀ hE_pos (by positivity)]
  nlinarith

end FaceDoubleCounting

end Papers.arxiv_2210_15162
