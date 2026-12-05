module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Spiro, Sam Adriaensen, Sam Mattheus,
   "Incidence-free sets and edge domination in incidence graphs", arXiv:2211.14339,
   https://arxiv.org/abs/2211.14339, DOI: https://doi.org/10.1002/jcd.21925. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.IncidenceStructure
public import PaperLib.Combinatorics.SpectralGraph.BipartiteMixing
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2211_14339.GeneralBounds
public import Papers.arxiv_2211_14339.SemiBiplanes

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Biplanes from Binary Affine Spaces and Their Walsh Spectrum

Formalization of Section 6.3.3 of *Incidence-free sets and edge domination in incidence graphs*
(`arXiv:2211.14339v1`, `main.tex`, lines 1245–1329): the binary
affine space `AG(n, 2)`,
even- and odd-weight hyperplanes, affine-plane-free generating sets `S ⊆ W`, the semi-biplane
`sbp(2^(n - 1), |S|)`, the affine-hyperplane characterization of its Levi-graph adjacency spectrum
via Walsh eigenvectors, and the spectral edge-domination lower bound. The weight-one semi-biplane
and connected complement-matching counterexample are
formalized in `Papers.arxiv_2211_14339.SemiBiplanesAGCounterexample`.

## Main declarations

- **Binary affine space & weight hyperplanes**: `hammingWeight`, `paritySum`, `EvenWeightPoint`,
  `OddWeightPoint`, `card_evenWeightPoint`, `card_oddWeightPoint`, `oddWeightHyperplane`.
- **Binary affine semi-biplanes**: `IsAffinePlaneFree`, `isAffinePlaneFree_iff_no_four_sum_zero`,
  `AGSemiBiplaneBlock`, `isSemiBiplane_ag`, `collinearityGraph_ag_adj_iff`.
- **Affine hyperplanes of `W` & Walsh spectrum**: `oddAffineHyperplane`, `oddHyperplanes`,
  `oddHyperplanesFinset`, `mem_oddHyperplanesFinset_iff`, `card_oddHyperplanesFinset`,
  `ncard_inter_oddAffineHyperplane`, `roots_charpoly_adjMatrix_leviGraph_ag`.
- **Spectral edge-domination lower bound**: `maxHyperplaneIntersection`,
  `secondEigenvalue_leviGraph_ag_le`, `edgeDominationNumber_ge_of_agSemiBiplane_of_le`,
  `edgeDominationNumber_ge_of_agSemiBiplane`.

## Source correspondence

Corresponds to `main.tex`, Section 6.3.3 (lines 1245–1329):
- `AG(n, 2)` semi-biplane construction (`lines 1250–1260`): `EvenWeightPoint`, `OddWeightPoint`,
  `oddWeightHyperplane`, `IsAffinePlaneFree`, `isAffinePlaneFree_iff_no_four_sum_zero`,
  `AGSemiBiplaneBlock`, `isSemiBiplane_ag`, `collinearityGraph_ag_adj_iff`.
- Adjacency spectrum of `I(D)` (`lines 1262–1316`): `oddHyperplanes`, `oddHyperplanesFinset`,
  `mem_oddHyperplanesFinset_iff`, `card_oddHyperplanesFinset`,
  `roots_charpoly_adjMatrix_leviGraph_ag`.
- Spectral edge-domination bound (`lines 1320–1328`): `maxHyperplaneIntersection`,
  `secondEigenvalue_leviGraph_ag_le`, `edgeDominationNumber_ge_of_agSemiBiplane_of_le`,
  `edgeDominationNumber_ge_of_agSemiBiplane`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_14339

open Configuration SimpleGraph
open scoped Matrix Polynomial

/-! ### Binary Affine Space `AG(n, 2)` and Even/Odd Weight Hyperplanes -/

section BinaryAffineSpace

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide
private lemma zmod2_vec_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 :=
  funext fun i ↦ zmod2_add_self (x i)
private lemma zmod2_vec_sub_eq_add {n : ℕ} (x y : Fin n → ZMod 2) : x - y = x + y :=
  funext fun i ↦ zmod2_sub_eq_add (x i) (y i)
private lemma zmod2_vec_add_cancel_left {n : ℕ} (x y : Fin n → ZMod 2) : x + (x + y) = y := by
  rw [← add_assoc, zmod2_vec_add_self, zero_add]
private lemma zmod2_vec_add_cancel_right {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  rw [add_assoc, zmod2_vec_add_self, add_zero]
private lemma zmod2_vec_add_eq_iff {n : ℕ} {x y z : Fin n → ZMod 2} :
    x + y = z ↔ x = y + z :=
  ⟨fun h ↦ by rw [← h, add_comm x y, zmod2_vec_add_cancel_left],
    fun h ↦ by rw [h, add_comm y z, zmod2_vec_add_cancel_right]⟩
private lemma zmod2_vec_add_eq_zero_iff {n : ℕ} {x y : Fin n → ZMod 2} : x + y = 0 ↔ x = y := by
  simpa using zmod2_vec_add_eq_iff (x := x) (y := y) (z := 0)
private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 :=
  (zmod2_eq_zero_or_one a).resolve_left ha
private lemma zmod2_eq_zero_of_ne_one {a : ZMod 2} (ha : a ≠ 1) : a = 0 :=
  (zmod2_eq_zero_or_one a).resolve_right ha

/-- The Hamming weight of `x : Fin n → ZMod 2`: the number of nonzero coordinates. -/
def hammingWeight {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card

/-- Definitional unfolding of `hammingWeight`. -/
lemma hammingWeight_def {n : ℕ} (x : Fin n → ZMod 2) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card := rfl

/-- The coordinate parity sum `∑ i, x i` in `ZMod 2`. -/
def paritySum {n : ℕ} (x : Fin n → ZMod 2) : ZMod 2 := ∑ i : Fin n, x i

/-- Definitional unfolding of `paritySum`. -/
lemma paritySum_def {n : ℕ} (x : Fin n → ZMod 2) : paritySum x = ∑ i : Fin n, x i := rfl

/-- The zero vector has parity sum `0`. -/
@[simp] lemma paritySum_zero (n : ℕ) : paritySum (0 : Fin n → ZMod 2) = 0 := by simp [paritySum]

/-- `paritySum` is additive. -/
@[simp] lemma paritySum_add {n : ℕ} (x y : Fin n → ZMod 2) :
    paritySum (x + y) = paritySum x + paritySum y := by simp [paritySum, Finset.sum_add_distrib]

/-- `paritySum` commutes with subtraction. -/
@[simp] lemma paritySum_sub {n : ℕ} (x y : Fin n → ZMod 2) :
    paritySum (x - y) = paritySum x - paritySum y := by simp [paritySum, Finset.sum_sub_distrib]

/-- `paritySum` commutes with scalar multiplication. -/
@[simp] lemma paritySum_smul {n : ℕ} (c : ZMod 2) (x : Fin n → ZMod 2) :
    paritySum (c • x) = c * paritySum x := by simp [paritySum, Finset.mul_sum]

/-- A standard basis vector `Pi.single i 1` has parity sum `1`. -/
@[simp] lemma paritySum_single {n : ℕ} (i : Fin n) :
    paritySum (Pi.single i (1 : ZMod 2)) = 1 := by simp [paritySum]

/-- The parity sum equals the Hamming weight reduced modulo `2`. -/
lemma paritySum_eq_natCast_hammingWeight {n : ℕ} (x : Fin n → ZMod 2) :
    paritySum x = (hammingWeight x : ZMod 2) := by
  rw [paritySum, hammingWeight,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ x i ≠ 0)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0), x i =
      ((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hi).2]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ x i ≠ 0), x i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simpa using (Finset.mem_filter.mp hi).2
  rw [h1, h2, add_zero]

/-- A binary vector has parity sum `0` iff its Hamming weight is even. -/
lemma paritySum_eq_zero_iff_even_hammingWeight {n : ℕ} (x : Fin n → ZMod 2) :
    paritySum x = 0 ↔ Even (hammingWeight x) := by
  rw [paritySum_eq_natCast_hammingWeight, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- A binary vector has parity sum `1` iff its Hamming weight is odd. -/
lemma paritySum_eq_one_iff_odd_hammingWeight {n : ℕ} (x : Fin n → ZMod 2) :
    paritySum x = 1 ↔ Odd (hammingWeight x) := by
  rw [paritySum_eq_natCast_hammingWeight, Nat.odd_iff, ← ZMod.val_natCast]
  rcases zmod2_eq_zero_or_one (hammingWeight x : ZMod 2) with h | h <;> rw [h] <;> decide

/-- An even-weight point of `AG(n, 2)`. -/
@[ext] structure EvenWeightPoint (n : ℕ) where
  /-- The underlying coordinate vector in `Fin n → ZMod 2`. -/
  val : Fin n → ZMod 2
  /-- The coordinate parity sum vanishes. -/
  parity_eq_zero : paritySum val = 0

/-- An odd-weight point of `AG(n, 2)`. -/
@[ext] structure OddWeightPoint (n : ℕ) where
  /-- The underlying coordinate vector in `Fin n → ZMod 2`. -/
  val : Fin n → ZMod 2
  /-- The coordinate parity sum equals `1`. -/
  parity_eq_one : paritySum val = 1

/-- `DecidableEq` on `EvenWeightPoint n`. -/
instance instDecidableEqEvenWeightPoint (n : ℕ) : DecidableEq (EvenWeightPoint n) :=
  fun p q ↦ decidable_of_iff (p.val = q.val) ⟨fun h ↦ EvenWeightPoint.ext h, congrArg _⟩

/-- `DecidableEq` on `OddWeightPoint n`. -/
instance instDecidableEqOddWeightPoint (n : ℕ) : DecidableEq (OddWeightPoint n) :=
  fun p q ↦ decidable_of_iff (p.val = q.val) ⟨fun h ↦ OddWeightPoint.ext h, congrArg _⟩

/-- `Fintype` on `EvenWeightPoint n`. -/
instance instFintypeEvenWeightPoint (n : ℕ) : Fintype (EvenWeightPoint n) :=
  Fintype.ofEquiv { x : Fin n → ZMod 2 // paritySum x = 0 }
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.val, x.parity_eq_zero⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Fintype` on `OddWeightPoint n`. -/
instance instFintypeOddWeightPoint (n : ℕ) : Fintype (OddWeightPoint n) :=
  Fintype.ofEquiv { x : Fin n → ZMod 2 // paritySum x = 1 }
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.val, x.parity_eq_one⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- For `1 ≤ n`, there are `2 ^ (n - 1)` even-weight points in `AG(n, 2)`. -/
theorem card_evenWeightPoint {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (EvenWeightPoint n) = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let e : EvenWeightPoint (m + 1) ≃ (Fin m → ZMod 2) :=
    { toFun := fun x i ↦ x.val i.succ
      invFun := fun f ↦ ⟨Fin.cons (∑ i, f i) f, by
        simp [paritySum, Fin.sum_univ_succ, zmod2_add_self]⟩
      left_inv := fun x ↦ EvenWeightPoint.ext (funext <| Fin.cases (by
        have hx := x.parity_eq_zero
        rw [paritySum, Fin.sum_univ_succ] at hx
        have h := congrArg (· + ∑ i : Fin m, x.val i.succ) hx
        simpa [add_assoc, zmod2_add_self] using h.symm) (fun _ ↦ rfl))
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.succ_sub_one]

/-- For `1 ≤ n`, there are `2 ^ (n - 1)` odd-weight points in `AG(n, 2)`. -/
theorem card_oddWeightPoint {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (OddWeightPoint n) = 2 ^ (n - 1) := by
  let w : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  let e : OddWeightPoint n ≃ EvenWeightPoint n :=
    { toFun := fun y ↦ ⟨y.val + w, by simp [y.parity_eq_one, w, zmod2_add_self]⟩
      invFun := fun x ↦ ⟨x.val + w, by simp [x.parity_eq_zero, w]⟩
      left_inv := fun y ↦ OddWeightPoint.ext (zmod2_vec_add_cancel_right y.val w)
      right_inv := fun x ↦ EvenWeightPoint.ext (zmod2_vec_add_cancel_right x.val w) }
  rw [Fintype.card_congr e, card_evenWeightPoint hn]

/-- The affine hyperplane `W` of odd-weight points in `AG(n, 2)`. -/
def oddWeightHyperplane (n : ℕ) : AffineSubspace (ZMod 2) (Fin n → ZMod 2) where
  carrier := { x : Fin n → ZMod 2 | paritySum x = 1 }
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    change paritySum (c • (p₁ - p₂) + p₃) = 1
    simp [show paritySum p₁ = 1 from hp₁, show paritySum p₂ = 1 from hp₂,
      show paritySum p₃ = 1 from hp₃]

/-- Membership in `oddWeightHyperplane n` is equivalent to `paritySum x = 1`. -/
@[simp] lemma mem_oddWeightHyperplane_iff {n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ oddWeightHyperplane n ↔ paritySum x = 1 := Iff.rfl

end BinaryAffineSpace

/-! ### Affine-Plane-Free Subsets and the Binary Affine Semi-Biplane -/

section SemiBiplaneAGConstruction

/-- A finite subset `S` of `AG(n, 2)` is *affine-plane-free* if it contains no nonempty
`2`-dimensional affine subspace of `Fin n → ZMod 2`. -/
def IsAffinePlaneFree {n : ℕ} (S : Finset (Fin n → ZMod 2)) : Prop :=
  ∀ P : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
    (P : Set (Fin n → ZMod 2)).Nonempty →
    Module.finrank (ZMod 2) P.direction = 2 →
    ¬ (P : Set (Fin n → ZMod 2)) ⊆ (S : Set (Fin n → ZMod 2))

/-- In `AG(n, 2)`, a subset `S` contains no affine plane iff no four pairwise distinct points of
`S` sum to `0`. -/
theorem isAffinePlaneFree_iff_no_four_sum_zero {n : ℕ} (S : Finset (Fin n → ZMod 2)) :
    IsAffinePlaneFree S ↔
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ s₃ ∈ S, ∀ s₄ ∈ S,
        s₁ ≠ s₂ → s₁ ≠ s₃ → s₁ ≠ s₄ → s₂ ≠ s₃ → s₂ ≠ s₄ → s₃ ≠ s₄ →
        s₁ + s₂ + s₃ + s₄ ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hfree s₁ hs₁ s₂ hs₂ s₃ hs₃ s₄ hs₄ h12 h13 _ h23 _ _ hsum
    let u : Fin n → ZMod 2 := s₂ + s₁
    let v : Fin n → ZMod 2 := s₃ + s₁
    let D : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) ({u, v} : Set _)
    let P : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := AffineSubspace.mk' s₁ D
    have hu0 : u ≠ 0 := fun h ↦ h12 (zmod2_vec_add_eq_zero_iff.mp h).symm
    have hv0 : v ≠ 0 := fun h ↦ h13 (zmod2_vec_add_eq_zero_iff.mp h).symm
    have huv : u ≠ v := fun h ↦ h23 (by
      simpa [u, v, zmod2_vec_add_cancel_right] using congrArg (· + s₁) h)
    have hli : LinearIndependent (ZMod 2) ![u, v] := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have h0 : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
      rcases zmod2_eq_zero_or_one (g 0) with hg0 | hg0 <;>
        rcases zmod2_eq_zero_or_one (g 1) with hg1 | hg1
      · fin_cases i <;> simpa using ‹_›
      · rw [hg0, hg1, zero_smul, one_smul, zero_add] at h0; exact absurd h0 hv0
      · rw [hg0, hg1, one_smul, zero_smul, add_zero] at h0; exact absurd h0 hu0
      · rw [hg0, hg1, one_smul, one_smul] at h0; exact absurd (zmod2_vec_add_eq_zero_iff.mp h0) huv
    have hspanD : Submodule.span (ZMod 2) (Set.range ![u, v]) = D := by
      congr 1; ext x; simp [or_comm]
    have hdim : Module.finrank (ZMod 2) P.direction = 2 := by
      rw [AffineSubspace.direction_mk', ← hspanD, finrank_span_eq_card hli, Fintype.card_fin]
    refine hfree P ⟨s₁, AffineSubspace.self_mem_mk' s₁ D⟩ hdim fun x hx ↦ ?_
    have hxd : x - s₁ ∈ D := AffineSubspace.mem_mk'.mp hx
    rw [← hspanD, Finsupp.mem_span_range_iff_exists_finsupp] at hxd
    obtain ⟨c, hc⟩ := hxd
    have hlin : c 0 • u + c 1 • v = x + s₁ := by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two, zmod2_vec_sub_eq_add] using hc
    have hx_eq : x = s₁ + c 0 • u + c 1 • v := by
      have h' := (zmod2_vec_add_eq_iff.mp hlin.symm).trans (add_comm _ _); rw [h']; abel
    rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
      rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1
    · exact (show x = s₁ by simpa [hc0, hc1] using hx_eq) ▸ hs₁
    · exact (show x = s₃ by
        rw [hx_eq, hc0, hc1]; simp [v, add_comm s₃ s₁, zmod2_vec_add_cancel_left]) ▸ hs₃
    · exact (show x = s₂ by
        rw [hx_eq, hc0, hc1]; simp [u, add_comm s₂ s₁, zmod2_vec_add_cancel_left]) ▸ hs₂
    · exact (show x = s₄ by
        rw [hx_eq, hc0, hc1]
        have h1 : s₁ + u + v = s₁ + s₂ + s₃ := by
          calc s₁ + (s₂ + s₁) + (s₃ + s₁) = (s₁ + s₁) + (s₁ + s₂ + s₃) := by abel
            _ = s₁ + s₂ + s₃ := by rw [zmod2_vec_add_self, zero_add]
        simpa [h1] using zmod2_vec_add_eq_zero_iff.mp hsum) ▸ hs₄
  · intro hno4 P ⟨x₀, hx₀⟩ hdim hsub
    let b := Module.finBasisOfFinrankEq (ZMod 2) P.direction hdim
    let u : Fin n → ZMod 2 := (b 0).1
    let v : Fin n → ZMod 2 := (b 1).1
    have hu0 : u ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
    have hv0 : v ≠ 0 := fun h ↦ b.ne_zero 1 (Subtype.ext h)
    have huv : u ≠ v := fun h ↦ absurd (b.injective (Subtype.ext h)) (by decide)
    have huv0 : u + v ≠ 0 := fun h ↦ huv (zmod2_vec_add_eq_zero_iff.mp h)
    refine hno4 x₀ (hsub hx₀)
      (u + x₀) (hsub (AffineSubspace.vadd_mem_of_mem_direction (b 0).2 hx₀))
      (v + x₀) (hsub (AffineSubspace.vadd_mem_of_mem_direction (b 1).2 hx₀))
      ((u + v) + x₀)
        (hsub (AffineSubspace.vadd_mem_of_mem_direction (P.direction.add_mem (b 0).2 (b 1).2) hx₀))
      (fun h ↦ hu0 (by simpa [zmod2_vec_add_self] using zmod2_vec_add_eq_iff.mp h.symm))
      (fun h ↦ hv0 (by simpa [zmod2_vec_add_self] using zmod2_vec_add_eq_iff.mp h.symm))
      (fun h ↦ huv0 (by simpa [zmod2_vec_add_self] using zmod2_vec_add_eq_iff.mp h.symm))
      (fun h ↦ huv (by simpa [zmod2_vec_add_cancel_right] using congrArg (· + x₀) h))
      (fun h ↦ hv0 (by
        have h1 : u = u + v := by simpa [zmod2_vec_add_cancel_right] using congrArg (· + x₀) h
        simpa [zmod2_vec_add_self, zmod2_vec_add_cancel_left] using (congrArg (u + ·) h1).symm))
      (fun h ↦ hu0 (by
        have h1 : v = u + v := by simpa [zmod2_vec_add_cancel_right] using congrArg (· + x₀) h
        simpa [zmod2_vec_add_self, zmod2_vec_add_cancel_right] using (congrArg (· + v) h1).symm)) ?_
    calc x₀ + (u + x₀) + (v + x₀) + (u + v + x₀)
        = (x₀ + x₀) + (x₀ + x₀) + (u + u) + (v + v) := by abel
      _ = 0 := by simp [zmod2_vec_add_self]

private lemma eq_pair_of_isAffinePlaneFree {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hfree : IsAffinePlaneFree S) {s₁ s₂ t₁ t₂ : Fin n → ZMod 2}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (hne : s₁ ≠ s₂) (heq : s₁ + s₂ = t₁ + t₂) :
    (s₁ = t₁ ∧ s₂ = t₂) ∨ (s₁ = t₂ ∧ s₂ = t₁) := by
  by_cases h1 : s₁ = t₁
  · exact Or.inl ⟨h1, by simpa [h1, zmod2_vec_add_cancel_left] using congrArg (s₁ + ·) heq⟩
  · by_cases h2 : s₁ = t₂
    · exact Or.inr ⟨h2, by
        simpa [h2, zmod2_vec_add_cancel_left, add_comm t₁ t₂] using congrArg (s₁ + ·) heq⟩
    · exfalso
      have ht_ne : t₁ ≠ t₂ := fun h ↦ hne (zmod2_vec_add_eq_zero_iff.mp (by
        simpa [h, zmod2_vec_add_self] using heq))
      have h2t1 : s₂ ≠ t₁ := fun h ↦ h2 (by
        rw [h] at heq
        simpa [add_comm t₁ t₂, zmod2_vec_add_cancel_right] using congrArg (· + t₁) heq)
      have h2t2 : s₂ ≠ t₂ := fun h ↦ h1 (by
        rw [h] at heq; simpa [zmod2_vec_add_cancel_right] using congrArg (· + t₂) heq)
      have hsum : s₁ + s₂ + t₁ + t₂ = 0 := by
        rw [add_assoc (s₁ + s₂) t₁ t₂, heq, zmod2_vec_add_self]
      exact (isAffinePlaneFree_iff_no_four_sum_zero S).mp hfree
        s₁ hs₁ s₂ hs₂ t₁ ht₁ t₂ ht₂ hne h1 h2 h2t1 h2t2 ht_ne hsum

/-- A block `y + S` of the binary affine semi-biplane associated with `S ⊆ W`. -/
@[ext] structure AGSemiBiplaneBlock (n : ℕ) (S : Finset (Fin n → ZMod 2)) where
  /-- The odd-weight translate `y ∈ W` defining `y + S`. -/
  center : OddWeightPoint n

/-- `DecidableEq` on `AGSemiBiplaneBlock n S`. -/
instance instDecidableEqAGSemiBiplaneBlock (n : ℕ) (S : Finset (Fin n → ZMod 2)) :
    DecidableEq (AGSemiBiplaneBlock n S) :=
  fun b₁ b₂ ↦ decidable_of_iff (b₁.center = b₂.center)
    ⟨fun h ↦ AGSemiBiplaneBlock.ext h, congrArg _⟩

/-- `Fintype` on `AGSemiBiplaneBlock n S`. -/
instance instFintypeAGSemiBiplaneBlock (n : ℕ) (S : Finset (Fin n → ZMod 2)) :
    Fintype (AGSemiBiplaneBlock n S) :=
  Fintype.ofEquiv (OddWeightPoint n)
    ⟨AGSemiBiplaneBlock.mk, AGSemiBiplaneBlock.center, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Incidence on `(EvenWeightPoint n, AGSemiBiplaneBlock n S)`: `p ∈ b` iff `p + b.center ∈ S`. -/
instance instMembershipAGSemiBiplaneBlock (n : ℕ) (S : Finset (Fin n → ZMod 2)) :
    Membership (EvenWeightPoint n) (AGSemiBiplaneBlock n S) :=
  ⟨fun b p ↦ p.val + b.center.val ∈ S⟩

/-- Decidable incidence for `AGSemiBiplaneBlock n S`. -/
instance instDecidableMemAGSemiBiplaneBlock (n : ℕ) (S : Finset (Fin n → ZMod 2))
    (p : EvenWeightPoint n) (b : AGSemiBiplaneBlock n S) : Decidable (p ∈ b) :=
  inferInstanceAs (Decidable (p.val + b.center.val ∈ S))

/-- Explicit membership criterion for `AGSemiBiplaneBlock n S`. -/
@[simp] lemma mem_agSemiBiplaneBlock_iff {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    {p : EvenWeightPoint n} {b : AGSemiBiplaneBlock n S} :
    p ∈ b ↔ p.val + b.center.val ∈ S := Iff.rfl

private lemma two_le_card_of_affineSpan_eq_oddWeightHyperplane {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n → ZMod 2)}
    (hspan : affineSpan (ZMod 2) (S : Set (Fin n → ZMod 2)) = oddWeightHyperplane n) :
    2 ≤ S.card := by
  by_contra hlt
  have hdir : (oddWeightHyperplane n).direction = ⊥ := by
    rw [← hspan, direction_affineSpan,
      vectorSpan_of_subsingleton _ (Finset.card_le_one.mp (by omega))]
  let e0 : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin n → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
  have hmem : e0 -ᵥ e1 ∈ (oddWeightHyperplane n).direction :=
    AffineSubspace.vsub_mem_direction (by simp [e0]) (by simp [e1])
  rw [hdir, Submodule.mem_bot] at hmem
  have := congrFun (vsub_eq_zero_iff_eq.mp hmem) ⟨0, by omega⟩
  simp [e0, e1] at this

private lemma card_translate_pair_zero_or_two {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hnoPlane : IsAffinePlaneFree S) {x₁ x₂ : Fin n → ZMod 2} (hne : x₁ ≠ x₂) :
    Nat.card { y : Fin n → ZMod 2 // x₁ + y ∈ S ∧ x₂ + y ∈ S } = 0 ∨
      Nat.card { y : Fin n → ZMod 2 // x₁ + y ∈ S ∧ x₂ + y ∈ S } = 2 := by
  by_cases hemp : IsEmpty { y : Fin n → ZMod 2 // x₁ + y ∈ S ∧ x₂ + y ∈ S }
  · exact Or.inl Nat.card_of_isEmpty
  · right
    obtain ⟨⟨y₀, hy₀1, hy₀2⟩⟩ := not_isEmpty_iff.mp hemp
    let s₀ := x₁ + y₀; let t₀ := x₂ + y₀
    have hst_ne : s₀ ≠ t₀ := fun h ↦ hne (by
      simpa [s₀, t₀, zmod2_vec_add_cancel_right] using congrArg (· + y₀) h)
    have hst_sum : s₀ + t₀ = x₁ + x₂ := by
      calc s₀ + t₀ = (x₁ + x₂) + (y₀ + y₀) := by dsimp [s₀, t₀]; abel
        _ = x₁ + x₂ := by rw [zmod2_vec_add_self, add_zero]
    let y₁ := x₁ + t₀
    have hy₁1 : x₁ + y₁ ∈ S := by rwa [zmod2_vec_add_cancel_left]
    have hy₁2 : x₂ + y₁ ∈ S := by
      have : x₂ + y₁ = s₀ := by
        dsimp [y₁]; rw [← add_assoc, add_comm x₂ x₁, ← hst_sum, zmod2_vec_add_cancel_right]
      rwa [this]
    have hy01 : y₀ ≠ y₁ := fun h ↦
      hst_ne (by change x₁ + y₀ = t₀; rw [h, zmod2_vec_add_cancel_left])
    let e : Bool ≃ { y : Fin n → ZMod 2 // x₁ + y ∈ S ∧ x₂ + y ∈ S } :=
      { toFun := fun f ↦ if f then ⟨y₀, hy₀1, hy₀2⟩ else ⟨y₁, hy₁1, hy₁2⟩
        invFun := fun y ↦ decide (y.1 = y₀)
        left_inv := fun f ↦ by cases f <;> simp [hy01.symm]
        right_inv := fun ⟨y, hy1, hy2⟩ ↦ by
          have heq : s₀ + t₀ = (x₁ + y) + (x₂ + y) := by
            rw [hst_sum]
            calc x₁ + x₂ = (x₁ + x₂) + (y + y) := by rw [zmod2_vec_add_self, add_zero]
              _ = (x₁ + y) + (x₂ + y) := by abel
          rcases eq_pair_of_isAffinePlaneFree hnoPlane hy₀1 hy₀2 hy1 hy2 hst_ne heq with
            ⟨h1, -⟩ | ⟨-, h2⟩
          · have : y = y₀ := by
              simpa [s₀, zmod2_vec_add_cancel_left] using (congrArg (x₁ + ·) h1).symm
            simp [this]
          · have : y = y₁ := by
              simpa [y₁, zmod2_vec_add_cancel_left] using (congrArg (x₁ + ·) h2).symm
            simp [this, hy01.symm] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma card_pairLine_ag_zero_or_two {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hSW : ∀ s ∈ S, paritySum s = 1) (hnoPlane : IsAffinePlaneFree S)
    {p₁ p₂ : EvenWeightPoint n} (hne : p₁ ≠ p₂) :
    pairLineCount (AGSemiBiplaneBlock n S) p₁ p₂ = 0 ∨
      pairLineCount (AGSemiBiplaneBlock n S) p₁ p₂ = 2 := by
  let e : { b : AGSemiBiplaneBlock n S // p₁ ∈ b ∧ p₂ ∈ b } ≃
      { y : Fin n → ZMod 2 // p₁.val + y ∈ S ∧ p₂.val + y ∈ S } :=
    ⟨fun b ↦ ⟨b.1.center.val, b.2⟩,
      fun y ↦ ⟨⟨⟨y.1, by simpa [p₁.parity_eq_zero] using hSW _ y.2.1⟩⟩, y.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [pairLineCount_def, Nat.card_congr e]
  exact card_translate_pair_zero_or_two hnoPlane (fun h ↦ hne (EvenWeightPoint.ext h))

private lemma card_blockInter_ag_zero_or_two {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hSW : ∀ s ∈ S, paritySum s = 1) (hnoPlane : IsAffinePlaneFree S)
    {b₁ b₂ : AGSemiBiplaneBlock n S} (hne : b₁ ≠ b₂) :
    blockInterCount (EvenWeightPoint n) b₁ b₂ = 0 ∨
      blockInterCount (EvenWeightPoint n) b₁ b₂ = 2 := by
  let e : { p : EvenWeightPoint n // p ∈ b₁ ∧ p ∈ b₂ } ≃
      { x : Fin n → ZMod 2 // b₁.center.val + x ∈ S ∧ b₂.center.val + x ∈ S } :=
    ⟨fun p ↦ ⟨p.1.val, by simpa [add_comm] using p.2.1, by simpa [add_comm] using p.2.2⟩,
      fun x ↦ ⟨⟨x.1, by simpa [b₁.center.parity_eq_one] using hSW _ x.2.1⟩,
        by simpa [add_comm] using x.2.1, by simpa [add_comm] using x.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [blockInterCount_def, Nat.card_congr e]
  exact card_translate_pair_zero_or_two hnoPlane
    (fun h ↦ hne (AGSemiBiplaneBlock.ext (OddWeightPoint.ext h)))

/-- If `S ⊆ W` affinely spans `W` in `AG(n, 2)` (`2 ≤ n`) and contains no affine plane, then
`(EvenWeightPoint n, AGSemiBiplaneBlock n S)` is a semi-biplane of order `(2 ^ (n - 1), S.card)`. -/
theorem isSemiBiplane_ag {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n → ZMod 2))
    (hSW : ∀ s ∈ S, paritySum s = 1)
    (hspan : affineSpan (ZMod 2) (S : Set (Fin n → ZMod 2)) = oddWeightHyperplane n)
    (hnoPlane : IsAffinePlaneFree S) :
    IsSemiBiplane (EvenWeightPoint n) (AGSemiBiplaneBlock n S) (2 ^ (n - 1)) S.card := by
  have hn1 : 1 ≤ n := by omega
  have hS2 : 2 ≤ S.card := two_le_card_of_affineSpan_eq_oddWeightHyperplane hn hspan
  obtain ⟨s₀, hs₀, t₀, ht₀, hst_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  refine
    { card_points := by rw [Nat.card_eq_fintype_card, card_evenWeightPoint hn1]
      card_lines := by
        rw [Nat.card_eq_fintype_card, Fintype.card_congr
          (⟨AGSemiBiplaneBlock.center, AGSemiBiplaneBlock.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
            AGSemiBiplaneBlock n S ≃ OddWeightPoint n), card_oddWeightPoint hn1]
      isTactical :=
        { lineCount_eq := fun p ↦ by
            rw [lineCount, Nat.card_eq_fintype_card]
            let e : { b : AGSemiBiplaneBlock n S // p ∈ b } ≃ { s : Fin n → ZMod 2 // s ∈ S } :=
              ⟨fun b ↦ ⟨p.val + b.1.center.val, b.2⟩,
                fun s ↦ ⟨⟨⟨p.val + s.1, by simp [p.parity_eq_zero, hSW s.1 s.2]⟩⟩,
                  by rw [mem_agSemiBiplaneBlock_iff, zmod2_vec_add_cancel_left]; exact s.2⟩,
                fun b ↦ Subtype.ext (AGSemiBiplaneBlock.ext (OddWeightPoint.ext
                  (zmod2_vec_add_cancel_left p.val b.1.center.val))),
                fun s ↦ Subtype.ext (zmod2_vec_add_cancel_left p.val s.1)⟩
            rw [Fintype.card_congr e, Fintype.card_coe]
          pointCount_eq := fun b ↦ by
            rw [pointCount, Nat.card_eq_fintype_card]
            let e : { p : EvenWeightPoint n // p ∈ b } ≃ { s : Fin n → ZMod 2 // s ∈ S } :=
              ⟨fun p ↦ ⟨p.1.val + b.center.val, p.2⟩,
                fun s ↦ ⟨⟨s.1 + b.center.val,
                  by simp [hSW s.1 s.2, b.center.parity_eq_one, zmod2_add_self]⟩,
                  by rw [mem_agSemiBiplaneBlock_iff, zmod2_vec_add_cancel_right]; exact s.2⟩,
                fun p ↦ Subtype.ext (EvenWeightPoint.ext
                  (zmod2_vec_add_cancel_right p.1.val b.center.val)),
                fun s ↦ Subtype.ext (zmod2_vec_add_cancel_right s.1 b.center.val)⟩
            rw [Fintype.card_congr e, Fintype.card_coe] }
      lam_pos := by decide
      pairLineCount_le := fun hne ↦ by
        rcases card_pairLine_ag_zero_or_two hSW hnoPlane hne with h0 | h2 <;> omega
      exists_pairLineCount_eq := by
        let p₁ : EvenWeightPoint n := ⟨0, paritySum_zero n⟩
        let p₂ : EvenWeightPoint n :=
          ⟨s₀ + t₀, by simp [hSW s₀ hs₀, hSW t₀ ht₀, zmod2_add_self]⟩
        have hpne : p₁ ≠ p₂ := fun h ↦ hst_ne (zmod2_vec_add_eq_zero_iff.mp
          (congrArg EvenWeightPoint.val h).symm)
        refine ⟨p₁, p₂, hpne, (card_pairLine_ag_zero_or_two hSW hnoPlane hpne).resolve_left ?_⟩
        let b₀ : AGSemiBiplaneBlock n S := ⟨⟨s₀, hSW s₀ hs₀⟩⟩
        have hpos : 0 < pairLineCount (AGSemiBiplaneBlock n S) p₁ p₂ := by
          rw [pairLineCount_def]
          exact @Nat.card_pos _ ⟨⟨b₀, by simpa [p₁, b₀] using hs₀, by
            rw [mem_agSemiBiplaneBlock_iff]; dsimp [p₂, b₀]
            rwa [add_comm s₀ t₀, zmod2_vec_add_cancel_right]⟩⟩ inferInstance
        omega
      blockInterCount_le := fun hne ↦ by
        rcases card_blockInter_ag_zero_or_two hSW hnoPlane hne with h0 | h2 <;> omega
      exists_blockInterCount_eq := by
        let b₁ : AGSemiBiplaneBlock n S := ⟨⟨s₀, hSW s₀ hs₀⟩⟩
        let b₂ : AGSemiBiplaneBlock n S := ⟨⟨t₀, hSW t₀ ht₀⟩⟩
        have hbne : b₁ ≠ b₂ := fun h ↦ hst_ne (congrArg (fun b ↦ b.center.val) h)
        refine ⟨b₁, b₂, hbne, (card_blockInter_ag_zero_or_two hSW hnoPlane hbne).resolve_left ?_⟩
        let p₀ : EvenWeightPoint n := ⟨0, paritySum_zero n⟩
        have hpos : 0 < blockInterCount (EvenWeightPoint n) b₁ b₂ := by
          rw [blockInterCount_def]
          exact @Nat.card_pos _
            ⟨⟨p₀, by simpa [p₀, b₁] using hs₀, by simpa [p₀, b₂] using ht₀⟩⟩ inferInstance
        omega
      pairLineCount_zero_or_two := fun hne ↦ card_pairLine_ag_zero_or_two hSW hnoPlane hne
      blockInterCount_zero_or_two := fun hne ↦ card_blockInter_ag_zero_or_two hSW hnoPlane hne
      connected_leviGraph := by
        let G := Configuration.leviGraph (EvenWeightPoint n) (AGSemiBiplaneBlock n S)
        let p₀ : EvenWeightPoint n := ⟨0, paritySum_zero n⟩
        have : Nonempty (EvenWeightPoint n ⊕ AGSemiBiplaneBlock n S) := ⟨Sum.inl p₀⟩
        have hstep : ∀ v ∈ vectorSpan (ZMod 2) (S : Set (Fin n → ZMod 2)),
            ∃ hv : paritySum v = 0, ∀ q : EvenWeightPoint n,
              G.Reachable (Sum.inl q) (Sum.inl ⟨q.val + v, by simp [q.parity_eq_zero, hv]⟩) := by
          intro v hv; rw [vectorSpan_def] at hv
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨s, hs, t, ht, rfl⟩
            have hst : paritySum (s - t) = 0 := by simp [hSW s hs, hSW t ht]
            refine ⟨hst, fun q ↦ ?_⟩
            let b : AGSemiBiplaneBlock n S :=
              ⟨⟨q.val + t, by simp [q.parity_eq_zero, hSW t ht]⟩⟩
            have h1 : G.Adj (Sum.inl q) (Sum.inr b) := by
              rw [Configuration.leviGraph_adj_inl_inr, mem_agSemiBiplaneBlock_iff]
              dsimp [b]; rwa [zmod2_vec_add_cancel_left]
            have h2 : G.Adj (Sum.inr b)
                (Sum.inl ⟨q.val + (s - t), by simp [q.parity_eq_zero, hst]⟩) := by
              rw [Configuration.leviGraph_adj_inr_inl, mem_agSemiBiplaneBlock_iff]; dsimp [b]
              have : q.val + (s - t) + (q.val + t) = s := by
                rw [zmod2_vec_sub_eq_add]
                calc q.val + (s + t) + (q.val + t) = (q.val + q.val) + (t + t) + s := by abel
                  _ = s := by simp [zmod2_vec_add_self]
              rwa [this]
            exact h1.reachable.trans h2.reachable
          · exact ⟨paritySum_zero n, fun q ↦ by simp⟩
          · rintro v₁ v₂ _ _ ⟨hv₁, hr₁⟩ ⟨hv₂, hr₂⟩
            refine ⟨by simp [hv₁, hv₂], fun q ↦ ?_⟩
            let q₁ : EvenWeightPoint n := ⟨q.val + v₁, by simp [q.parity_eq_zero, hv₁]⟩
            have hq : (⟨q.val + (v₁ + v₂), by simp [q.parity_eq_zero, hv₁, hv₂]⟩ :
                EvenWeightPoint n) =
                ⟨q₁.val + v₂, by simp [q₁.parity_eq_zero, hv₂]⟩ :=
              EvenWeightPoint.ext (add_assoc _ _ _).symm
            rw [hq]
            exact (hr₁ q).trans (hr₂ q₁)
          · rintro c v _ ⟨hv, hr⟩
            rcases zmod2_eq_zero_or_one c with rfl | rfl
            · exact ⟨by simp, fun q ↦ by simp⟩
            · exact ⟨by simpa using hv, fun q ↦ by simpa using hr q⟩
        have hreach_pt : ∀ p : EvenWeightPoint n, G.Reachable (Sum.inl p₀) (Sum.inl p) := fun p ↦ by
          have hv : p.val ∈ vectorSpan (ZMod 2) (S : Set (Fin n → ZMod 2)) := by
            rw [← direction_affineSpan, hspan]
            have hsub := AffineSubspace.vsub_mem_direction
              (show p.val + s₀ ∈ oddWeightHyperplane n by simp [p.parity_eq_zero, hSW s₀ hs₀])
              (show s₀ ∈ oddWeightHyperplane n from hSW s₀ hs₀)
            simpa [vsub_eq_sub, zmod2_vec_sub_eq_add, zmod2_vec_add_cancel_right] using hsub
          obtain ⟨_, hr⟩ := hstep p.val hv
          simpa [p₀] using hr p₀
        refine SimpleGraph.Connected.mk fun u v ↦ ?_
        have hreach : ∀ w, G.Reachable (Sum.inl p₀) w := by
          rintro (p | b)
          · exact hreach_pt p
          · let p : EvenWeightPoint n :=
              ⟨b.center.val + s₀, by simp [b.center.parity_eq_one, hSW s₀ hs₀, zmod2_add_self]⟩
            have hadj : G.Adj (Sum.inl p) (Sum.inr b) := by
              rw [Configuration.leviGraph_adj_inl_inr, mem_agSemiBiplaneBlock_iff]
              dsimp [p]; rwa [add_comm b.center.val s₀, zmod2_vec_add_cancel_right]
            exact (hreach_pt p).trans hadj.reachable
        exact (hreach u).symm.trans (hreach v) }

/-- Two points `p₁, p₂` of `EvenWeightPoint n` are collinear in the binary affine semi-biplane iff
`p₁.val + p₂.val` is the sum of two distinct elements of `S`. -/
theorem collinearityGraph_ag_adj_iff {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hSW : ∀ s ∈ S, paritySum s = 1) {p₁ p₂ : EvenWeightPoint n} :
    (collinearityGraph (EvenWeightPoint n) (AGSemiBiplaneBlock n S)).Adj p₁ p₂ ↔
      ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ p₁.val + p₂.val = s + t := by
  rw [collinearityGraph_adj_iff]
  constructor
  · rintro ⟨hne, b, hb1, hb2⟩
    refine ⟨p₁.val + b.center.val, hb1, p₂.val + b.center.val, hb2, fun h ↦ hne
      (EvenWeightPoint.ext (by
        simpa [zmod2_vec_add_cancel_right] using congrArg (· + b.center.val) h)), ?_⟩
    calc p₁.val + p₂.val = (p₁.val + p₂.val) + (b.center.val + b.center.val) := by
            rw [zmod2_vec_add_self, add_zero]
      _ = (p₁.val + b.center.val) + (p₂.val + b.center.val) := by abel
  · rintro ⟨s, hs, t, ht, hst, heq⟩
    refine ⟨fun h ↦ hst (zmod2_vec_add_eq_zero_iff.mp (by
      simpa [h, zmod2_vec_add_self] using heq.symm)),
      ⟨⟨p₁.val + s, by simp [p₁.parity_eq_zero, hSW s hs]⟩⟩,
      by rw [mem_agSemiBiplaneBlock_iff, zmod2_vec_add_cancel_left]; exact hs,
      by
        rw [mem_agSemiBiplaneBlock_iff]
        have : p₂.val + (p₁.val + s) = t := by
          rw [← add_assoc, add_comm p₂.val p₁.val, heq, add_comm s t, zmod2_vec_add_cancel_right]
        rwa [this]⟩

end SemiBiplaneAGConstruction

/-! ### Affine Hyperplanes of `W` and Walsh Spectrum of `I(D)` -/

section HyperplanesAndWalshSpectrum

/-- The affine subspace `{ x ∈ W | a ⬝ᵥ x = 0 }` of `oddWeightHyperplane n`. -/
def oddAffineHyperplane (n : ℕ) (a : Fin n → ZMod 2) :
    AffineSubspace (ZMod 2) (Fin n → ZMod 2) where
  carrier := { x : Fin n → ZMod 2 | paritySum x = 1 ∧ dotProduct a x = 0 }
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ :=
    ⟨by change paritySum (c • (p₁ - p₂) + p₃) = 1; simp [hp₁.1, hp₂.1, hp₃.1],
      by
        change dotProduct a (c • (p₁ - p₂) + p₃) = 0
        simp [dotProduct_add, dotProduct_smul, dotProduct_sub, hp₁.2, hp₂.2, hp₃.2]⟩

/-- Explicit membership characterization of `oddAffineHyperplane n a`. -/
@[simp] lemma mem_oddAffineHyperplane_iff {n : ℕ} {a x : Fin n → ZMod 2} :
    x ∈ oddAffineHyperplane n a ↔ paritySum x = 1 ∧ dotProduct a x = 0 := Iff.rfl

/-- Distinct vectors `a ≠ b` determine distinct subspaces `oddAffineHyperplane n a`. -/
lemma oddAffineHyperplane_injective (n : ℕ) : Function.Injective (oddAffineHyperplane n) := by
  intro a b hab; ext i
  have hi : Pi.single i (1 : ZMod 2) ∈ oddAffineHyperplane n a ↔
      Pi.single i (1 : ZMod 2) ∈ oddAffineHyperplane n b := by rw [hab]
  simp only [mem_oddAffineHyperplane_iff, paritySum_single, dotProduct_single, mul_one,
    true_and] at hi
  rcases zmod2_eq_zero_or_one (a i) with ha | ha <;>
    rcases zmod2_eq_zero_or_one (b i) with hb | hb <;> simp_all

/-- The set of affine hyperplanes of `W` (nonempty affine subspaces of `W` of dimension `n - 2`). -/
def oddHyperplanes (n : ℕ) : Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
  { H : AffineSubspace (ZMod 2) (Fin n → ZMod 2) |
      H ≤ oddWeightHyperplane n ∧ (H : Set (Fin n → ZMod 2)).Nonempty ∧
        Module.finrank (ZMod 2) H.direction = n - 2 }

/-- The finite set of affine hyperplanes `oddAffineHyperplane n a` (`a ∉ {0, 1}`). -/
def oddHyperplanesFinset (n : ℕ) : Finset (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
  ((Finset.univ : Finset (Fin n → ZMod 2)).filter fun a ↦ a ≠ 0 ∧ a ≠ fun _ ↦ 1).map
    ⟨oddAffineHyperplane n, oddAffineHyperplane_injective n⟩

private lemma compl_vec_ne_zero_and_one {n : ℕ} {a : Fin n → ZMod 2}
    (ha0 : a ≠ 0) (ha1 : a ≠ fun _ ↦ 1) :
    a + (fun _ ↦ 1) ≠ 0 ∧ a + (fun _ ↦ 1) ≠ fun _ ↦ 1 :=
  ⟨fun h ↦ ha1 (zmod2_vec_add_eq_zero_iff.mp h),
    fun h ↦ ha0 (by simpa [zmod2_vec_add_self] using zmod2_vec_add_eq_iff.mp h)⟩

private lemma compl_mem_oddHyperplanesFinset {n : ℕ} {a : Fin n → ZMod 2}
    (ha0 : a ≠ 0) (ha1 : a ≠ fun _ ↦ 1) :
    oddAffineHyperplane n (a + fun _ ↦ 1) ∈ oddHyperplanesFinset n :=
  Finset.mem_map.mpr ⟨a + fun _ ↦ 1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, compl_vec_ne_zero_and_one ha0 ha1⟩, rfl⟩

private lemma oddAffineHyperplane_mem_oddHyperplanes {n : ℕ} {a : Fin n → ZMod 2}
    (ha0 : a ≠ 0) (ha1 : a ≠ fun _ ↦ 1) :
    oddAffineHyperplane n a ∈ oddHyperplanes n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin n, a j = 0 := by
    by_contra h; push Not at h; exact ha1 (funext fun j ↦ zmod2_eq_one_of_ne_zero (h j))
  obtain ⟨i, hi⟩ : ∃ i : Fin n, a i = 1 := by
    by_contra h; push Not at h; exact ha0 (funext fun i ↦ zmod2_eq_zero_of_ne_one (h i))
  have hx₀ : Pi.single j (1 : ZMod 2) ∈ oddAffineHyperplane n a := by simp [hj]
  let f : (Fin n → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
    { toFun := fun x ↦ (paritySum x, dotProduct a x)
      map_add' := fun x y ↦ by simp [dotProduct_add]
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hdir : (oddAffineHyperplane n a).direction = LinearMap.ker f := by
    ext v; rw [LinearMap.mem_ker]; constructor
    · intro hv
      have hadd := AffineSubspace.vadd_mem_of_mem_direction hv hx₀
      have h1 : paritySum v = 0 := by simpa [vadd_eq_add] using hadd.1
      have h2 : dotProduct a v = 0 := by
        simpa [vadd_eq_add, dotProduct_add, dotProduct_single, hj] using hadd.2
      exact Prod.ext h1 h2
    · intro hv
      have h1 : paritySum v = 0 := congrArg Prod.fst hv
      have h2 : dotProduct a v = 0 := congrArg Prod.snd hv
      have hmem : v + Pi.single j (1 : ZMod 2) ∈ oddAffineHyperplane n a := by
        simp [h1, h2, hj, dotProduct_add, dotProduct_single]
      simpa [vsub_eq_sub, zmod2_vec_sub_eq_add, zmod2_vec_add_cancel_right] using
        AffineSubspace.vsub_mem_direction hmem hx₀
  have hsurj : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]; rintro ⟨c₁, c₂⟩ _
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
    · exact ⟨0, by simp [f]⟩
    · exact ⟨Pi.single i 1 + Pi.single j 1, by
        ext <;> simp [f, hi, hj, dotProduct_add, dotProduct_single, zmod2_add_self]⟩
    · exact ⟨Pi.single j 1, by ext <;> simp [f, hj, dotProduct_single]⟩
    · exact ⟨Pi.single i 1, by ext <;> simp [f, hi, dotProduct_single]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin] at hrk
  exact ⟨fun _ hx ↦ hx.1, ⟨Pi.single j 1, hx₀⟩, by rw [hdir]; omega⟩

/-- For `2 ≤ n`, `oddHyperplanesFinset n` consists precisely of the affine hyperplanes of
`oddWeightHyperplane n`. -/
theorem mem_oddHyperplanesFinset_iff {n : ℕ} (hn : 2 ≤ n)
    {H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} :
    H ∈ oddHyperplanesFinset n ↔ H ∈ oddHyperplanes n := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hH
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hH
    obtain ⟨ha0, ha1⟩ := (Finset.mem_filter.mp ha).2
    exact oddAffineHyperplane_mem_oddHyperplanes ha0 ha1
  · rintro ⟨hH_le, ⟨x₀, hx₀⟩, hdim⟩
    let Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) H.direction :=
      { toFun := fun a ↦
          { toFun := fun v ↦ dotProduct a v.1
            map_add' := fun u w ↦ dotProduct_add a u.1 w.1
            map_smul' := fun c u ↦ by simp [dotProduct_smul] }
        map_add' := fun a b ↦ by ext v; exact add_dotProduct a b v.1
        map_smul' := fun c a ↦ by ext v; simp [smul_dotProduct] }
    have hker_dim : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker Φ
      have hle : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤
          Module.finrank (ZMod 2) (Module.Dual (ZMod 2) H.direction) := Submodule.finrank_le _
      rw [Subspace.dual_finrank_eq, hdim] at hle
      rw [Module.finrank_pi, Fintype.card_fin] at hrk; omega
    have hcard_ker : 4 ≤ Fintype.card (LinearMap.ker Φ) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hker_dim
    have hnot_sub : ¬ ∀ a ∈ LinearMap.ker Φ, a ∈ ({0, fun _ ↦ 1} : Finset (Fin n → ZMod 2)) := by
      intro hall
      let g : LinearMap.ker Φ → { x : Fin n → ZMod 2 // x ∈ ({0, fun _ ↦ 1} : Finset _) } :=
        fun a ↦ ⟨a.1, hall a.1 a.2⟩
      have hle := Fintype.card_le_of_injective g fun a b h ↦ by
        have hv : (g a).1 = (g b).1 := congrArg Subtype.val h
        exact Subtype.ext hv
      rw [Fintype.card_coe] at hle
      have h2 : ({0, fun _ ↦ 1} : Finset (Fin n → ZMod 2)).card ≤ 2 := Finset.card_le_two
      omega
    push Not at hnot_sub
    obtain ⟨b, hb_ker, hb_not⟩ := hnot_sub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb_not
    obtain ⟨hb0, hb1⟩ := hb_not
    have h1_ker : (fun _ : Fin n ↦ (1 : ZMod 2)) ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker]; ext v
      have hv_add : paritySum (v.1 + x₀) = 1 :=
        hH_le (AffineSubspace.vadd_mem_of_mem_direction v.2 hx₀)
      have hv_par : paritySum v.1 = 0 := by
        simpa [show paritySum x₀ = 1 from hH_le hx₀] using hv_add
      simpa [Φ, dotProduct, paritySum] using hv_par
    let a : Fin n → ZMod 2 := if dotProduct b x₀ = 0 then b else b + fun _ ↦ 1
    have ha_ker : a ∈ LinearMap.ker Φ := by
      dsimp [a]; split_ifs
      · exact hb_ker
      · exact (LinearMap.ker Φ).add_mem hb_ker h1_ker
    have ha01 : a ≠ 0 ∧ a ≠ fun _ ↦ 1 := by
      dsimp [a]; split_ifs
      · exact ⟨hb0, hb1⟩
      · exact compl_vec_ne_zero_and_one hb0 hb1
    have hax₀ : dotProduct a x₀ = 0 := by
      dsimp [a]; split_ifs with h0
      · exact h0
      · rw [add_dotProduct, zmod2_eq_one_of_ne_zero h0,
          show dotProduct (fun _ : Fin n ↦ (1 : ZMod 2)) x₀ = 1 by
            simpa [dotProduct, paritySum] using hH_le hx₀, zmod2_add_self]
    have hH_le_a : H ≤ oddAffineHyperplane n a := fun x hx ↦
      ⟨hH_le hx, by
        simpa [Φ, dotProduct_sub, hax₀] using LinearMap.congr_fun (LinearMap.mem_ker.mp ha_ker)
          ⟨x - x₀, AffineSubspace.vsub_mem_direction hx hx₀⟩⟩
    have hdir_eq : H.direction = (oddAffineHyperplane n a).direction :=
      Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hH_le_a)
        (by rw [hdim, (oddAffineHyperplane_mem_oddHyperplanes ha01.1 ha01.2).2.2])
    have hEq : H = oddAffineHyperplane n a := by
      ext x; refine ⟨fun hx ↦ hH_le_a hx, fun hx ↦ ?_⟩
      have hv : x - x₀ ∈ H.direction :=
        hdir_eq ▸ AffineSubspace.vsub_mem_direction hx (hH_le_a hx₀)
      simpa [vadd_eq_add, sub_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hv hx₀
    rw [hEq]
    exact Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha01⟩, rfl⟩

/-- For `2 ≤ n`, the odd-weight hyperplane `W` contains exactly `2 ^ n - 2` affine hyperplanes. -/
theorem card_oddHyperplanesFinset {n : ℕ} (hn : 2 ≤ n) :
    (oddHyperplanesFinset n).card = 2 ^ n - 2 := by
  rw [oddHyperplanesFinset, Finset.card_map]
  have h01 : (0 : Fin n → ZMod 2) ≠ fun _ ↦ 1 := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp at this
  have hfilt : (Finset.univ.filter fun a : Fin n → ZMod 2 ↦ a ≠ 0 ∧ a ≠ fun _ ↦ 1) =
      (Finset.univ.erase (0 : Fin n → ZMod 2)).erase (fun _ ↦ 1) := by ext a; simp [and_comm]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]
  omega

private def signZMod2 (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

private lemma signZMod2_add (x y : ZMod 2) : signZMod2 (x + y) = signZMod2 x * signZMod2 y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> simp [signZMod2, zmod2_add_self]

private lemma signZMod2_zero : signZMod2 0 = 1 := by simp [signZMod2]
private lemma signZMod2_one : signZMod2 1 = -1 := by simp [signZMod2]

private lemma multiset_map_abs_add_neg_abs (s : Multiset ℝ) :
    s.map (fun x ↦ |x|) + s.map (fun x ↦ -|x|) = s + s.map Neg.neg := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.add_cons]; rw [ih]
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha, neg_neg, Multiset.cons_swap]

/-- For `S ⊆ W`, the intersection cardinality `|oddAffineHyperplane n a ∩ S|` equals the number
of elements `s ∈ S` satisfying `a ⬝ᵥ s = 0`. -/
lemma ncard_inter_oddAffineHyperplane {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hSW : ∀ s ∈ S, paritySum s = 1) (a : Fin n → ZMod 2) :
    ((oddAffineHyperplane n a : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard =
      (S.filter fun s ↦ dotProduct a s = 0).card := by
  have hset : (oddAffineHyperplane n a : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2)) =
      ((S.filter fun s ↦ dotProduct a s = 0 : Finset _) : Set _) := by
    ext s; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_oddAffineHyperplane_iff,
      Finset.mem_filter]
    exact ⟨fun ⟨⟨_, hd⟩, hs⟩ ↦ ⟨hs, hd⟩, fun ⟨hs, hd⟩ ↦ ⟨⟨hSW s hs, hd⟩, hs⟩⟩
  rw [hset, Set.ncard_coe_finset]

private lemma ncard_inter_add_compl {n : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hSW : ∀ s ∈ S, paritySum s = 1) (a : Fin n → ZMod 2) :
    ((oddAffineHyperplane n a : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard +
      ((oddAffineHyperplane n (a + fun _ ↦ 1) : Set (Fin n → ZMod 2)) ∩
        (S : Set (Fin n → ZMod 2))).ncard = S.card := by
  rw [ncard_inter_oddAffineHyperplane hSW a, ncard_inter_oddAffineHyperplane hSW (a + fun _ ↦ 1)]
  have hcomp : (S.filter fun s ↦ dotProduct (a + fun _ ↦ 1) s = 0) =
      (S.filter fun s ↦ ¬ dotProduct a s = 0) := by
    ext s; simp only [Finset.mem_filter, and_congr_right_iff]; intro hs
    rw [add_dotProduct, show dotProduct (fun _ : Fin n ↦ (1 : ZMod 2)) s = 1 by
      simpa [dotProduct, paritySum] using hSW s hs]
    rcases zmod2_eq_zero_or_one (dotProduct a s) with h | h <;> simp [h, zmod2_add_self]
  rw [hcomp]
  exact Finset.card_filter_add_card_filter_not (s := S) (p := fun s ↦ dotProduct a s = 0)

/-- The real adjacency spectrum of the Levi incidence graph `I(D)` of a binary affine
construction `S ⊆ W` (`2 ≤ n`) equals `{|S|, -|S|}` together with `|S| - 2 |H ∩ S|` as `H` ranges
over all affine hyperplanes of `W`. -/
theorem roots_charpoly_adjMatrix_leviGraph_ag {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n → ZMod 2)) (hSW : ∀ s ∈ S, paritySum s = 1) :
    ((Configuration.leviGraph (EvenWeightPoint n)
        (AGSemiBiplaneBlock n S)).adjMatrix ℝ).charpoly.roots =
      {(S.card : ℝ), -(S.card : ℝ)} +
        (oddHyperplanesFinset n).val.map
          fun (H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) ↦
            (S.card : ℝ) -
              2 * (((H : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  let i₀ : Fin n := ⟨0, hn1⟩
  let P := EvenWeightPoint n; let L := AGSemiBiplaneBlock n S
  let G := Configuration.leviGraph P L
  let I := { a : Fin n → ZMod 2 // a i₀ = 0 }
  let w₀ : OddWeightPoint n := ⟨Pi.single i₀ 1, paritySum_single i₀⟩
  let ePL : P ≃ L :=
    ⟨fun y ↦ ⟨⟨y.val + w₀.val, by simp [y.parity_eq_zero, w₀.parity_eq_one]⟩⟩,
      fun b ↦ ⟨b.center.val + w₀.val,
        by simp [b.center.parity_eq_one, w₀.parity_eq_one, zmod2_add_self]⟩,
      fun y ↦ EvenWeightPoint.ext (zmod2_vec_add_cancel_right y.val w₀.val),
      fun b ↦ AGSemiBiplaneBlock.ext (OddWeightPoint.ext
        (zmod2_vec_add_cancel_right b.center.val w₀.val))⟩
  let N : Matrix P P ℝ := G.biadjMatrix.submatrix id ePL
  have hN_apply : ∀ x y : P, N x y = if x.val + y.val + w₀.val ∈ S then 1 else 0 := fun x y ↦ by
    dsimp only [N, G, P, L, ePL]
    simp only [Matrix.submatrix_apply, id_eq, SimpleGraph.biadjMatrix_apply,
      Configuration.leviGraph_adj_inl_inr, mem_agSemiBiplaneBlock_iff, Equiv.coe_fn_mk, add_assoc]
  have hN_symm : Nᵀ = N := by
    ext x y; rw [Matrix.transpose_apply, hN_apply, hN_apply, add_comm y.val x.val]
  have hNN : N * Nᵀ = G.biadjMatrix * G.biadjMatrixᵀ := by
    ext x y; simp only [N, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    exact Equiv.sum_comp ePL fun b ↦ G.biadjMatrix x b * G.biadjMatrix y b
  let χ : I → P → ℝ := fun a x ↦ signZMod2 (dotProduct a.1 x.val)
  let μ : I → ℝ := fun a ↦ ∑ s ∈ S, signZMod2 (dotProduct a.1 s)
  let M : Matrix P I ℝ := Matrix.of fun x a ↦ χ a x
  have hcardP : Fintype.card P = 2 ^ (n - 1) := card_evenWeightPoint hn1
  have hcardI : Fintype.card I = 2 ^ (n - 1) := by
    let eI : I ≃ ({ i : Fin n // i ≠ i₀ } → ZMod 2) :=
      ⟨fun a i ↦ a.1 i.1, fun f ↦ ⟨fun i ↦ if h : i = i₀ then 0 else f ⟨i, h⟩, by simp⟩,
        fun a ↦ Subtype.ext (funext fun i ↦ by
          by_cases h : i = i₀
          · subst h; simp [a.2]
          · simp [h]),
        fun f ↦ funext fun i ↦ by simp [i.2]⟩
    rw [Fintype.card_congr eI, Fintype.card_fun, ZMod.card,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hcardPI : Fintype.card P = Fintype.card I := hcardP.trans hcardI.symm
  let d : ℝ := (2 ^ (n - 1) : ℕ)
  have hMtM : Mᵀ * M = d • (1 : Matrix I I ℝ) := by
    ext a b; rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show ∑ x : P, Mᵀ a x * M x b = ∑ x : P, signZMod2 (dotProduct (a.1 + b.1) x.val) from
      Finset.sum_congr rfl fun x _ ↦ by simp [M, χ, add_dotProduct, signZMod2_add]]
    by_cases hab : a = b
    · subst hab; simp [zmod2_vec_add_self, signZMod2_zero, hcardP, d]
    · simp only [Matrix.one_apply_ne hab, mul_zero]
      obtain ⟨j, hj⟩ : ∃ j : Fin n, (a.1 + b.1) j = 1 := by
        by_contra hall; push Not at hall
        exact hab (Subtype.ext (zmod2_vec_add_eq_zero_iff.mp
          (funext fun j ↦ zmod2_eq_zero_of_ne_one (hall j))))
      let v : Fin n → ZMod 2 := Pi.single i₀ 1 + Pi.single j 1
      have hv_par : paritySum v = 0 := by simp [v, zmod2_add_self]
      have hcv : dotProduct (a.1 + b.1) v = 1 := by
        simp [v, dotProduct_add, dotProduct_single, a.2, b.2, hj]
      let τ : P ≃ P :=
        ⟨fun x ↦ ⟨x.val + v, by simp [x.parity_eq_zero, hv_par]⟩,
          fun x ↦ ⟨x.val + v, by simp [x.parity_eq_zero, hv_par]⟩,
          fun x ↦ EvenWeightPoint.ext (zmod2_vec_add_cancel_right x.val v),
          fun x ↦ EvenWeightPoint.ext (zmod2_vec_add_cancel_right x.val v)⟩
      have hneg : ∑ x : P, signZMod2 (dotProduct (a.1 + b.1) x.val) =
          -(∑ x : P, signZMod2 (dotProduct (a.1 + b.1) x.val)) := by
        calc ∑ x : P, signZMod2 (dotProduct (a.1 + b.1) x.val)
            = ∑ x : P, signZMod2 (dotProduct (a.1 + b.1) (τ x).val) := (Equiv.sum_comp τ _).symm
          _ = ∑ x : P, -signZMod2 (dotProduct (a.1 + b.1) x.val) :=
              Finset.sum_congr rfl fun x _ ↦ by
                simp [τ, dotProduct_add, hcv, signZMod2_add, signZMod2_one]
          _ = -(∑ x : P, signZMod2 (dotProduct (a.1 + b.1) x.val)) := by rw [Finset.sum_neg_distrib]
      linarith
  have hleft_inv : (d⁻¹ • Mᵀ) * M = (1 : Matrix I I ℝ) := by
    rw [Matrix.smul_mul, hMtM, smul_smul, inv_mul_cancel₀ (by positivity : d ≠ 0), one_smul]
  have hright_inv : M * (d⁻¹ • Mᵀ) = (1 : Matrix P P ℝ) :=
    (Matrix.mul_eq_one_comm_of_card_eq I P ℝ hcardPI.symm).mp hleft_inv
  have hNM : N * M = M * Matrix.diagonal μ := by
    ext x a; rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hsplit : ∑ y : P, N x y * M y a =
        ∑ y ∈ Finset.univ.filter (fun y : P ↦ x.val + y.val + w₀.val ∈ S), χ a y := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun y : P ↦ x.val + y.val + w₀.val ∈ S)]
      have hzero : ∑ y ∈ Finset.univ.filter (fun y : P ↦ ¬ x.val + y.val + w₀.val ∈ S),
          N x y * M y a = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by simp [hN_apply, (Finset.mem_filter.mp hy).2]
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun y hy ↦ by simp [hN_apply, M, (Finset.mem_filter.mp hy).2]
    have hbij : ∑ y ∈ Finset.univ.filter (fun y : P ↦ x.val + y.val + w₀.val ∈ S), χ a y =
        ∑ s ∈ S, signZMod2 (dotProduct a.1 (x.val + w₀.val + s)) :=
      Finset.sum_bij (fun y _ ↦ x.val + y.val + w₀.val)
        (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
        (fun _ _ _ _ h ↦ EvenWeightPoint.ext (by
          have h1 := congrArg (· + w₀.val) h; simp only [zmod2_vec_add_cancel_right] at h1
          simpa [zmod2_vec_add_cancel_left] using congrArg (x.val + ·) h1))
        (fun s hs ↦ ⟨⟨x.val + w₀.val + s, by
          simp [x.parity_eq_zero, w₀.parity_eq_one, hSW s hs, zmod2_add_self]⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have : x.val + (x.val + w₀.val + s) + w₀.val = s := by
              calc x.val + (x.val + w₀.val + s) + w₀.val
                  = (x.val + x.val) + (w₀.val + w₀.val) + s := by abel
                _ = s := by simp [zmod2_vec_add_self]
            rwa [this]⟩, by
            calc x.val + (x.val + w₀.val + s) + w₀.val
                = (x.val + x.val) + (w₀.val + w₀.val) + s := by abel
              _ = s := by simp [zmod2_vec_add_self]⟩)
        (fun y _ ↦ by
          dsimp [χ]; congr 2
          calc y.val = (x.val + x.val) + (w₀.val + w₀.val) + y.val := by simp [zmod2_vec_add_self]
            _ = x.val + w₀.val + (x.val + y.val + w₀.val) := by abel)
    rw [hsplit, hbij]
    dsimp [M, χ, μ]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [dotProduct_add, dotProduct_add, show dotProduct a.1 w₀.val = 0 by
        simp [w₀, dotProduct_single, a.2], add_zero, signZMod2_add]
  have hdiag : (d⁻¹ • Mᵀ) * ((N * Nᵀ) * M) = Matrix.diagonal (fun a : I ↦ (μ a) ^ 2) := by
    rw [hN_symm, Matrix.mul_assoc, hNM, ← Matrix.mul_assoc N M, hNM, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc, hleft_inv, Matrix.one_mul]
    congr 1; ext a; ring
  have hchar_NN : (N * Nᵀ).charpoly = ∏ a : I, (Polynomial.X - Polynomial.C ((μ a) ^ 2)) := by
    have hcomm := Matrix.charpoly_mul_comm_of_le (d⁻¹ • Mᵀ) ((N * Nᵀ) * M) hcardPI.le
    rw [hdiag, Matrix.charpoly_diagonal, Matrix.mul_assoc, hright_inv, Matrix.mul_one,
      hcardPI, Nat.sub_self, pow_zero, one_mul] at hcomm
    exact hcomm.symm
  have hroots_NN : (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots =
      Finset.univ.val.map fun a : I ↦ (μ a) ^ 2 := by
    rw [← hNN, hchar_NN, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hG_roots : (G.adjMatrix ℝ).charpoly.roots =
      Finset.univ.val.map μ + Finset.univ.val.map (fun a : I ↦ -(μ a)) := by
    rw [SimpleGraph.roots_charpoly_adjMatrix_eq_biadjMatrix_of_card_eq G
        (fun _ _ ↦ Configuration.not_leviGraph_adj_inl_inl)
        (fun _ _ ↦ Configuration.not_leviGraph_adj_inr_inr) (Fintype.card_congr ePL),
      hroots_NN, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs]
    simpa [Multiset.map_map, Function.comp_def] using
      multiset_map_abs_add_neg_abs (Finset.univ.val.map μ)
  let a₀ : I := ⟨0, rfl⟩
  have hμ0 : μ a₀ = (S.card : ℝ) := by simp [μ, a₀, signZMod2_zero]
  have hμ_hyp : ∀ a : Fin n → ZMod 2, -(∑ s ∈ S, signZMod2 (dotProduct a s)) =
      (S.card : ℝ) - 2 * (((oddAffineHyperplane n a : Set (Fin n → ZMod 2)) ∩
        (S : Set (Fin n → ZMod 2))).ncard : ℝ) := fun a ↦ by
    rw [ncard_inter_oddAffineHyperplane hSW a]
    have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun s ↦ dotProduct a s = 0)
      (fun s ↦ signZMod2 (dotProduct a s))).symm
    have h1 : ∑ s ∈ S.filter (fun s ↦ dotProduct a s = 0), signZMod2 (dotProduct a s) =
        ((S.filter (fun s ↦ dotProduct a s = 0)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_congr rfl fun s hs ↦ by simp [(Finset.mem_filter.mp hs).2, signZMod2_zero]
    have h2 : ∑ s ∈ S.filter (fun s ↦ ¬ dotProduct a s = 0), signZMod2 (dotProduct a s) =
        -((S.filter (fun s ↦ ¬ dotProduct a s = 0)).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s hs ↦ by
        simp [zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hs).2, signZMod2_one]
    have hcard_add : ((S.filter (fun s ↦ dotProduct a s = 0)).card : ℝ) +
        ((S.filter (fun s ↦ ¬ dotProduct a s = 0)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast
        Finset.card_filter_add_card_filter_not (s := S) (p := fun s ↦ dotProduct a s = 0)
    rw [hsplit, h1, h2]; linarith
  have hμ_hyp_compl : ∀ a : Fin n → ZMod 2, (∑ s ∈ S, signZMod2 (dotProduct a s)) =
      (S.card : ℝ) - 2 * (((oddAffineHyperplane n (a + fun _ ↦ 1) : Set (Fin n → ZMod 2)) ∩
        (S : Set (Fin n → ZMod 2))).ncard : ℝ) := fun a ↦ by
    have hadd : (((oddAffineHyperplane n a : Set (Fin n → ZMod 2)) ∩ (S : Set _)).ncard : ℝ) +
        (((oddAffineHyperplane n (a + fun _ ↦ 1) : Set (Fin n → ZMod 2)) ∩
          (S : Set _)).ncard : ℝ) = (S.card : ℝ) := by
      exact_mod_cast ncard_inter_add_compl hSW a
    linarith [hμ_hyp a]
  let fH : AffineSubspace (ZMod 2) (Fin n → ZMod 2) → ℝ :=
    fun H ↦ (S.card : ℝ) -
      2 * (((H : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard : ℝ)
  have hA_part : (Finset.univ.filter fun a : Fin n → ZMod 2 ↦ a ≠ 0 ∧ a ≠ fun _ ↦ 1) =
      (Finset.univ.erase a₀).image (fun a : I ↦ a.1) ∪
        (Finset.univ.erase a₀).image (fun a : I ↦ a.1 + fun _ ↦ 1) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Finset.mem_erase, and_true, ne_eq]
    constructor
    · rintro ⟨hb0, hb1⟩
      rcases zmod2_eq_zero_or_one (b i₀) with hb | hb
      · exact Or.inl ⟨⟨b, hb⟩, fun h ↦ hb0 (congrArg Subtype.val h), rfl⟩
      · exact Or.inr ⟨⟨b + fun _ ↦ 1, by simp [hb, zmod2_add_self]⟩,
          fun h ↦ hb1 (zmod2_vec_add_eq_zero_iff.mp (congrArg Subtype.val h)),
          zmod2_vec_add_cancel_right b (fun _ ↦ 1)⟩
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨fun h ↦ ha (Subtype.ext h), fun h ↦ by
          have := congrFun h i₀; rw [a.2] at this; exact absurd this (by decide)⟩
      · exact ⟨fun h ↦ by have := congrFun h i₀; simp [a.2] at this,
          fun h ↦ ha (Subtype.ext (by
            simpa [zmod2_vec_add_self] using zmod2_vec_add_eq_iff.mp h))⟩
  have hA_disj : Disjoint ((Finset.univ.erase a₀).image (fun a : I ↦ a.1))
      ((Finset.univ.erase a₀).image (fun a : I ↦ a.1 + fun _ ↦ 1)) := by
    rw [Finset.disjoint_left]; intro _ hx1 hx2
    obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨a₂, -, h⟩ := Finset.mem_image.mp hx2
    have := congrFun h i₀; simp [a₁.2, a₂.2] at this
  have hval_H : (oddHyperplanesFinset n).val.map fH =
      (Finset.univ.erase a₀).val.map (fun a : I ↦ -(μ a)) +
        (Finset.univ.erase a₀).val.map μ := by
    rw [oddHyperplanesFinset, Finset.map_val, Multiset.map_map, hA_part,
      ← Finset.disjUnion_eq_union _ _ hA_disj, Finset.disjUnion_val, Multiset.map_add,
      Finset.image_val_of_injOn (fun _ _ _ _ h ↦ Subtype.ext h),
      Finset.image_val_of_injOn (fun a₁ _ a₂ _ h ↦ Subtype.ext (by
        have h1 : a₁.1 + (fun _ ↦ (1 : ZMod 2)) + (fun _ ↦ 1) =
            a₂.1 + (fun _ ↦ 1) + (fun _ ↦ 1) := congrArg (· + fun _ ↦ 1) h
        rwa [zmod2_vec_add_cancel_right, zmod2_vec_add_cancel_right] at h1)),
      Multiset.map_map, Multiset.map_map]
    exact congrArg₂ (· + ·) (Multiset.map_congr rfl fun a _ ↦ (hμ_hyp a.1).symm)
      (Multiset.map_congr rfl fun a _ ↦ (hμ_hyp_compl a.1).symm)
  have huniv_split : (Finset.univ : Finset I).val = a₀ ::ₘ (Finset.univ.erase a₀).val := by
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ a₀)]
    rw [Finset.insert_val_of_notMem (Finset.notMem_erase a₀ _)]
  rw [hG_roots, hval_H, huniv_split, Multiset.map_cons, Multiset.map_cons, hμ0]
  have hpair : ({(S.card : ℝ), -(S.card : ℝ)} : Multiset ℝ) =
      (S.card : ℝ) ::ₘ {-(S.card : ℝ)} := rfl
  rw [hpair, Multiset.cons_add, Multiset.cons_add, Multiset.add_cons, Multiset.singleton_add,
    add_comm (Multiset.map (fun a : I ↦ -(μ a)) _)]

end HyperplanesAndWalshSpectrum

/-! ### Spectral Edge-Domination Lower Bound -/

section SpectralEdgeDominationBound

/-- The maximum intersection size `|H ∩ S|` over all affine hyperplanes `H` of `W` in `AG(n, 2)`. -/
noncomputable def maxHyperplaneIntersection (n : ℕ) (S : Finset (Fin n → ZMod 2)) : ℕ :=
  (oddHyperplanesFinset n).sup fun (H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) ↦
    ((H : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard

private lemma le_two_mul_of_forall_inter_le {n : ℕ} (hn : 2 ≤ n)
    {S : Finset (Fin n → ZMod 2)} (hSW : ∀ s ∈ S, paritySum s = 1) {m : ℕ}
    (hm : ∀ H ∈ oddHyperplanesFinset n,
      ((H : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard ≤ m) :
    S.card ≤ 2 * m := by
  let a : Fin n → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  have ha0 : a ≠ 0 := fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [a] at this
  have ha1 : a ≠ fun _ ↦ 1 := fun h ↦ by have := congrFun h ⟨1, by omega⟩; simp [a] at this
  have hH1 : oddAffineHyperplane n a ∈ oddHyperplanesFinset n :=
    Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0, ha1⟩, rfl⟩
  have hm1 := hm _ hH1
  have hm2 := hm _ (compl_mem_oddHyperplanesFinset ha0 ha1)
  have hadd := ncard_inter_add_compl hSW a
  omega

/-- The second largest adjacency eigenvalue of the binary affine semi-biplane Levi graph is at most
`2 * m - |S|`, where `m` upper-bounds every affine hyperplane intersection `|H ∩ S|`. -/
theorem secondEigenvalue_leviGraph_ag_le {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n → ZMod 2)) (hSW : ∀ s ∈ S, paritySum s = 1)
    (hspan : affineSpan (ZMod 2) (S : Set (Fin n → ZMod 2)) = oddWeightHyperplane n)
    (hnoPlane : IsAffinePlaneFree S) {m : ℕ}
    (hm : ∀ H ∈ oddHyperplanesFinset n,
      ((H : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard ≤ m) :
    have _ := isSemiBiplane_ag hn S hSW hspan hnoPlane
    (Configuration.leviGraph (EvenWeightPoint n) (AGSemiBiplaneBlock n S)).adjEigenvalues
      ⟨1, leviGraph_card_gt_one (P := EvenWeightPoint n) (L := AGSemiBiplaneBlock n S)
        (v := 2 ^ (n - 1)) (k := S.card) (lam := 2)⟩ ≤
      2 * (m : ℝ) - (S.card : ℝ) := by
  have := isSemiBiplane_ag hn S hSW hspan hnoPlane
  let G := Configuration.leviGraph (EvenWeightPoint n) (AGSemiBiplaneBlock n S)
  have hroots := roots_charpoly_adjMatrix_leviGraph_ag hn S hSW
  have hcons : (G.adjMatrix ℝ).charpoly.roots =
      (S.card : ℝ) ::ₘ ({-(S.card : ℝ)} +
        (oddHyperplanesFinset n).val.map
          fun (H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) ↦
            (S.card : ℝ) -
              2 * (((H : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard : ℝ)) := by
    change (G.adjMatrix ℝ).charpoly.roots = _ at hroots
    rw [hroots]
    have hpair : ({(S.card : ℝ), -(S.card : ℝ)} : Multiset ℝ) =
        (S.card : ℝ) ::ₘ {-(S.card : ℝ)} := rfl
    rw [hpair, Multiset.cons_add]
  refine G.adjEigenvalues_one_le_of_roots_charpoly_eq_cons
    (leviGraph_card_gt_one (P := EvenWeightPoint n) (L := AGSemiBiplaneBlock n S)
      (v := 2 ^ (n - 1)) (k := S.card) (lam := 2)) hcons ?_
  intro x hx
  rcases Multiset.mem_add.mp hx with hx1 | hx2
  · rw [Multiset.mem_singleton.mp hx1]; linarith [Nat.cast_nonneg (α := ℝ) m]
  · obtain ⟨H, hH, rfl⟩ := Multiset.mem_map.mp hx2
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hH
    obtain ⟨ha0, ha1⟩ := (Finset.mem_filter.mp ha).2
    have hmc := hm _ (compl_mem_oddHyperplanesFinset ha0 ha1)
    have hadd := ncard_inter_add_compl hSW a
    have hcast : (((oddAffineHyperplane n a : Set (Fin n → ZMod 2)) ∩
        (S : Set (Fin n → ZMod 2))).ncard : ℝ) + (m : ℝ) ≥ (S.card : ℝ) := by
      exact_mod_cast (by omega : S.card ≤
        ((oddAffineHyperplane n a : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard + m)
    dsimp only [Function.Embedding.coeFn_mk]
    linarith

/-- Spectral edge-domination lower bound for a binary affine semi-biplane in terms of any upper
bound `m` on affine hyperplane intersections `|H ∩ S|`. -/
theorem edgeDominationNumber_ge_of_agSemiBiplane_of_le {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n → ZMod 2)) (hSW : ∀ s ∈ S, paritySum s = 1)
    (hspan : affineSpan (ZMod 2) (S : Set (Fin n → ZMod 2)) = oddWeightHyperplane n)
    (hnoPlane : IsAffinePlaneFree S) {m : ℕ}
    (hm : ∀ H ∈ oddHyperplanesFinset n,
      ((H : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard ≤ m) :
    ((S.card : ℝ) / (m : ℝ)) * (2 : ℝ) ^ (n - 2) ≤
      (edgeDominationNumber (EvenWeightPoint n) (AGSemiBiplaneBlock n S) : ℝ) := by
  have := isSemiBiplane_ag hn S hSW hspan hnoPlane
  have hS2 : 2 ≤ S.card := two_le_card_of_affineSpan_eq_oddWeightHyperplane hn hspan
  have hS_le : S.card ≤ 2 * m := le_two_mul_of_forall_inter_le hn hSW hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hprop := edgeDominationNumber_ge_of_sis_secondEigenvalue
    (P := EvenWeightPoint n) (L := AGSemiBiplaneBlock n S)
    (v := 2 ^ (n - 1)) (k := S.card) (lam := 2)
  dsimp only at hprop
  have hlam2_le := secondEigenvalue_leviGraph_ag_le hn S hSW hspan hnoPlane hm
  set lam2 := (Configuration.leviGraph (EvenWeightPoint n) (AGSemiBiplaneBlock n S)).adjEigenvalues
    ⟨1, leviGraph_card_gt_one (P := EvenWeightPoint n) (L := AGSemiBiplaneBlock n S)
      (v := 2 ^ (n - 1)) (k := S.card) (lam := 2)⟩
  have hlam2_nn : 0 ≤ lam2 :=
    secondEigenvalue_leviGraph_nonneg (P := EvenWeightPoint n) (L := AGSemiBiplaneBlock n S)
      (v := 2 ^ (n - 1)) (k := S.card) (lam := 2)
  have hdiv : (S.card : ℝ) / (2 * (m : ℝ)) ≤ (S.card : ℝ) / (lam2 + (S.card : ℝ)) :=
    div_le_div_of_nonneg_left hk_pos.le (by linarith) (by linarith)
  have hv_eq : ((2 ^ (n - 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hstep : ((S.card : ℝ) / (m : ℝ)) * (2 : ℝ) ^ (n - 2) =
      (S.card : ℝ) / (2 * (m : ℝ)) * ((2 ^ (n - 1) : ℕ) : ℝ) := by
    rw [hv_eq]; field_simp [hm_pos.ne']
  rw [hstep]
  exact (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)).trans hprop

/-- Spectral edge-domination lower bound for a binary affine semi-biplane: if `m` is the maximum
intersection size of `S` with an affine hyperplane of `W`, then
`(S.card / m) * 2 ^ (n - 2) ≤ edgeDominationNumber`. -/
theorem edgeDominationNumber_ge_of_agSemiBiplane {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (Fin n → ZMod 2)) (hSW : ∀ s ∈ S, paritySum s = 1)
    (hspan : affineSpan (ZMod 2) (S : Set (Fin n → ZMod 2)) = oddWeightHyperplane n)
    (hnoPlane : IsAffinePlaneFree S) :
    ((S.card : ℝ) / (maxHyperplaneIntersection n S : ℝ)) * (2 : ℝ) ^ (n - 2) ≤
      (edgeDominationNumber (EvenWeightPoint n) (AGSemiBiplaneBlock n S) : ℝ) :=
  edgeDominationNumber_ge_of_agSemiBiplane_of_le hn S hSW hspan hnoPlane fun _ hH ↦
    Finset.le_sup (f := fun (H : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) ↦
      ((H : Set (Fin n → ZMod 2)) ∩ (S : Set (Fin n → ZMod 2))).ncard) hH

end SpectralEdgeDominationBound

end Papers.arxiv_2211_14339

end
