module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Gutiérrez, Hugo Parlier, Paul Turner,
   "Quadratis Puzzles", arXiv:2208.01367, https://arxiv.org/abs/2208.01367. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01367.Defs

import Mathlib.Tactic.FinCases

/-!
# Quadratis Puzzles: Concrete Boards, Configurations, and Genus Computations

Formalization of the concrete square-tiled boards, pastings, configuration counts, and Euler genus
computations for Figures 1, 2, and 3 from `QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`).

## Main declarations

- `Papers.arxiv_2208_01367.fig1Squares`, `Papers.arxiv_2208_01367.fig1Origami`: the 19-square
  planar shape and non-standard pasting from Figure 1, proved connected with 9 vertices and
  topological genus 6.
- `Papers.arxiv_2208_01367.gridSquares`, `Papers.arxiv_2208_01367.gridTorusOrigami`,
  `Papers.arxiv_2208_01367.gridEquiv`: the $N \times N$ torus board under `standardPasting`,
  proved connected with `cornerPerm = 1`, $N^2$ vertices, and topological genus 1 for `1 ≤ N`.
- `Papers.arxiv_2208_01367.crossSquares`, `Papers.arxiv_2208_01367.crossOrigami`,
  `Papers.arxiv_2208_01367.crossScheme`, `Papers.arxiv_2208_01367.fig3Config`,
  `Papers.arxiv_2208_01367.crossHomeConfig`: the 9-square cross board from Figure 2(b), proved
  connected with 7 vertices and topological genus 2, together with the 630-configuration `(1, 4, 4)`
  color scheme and five configurations from Figure 3.

## Source correspondence

`QuadratisPuzzlesFinalVersion.tex` (`arXiv:2208.01367`):
- Section *Defining puzzles* (L70–L125): `fig1Squares`, `fig1Origami`,
  `fig1Origami_ne_standardPasting`, `gridSquares`, `gridTorusOrigami`, `crossSquares`,
  `crossOrigami`, `crossScheme`, `card_crossConfig`, `fig3Config`, `crossHomeConfig`.
- Section *Relationships to moduli theory* (L192–L194): `fig1Origami_isConnected`,
  `genus_fig1Origami`, `crossOrigami_isConnected`, `genus_crossOrigami`.

## Formalization notes

None in this module (see `Papers/arxiv_2208_01367/README.md` under `## Formalization Notes` for
the Figure 8(b) configuration count).
-/

public section

namespace Papers.arxiv_2208_01367

open scoped Nat

section OrbitHelpers

private lemma vertex_card_of_orbit_map {Sq : Type*} [Finite Sq]
    (O : Dynamics.Origami Sq) {k : ℕ} (f : Sq → Fin k)
    (hinv : ∀ s : Sq, f (O.cornerPerm s) = f s)
    (hsurj : Function.Surjective f)
    (hinj : ∀ s t : Sq, f s = f t → O.cornerPerm.SameCycle s t) :
    Nat.card O.Vertices = k := by
  have := Fintype.ofFinite Sq
  have hzpow : ∀ (n : ℤ) (s : Sq), f ((O.cornerPerm ^ n) s) = f s := by
    intro n s
    induction n using Int.induction_on generalizing s with
    | zero => simp
    | succ m ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hinv, ih]
    | pred m ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      have h' : f (O.cornerPerm⁻¹ s) = f (O.cornerPerm (O.cornerPerm⁻¹ s)) :=
        (hinv (O.cornerPerm⁻¹ s)).symm
      change f (O.cornerPerm⁻¹ s) = f (O.cornerPerm (O.cornerPerm.symm s)) at h'
      rw [O.cornerPerm.apply_symm_apply] at h'
      exact (ih (O.cornerPerm⁻¹ s)).trans h'
  have hwell : ∀ s₁ s₂ : Sq, O.cornerPerm.SameCycle s₁ s₂ → f s₁ = f s₂ := by
    rintro s₁ s₂ ⟨n, rfl⟩
    exact (hzpow n s₁).symm
  let g : O.Vertices → Fin k := Quotient.lift f fun s₁ s₂ h ↦ hwell s₁ s₂ h
  have hg_bij : Function.Bijective g := by
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨s₁, rfl⟩ := O.vertexMk_surjective v₁
      obtain ⟨s₂, rfl⟩ := O.vertexMk_surjective v₂
      exact (O.vertexMk_eq_iff s₁ s₂).mpr (hinj s₁ s₂ hv)
    · obtain ⟨s, rfl⟩ := hsurj i
      exact ⟨O.vertexMk s, rfl⟩
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_bijective hg_bij).trans (Fintype.card_fin k)

private lemma sameCycle_of_canon {Sq : Type*} (σ : Equiv.Perm Sq) {k : ℕ}
    (f : Sq → Fin k) (r : Fin k → Sq) (pos : Sq → ℕ)
    (hreach : ∀ s : Sq, σ^[pos s] (r (f s)) = s) :
    ∀ s t : Sq, f s = f t → σ.SameCycle s t := by
  have hiter : ∀ (n : ℕ) (x : Sq), (σ ^ n) x = σ^[n] x := by
    intro n x
    induction n generalizing x with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
  intro s t h
  have h1 : σ.SameCycle (r (f s)) s := ⟨(pos s : ℤ), by rw [zpow_natCast, hiter, hreach s]⟩
  have h2 : σ.SameCycle (r (f t)) t := ⟨(pos t : ℤ), by rw [zpow_natCast, hiter, hreach t]⟩
  rw [← h] at h2
  exact h1.symm.trans h2

private lemma monodromy_orbit_step_a {Sq : Type*} (O : Dynamics.Origami Sq) {s₀ s : Sq}
    (hs : ∃ g ∈ O.monodromySubgroup, g s₀ = s) :
    ∃ g ∈ O.monodromySubgroup, g s₀ = O.σa s := by
  obtain ⟨g, hg, rfl⟩ := hs
  exact ⟨O.σa * g, Subgroup.mul_mem _ O.σa_mem_monodromySubgroup hg, rfl⟩

private lemma monodromy_orbit_step_b {Sq : Type*} (O : Dynamics.Origami Sq) {s₀ s : Sq}
    (hs : ∃ g ∈ O.monodromySubgroup, g s₀ = s) :
    ∃ g ∈ O.monodromySubgroup, g s₀ = O.σb s := by
  obtain ⟨g, hg, rfl⟩ := hs
  exact ⟨O.σb * g, Subgroup.mul_mem _ O.σb_mem_monodromySubgroup hg, rfl⟩

end OrbitHelpers

section Figure1Board

/-- The 19-square planar shape shown in Figure 1 of the paper. -/
def fig1Squares : Finset (ℤ × ℤ) :=
  { (2, 5),
    (0, 4), (1, 4), (2, 4), (3, 4),
    (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (5, 3),
    (0, 2), (2, 2), (3, 2), (4, 2),
    (0, 1), (1, 1), (2, 1),
    (0, 0) }

/-- The Figure 1 shape contains exactly 19 unit squares. -/
theorem card_fig1Squares : fig1Squares.card = 19 := by decide

private def fig1NextA (p : ℤ × ℤ) : ℤ × ℤ :=
  match p with
  | (2, 5) => (0, 4)
  | (3, 4) => (0, 2)
  | (5, 3) => (0, 3)
  | (0, 2) => (2, 2)
  | (4, 2) => (0, 1)
  | (2, 1) => (0, 0)
  | (0, 0) => (2, 5)
  | (x, y) => (x + 1, y)

private def fig1PrevA (p : ℤ × ℤ) : ℤ × ℤ :=
  match p with
  | (0, 4) => (2, 5)
  | (0, 2) => (3, 4)
  | (0, 3) => (5, 3)
  | (2, 2) => (0, 2)
  | (0, 1) => (4, 2)
  | (0, 0) => (2, 1)
  | (2, 5) => (0, 0)
  | (x, y) => (x - 1, y)

private def fig1NextB (p : ℤ × ℤ) : ℤ × ℤ :=
  match p with
  | (0, 4) => (0, 0)
  | (1, 1) => (1, 3)
  | (1, 4) => (2, 1)
  | (2, 5) => (3, 2)
  | (3, 4) => (4, 2)
  | (4, 3) => (5, 3)
  | (5, 3) => (1, 1)
  | (x, y) => (x, y + 1)

private def fig1PrevB (p : ℤ × ℤ) : ℤ × ℤ :=
  match p with
  | (0, 0) => (0, 4)
  | (1, 3) => (1, 1)
  | (2, 1) => (1, 4)
  | (3, 2) => (2, 5)
  | (4, 2) => (3, 4)
  | (5, 3) => (4, 3)
  | (1, 1) => (5, 3)
  | (x, y) => (x, y - 1)

private lemma fig1NextA_mem {p : ℤ × ℤ} (hp : p ∈ fig1Squares) :
    fig1NextA p ∈ fig1Squares :=
  (by decide : ∀ q ∈ fig1Squares, fig1NextA q ∈ fig1Squares) p hp

private lemma fig1PrevA_mem {p : ℤ × ℤ} (hp : p ∈ fig1Squares) :
    fig1PrevA p ∈ fig1Squares :=
  (by decide : ∀ q ∈ fig1Squares, fig1PrevA q ∈ fig1Squares) p hp

private lemma fig1PrevA_nextA {p : ℤ × ℤ} (hp : p ∈ fig1Squares) :
    fig1PrevA (fig1NextA p) = p :=
  (by decide : ∀ q ∈ fig1Squares, fig1PrevA (fig1NextA q) = q) p hp

private lemma fig1NextA_prevA {p : ℤ × ℤ} (hp : p ∈ fig1Squares) :
    fig1NextA (fig1PrevA p) = p :=
  (by decide : ∀ q ∈ fig1Squares, fig1NextA (fig1PrevA q) = q) p hp

private lemma fig1NextB_mem {p : ℤ × ℤ} (hp : p ∈ fig1Squares) :
    fig1NextB p ∈ fig1Squares :=
  (by decide : ∀ q ∈ fig1Squares, fig1NextB q ∈ fig1Squares) p hp

private lemma fig1PrevB_mem {p : ℤ × ℤ} (hp : p ∈ fig1Squares) :
    fig1PrevB p ∈ fig1Squares :=
  (by decide : ∀ q ∈ fig1Squares, fig1PrevB q ∈ fig1Squares) p hp

private lemma fig1PrevB_nextB {p : ℤ × ℤ} (hp : p ∈ fig1Squares) :
    fig1PrevB (fig1NextB p) = p :=
  (by decide : ∀ q ∈ fig1Squares, fig1PrevB (fig1NextB q) = q) p hp

private lemma fig1NextB_prevB {p : ℤ × ℤ} (hp : p ∈ fig1Squares) :
    fig1NextB (fig1PrevB p) = p :=
  (by decide : ∀ q ∈ fig1Squares, fig1NextB (fig1PrevB q) = q) p hp

/-- The non-standard 19-square board defined by Figures 1(b) and 1(c). -/
def fig1Origami : Dynamics.Origami fig1Squares where
  σa :=
    { toFun := fun s ↦ ⟨fig1NextA s.1, fig1NextA_mem s.2⟩
      invFun := fun s ↦ ⟨fig1PrevA s.1, fig1PrevA_mem s.2⟩
      left_inv := fun s ↦ Subtype.ext (fig1PrevA_nextA s.2)
      right_inv := fun s ↦ Subtype.ext (fig1NextA_prevA s.2) }
  σb :=
    { toFun := fun s ↦ ⟨fig1NextB s.1, fig1NextB_mem s.2⟩
      invFun := fun s ↦ ⟨fig1PrevB s.1, fig1PrevB_mem s.2⟩
      left_inv := fun s ↦ Subtype.ext (fig1PrevB_nextB s.2)
      right_inv := fun s ↦ Subtype.ext (fig1NextB_prevB s.2) }

/-- The Figure 1 pasting is not the standard pasting on `fig1Squares`. -/
theorem fig1Origami_ne_standardPasting : fig1Origami ≠ standardPasting fig1Squares := by
  intro h
  have hwrap : ((standardPasting fig1Squares).σa ⟨(0, 0), by decide⟩).1 = (0, 0) :=
    standardPasting_σa_of_right_notMem ⟨(0, 0), by decide⟩ 0 (by decide) le_rfl (by decide)
      (fun x hx1 hx2 ↦ by
        obtain rfl : x = 0 := by dsimp only at hx2; omega
        decide)
  have h1 : (fig1Origami.σa ⟨(0, 0), by decide⟩).1 = (2, 5) := rfl
  have h2 := congrArg
    (fun O : Dynamics.Origami fig1Squares ↦ (O.σa ⟨(0, 0), by decide⟩).1) h
  rw [h1, hwrap] at h2
  exact absurd h2 (by decide)

private lemma fig1_from_03 (s : fig1Squares) :
    ∃ g ∈ fig1Origami.monodromySubgroup, g ⟨(0, 3), by decide⟩ = s := by
  let R (p : ℤ × ℤ) (hp : p ∈ fig1Squares) : Prop :=
    ∃ g ∈ fig1Origami.monodromySubgroup, g ⟨(0, 3), by decide⟩ = ⟨p, hp⟩
  have h03 : R (0, 3) (by decide) := ⟨1, Subgroup.one_mem _, rfl⟩
  have h13 : R (1, 3) (by decide) := monodromy_orbit_step_a fig1Origami h03
  have h23 : R (2, 3) (by decide) := monodromy_orbit_step_a fig1Origami h13
  have h33 : R (3, 3) (by decide) := monodromy_orbit_step_a fig1Origami h23
  have h43 : R (4, 3) (by decide) := monodromy_orbit_step_a fig1Origami h33
  have h53 : R (5, 3) (by decide) := monodromy_orbit_step_a fig1Origami h43
  have h04 : R (0, 4) (by decide) := monodromy_orbit_step_b fig1Origami h03
  have h14 : R (1, 4) (by decide) := monodromy_orbit_step_b fig1Origami h13
  have h24 : R (2, 4) (by decide) := monodromy_orbit_step_b fig1Origami h23
  have h34 : R (3, 4) (by decide) := monodromy_orbit_step_b fig1Origami h33
  have h25 : R (2, 5) (by decide) := monodromy_orbit_step_b fig1Origami h24
  have h00 : R (0, 0) (by decide) := monodromy_orbit_step_b fig1Origami h04
  have h01 : R (0, 1) (by decide) := monodromy_orbit_step_b fig1Origami h00
  have h02 : R (0, 2) (by decide) := monodromy_orbit_step_b fig1Origami h01
  have h11 : R (1, 1) (by decide) := monodromy_orbit_step_b fig1Origami h53
  have h21 : R (2, 1) (by decide) := monodromy_orbit_step_b fig1Origami h14
  have h22 : R (2, 2) (by decide) := monodromy_orbit_step_a fig1Origami h02
  have h32 : R (3, 2) (by decide) := monodromy_orbit_step_a fig1Origami h22
  have h42 : R (4, 2) (by decide) := monodromy_orbit_step_a fig1Origami h32
  rcases s with ⟨p, hp⟩
  fin_cases hp <;>
    (first
      | exact h03 | exact h13 | exact h23 | exact h33 | exact h43 | exact h53
      | exact h04 | exact h14 | exact h24 | exact h34 | exact h25 | exact h00
      | exact h01 | exact h02 | exact h11 | exact h21 | exact h22 | exact h32 | exact h42)

/-- The Figure 1 board is a connected surface. -/
theorem fig1Origami_isConnected : fig1Origami.IsConnected := by
  refine ⟨⟨⟨(0, 3), by decide⟩⟩, ⟨fun s₁ s₂ ↦ ?_⟩⟩
  obtain ⟨g₁, hg₁, rfl⟩ := fig1_from_03 s₁
  obtain ⟨g₂, hg₂, rfl⟩ := fig1_from_03 s₂
  exact ⟨⟨g₂ * g₁⁻¹, Subgroup.mul_mem _ hg₂ (Subgroup.inv_mem _ hg₁)⟩, by
    change (g₂ * g₁⁻¹) (g₁ _) = _
    simp⟩

private def fig1OrbitId (s : fig1Squares) : Fin 9 :=
  match s.1 with
  | (0, 4) | (1, 4) | (2, 5) | (2, 4) | (5, 3) => 0
  | (0, 0) | (4, 3) | (3, 4) | (2, 1) => 1
  | (0, 3) => 2
  | (1, 3) => 3
  | (2, 3) => 4
  | (3, 3) | (4, 2) => 5
  | (0, 1) | (1, 1) | (0, 2) => 6
  | (2, 2) => 7
  | (3, 2) => 8
  | _ => 0

private def fig1OrbitRep : Fin 9 → fig1Squares
  | 0 => ⟨(0, 4), by decide⟩
  | 1 => ⟨(0, 0), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(1, 3), by decide⟩
  | 4 => ⟨(2, 3), by decide⟩
  | 5 => ⟨(3, 3), by decide⟩
  | 6 => ⟨(0, 1), by decide⟩
  | 7 => ⟨(2, 2), by decide⟩
  | 8 => ⟨(3, 2), by decide⟩

private def fig1OrbitPos (s : fig1Squares) : ℕ :=
  match s.1 with
  | (0, 4) => 0 | (1, 4) => 1 | (2, 5) => 2 | (2, 4) => 3 | (5, 3) => 4
  | (0, 0) => 0 | (4, 3) => 1 | (3, 4) => 2 | (2, 1) => 3
  | (3, 3) => 0 | (4, 2) => 1
  | (0, 1) => 0 | (1, 1) => 1 | (0, 2) => 2
  | _ => 0

private lemma fig1_cornerPerm_inv (s : fig1Squares) :
    fig1OrbitId (fig1Origami.cornerPerm s) = fig1OrbitId s := by
  rcases s with ⟨p, hp⟩
  fin_cases hp <;> rfl

private lemma fig1_cornerPerm_reach (s : fig1Squares) :
    fig1Origami.cornerPerm^[fig1OrbitPos s] (fig1OrbitRep (fig1OrbitId s)) = s := by
  rcases s with ⟨p, hp⟩
  fin_cases hp <;> rfl

/-- The Figure 1 board has exactly 9 vertices. -/
theorem card_vertices_fig1Origami : Fintype.card fig1Origami.Vertices = 9 := by
  rw [← Nat.card_eq_fintype_card]
  refine vertex_card_of_orbit_map fig1Origami fig1OrbitId fig1_cornerPerm_inv ?_
    (sameCycle_of_canon fig1Origami.cornerPerm fig1OrbitId fig1OrbitRep fig1OrbitPos
      fig1_cornerPerm_reach)
  intro i
  exact ⟨fig1OrbitRep i, by fin_cases i <;> rfl⟩

/-- The Figure 1 board is a genus 6 surface. -/
theorem genus_fig1Origami : fig1Origami.genus = 6 := by
  have : Nonempty fig1Squares := ⟨⟨(0, 3), by decide⟩⟩
  rw [Dynamics.Origami.genus_of_nonempty, Fintype.card_coe, card_fig1Squares,
    card_vertices_fig1Origami]

end Figure1Board

section GridTorus

/-- The planar $N \times N$ integer grid square `[0, N) × [0, N)`. -/
def gridSquares (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Ico (0 : ℤ) N) ×ˢ (Finset.Ico (0 : ℤ) N)

lemma mem_gridSquares_iff {N : ℕ} {p : ℤ × ℤ} :
    p ∈ gridSquares N ↔ 0 ≤ p.1 ∧ p.1 < N ∧ 0 ≤ p.2 ∧ p.2 < N := by
  simp only [gridSquares, Finset.mem_product, Finset.mem_Ico]
  omega

/-- The $N \times N$ square grid has cardinality $N^2$. -/
@[simp]
theorem card_gridSquares (N : ℕ) : (gridSquares N).card = N * N := by
  simp only [gridSquares, Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- Coordinate equivalence between `Fin N × Fin N` and `gridSquares N`. -/
def gridEquiv (N : ℕ) : Fin N × Fin N ≃ gridSquares N where
  toFun p := ⟨(p.1.1, p.2.1), mem_gridSquares_iff.mpr
    ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.2, Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.2⟩⟩
  invFun s :=
    have hs := mem_gridSquares_iff.mp s.2
    (⟨s.1.1.toNat, by omega⟩, ⟨s.1.2.toNat, by omega⟩)
  left_inv p := by
    ext <;> simp
  right_inv s := by
    have hs := mem_gridSquares_iff.mp s.2
    ext <;> simp [hs.1, hs.2.2.1]

@[simp]
lemma gridEquiv_apply_val (N : ℕ) (p : Fin N × Fin N) :
    (gridEquiv N p).1 = ((p.1.1 : ℤ), (p.2.1 : ℤ)) := by rfl

/-- Standard $N \times N$ torus board. -/
def gridTorusOrigami (N : ℕ) : Dynamics.Origami (gridSquares N) :=
  standardPasting (gridSquares N)

lemma gridTorusOrigami_def (N : ℕ) :
    gridTorusOrigami N = standardPasting (gridSquares N) := by rfl

/-- Horizontal step on `gridTorusOrigami N` shifts `(i, j)` to `(i + 1, j)` modulo `N`. -/
@[simp]
theorem gridTorusOrigami_σa_apply {N : ℕ} [NeZero N] (i j : Fin N) :
    (gridTorusOrigami N).σa (gridEquiv N (i, j)) = gridEquiv N (i + 1, j) := by
  apply Subtype.ext
  have hlt1 : 1 < N ∨ N = 1 := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    omega
  by_cases hlt : i.1 + 1 < N
  · have hmem : ((i.1 : ℤ) + 1, (j.1 : ℤ)) ∈ gridSquares N :=
      mem_gridSquares_iff.mpr ⟨by omega, by omega, by omega, Int.ofNat_lt.mpr j.2⟩
    have hstep := standardPasting_σa_of_right_mem (gridEquiv N (i, j)) hmem
    have h1 : (1 : Fin N).1 = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
    have hadd : (i + 1).1 = i.1 + 1 := by
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
    simpa [gridTorusOrigami_def, hadd] using hstep
  · have hi : i.1 + 1 = N := by omega
    have hnot : ((i.1 : ℤ) + 1, (j.1 : ℤ)) ∉ gridSquares N := by
      rw [mem_gridSquares_iff]; omega
    have hwrap := standardPasting_σa_of_right_notMem (gridEquiv N (i, j)) 0 hnot
      (by simp only [gridEquiv_apply_val]; omega)
      (by rw [mem_gridSquares_iff]; simp only [gridEquiv_apply_val]; omega)
      (fun x hx1 hx2 ↦ mem_gridSquares_iff.mpr
        ⟨hx1, by simp only [gridEquiv_apply_val] at hx2; omega,
          by simp only [gridEquiv_apply_val]; omega, Int.ofNat_lt.mpr j.2⟩)
    have hadd : (i + 1).1 = 0 := by
      rcases hlt1 with hN | rfl
      · have h1 : (1 : Fin N).1 = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt hN
        rw [Fin.val_add, h1, hi, Nat.mod_self]
      · exact Nat.lt_one_iff.mp (i + 1).2
    simpa [gridTorusOrigami_def, hadd] using hwrap

/-- Vertical step on `gridTorusOrigami N` shifts `(i, j)` to `(i, j + 1)` modulo `N`. -/
@[simp]
theorem gridTorusOrigami_σb_apply {N : ℕ} [NeZero N] (i j : Fin N) :
    (gridTorusOrigami N).σb (gridEquiv N (i, j)) = gridEquiv N (i, j + 1) := by
  apply Subtype.ext
  have hlt1 : 1 < N ∨ N = 1 := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    omega
  by_cases hlt : j.1 + 1 < N
  · have hmem : ((i.1 : ℤ), (j.1 : ℤ) + 1) ∈ gridSquares N :=
      mem_gridSquares_iff.mpr ⟨by omega, Int.ofNat_lt.mpr i.2, by omega, by omega⟩
    have hstep := standardPasting_σb_of_up_mem (gridEquiv N (i, j)) hmem
    have h1 : (1 : Fin N).1 = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt (by omega)
    have hadd : (j + 1).1 = j.1 + 1 := by
      rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
    simpa [gridTorusOrigami_def, hadd] using hstep
  · have hj : j.1 + 1 = N := by omega
    have hnot : ((i.1 : ℤ), (j.1 : ℤ) + 1) ∉ gridSquares N := by
      rw [mem_gridSquares_iff]; omega
    have hwrap := standardPasting_σb_of_up_notMem (gridEquiv N (i, j)) 0 hnot
      (by simp only [gridEquiv_apply_val]; omega)
      (by rw [mem_gridSquares_iff]; simp only [gridEquiv_apply_val]; omega)
      (fun y hy1 hy2 ↦ mem_gridSquares_iff.mpr
        ⟨by simp only [gridEquiv_apply_val]; omega, Int.ofNat_lt.mpr i.2,
          hy1, by simp only [gridEquiv_apply_val] at hy2; omega⟩)
    have hadd : (j + 1).1 = 0 := by
      rcases hlt1 with hN | rfl
      · have h1 : (1 : Fin N).1 = 1 := by change 1 % N = 1; exact Nat.mod_eq_of_lt hN
        rw [Fin.val_add, h1, hj, Nat.mod_self]
      · exact Nat.lt_one_iff.mp (j + 1).2
    simpa [gridTorusOrigami_def, hadd] using hwrap

private lemma gridTorusOrigami_σa_pow {N : ℕ} [NeZero N] (i j : Fin N) (k : ℕ) :
    ((gridTorusOrigami N).σa ^ k) (gridEquiv N (i, j)) =
      gridEquiv N (i + Fin.ofNat N k, j) := by
  induction k generalizing i with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, gridTorusOrigami_σa_apply]
    have hsucc : Fin.ofNat N (m + 1) = Fin.ofNat N m + 1 :=
      Fin.ext (by simp [Fin.val_add])
    rw [hsucc, ← add_assoc]

private lemma gridTorusOrigami_σb_pow {N : ℕ} [NeZero N] (i j : Fin N) (k : ℕ) :
    ((gridTorusOrigami N).σb ^ k) (gridEquiv N (i, j)) =
      gridEquiv N (i, j + Fin.ofNat N k) := by
  induction k generalizing j with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, gridTorusOrigami_σb_apply]
    have hsucc : Fin.ofNat N (m + 1) = Fin.ofNat N m + 1 :=
      Fin.ext (by simp [Fin.val_add])
    rw [hsucc, ← add_assoc]

/-- Horizontal cycle characterization on `gridTorusOrigami N`: two squares lie in the same row
iff they share the same $y$-coordinate `j`. -/
@[simp]
theorem gridTorusOrigami_σa_sameCycle_iff {N : ℕ} [NeZero N] (i j i' j' : Fin N) :
    (gridTorusOrigami N).σa.SameCycle (gridEquiv N (i, j)) (gridEquiv N (i', j')) ↔ j = j' := by
  constructor
  · rintro ⟨m, hm⟩
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, gridTorusOrigami_σa_pow] at hm
      exact congrArg Prod.snd ((gridEquiv N).injective hm)
    · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, gridTorusOrigami_σa_pow] at hm
      exact congrArg Prod.snd ((gridEquiv N).injective hm)
  · rintro rfl
    refine ⟨((i' - i).1 : ℤ), ?_⟩
    rw [zpow_natCast, gridTorusOrigami_σa_pow]
    have hsub : Fin.ofNat N (i' - i).1 = i' - i := Fin.ext (by simp)
    rw [hsub, add_sub_cancel]

/-- Vertical cycle characterization on `gridTorusOrigami N`: two squares lie in the same column
iff they share the same $x$-coordinate `i`. -/
@[simp]
theorem gridTorusOrigami_σb_sameCycle_iff {N : ℕ} [NeZero N] (i j i' j' : Fin N) :
    (gridTorusOrigami N).σb.SameCycle (gridEquiv N (i, j)) (gridEquiv N (i', j')) ↔ i = i' := by
  constructor
  · rintro ⟨m, hm⟩
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast, gridTorusOrigami_σb_pow] at hm
      exact congrArg Prod.fst ((gridEquiv N).injective hm)
    · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, gridTorusOrigami_σb_pow] at hm
      exact congrArg Prod.fst ((gridEquiv N).injective hm)
  · rintro rfl
    refine ⟨((j' - j).1 : ℤ), ?_⟩
    rw [zpow_natCast, gridTorusOrigami_σb_pow]
    have hsub : Fin.ofNat N (j' - j).1 = j' - j := Fin.ext (by simp)
    rw [hsub, add_sub_cancel]

/-- Action of a horizontal push move on the `N × N` torus board. -/
theorem horizMovePerm_gridTorusOrigami {N : ℕ} [NeZero N] (i j i' j' : Fin N) :
    horizMovePerm (gridTorusOrigami N) (gridEquiv N (i, j)) (gridEquiv N (i', j')) =
      gridEquiv N (if j = j' then i' + 1 else i', j') := by
  classical
  rw [horizMovePerm_apply]
  by_cases h : j = j' <;> simp [h]

/-- Action of a vertical push move on the `N × N` torus board. -/
theorem vertMovePerm_gridTorusOrigami {N : ℕ} [NeZero N] (i j i' j' : Fin N) :
    vertMovePerm (gridTorusOrigami N) (gridEquiv N (i, j)) (gridEquiv N (i', j')) =
      gridEquiv N (i', if i = i' then j' + 1 else j') := by
  classical
  rw [vertMovePerm_apply]
  by_cases h : i = i' <;> simp [h]

/-- The chroma-squares color scheme on `N × N`: `N` colors with `N` squares each. -/
def chromaScheme (N : ℕ) : Fin N → ℕ := fun _ ↦ N

@[simp]
lemma chromaScheme_apply (N : ℕ) (c : Fin N) : chromaScheme N c = N := by rfl

/-- On the $N \times N$ torus board, horizontal and vertical shifts commute, so `cornerPerm = 1`. -/
@[simp]
theorem gridTorusOrigami_cornerPerm {N : ℕ} [NeZero N] :
    (gridTorusOrigami N).cornerPerm = 1 := by
  ext1 s
  obtain ⟨⟨i, j⟩, rfl⟩ := (gridEquiv N).surjective s
  rw [Equiv.Perm.one_apply, Dynamics.Origami.cornerPerm_apply]
  rw [gridTorusOrigami_σb_apply, gridTorusOrigami_σa_apply]
  have h1 : (gridTorusOrigami N).σb⁻¹ (gridEquiv N (i + 1, j + 1)) = gridEquiv N (i + 1, j) := by
    rw [Equiv.Perm.inv_eq_iff_eq, gridTorusOrigami_σb_apply]
  have h2 : (gridTorusOrigami N).σa⁻¹ (gridEquiv N (i + 1, j)) = gridEquiv N (i, j) := by
    rw [Equiv.Perm.inv_eq_iff_eq, gridTorusOrigami_σa_apply]
  rw [h1, h2]

/-- The $N \times N$ torus board is connected whenever `1 ≤ N`. -/
theorem gridTorusOrigami_isConnected (N : ℕ) (hN : 1 ≤ N) :
    (gridTorusOrigami N).IsConnected := by
  rw [gridTorusOrigami_def, standardPasting_def]
  let R : Dynamics.PolysquareRegion :=
    { squares := gridSquares N, horizWalls := ∅, vertWalls := ∅ }
  have hc0 : (0, 0) ∈ R.squares := mem_gridSquares_iff.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩
  refine Dynamics.PolysquareRegion.IsConnected.isConnected_toOrigami
    (Dynamics.PolysquareRegion.isConnected_of_star hc0 fun c hc ↦ ?_)
  obtain ⟨hx0, hxN, hy0, hyN⟩ := mem_gridSquares_iff.mp hc
  have hrow : ∀ k : ℕ, (k : ℤ) < N → Relation.ReflTransGen R.CanStep (0, 0) (k, 0) := by
    intro k hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ m ih =>
      refine Relation.ReflTransGen.tail (ih (by omega)) (Or.inl ⟨⟨?_, ?_, ?_⟩, rfl⟩)
      · exact mem_gridSquares_iff.mpr ⟨by omega, by omega, le_rfl, by omega⟩
      · exact mem_gridSquares_iff.mpr ⟨by omega, by omega, le_rfl, by omega⟩
      · exact Finset.notMem_empty _
  have hcol : ∀ (x : ℤ) (k : ℕ), 0 ≤ x → x < N → (k : ℤ) < N →
      Relation.ReflTransGen R.CanStep (x, 0) (x, k) := by
    intro x k hx1 hx2 hk
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ m ih =>
      refine Relation.ReflTransGen.tail (ih (by omega))
        (Or.inr (Or.inr (Or.inl ⟨⟨?_, ?_, ?_⟩, rfl⟩)))
      · exact mem_gridSquares_iff.mpr ⟨hx1, hx2, by omega, by omega⟩
      · exact mem_gridSquares_iff.mpr ⟨hx1, hx2, by omega, by omega⟩
      · exact Finset.notMem_empty _
  have h1 := hrow c.1.toNat (by omega)
  have h2 := hcol c.1 c.2.toNat hx0 hxN (by omega)
  rw [Int.toNat_of_nonneg hx0] at h1
  rw [Int.toNat_of_nonneg hy0] at h2
  exact h1.trans h2

/-- The $N \times N$ torus board has $N^2$ vertices when `1 ≤ N`. -/
@[simp]
theorem card_vertices_gridTorusOrigami (N : ℕ) (hN : 1 ≤ N) :
    Fintype.card (gridTorusOrigami N).Vertices = N * N := by
  have : NeZero N := ⟨by omega⟩
  have hbij : Function.Bijective (gridTorusOrigami N).vertexMk := by
    refine ⟨fun s₁ s₂ h ↦ ?_, (gridTorusOrigami N).vertexMk_surjective⟩
    rw [Dynamics.Origami.vertexMk_eq_iff, gridTorusOrigami_cornerPerm] at h
    rcases h with ⟨k, hk⟩
    simpa using hk
  rw [← Fintype.card_of_bijective hbij, Fintype.card_coe, card_gridSquares]

/-- The $N \times N$ torus board has topological genus 1 whenever `1 ≤ N`. -/
theorem genus_gridTorusOrigami (N : ℕ) (hN : 1 ≤ N) :
    (gridTorusOrigami N).genus = 1 := by
  have : Nonempty (gridSquares N) :=
    ⟨⟨(0, 0), mem_gridSquares_iff.mpr ⟨le_rfl, by omega, le_rfl, by omega⟩⟩⟩
  rw [Dynamics.Origami.genus_of_nonempty, Fintype.card_coe, card_gridSquares,
    card_vertices_gridTorusOrigami N hN, Nat.sub_self, Nat.zero_div, zero_add]

end GridTorus

section CrossBoard

/-- The 9-square cross-shaped planar board shown in Figure 2(b). -/
def crossSquares : Finset (ℤ × ℤ) :=
  { (-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0),
    (0, -2), (0, -1), (0, 1), (0, 2) }

/-- `crossSquares` has cardinality 9. -/
theorem card_crossSquares : crossSquares.card = 9 := by decide

/-- Standard pasting of `crossSquares` (Figure 2(b)). -/
def crossOrigami : Dynamics.Origami crossSquares :=
  standardPasting crossSquares

lemma crossOrigami_def : crossOrigami = standardPasting crossSquares := by rfl

private def crossNextA (p : ℤ × ℤ) : ℤ × ℤ :=
  match p with
  | (-2, 0) => (-1, 0)
  | (-1, 0) => (0, 0)
  | (0, 0) => (1, 0)
  | (1, 0) => (2, 0)
  | (2, 0) => (-2, 0)
  | _ => p

private def crossPrevA (p : ℤ × ℤ) : ℤ × ℤ :=
  match p with
  | (-1, 0) => (-2, 0)
  | (0, 0) => (-1, 0)
  | (1, 0) => (0, 0)
  | (2, 0) => (1, 0)
  | (-2, 0) => (2, 0)
  | _ => p

private def crossNextB (p : ℤ × ℤ) : ℤ × ℤ :=
  match p with
  | (0, -2) => (0, -1)
  | (0, -1) => (0, 0)
  | (0, 0) => (0, 1)
  | (0, 1) => (0, 2)
  | (0, 2) => (0, -2)
  | _ => p

private def crossPrevB (p : ℤ × ℤ) : ℤ × ℤ :=
  match p with
  | (0, -1) => (0, -2)
  | (0, 0) => (0, -1)
  | (0, 1) => (0, 0)
  | (0, 2) => (0, 1)
  | (0, -2) => (0, 2)
  | _ => p

/-- Horizontal step formula for `crossOrigami`. -/
theorem crossOrigami_σa_val (s : crossSquares) :
    (crossOrigami.σa s).1 = match s.1 with
      | (-2, 0) => (-1, 0)
      | (-1, 0) => (0, 0)
      | (0, 0) => (1, 0)
      | (1, 0) => (2, 0)
      | (2, 0) => (-2, 0)
      | p => p := by
  rw [crossOrigami_def]
  rcases s with ⟨p, hp⟩
  fin_cases hp
  · exact standardPasting_σa_of_right_mem ⟨(-2, 0), by decide⟩ (by decide)
  · exact standardPasting_σa_of_right_mem ⟨(-1, 0), by decide⟩ (by decide)
  · exact standardPasting_σa_of_right_mem ⟨(0, 0), by decide⟩ (by decide)
  · exact standardPasting_σa_of_right_mem ⟨(1, 0), by decide⟩ (by decide)
  · exact standardPasting_σa_of_right_notMem ⟨(2, 0), by decide⟩ (-2) (by decide)
      (by dsimp only; omega) (by decide) fun x hx1 hx2 ↦ by
        dsimp only at hx2
        rcases (by omega : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2) with
          rfl | rfl | rfl | rfl | rfl <;> decide
  · exact standardPasting_σa_of_right_notMem ⟨(0, -2), by decide⟩ 0 (by decide) le_rfl
      (by decide) fun x hx1 hx2 ↦ by
        dsimp only at hx2; obtain rfl : x = 0 := by omega
        decide
  · exact standardPasting_σa_of_right_notMem ⟨(0, -1), by decide⟩ 0 (by decide) le_rfl
      (by decide) fun x hx1 hx2 ↦ by
        dsimp only at hx2; obtain rfl : x = 0 := by omega
        decide
  · exact standardPasting_σa_of_right_notMem ⟨(0, 1), by decide⟩ 0 (by decide) le_rfl
      (by decide) fun x hx1 hx2 ↦ by
        dsimp only at hx2; obtain rfl : x = 0 := by omega
        decide
  · exact standardPasting_σa_of_right_notMem ⟨(0, 2), by decide⟩ 0 (by decide) le_rfl
      (by decide) fun x hx1 hx2 ↦ by
        dsimp only at hx2; obtain rfl : x = 0 := by omega
        decide

/-- Vertical step formula for `crossOrigami`. -/
theorem crossOrigami_σb_val (s : crossSquares) :
    (crossOrigami.σb s).1 = match s.1 with
      | (0, -2) => (0, -1)
      | (0, -1) => (0, 0)
      | (0, 0) => (0, 1)
      | (0, 1) => (0, 2)
      | (0, 2) => (0, -2)
      | p => p := by
  rw [crossOrigami_def]
  rcases s with ⟨p, hp⟩
  fin_cases hp
  · exact standardPasting_σb_of_up_notMem ⟨(-2, 0), by decide⟩ 0 (by decide) le_rfl
      (by decide) fun y hy1 hy2 ↦ by
        dsimp only at hy2; obtain rfl : y = 0 := by omega
        decide
  · exact standardPasting_σb_of_up_notMem ⟨(-1, 0), by decide⟩ 0 (by decide) le_rfl
      (by decide) fun y hy1 hy2 ↦ by
        dsimp only at hy2; obtain rfl : y = 0 := by omega
        decide
  · exact standardPasting_σb_of_up_mem ⟨(0, 0), by decide⟩ (by decide)
  · exact standardPasting_σb_of_up_notMem ⟨(1, 0), by decide⟩ 0 (by decide) le_rfl
      (by decide) fun y hy1 hy2 ↦ by
        dsimp only at hy2; obtain rfl : y = 0 := by omega
        decide
  · exact standardPasting_σb_of_up_notMem ⟨(2, 0), by decide⟩ 0 (by decide) le_rfl
      (by decide) fun y hy1 hy2 ↦ by
        dsimp only at hy2; obtain rfl : y = 0 := by omega
        decide
  · exact standardPasting_σb_of_up_mem ⟨(0, -2), by decide⟩ (by decide)
  · exact standardPasting_σb_of_up_mem ⟨(0, -1), by decide⟩ (by decide)
  · exact standardPasting_σb_of_up_mem ⟨(0, 1), by decide⟩ (by decide)
  · exact standardPasting_σb_of_up_notMem ⟨(0, 2), by decide⟩ (-2) (by decide)
      (by dsimp only; omega) (by decide) fun y hy1 hy2 ↦ by
        dsimp only at hy2
        rcases (by omega : y = -2 ∨ y = -1 ∨ y = 0 ∨ y = 1 ∨ y = 2) with
          rfl | rfl | rfl | rfl | rfl <;> decide

/-- The Figure 2(b) cross board is connected. -/
theorem crossOrigami_isConnected : crossOrigami.IsConnected := by
  rw [crossOrigami_def, standardPasting_def]
  let R : Dynamics.PolysquareRegion :=
    { squares := crossSquares, horizWalls := ∅, vertWalls := ∅ }
  have hc0 : (0, 0) ∈ R.squares := by decide
  refine Dynamics.PolysquareRegion.IsConnected.isConnected_toOrigami
    (Dynamics.PolysquareRegion.isConnected_of_star hc0 fun c hc ↦ ?_)
  have h10 : R.CanStep (0, 0) (1, 0) := Or.inl ⟨by decide, rfl⟩
  have h20 : R.CanStep (1, 0) (2, 0) := Or.inl ⟨by decide, rfl⟩
  have hm10 : R.CanStep (0, 0) (-1, 0) := Or.inr (Or.inl ⟨by decide, rfl⟩)
  have hm20 : R.CanStep (-1, 0) (-2, 0) := Or.inr (Or.inl ⟨by decide, rfl⟩)
  have h01 : R.CanStep (0, 0) (0, 1) := Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))
  have h02 : R.CanStep (0, 1) (0, 2) := Or.inr (Or.inr (Or.inl ⟨by decide, rfl⟩))
  have h0m1 : R.CanStep (0, 0) (0, -1) := Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))
  have h0m2 : R.CanStep (0, -1) (0, -2) := Or.inr (Or.inr (Or.inr ⟨by decide, rfl⟩))
  fin_cases hc
  · exact (Relation.ReflTransGen.single hm10).tail hm20
  · exact Relation.ReflTransGen.single hm10
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h10
  · exact (Relation.ReflTransGen.single h10).tail h20
  · exact (Relation.ReflTransGen.single h0m1).tail h0m2
  · exact Relation.ReflTransGen.single h0m1
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h02

private lemma cross_σa_eq (s : crossSquares) :
    crossOrigami.σa s = ⟨crossNextA s.1, by rcases s with ⟨p, hp⟩; fin_cases hp <;> decide⟩ := by
  apply Subtype.ext
  rw [crossOrigami_σa_val]
  rcases s with ⟨p, hp⟩
  fin_cases hp <;> rfl

private lemma cross_σb_eq (s : crossSquares) :
    crossOrigami.σb s = ⟨crossNextB s.1, by rcases s with ⟨p, hp⟩; fin_cases hp <;> decide⟩ := by
  apply Subtype.ext
  rw [crossOrigami_σb_val]
  rcases s with ⟨p, hp⟩
  fin_cases hp <;> rfl

private lemma cross_σa_inv_eq (s : crossSquares) :
    crossOrigami.σa⁻¹ s = ⟨crossPrevA s.1, by rcases s with ⟨p, hp⟩; fin_cases hp <;> decide⟩ := by
  rw [Equiv.Perm.inv_eq_iff_eq, cross_σa_eq]
  apply Subtype.ext
  rcases s with ⟨p, hp⟩
  fin_cases hp <;> rfl

private lemma cross_σb_inv_eq (s : crossSquares) :
    crossOrigami.σb⁻¹ s = ⟨crossPrevB s.1, by rcases s with ⟨p, hp⟩; fin_cases hp <;> decide⟩ := by
  rw [Equiv.Perm.inv_eq_iff_eq, cross_σb_eq]
  apply Subtype.ext
  rcases s with ⟨p, hp⟩
  fin_cases hp <;> rfl

private lemma cross_cornerPerm_val (s : crossSquares) :
    (crossOrigami.cornerPerm s).1 = match s.1 with
      | (-1, 0) => (0, -1)
      | (0, -1) => (0, 0)
      | (0, 0) => (-1, 0)
      | p => p := by
  rw [Dynamics.Origami.cornerPerm_apply, cross_σb_eq, cross_σa_eq, cross_σb_inv_eq,
    cross_σa_inv_eq]
  rcases s with ⟨p, hp⟩
  fin_cases hp <;> rfl

private def crossOrbitId (s : crossSquares) : Fin 7 :=
  match s.1 with
  | (-2, 0) => 0
  | (-1, 0) | (0, -1) | (0, 0) => 1
  | (1, 0) => 2
  | (2, 0) => 3
  | (0, -2) => 4
  | (0, 1) => 5
  | (0, 2) => 6
  | _ => 0

/-- The Figure 2(b) cross board has exactly 7 vertices. -/
theorem card_vertices_crossOrigami : Fintype.card crossOrigami.Vertices = 7 := by
  rw [← Nat.card_eq_fintype_card]
  refine vertex_card_of_orbit_map crossOrigami crossOrbitId ?_ ?_ ?_
  · intro s
    have hval := cross_cornerPerm_val s
    rcases s with ⟨p, hp⟩
    fin_cases hp <;> simp [crossOrbitId, hval]
  · intro i
    fin_cases i
    · exact ⟨⟨(-2, 0), by decide⟩, by decide⟩
    · exact ⟨⟨(0, 0), by decide⟩, by decide⟩
    · exact ⟨⟨(1, 0), by decide⟩, by decide⟩
    · exact ⟨⟨(2, 0), by decide⟩, by decide⟩
    · exact ⟨⟨(0, -2), by decide⟩, by decide⟩
    · exact ⟨⟨(0, 1), by decide⟩, by decide⟩
    · exact ⟨⟨(0, 2), by decide⟩, by decide⟩
  · intro s t h
    have hc1 : crossOrigami.cornerPerm ⟨(-1, 0), by decide⟩ = ⟨(0, -1), by decide⟩ :=
      Subtype.ext (cross_cornerPerm_val ⟨(-1, 0), by decide⟩)
    have hc2 : crossOrigami.cornerPerm ⟨(0, -1), by decide⟩ = ⟨(0, 0), by decide⟩ :=
      Subtype.ext (cross_cornerPerm_val ⟨(0, -1), by decide⟩)
    have hc3 : crossOrigami.cornerPerm ⟨(0, 0), by decide⟩ = ⟨(-1, 0), by decide⟩ :=
      Subtype.ext (cross_cornerPerm_val ⟨(0, 0), by decide⟩)
    rcases s with ⟨ps, hps⟩
    rcases t with ⟨pt, hpt⟩
    fin_cases hps <;> fin_cases hpt <;> simp only [crossOrbitId] at h <;>
      first
      | contradiction
      | exact Equiv.Perm.SameCycle.refl _ _
      | exact ⟨1, by simpa using hc1⟩
      | exact ⟨2, by simpa [pow_two] using (congrArg crossOrigami.cornerPerm hc1).trans hc2⟩
      | exact ⟨1, by simpa using hc2⟩
      | exact ⟨2, by simpa [pow_two] using (congrArg crossOrigami.cornerPerm hc2).trans hc3⟩
      | exact ⟨1, by simpa using hc3⟩
      | exact ⟨2, by simpa [pow_two] using (congrArg crossOrigami.cornerPerm hc3).trans hc1⟩

/-- The Figure 2(b) cross board is a genus 2 double-torus surface. -/
theorem genus_crossOrigami : crossOrigami.genus = 2 := by
  have : Nonempty crossSquares := ⟨⟨(0, 0), by decide⟩⟩
  rw [Dynamics.Origami.genus_of_nonempty, Fintype.card_coe, card_crossSquares,
    card_vertices_crossOrigami]

/-- The `(1, 4, 4)` color scheme of Figure 3 (`0` = pink, `1` = blue, `2` = purple). -/
def crossScheme : Fin 3 → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 4

@[simp]
theorem crossScheme_zero : crossScheme 0 = 1 := by rfl

@[simp]
theorem crossScheme_one : crossScheme 1 = 4 := by rfl

@[simp]
theorem crossScheme_two : crossScheme 2 = 4 := by rfl

/-- There are exactly 630 configurations on the cross board for the `(1, 4, 4)` scheme. -/
theorem card_crossConfig :
    Fintype.card (Config crossSquares (Fin 3) crossScheme) = 630 := by
  have hsum : ∑ c : Fin 3, crossScheme c = Fintype.card crossSquares := by
    rw [Fintype.card_coe, card_crossSquares]; decide
  have hmul := card_config_mul_prod_factorial crossSquares (Fin 3) crossScheme hsum
  rw [Fintype.card_coe, card_crossSquares] at hmul
  have hprod : ∏ c : Fin 3, (crossScheme c)! = 576 := by decide
  have h9 : 9! = 630 * 576 := by decide
  rw [hprod, h9] at hmul
  exact Nat.mul_right_cancel (by positivity) hmul

/-- The five concrete `(1, 4, 4)` configurations illustrated in Figure 3. -/
def fig3Config (i : Fin 5) : Config crossSquares (Fin 3) crossScheme where
  color s := match i, s.1 with
    | 0, (0, 0) => 0
    | 0, (-1, 0) | 0, (1, 0) | 0, (0, 1) | 0, (0, -1) => 1
    | 1, (0, 1) => 0
    | 1, (-2, 0) | 1, (-1, 0) | 1, (1, 0) | 1, (2, 0) => 1
    | 2, (-2, 0) => 0
    | 2, (0, 0) | 2, (1, 0) | 2, (0, -1) | 2, (0, -2) => 1
    | 3, (2, 0) => 0
    | 3, (-2, 0) | 3, (-1, 0) | 3, (1, 0) | 3, (0, -1) => 1
    | 4, (0, 0) => 0
    | 4, (-2, 0) | 4, (2, 0) | 4, (0, -2) | 4, (0, 2) => 1
    | _, _ => 2
  card_fiber c := by
    fin_cases i <;> fin_cases c <;> decide

/-- The five Figure 3 configurations are pairwise distinct. -/
theorem fig3Config_injective : Function.Injective fig3Config := by
  intro i j hij
  have hc : ∀ p : ℤ × ℤ, (hp : p ∈ crossSquares) →
      (fig3Config i).color ⟨p, hp⟩ = (fig3Config j).color ⟨p, hp⟩ :=
    fun p hp ↦ congrArg (fun f : Config crossSquares (Fin 3) crossScheme ↦ f.color ⟨p, hp⟩) hij
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact absurd (hc (0, 0) (by decide)) (by decide)
    | exact absurd (hc (0, 1) (by decide)) (by decide)

/-- Home configuration (`fig3Config 0`) for the `(1, 4, 4)` cross-board puzzle. -/
def crossHomeConfig : Config crossSquares (Fin 3) crossScheme :=
  fig3Config 0

end CrossBoard

end Papers.arxiv_2208_01367
