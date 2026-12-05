module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob van den Berg, Henk Don, "An OSSS-type
   inequality for uniformly drawn subsets of fixed size", arXiv:2210.16100,
   https://arxiv.org/abs/2210.16100. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16100.BoxGeometry

/-!
# Schramm–Steif Boundary-Cut Exploration Decision Trees

Formalization of the boundary-cut exploration decision trees of Schramm and Steif (`\cite{SS10}`,
Section 4) as adapted in Section 3.2 of Jacob van den Berg and
Henk Don, *"An OSSS-type inequality for uniformly drawn subsets of fixed size"*,
`arXiv:2210.16100`:

1. **Boundary-cut exploration walks** (`upperCutWalk`, `lowerCutWalk`): shifted rhombus boundary
   orbits (`rhombusBaseEdge`), four-arc corner geometry, and the two-exploration characterization
   of `horizCrossingEvent R` (`schrammSteif_crossing_iff`).
2. **Adaptive decision tree** (`schrammSteifTree`): adaptive querying of unexamined box sites
   along `upperCutWalk` followed by `lowerCutWalk`, with full determination
   (`determinesAt_schrammSteifTree`) and explored-face containment
   (`exploredFaces_of_isRevealed_schrammSteifTree`).

## Main declarations

- `Papers.arxiv_2210_16100.upperCutWalk`,
  `Papers.arxiv_2210_16100.lowerCutWalk`,
  `Papers.arxiv_2210_16100.schrammSteif_crossing_iff`.
- `Papers.arxiv_2210_16100.schrammSteifFaces`,
  `Papers.arxiv_2210_16100.schrammSteifTree`,
  `Papers.arxiv_2210_16100.determinesAt_and_revealed_subset_schrammSteifTree`,
  `Papers.arxiv_2210_16100.determinesAt_schrammSteifTree`,
  `Papers.arxiv_2210_16100.exploredFaces_of_isRevealed_schrammSteifTree`.

## Source correspondence

- Section 3.2: `upperCutWalk`, `lowerCutWalk`,
  `schrammSteif_crossing_iff`, `schrammSteifTree`, `determinesAt_schrammSteifTree`,
  `exploredFaces_of_isRevealed_schrammSteifTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_16100

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Section 1: Boundary-Cut Exploration Walks on `hexRhombus (R - 1)` -/

section BoundaryCutWalks

/-- Shifted boundary edge `(bdryNext (hexRhombus n))^[s] (hexEdge5 (0, 0))`. -/
def rhombusBaseEdge (n s : ℕ) : HexDirEdge :=
  (bdryNext (hexRhombus n))^[s] (hexEdge5 (0, 0))

theorem rhombusBaseEdge_mem (n s : ℕ) :
    rhombusBaseEdge n s ∈ bdryEdges (hexRhombus n) :=
  bdryNext_iterate_mem (rhombusCycle_zero_mem n) s

theorem bdryNext_iterate_rhombusBaseEdge (n s k : ℕ) :
    (bdryNext (hexRhombus n))^[k] (rhombusBaseEdge n s) =
      rhombusCycle n ((s + k) % (8 * n + 6)) := by
  rw [rhombusBaseEdge, ← Function.iterate_add_apply, Nat.add_comm,
    ← bdryOrbitLen_hexRhombus n, ← bdryNext_iterate_mod (rhombusCycle_zero_mem n) (s + k),
    bdryOrbitLen_hexRhombus n,
    bdryNext_iterate_hexRhombus n (Nat.le_of_lt (Nat.mod_lt _ (by omega)))]

theorem bdryOrbitLen_rhombusBaseEdge (n s : ℕ) :
    bdryOrbitLen (hexRhombus n) (rhombusBaseEdge n s) = 8 * n + 6 := by
  have hret : (bdryNext (hexRhombus n))^[8 * n + 6] (hexEdge5 (0, 0)) = hexEdge5 (0, 0) :=
    bdryOrbitLen_hexRhombus n ▸ (bdryOrbitLen_spec (rhombusCycle_zero_mem n)).2.1
  let γ : ℕ → HexDirEdge := fun k ↦ (bdryNext (hexRhombus n))^[s + k] (hexEdge5 (0, 0))
  have hγ0 : γ 0 = rhombusBaseEdge n s := by dsimp only [γ]; rw [Nat.add_zero]; rfl
  rw [← hγ0]
  refine bdryOrbitLen_eq_of_cycle (by omega) (hγ0.symm ▸ rhombusBaseEdge_mem n s)
    (fun k _ ↦ by
      dsimp only [γ]
      rw [show s + (k + 1) = (s + k) + 1 by omega, Function.iterate_succ_apply'])
    ?_ ?_
  · dsimp only [γ]
    rw [Nat.add_zero, Function.iterate_add_apply, hret]
    rfl
  · intro k hk0 hkN heq
    dsimp only [γ] at heq
    rw [Nat.add_zero] at heq
    have hstep := congrArg ((bdryNext (hexRhombus n))^[((8 * n + 6) - s % (8 * n + 6))]) heq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at hstep
    have hmod : (bdryNext (hexRhombus n))^[s] (hexEdge5 (0, 0)) =
        (bdryNext (hexRhombus n))^[s % (8 * n + 6)] (hexEdge5 (0, 0)) := by
      have hm := (bdryNext_iterate_mod (rhombusCycle_zero_mem n) s).symm
      rwa [bdryOrbitLen_hexRhombus n] at hm
    have h1 : (bdryNext (hexRhombus n))^[8 * n + 6 - s % (8 * n + 6) + s] (hexEdge5 (0, 0)) =
        hexEdge5 (0, 0) := by
      rw [Function.iterate_add_apply, hmod, ← Function.iterate_add_apply,
        show 8 * n + 6 - s % (8 * n + 6) + s % (8 * n + 6) = 8 * n + 6 by
          have := Nat.mod_lt s (show 0 < 8 * n + 6 by omega); omega, hret]
    have h2 : (bdryNext (hexRhombus n))^[8 * n + 6 - s % (8 * n + 6) + (s + k)]
        (hexEdge5 (0, 0)) = (bdryNext (hexRhombus n))^[k] (hexEdge5 (0, 0)) := by
      rw [show 8 * n + 6 - s % (8 * n + 6) + (s + k) =
          k + (8 * n + 6 - s % (8 * n + 6) + s) by omega, Function.iterate_add_apply, h1]
    rw [h1, h2] at hstep
    exact (bdryOrbitLen_spec (rhombusCycle_zero_mem n)).2.2 k hk0
      (by rw [bdryOrbitLen_hexRhombus]; exact hkN) hstep

private lemma mod_sub_of_lt {a b : ℕ} (h1 : b ≤ a) (h2 : a < 2 * b) : a % b = a - b := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

private lemma hexLeft_rhombusCycle {n m : ℕ} (hm : m < 8 * n + 6) :
    hexLeft (rhombusCycle n m) =
      if m < 2 * n + 2 then (((m / 2 : ℕ) : ℤ), (0 : ℤ))
      else if m < 4 * n + 3 then ((n : ℤ), (((m - (2 * n + 2)) / 2 : ℕ) : ℤ))
      else if m < 6 * n + 5 then ((n : ℤ) - (((m - (4 * n + 3)) / 2 : ℕ) : ℤ), (n : ℤ))
      else ((0 : ℤ), (n : ℤ) - (((m - (6 * n + 5)) / 2 : ℕ) : ℤ)) := by
  have hrc : rhombusCycle n m =
      if m < 2 * n + 2 then
        if m % 2 = 0 then hexEdge5 ((m / 2 : ℕ), 0) else hexEdge0 ((m / 2 : ℕ), 0)
      else if m < 4 * n + 3 then
        if (m - (2 * n + 2)) % 2 = 0 then hexEdge1 (n, ((m - (2 * n + 2)) / 2 : ℕ))
        else hexEdge2 (n, ((m - (2 * n + 2)) / 2 : ℕ))
      else if m < 6 * n + 5 then
        if (m - (4 * n + 3)) % 2 = 0 then hexEdge2 ((n : ℤ) - ((m - (4 * n + 3)) / 2 : ℕ), n)
        else hexEdge3 ((n : ℤ) - ((m - (4 * n + 3)) / 2 : ℕ), n)
      else if m < 8 * n + 6 then
        if (m - (6 * n + 5)) % 2 = 0 then hexEdge4 (0, (n : ℤ) - ((m - (6 * n + 5)) / 2 : ℕ))
        else hexEdge5 (0, (n : ℤ) - ((m - (6 * n + 5)) / 2 : ℕ))
      else hexEdge5 (0, 0) := rfl
  rw [hrc]
  split_ifs <;>
    (ext <;> simp only [hexLeft_hexEdge0, hexLeft_hexEdge1, hexLeft_hexEdge2,
      hexLeft_hexEdge3, hexLeft_hexEdge4, hexLeft_hexEdge5])

private lemma rhombusCycle_corner_of_even {n c : ℕ} (hc : c ≤ 4 * n + 2)
    (hc_range : c ≤ 2 * n + 1 ∨ c = 3 * n + 2) :
    hexLeft (rhombusCycle n (2 * c)) = hexLeft (rhombusCycle n (2 * c + 1)) := by
  rw [hexLeft_rhombusCycle (by omega), hexLeft_rhombusCycle (by omega)]
  split_ifs
  all_goals first
    | (exfalso; omega)
    | (simp only [Prod.mk.injEq]; constructor <;>
        first | exact True.intro | { congr 1; omega })

/-- Upper Schramm–Steif boundary-cut exploration walk $\beta_{v_0}$ on `hexRhombus (R - 1)` for
target height `y₀ : Fin R`, starting at $(R - 1, y_0)$ with `rhombusRight ∩ {y ≤ y₀}` colored
`true` and stopping upon hitting `rhombusLeft ∪ rhombusBottom`. -/
def upperCutWalk {R : ℕ} (_hR : 2 ≤ R) (y₀ : Fin R) (σ : (ℤ × ℤ) → Bool) : List HexDirEdge :=
  let n := R - 1
  let e₁ := rhombusBaseEdge n (2 * n + 1)
  let M₁ := 2 * y₀.1 + 2
  exploreWalk (hexRhombus n) (bdryBeta (hexRhombus n) e₁ M₁) σ
    (fun e ↦ decide (e ∈ bdryArc (hexRhombus n) e₁ (4 * n + 4) (8 * n + 6)))
    (startEdge (hexRhombus n) e₁ M₁ σ)

/-- Lower Schramm–Steif dual boundary-cut exploration walk $\beta'_{v_0}$ on `hexRhombus (R - 1)`
for target height `y₀ : Fin R`, starting at $(R - 1, y_0)$ on `fun p ↦ !σ p` with
`rhombusBottom ∪ (rhombusRight ∩ {y ≤ y₀})` colored `true` in `!σ` and stopping upon hitting
`rhombusTop ∪ rhombusLeft`. -/
def lowerCutWalk {R : ℕ} (_hR : 2 ≤ R) (y₀ : Fin R) (σ : (ℤ × ℤ) → Bool) : List HexDirEdge :=
  let n := R - 1
  let e₂ := rhombusBaseEdge n 0
  let M₂ := 2 * n + 2 + 2 * y₀.1 + 1
  exploreWalk (hexRhombus n) (bdryBeta (hexRhombus n) e₂ M₂) (fun p ↦ !σ p)
    (fun e ↦ decide (e ∈ bdryArc (hexRhombus n) e₂ (4 * n + 4) (8 * n + 6)))
    (startEdge (hexRhombus n) e₂ M₂ (fun p ↦ !σ p))

/-- Definitional expansion of `upperCutWalk`. -/
theorem upperCutWalk_def {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) (σ : (ℤ × ℤ) → Bool) :
    upperCutWalk hR y₀ σ =
      let n := R - 1
      let e₁ := rhombusBaseEdge n (2 * n + 1)
      let M₁ := 2 * y₀.1 + 2
      exploreWalk (hexRhombus n) (bdryBeta (hexRhombus n) e₁ M₁) σ
        (fun e ↦ decide (e ∈ bdryArc (hexRhombus n) e₁ (4 * n + 4) (8 * n + 6)))
        (startEdge (hexRhombus n) e₁ M₁ σ) := rfl

/-- Definitional expansion of `lowerCutWalk`. -/
theorem lowerCutWalk_def {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) (σ : (ℤ × ℤ) → Bool) :
    lowerCutWalk hR y₀ σ =
      let n := R - 1
      let e₂ := rhombusBaseEdge n 0
      let M₂ := 2 * n + 2 + 2 * y₀.1 + 1
      exploreWalk (hexRhombus n) (bdryBeta (hexRhombus n) e₂ M₂) (fun p ↦ !σ p)
        (fun e ↦ decide (e ∈ bdryArc (hexRhombus n) e₂ (4 * n + 4) (8 * n + 6)))
        (startEdge (hexRhombus n) e₂ M₂ (fun p ↦ !σ p)) := rfl

/-- Whether the upper boundary-cut exploration walk hits `rhombusLeft (R - 1)`. -/
def upperCutHits {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) (σ : (ℤ × ℤ) → Bool) : Prop :=
  let n := R - 1
  (upperCutWalk hR y₀ σ).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈
    bdryArc (hexRhombus n) (rhombusBaseEdge n (2 * n + 1)) (4 * n + 4) (6 * n + 5)

/-- Whether the dual lower boundary-cut exploration walk hits `rhombusTop (R - 1)`. -/
def lowerCutHits {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) (σ : (ℤ × ℤ) → Bool) : Prop :=
  let n := R - 1
  (lowerCutWalk hR y₀ σ).getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈
    bdryArc (hexRhombus n) (rhombusBaseEdge n 0) (4 * n + 4) (6 * n + 5)

theorem isFourArcCorners_upperCut {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) :
    IsFourArcCorners (hexRhombus (R - 1)) (rhombusBaseEdge (R - 1) (2 * (R - 1) + 1))
      (2 * y₀.1 + 2) (4 * (R - 1) + 4) (6 * (R - 1) + 5) := by
  have hy₀ : y₀.1 ≤ R - 1 := by omega
  set n := R - 1
  have hn : n = R - 1 := rfl
  refine
    { k2_pos := by omega
      k2_lt_k3 := by omega
      k3_lt_k4 := by omega
      k4_lt_N := by rw [bdryOrbitLen_rhombusBaseEdge]; omega
      corner0 := ?_
      corner2 := ?_
      corner3 := ?_
      corner4 := ?_ }
  · conv_rhs => rw [← Function.iterate_zero_apply (f := bdryNext (hexRhombus n))
      (x := rhombusBaseEdge n (2 * n + 1))]
    rw [bdryOrbitLen_rhombusBaseEdge, bdryNext_iterate_rhombusBaseEdge,
      bdryNext_iterate_rhombusBaseEdge,
      mod_sub_of_lt (by omega) (by omega), Nat.mod_eq_of_lt (by omega),
      show 2 * n + 1 + (8 * n + 6 - 1) - (8 * n + 6) = 2 * n by omega,
      show 2 * n + 1 + 0 = 2 * n + 1 by omega]
    exact rhombusCycle_corner_of_even (n := n) (c := n) (by omega) (Or.inl (by omega))
  · rw [bdryNext_iterate_rhombusBaseEdge, bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show 2 * n + 1 + (2 * y₀.1 + 2 - 1) = 2 * (n + y₀.1 + 1) by omega,
      show 2 * n + 1 + (2 * y₀.1 + 2) = 2 * (n + y₀.1 + 1) + 1 by omega]
    exact rhombusCycle_corner_of_even (n := n) (c := n + y₀.1 + 1) (by omega) (Or.inl (by omega))
  · rw [bdryNext_iterate_rhombusBaseEdge, bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show 2 * n + 1 + (4 * n + 4 - 1) = 2 * (3 * n + 2) by omega,
      show 2 * n + 1 + (4 * n + 4) = 2 * (3 * n + 2) + 1 by omega]
    exact rhombusCycle_corner_of_even (n := n) (c := 3 * n + 2) (by omega) (Or.inr (by omega))
  · rw [bdryNext_iterate_rhombusBaseEdge, bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega),
      show 2 * n + 1 + (6 * n + 5) = 8 * n + 6 by omega, Nat.mod_self,
      hexLeft_rhombusCycle (by omega), hexLeft_rhombusCycle (by omega)]
    split_ifs <;> (ext <;> dsimp <;> omega)

theorem isFourArcCorners_lowerCut {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) :
    IsFourArcCorners (hexRhombus (R - 1)) (rhombusBaseEdge (R - 1) 0)
      (2 * (R - 1) + 2 + 2 * y₀.1 + 1) (4 * (R - 1) + 4) (6 * (R - 1) + 5) := by
  have hy₀ : y₀.1 ≤ R - 1 := by omega
  set n := R - 1
  have hn : n = R - 1 := rfl
  refine
    { k2_pos := by omega
      k2_lt_k3 := by omega
      k3_lt_k4 := by omega
      k4_lt_N := by rw [bdryOrbitLen_rhombusBaseEdge]; omega
      corner0 := ?_
      corner2 := ?_
      corner3 := ?_
      corner4 := ?_ }
  · conv_rhs => rw [← Function.iterate_zero_apply (f := bdryNext (hexRhombus n))
      (x := rhombusBaseEdge n 0)]
    rw [bdryOrbitLen_rhombusBaseEdge, bdryNext_iterate_rhombusBaseEdge,
      bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      hexLeft_rhombusCycle (by omega), hexLeft_rhombusCycle (by omega)]
    split_ifs <;> (ext <;> dsimp <;> omega)
  · rw [bdryNext_iterate_rhombusBaseEdge, bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show 0 + (2 * n + 2 + 2 * y₀.1 + 1 - 1) = 2 * (n + y₀.1 + 1) by omega,
      show 0 + (2 * n + 2 + 2 * y₀.1 + 1) = 2 * (n + y₀.1 + 1) + 1 by omega]
    exact rhombusCycle_corner_of_even (n := n) (c := n + y₀.1 + 1) (by omega) (Or.inl (by omega))
  · rw [bdryNext_iterate_rhombusBaseEdge, bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      hexLeft_rhombusCycle (by omega), hexLeft_rhombusCycle (by omega)]
    split_ifs <;> (ext <;> dsimp <;> omega)
  · rw [bdryNext_iterate_rhombusBaseEdge, bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      show 0 + (6 * n + 5 - 1) = 2 * (3 * n + 2) by omega,
      show 0 + (6 * n + 5) = 2 * (3 * n + 2) + 1 by omega]
    exact rhombusCycle_corner_of_even (n := n) (c := 3 * n + 2) (by omega) (Or.inr (by omega))

theorem edgeFaces_upperCut_A1 {n y₀ : ℕ} (hy₀ : y₀ ≤ n) :
    edgeFaces (bdryArc (hexRhombus n) (rhombusBaseEdge n (2 * n + 1)) 0 (2 * y₀ + 2)) =
      (rhombusRight n).filter fun p ↦ p.2 ≤ (y₀ : ℤ) := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, Finset.mem_filter, mem_rhombusRight_iff]
  constructor
  · rintro ⟨_, ⟨k, _, hk, rfl⟩, hL⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)] at hL
    split_ifs at hL <;> (simp only [Prod.mk.injEq] at hL; omega)
  · rintro ⟨⟨rfl, hb0, hbn⟩, hby⟩
    refine ⟨_, ⟨2 * b.toNat + 1, Nat.zero_le _, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)]
    split_ifs <;> (ext <;> dsimp <;> omega)

theorem edgeFaces_upperCut_B1 {n y₀ : ℕ} (hy₀ : y₀ ≤ n) :
    edgeFaces (bdryArc (hexRhombus n) (rhombusBaseEdge n (2 * n + 1))
      (2 * y₀ + 2) (4 * n + 4)) =
      ((rhombusRight n).filter fun p ↦ (y₀ : ℤ) ≤ p.2) ∪ rhombusTop n := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, Finset.mem_union, Finset.mem_filter,
    mem_rhombusRight_iff, mem_rhombusTop_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)] at hL
    split_ifs at hL <;> (simp only [Prod.mk.injEq] at hL; omega)
  · rintro (⟨⟨rfl, hb0, hbn⟩, hby⟩ | ⟨ha0, han, rfl⟩)
    · refine ⟨_, ⟨2 * b.toNat + 2, by omega, by omega, rfl⟩, ?_⟩
      rw [bdryNext_iterate_rhombusBaseEdge,
        Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)]
      split_ifs <;> (ext <;> dsimp <;> omega)
    · refine ⟨_, ⟨2 * n + 2 + 2 * (n - a.toNat), by omega, by omega, rfl⟩, ?_⟩
      rw [bdryNext_iterate_rhombusBaseEdge,
        Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)]
      split_ifs <;> (ext <;> dsimp <;> omega)

theorem edgeFaces_upperCut_A2 (n : ℕ) :
    edgeFaces (bdryArc (hexRhombus n) (rhombusBaseEdge n (2 * n + 1)) (4 * n + 4) (6 * n + 5)) =
      rhombusLeft n := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rhombusLeft_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)] at hL
    split_ifs at hL <;> (simp only [Prod.mk.injEq] at hL; omega)
  · rintro ⟨rfl, hb0, hbn⟩
    refine ⟨_, ⟨4 * n + 4 + 2 * (n - b.toNat), by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)]
    split_ifs <;> (ext <;> dsimp <;> omega)

theorem edgeFaces_lowerCut_A1 {n y₀ : ℕ} (hy₀ : y₀ ≤ n) :
    edgeFaces (bdryArc (hexRhombus n) (rhombusBaseEdge n 0) 0 (2 * n + 2 + 2 * y₀ + 1)) =
      rhombusBottom n ∪ ((rhombusRight n).filter fun p ↦ p.2 ≤ (y₀ : ℤ)) := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, Finset.mem_union, Finset.mem_filter,
    mem_rhombusBottom_iff, mem_rhombusRight_iff]
  constructor
  · rintro ⟨_, ⟨k, _, hk, rfl⟩, hL⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)] at hL
    split_ifs at hL <;> (simp only [Prod.mk.injEq] at hL; omega)
  · rintro (⟨ha0, han, rfl⟩ | ⟨⟨rfl, hb0, hbn⟩, hby⟩)
    · have ha_le : a.toNat ≤ n := by omega
      refine ⟨_, ⟨2 * a.toNat, Nat.zero_le _, by omega, rfl⟩, ?_⟩
      rw [bdryNext_iterate_rhombusBaseEdge,
        Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)]
      split_ifs <;> (ext <;> dsimp <;> omega)
    · have hb_le : b.toNat ≤ n := by omega
      refine ⟨_, ⟨2 * n + 2 + 2 * b.toNat, Nat.zero_le _, by omega, rfl⟩, ?_⟩
      rw [bdryNext_iterate_rhombusBaseEdge,
        Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)]
      split_ifs <;> (ext <;> dsimp <;> omega)

theorem edgeFaces_lowerCut_B1 (n y₀ : ℕ) :
    edgeFaces (bdryArc (hexRhombus n) (rhombusBaseEdge n 0)
      (2 * n + 2 + 2 * y₀ + 1) (4 * n + 4)) =
      (rhombusRight n).filter fun p ↦ (y₀ : ℤ) ≤ p.2 := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, Finset.mem_filter, mem_rhombusRight_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)] at hL
    split_ifs at hL <;> (simp only [Prod.mk.injEq] at hL; omega)
  · rintro ⟨⟨rfl, hb0, hbn⟩, hby⟩
    have hb_le : b.toNat ≤ n := by omega
    refine ⟨_, ⟨2 * n + 2 + 2 * b.toNat + 1, by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)]
    split_ifs <;> (ext <;> dsimp <;> omega)

theorem edgeFaces_lowerCut_A2 (n : ℕ) :
    edgeFaces (bdryArc (hexRhombus n) (rhombusBaseEdge n 0) (4 * n + 4) (6 * n + 5)) =
      rhombusTop n := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rhombusTop_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)] at hL
    split_ifs at hL <;> (simp only [Prod.mk.injEq] at hL; omega)
  · rintro ⟨ha0, han, rfl⟩
    have ha_le : a.toNat ≤ n := by omega
    refine ⟨_, ⟨4 * n + 4 + 2 * (n - a.toNat), by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)]
    split_ifs <;> (ext <;> dsimp <;> omega)

theorem edgeFaces_lowerCut_B2 (n : ℕ) :
    edgeFaces (bdryArc (hexRhombus n) (rhombusBaseEdge n 0) (6 * n + 5) (8 * n + 6)) =
      rhombusLeft n := by
  ext ⟨a, b⟩
  simp only [mem_edgeFaces, mem_bdryArc_iff, mem_rhombusLeft_iff]
  constructor
  · rintro ⟨_, ⟨k, hk1, hk2, rfl⟩, hL⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)] at hL
    split_ifs at hL <;> (simp only [Prod.mk.injEq] at hL; omega)
  · rintro ⟨rfl, hb0, hbn⟩
    refine ⟨_, ⟨6 * n + 5 + 2 * (n - b.toNat), by omega, by omega, rfl⟩, ?_⟩
    rw [bdryNext_iterate_rhombusBaseEdge,
      Nat.mod_eq_of_lt (by omega), hexLeft_rhombusCycle (by omega)]
    split_ifs <;> (ext <;> dsimp <;> omega)

private lemma exploreWalk_stop_union_B2_hits_A2_iff {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₂ k₃ k₄ : ℕ}
    (hc : IsFourArcCorners D e₀ k₂ k₃ k₄) (σ : (ℤ × ℤ) → Bool) :
    let N := bdryOrbitLen D e₀
    let W := exploreWalk D (bdryBeta D e₀ k₂) σ (fun e ↦ decide (e ∈ bdryArc D e₀ k₃ N))
      (startEdge D e₀ k₂ σ)
    W.getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈ bdryArc D e₀ k₃ k₄ ↔
      HasPrimalWalk D σ true (edgeFaces (bdryArc D e₀ 0 k₂)) (edgeFaces (bdryArc D e₀ k₃ k₄)) := by
  set N := bdryOrbitLen D e₀
  set β := bdryBeta D e₀ k₂
  set e_s := startEdge D e₀ k₂ σ
  set stop : HexDirEdge → Bool := fun e ↦ decide (e ∈ bdryArc D e₀ k₃ N)
  set W := exploreWalkAux D β σ stop (inDomEdges D).card e_s
  have hW_len : W.length = (exploreWalkAux D β σ stop (inDomEdges D).card e_s).length := rfl
  have hW_eq : exploreWalk D (bdryBeta D e₀ k₂) σ stop (startEdge D e₀ k₂ σ) = W := rfl
  change W.getLast (exploreWalkAux_ne_nil _ _ _ _ _ _) ∈ bdryArc D e₀ k₃ k₄ ↔
    HasPrimalWalk D σ true (edgeFaces (bdryArc D e₀ 0 k₂)) (edgeFaces (bdryArc D e₀ k₃ k₄))
  have hMN : k₂ < N := by
    have := hc.k2_lt_k3; have := hc.k3_lt_k4; have := hc.k4_lt_N; omega
  have hne := exploreWalkAux_ne_nil D β σ stop (inDomEdges D).card e_s
  have hlen : 0 < W.length := List.length_pos_iff.mpr hne
  have hlast_eq : W.getLast hne = W[W.length - 1]'(by omega) := List.getLast_eq_getElem hne
  have hcolors := exploreWalkAux_left_true_right_false (D := D) (β := β) (σ := σ) (stop := stop)
    (n := (inDomEdges D).card) (invTgt_startEdge he₀ hc.k2_pos hMN σ)
  constructor
  · intro hhit
    rw [hlast_eq] at hhit
    have hL_in : hexLeft (W[W.length - 1]'(by omega)) ∈ D := by
      rw [mem_bdryArc_iff] at hhit; obtain ⟨k, _, _, hkeq⟩ := hhit
      exact hkeq ▸ (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)).1
    obtain ⟨u, hu, w, hw⟩ := exists_true_walk_in_leftFaces hD he₀ hc.k2_pos hMN hc.corner0
      (b := W.length - 1) (by rw [hW_eq]; omega) hL_in
    exact ⟨u, hu, _, mem_edgeFaces.mpr ⟨_, hhit, rfl⟩, w,
      fun p hp ↦ ⟨(mem_leftFaces_iff.mp (hw p hp)).2, hcolors.1 p (hw p hp)⟩⟩
  · intro hT
    by_contra hnohit
    have hterm := exploreWalk_terminated (D := D) (β := β) (σ := σ) (stop := stop)
      (startEdge_mem_inDomEdges he₀ k₂ σ) (invSrc_startEdge he₀ hc.k2_pos hMN σ)
    change stop (W.getLast hne) = true ∨ invTgt D β σ (W.getLast hne) = false at hterm
    have hlast_hit : W[W.length - 1]'(by omega) ∈ bdryArc D e₀ k₄ N ∨
        W[W.length - 1]'(by omega) = endEdge D e₀ σ := by
      rcases hterm with hstop | hinvF
      · left
        have hmemN := of_decide_eq_true hstop
        rw [hlast_eq, mem_bdryArc_iff] at hmemN hnohit
        obtain ⟨k, hk3, hkN, hkeq⟩ := hmemN
        refine mem_bdryArc_iff.mpr ⟨k, ?_, hkN, hkeq⟩
        by_contra hlt4
        exact hnohit ⟨k, hk3, not_le.mp hlt4, hkeq⟩
      · right
        have hlen2 : 2 ≤ W.length := by
          by_contra hlt
          have hidx0 : W.length - 1 = 0 := by omega
          have hW0 : W.getLast hne = e_s := by
            rw [hlast_eq]; simp only [hidx0]; exact exploreWalkAux_getElem_zero _ _
          rw [hW0, invTgt_startEdge he₀ hc.k2_pos hMN σ] at hinvF
          exact Bool.noConfusion hinvF
        have hst := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
          (n := (inDomEdges D).card) (e := e_s) (i := W.length - 2) (by omega)
        have hlast_next : W[W.length - 1]'(by omega) =
            exploreNext D β σ (W[W.length - 2]'(by omega)) := by
          have hidx : W.length - 2 + 1 = W.length - 1 := by omega
          simpa [hidx] using hst.2.2
        exact eq_endEdge_of_invSrc_not_invTgt hD he₀ hc.k2_pos hMN
          (exploreWalkAux_subset_inDomEdges (startEdge_mem_inDomEdges he₀ k₂ σ) _
            (List.getElem_mem (l := W) (n := W.length - 1) (by omega)))
          (hlast_next ▸ exploreNext_invSrc hst.2.1) (hlast_eq ▸ hinvF)
    have hF : HasPrimalWalk D σ false (edgeFaces (bdryArc D e₀ k₂ (k₃ + 1)))
        (edgeFaces (bdryArc D e₀ k₄ N)) := by
      refine exists_false_walk_of_prefix_no_A2 hD he₀ hc.k2_pos hc.k2_lt_k3 hc.k3_lt_k4 hc.k4_lt_N
        hc.corner2 hc.corner4 (stop := stop) (c₀ := W.length - 1)
        (by change W.length - 1 < W.length; omega) hlast_hit
        (fun i hi hmem ↦ ?_)
      have hsi := exploreWalkAux_getElem_succ (D := D) (β := β) (σ := σ) (stop := stop)
        (n := (inDomEdges D).card) (e := e_s) (i := i) (by omega)
      rw [mem_bdryArc_iff] at hmem
      obtain ⟨k, hk3, hk4, hkeq⟩ := hmem
      exact (of_decide_eq_false hsi.1)
        (mem_bdryArc_iff.mpr ⟨k, hk3, lt_trans hk4 hc.k4_lt_N, hkeq⟩)
    rw [edgeFaces_bdryArc_succ_of_corner hc.k2_lt_k3 hc.corner3] at hF
    exact not_both_crossings hD he₀ hc ⟨hT, hF⟩

private lemma hasPrimalWalk_not_iff {D : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool} {c : Bool}
    {S T : Finset (ℤ × ℤ)} :
    HasPrimalWalk D (fun p ↦ !σ p) c S T ↔ HasPrimalWalk D σ (!c) S T := by
  change (∃ u, u ∈ S ∧ ∃ v, v ∈ T ∧ ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
      ∀ p ∈ w.support, p ∈ D ∧ (fun q ↦ !σ q) p = c) ↔
    (∃ u, u ∈ S ∧ ∃ v, v ∈ T ∧ ∃ w : SimpleGraph.triangularLatticeGraph.Walk u v,
      ∀ p ∈ w.support, p ∈ D ∧ σ p = !c)
  simp only [Bool.not_eq_eq_eq_not]

private lemma upperCutHits_iff {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) (σ : (ℤ × ℤ) → Bool) :
    upperCutHits hR y₀ σ ↔
      HasPrimalWalk (hexRhombus (R - 1)) σ true
        ((rhombusRight (R - 1)).filter fun p ↦ p.2 ≤ (y₀.1 : ℤ)) (rhombusLeft (R - 1)) := by
  have hy₀ : y₀.1 ≤ R - 1 := by omega
  set n := R - 1
  have hN : bdryOrbitLen (hexRhombus n) (rhombusBaseEdge n (2 * n + 1)) = 8 * n + 6 :=
    bdryOrbitLen_rhombusBaseEdge n (2 * n + 1)
  have hiff := exploreWalk_stop_union_B2_hits_A2_iff (isHexJordanDomain_hexRhombus n)
    (rhombusBaseEdge_mem n (2 * n + 1)) (isFourArcCorners_upperCut hR y₀) σ
  rw [hN, edgeFaces_upperCut_A1 hy₀, edgeFaces_upperCut_A2 n] at hiff
  exact hiff

private lemma lowerCutHits_iff {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) (σ : (ℤ × ℤ) → Bool) :
    lowerCutHits hR y₀ σ ↔
      ¬ HasPrimalWalk (hexRhombus (R - 1)) σ true
        ((rhombusRight (R - 1)).filter fun p ↦ (y₀.1 : ℤ) ≤ p.2) (rhombusLeft (R - 1)) := by
  have hy₀ : y₀.1 ≤ R - 1 := by omega
  set n := R - 1
  have hN : bdryOrbitLen (hexRhombus n) (rhombusBaseEdge n 0) = 8 * n + 6 :=
    bdryOrbitLen_rhombusBaseEdge n 0
  have hiff := exploreWalk_stop_union_B2_hits_A2_iff (isHexJordanDomain_hexRhombus n)
    (rhombusBaseEdge_mem n 0) (isFourArcCorners_lowerCut hR y₀) (fun p ↦ !σ p)
  rw [hN, edgeFaces_lowerCut_A1 hy₀, edgeFaces_lowerCut_A2 n, hasPrimalWalk_not_iff,
    Bool.not_true] at hiff
  have hdual := hex_four_arc_duality (isHexJordanDomain_hexRhombus n)
    (rhombusBaseEdge_mem n 0) (isFourArcCorners_lowerCut hR y₀) (fun p ↦ !σ p)
  rw [hN, edgeFaces_lowerCut_A1 hy₀, edgeFaces_lowerCut_B1 n y₀.1,
    edgeFaces_lowerCut_A2 n, edgeFaces_lowerCut_B2 n,
    hasPrimalWalk_not_iff, hasPrimalWalk_not_iff, Bool.not_true, Bool.not_false] at hdual
  exact hiff.trans hdual

/-- **Schramm–Steif Two-Exploration Characterization**: horizontal box crossing of `boxSet R`
holds if and only if either the upper boundary-cut exploration $\beta_{v_0}$ hits `rhombusLeft` or
the dual lower boundary-cut exploration $\beta'_{v_0}$ does not hit `rhombusTop`. -/
theorem schrammSteif_crossing_iff {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) (ω : boxSet R → Bool) :
    ω ∈ horizCrossingEvent R ↔
      upperCutHits hR y₀ (extendBoxConfig (by omega : 1 ≤ R) ω) ∨
      ¬ lowerCutHits hR y₀ (extendBoxConfig (by omega : 1 ≤ R) ω) := by
  classical
  have hR1 : 1 ≤ R := by omega
  set σ := extendBoxConfig hR1 ω
  rw [horizCrossingEvent_iff_walkEvent_extend hR1 ω, upperCutHits_iff hR y₀ σ,
    lowerCutHits_iff hR y₀ σ, Decidable.or_iff_not_imp_right, not_not]
  constructor
  · rintro ⟨u, hu, v, hv, w, hw⟩ hno_low
    have hv' := mem_rhombusRight_iff.mp hv
    rcases le_total v.2 (y₀.1 : ℤ) with hvy | hvy
    · exact ⟨v, Finset.mem_filter.mpr ⟨hv, hvy⟩, u, hu, w.reverse, fun p hp ↦
        hw p (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp; exact hp)⟩
    · exact absurd ⟨v, Finset.mem_filter.mpr ⟨hv, hvy⟩, u, hu, w.reverse, fun p hp ↦
        hw p (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp; exact hp)⟩ hno_low
  · intro h
    by_cases hlow : HasPrimalWalk (hexRhombus (R - 1)) σ true
        ((rhombusRight (R - 1)).filter fun p ↦ (y₀.1 : ℤ) ≤ p.2) (rhombusLeft (R - 1))
    · obtain ⟨v, hv, u, hu, w, hw⟩ := hlow
      exact ⟨u, hu, v, (Finset.mem_filter.mp hv).1, w.reverse, fun p hp ↦
        hw p (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp; exact hp)⟩
    · obtain ⟨v, hv, u, hu, w, hw⟩ := h hlow
      exact ⟨u, hu, v, (Finset.mem_filter.mp hv).1, w.reverse, fun p hp ↦
        hw p (by rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp; exact hp)⟩

end BoundaryCutWalks

/-! ### Section 2: Adaptive Schramm–Steif Decision Trees -/

section SchrammSteifTrees

/-- The finite set of box sites in `boxSet R` explored by either the upper or lower Schramm–Steif
boundary-cut exploration walk on `extendBoxConfig _ ω`. -/
noncomputable def schrammSteifFaces {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R)
    (ω : boxSet R → Bool) : Finset (boxSet R) :=
  let hR1 : 1 ≤ R := by omega
  let n := R - 1
  let σ := extendBoxConfig hR1 ω
  Finset.univ.filter fun w : boxSet R ↦
    (boxGraphIsoRhombus hR1 w).1 ∈
      exploredFaces (hexRhombus n) (upperCutWalk hR y₀ σ) ∪
        exploredFaces (hexRhombus n) (lowerCutWalk hR y₀ σ)

theorem mem_schrammSteifFaces_iff {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R)
    (ω : boxSet R → Bool) (w : boxSet R) :
    w ∈ schrammSteifFaces hR y₀ ω ↔
      (boxGraphIsoRhombus (by omega : 1 ≤ R) w).1 ∈
        exploredFaces (hexRhombus (R - 1))
          (upperCutWalk hR y₀ (extendBoxConfig (by omega : 1 ≤ R) ω)) ∪
        exploredFaces (hexRhombus (R - 1))
          (lowerCutWalk hR y₀ (extendBoxConfig (by omega : 1 ≤ R) ω)) := by
  dsimp only [schrammSteifFaces]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- First face in `D \ Q` encountered along a list of directed dual edges `W`. -/
noncomputable def firstUnqueriedInList (D : Finset (ℤ × ℤ)) (Q : Set (ℤ × ℤ)) :
    List HexDirEdge → Option (ℤ × ℤ)
  | [] => none
  | e :: es =>
    @ite _ (hexLeft e ∈ D ∧ hexLeft e ∉ Q) (Classical.propDecidable _) (some (hexLeft e))
      (@ite _ (hexRight e ∈ D ∧ hexRight e ∉ Q) (Classical.propDecidable _) (some (hexRight e))
        (firstUnqueriedInList D Q es))

private lemma firstUnqueriedInList_none_iff {D : Finset (ℤ × ℤ)} {Q : Set (ℤ × ℤ)}
    {W : List HexDirEdge} :
    firstUnqueriedInList D Q W = none ↔ ∀ u ∈ exploredFaces D W, u ∈ Q := by
  induction W with
  | nil => simp [firstUnqueriedInList, mem_exploredFaces_iff]
  | cons e es ih =>
    simp only [firstUnqueriedInList]
    split_ifs with hL hR
    · simp only [false_iff, not_forall]
      exact ⟨hexLeft e,
        mem_exploredFaces_iff.mpr ⟨⟨e, List.mem_cons_self, Or.inl rfl⟩, hL.1⟩, hL.2⟩
    · simp only [false_iff, not_forall]
      exact ⟨hexRight e,
        mem_exploredFaces_iff.mpr ⟨⟨e, List.mem_cons_self, Or.inr rfl⟩, hR.1⟩, hR.2⟩
    · rw [ih]
      constructor
      · intro hall u hu
        rw [mem_exploredFaces_iff] at hu
        obtain ⟨⟨e', he', hside⟩, huD⟩ := hu
        rcases List.mem_cons.mp he' with rfl | he'
        · rcases hside with rfl | rfl
          · exact Classical.not_not.mp fun hn ↦ hL ⟨huD, hn⟩
          · exact Classical.not_not.mp fun hn ↦ hR ⟨huD, hn⟩
        · exact hall u (mem_exploredFaces_iff.mpr ⟨⟨e', he', hside⟩, huD⟩)
      · intro hall u hu
        rw [mem_exploredFaces_iff] at hu
        obtain ⟨⟨e', he', hside⟩, huD⟩ := hu
        exact hall u (mem_exploredFaces_iff.mpr ⟨⟨e', List.mem_cons_of_mem _ he', hside⟩, huD⟩)

private lemma firstUnqueriedInList_some_spec {D : Finset (ℤ × ℤ)} {Q : Set (ℤ × ℤ)}
    {W : List HexDirEdge} {u : ℤ × ℤ} (h : firstUnqueriedInList D Q W = some u) :
    u ∈ exploredFaces D W ∧ u ∉ Q := by
  induction W with
  | nil => simp [firstUnqueriedInList] at h
  | cons e es ih =>
    simp only [firstUnqueriedInList] at h
    split_ifs at h with hL hR
    · cases h
      exact ⟨mem_exploredFaces_iff.mpr ⟨⟨e, List.mem_cons_self, Or.inl rfl⟩, hL.1⟩, hL.2⟩
    · cases h
      exact ⟨mem_exploredFaces_iff.mpr ⟨⟨e, List.mem_cons_self, Or.inr rfl⟩, hR.1⟩, hR.2⟩
    · obtain ⟨h1, h2⟩ := ih h
      rw [mem_exploredFaces_iff] at h1 ⊢
      obtain ⟨⟨e', he', hside⟩, huD⟩ := h1
      exact ⟨⟨⟨e', List.mem_cons_of_mem _ he', hside⟩, huD⟩, h2⟩

private lemma exploreNext_face_mem (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool)
    (σ : (ℤ × ℤ) → Bool) (e : HexDirEdge) :
    hexLeft (exploreNext D β σ e) = hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∨
      hexRight (exploreNext D β σ e) = hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) := by
  have hexp : exploreNext D β σ e =
      if effColor D β σ (hexTarget e) (hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1)) = true then
        (hexTarget e, hexRevIdx e.1 e.2 + 1)
      else (hexTarget e, hexRevIdx e.1 e.2 + 2) := rfl
  rw [hexp]
  split_ifs
  · left; rfl
  · right
    rw [hexRight_def]
    congr 1
    rcases hexRevIdx e.1 e.2 with ⟨_ | _ | _ | k, hk⟩
    · ext; simp
    · ext; simp
    · ext; simp
    · omega

private lemma firstUnqueriedInList_some_mem_true {D : Finset (ℤ × ℤ)} {β : HexVertex → Bool}
    {σ₁ σ₂ : (ℤ × ℤ) → Bool} {stop : HexDirEdge → Bool} {Q : Set (ℤ × ℤ)}
    (hagree : ∀ p ∈ D, p ∈ Q → σ₁ p = σ₂ p)
    {m : ℕ} {e : HexDirEdge} {u : ℤ × ℤ}
    (h : firstUnqueriedInList D Q (exploreWalkAux D β σ₁ stop m e) = some u) :
    u ∈ exploredFaces D (exploreWalkAux D β σ₂ stop m e) := by
  have haux_succ : ∀ (σ' : (ℤ × ℤ) → Bool) (k' : ℕ) (e' : HexDirEdge),
      exploreWalkAux D β σ' stop (k' + 1) e' =
        if stop e' || !invTgt D β σ' e' then [e']
        else e' :: exploreWalkAux D β σ' stop k' (exploreNext D β σ' e') := fun _ _ _ ↦ rfl
  induction m generalizing e with
  | zero =>
    have hw : exploreWalkAux D β σ₁ stop 0 e = [e] := rfl
    have hw2 : exploreWalkAux D β σ₂ stop 0 e = [e] := rfl
    rw [hw] at h; rw [hw2]
    exact (firstUnqueriedInList_some_spec h).1
  | succ k ih =>
    have he_mem2 : e ∈ exploreWalkAux D β σ₂ stop (k + 1) e := by
      have h0 := exploreWalkAux_getElem_zero (D := D) (β := β) (σ := σ₂) (stop := stop) (k + 1) e
      have hm := List.getElem_mem (n := 0)
        (List.length_pos_iff.mpr (exploreWalkAux_ne_nil D β σ₂ stop (k + 1) e))
      rwa [h0] at hm
    cases hstop1 : (stop e || !invTgt D β σ₁ e) with
    | true =>
      have hw1 : exploreWalkAux D β σ₁ stop (k + 1) e = [e] := by
        rw [haux_succ, hstop1]; rfl
      rw [hw1, firstUnqueriedInList, firstUnqueriedInList] at h
      split_ifs at h with hL hR
      · cases h; exact mem_exploredFaces_iff.mpr ⟨⟨e, he_mem2, Or.inl rfl⟩, hL.1⟩
      · cases h; exact mem_exploredFaces_iff.mpr ⟨⟨e, he_mem2, Or.inr rfl⟩, hR.1⟩
    | false =>
      have hw1 : exploreWalkAux D β σ₁ stop (k + 1) e =
          e :: exploreWalkAux D β σ₁ stop k (exploreNext D β σ₁ e) := by
        rw [haux_succ, hstop1]; rfl
      rw [hw1] at h
      simp only [firstUnqueriedInList] at h
      split_ifs at h with hL hR
      · cases h; exact mem_exploredFaces_iff.mpr ⟨⟨e, he_mem2, Or.inl rfl⟩, hL.1⟩
      · cases h; exact mem_exploredFaces_iff.mpr ⟨⟨e, he_mem2, Or.inr rfl⟩, hR.1⟩
      · have hinv : invTgt D β σ₁ e = invTgt D β σ₂ e := by
          have hinv_eq : ∀ σ' : (ℤ × ℤ) → Bool,
              invTgt D β σ' e =
                (effColor D β σ' (hexTarget e) (hexLeft e) &&
                  !effColor D β σ' (hexTarget e) (hexRight e)) := fun _ ↦ rfl
          have heff_eq : ∀ (σ' : (ℤ × ℤ) → Bool) (f : ℤ × ℤ),
              effColor D β σ' (hexTarget e) f =
                if f ∈ D then σ' f else β (hexTarget e) := fun _ _ ↦ rfl
          rw [hinv_eq, hinv_eq, heff_eq, heff_eq, heff_eq, heff_eq]
          congr 1
          · split_ifs with hLD
            · exact hagree _ hLD (Classical.not_not.mp fun hn ↦ hL ⟨hLD, hn⟩)
            · rfl
          · congr 1
            split_ifs with hRD
            · exact hagree _ hRD (Classical.not_not.mp fun hn ↦ hR ⟨hRD, hn⟩)
            · rfl
        have hstop2 : (stop e || !invTgt D β σ₂ e) = false := by rw [← hinv, hstop1]
        have hw2 : exploreWalkAux D β σ₂ stop (k + 1) e =
            e :: exploreWalkAux D β σ₂ stop k (exploreNext D β σ₂ e) := by
          rw [haux_succ, hstop2]; rfl
        by_cases hf : hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∈ D ∧
            hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∉ Q
        · have hf1 := exploreNext_face_mem D β σ₁ e
          have hf2 := exploreNext_face_mem D β σ₂ e
          have hhead1 : exploreWalkAux D β σ₁ stop k (exploreNext D β σ₁ e) =
              exploreNext D β σ₁ e ::
                (exploreWalkAux D β σ₁ stop k (exploreNext D β σ₁ e)).tail := by
            have h0 := exploreWalkAux_getElem_zero (D := D) (β := β) (σ := σ₁) (stop := stop)
              k (exploreNext D β σ₁ e)
            have hcons := (List.cons_head_tail
              (exploreWalkAux_ne_nil D β σ₁ stop k (exploreNext D β σ₁ e))).symm
            rwa [List.head_eq_getElem_zero, h0] at hcons
          have hhead2 : exploreNext D β σ₂ e ∈
              exploreWalkAux D β σ₂ stop k (exploreNext D β σ₂ e) := by
            have h0 := exploreWalkAux_getElem_zero (D := D) (β := β) (σ := σ₂) (stop := stop)
              k (exploreNext D β σ₂ e)
            have hm := List.getElem_mem (n := 0) (List.length_pos_iff.mpr
              (exploreWalkAux_ne_nil D β σ₂ stop k (exploreNext D β σ₂ e)))
            rwa [h0] at hm
          rw [hhead1, firstUnqueriedInList] at h
          have hu_eq : u = hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) := by
            rcases hf1 with hfl | hfr
            · rw [hfl] at h
              simp only [hf, and_self, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h
              exact h.symm
            · rw [hfr] at h
              split_ifs at h with hfl'
              · exfalso
                have hfl_eq : hexLeft (exploreNext D β σ₁ e) = hexLeft e := by
                  have hexp1 : exploreNext D β σ₁ e =
                      if effColor D β σ₁ (hexTarget e)
                          (hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1)) = true then
                        (hexTarget e, hexRevIdx e.1 e.2 + 1)
                      else (hexTarget e, hexRevIdx e.1 e.2 + 2) := rfl
                  rw [hexp1] at hfr ⊢
                  split_ifs at hfr ⊢
                  · exfalso
                    exact hexLeft_ne_hexRight (hexTarget e, hexRevIdx e.1 e.2 + 1) hfr.symm
                  · rw [hexLeft_def, hexTarget_def, hexLeft_def,
                      ← (hexFace_rev_left_right e.1 e.2).2]
                rw [hfl_eq] at hfl'
                exact hL hfl'
              · simp only [Option.some.injEq] at h
                exact h.symm
          rw [hu_eq, hw2]
          exact mem_exploredFaces_iff.mpr
            ⟨⟨exploreNext D β σ₂ e, List.mem_cons_of_mem _ hhead2, hf2⟩, hf.1⟩
        · have hf_eq : effColor D β σ₁ (hexTarget e)
                (hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1)) =
              effColor D β σ₂ (hexTarget e)
                (hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1)) := by
            by_cases hfD : hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1) ∈ D
            · rw [effColor_of_mem hfD, effColor_of_mem hfD]
              exact hagree _ hfD (Classical.not_not.mp fun hn ↦ hf ⟨hfD, hn⟩)
            · rw [effColor_of_notMem hfD, effColor_of_notMem hfD]
          have hnext_eq : exploreNext D β σ₁ e = exploreNext D β σ₂ e := by
            have hexp1 : exploreNext D β σ₁ e =
                if effColor D β σ₁ (hexTarget e)
                    (hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1)) = true then
                  (hexTarget e, hexRevIdx e.1 e.2 + 1)
                else (hexTarget e, hexRevIdx e.1 e.2 + 2) := rfl
            have hexp2 : exploreNext D β σ₂ e =
                if effColor D β σ₂ (hexTarget e)
                    (hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1)) = true then
                  (hexTarget e, hexRevIdx e.1 e.2 + 1)
                else (hexTarget e, hexRevIdx e.1 e.2 + 2) := rfl
            rw [hexp1, hexp2, hf_eq]
          rw [hnext_eq] at h
          have hmem := ih h
          rw [hw2]
          rw [mem_exploredFaces_iff] at hmem ⊢
          obtain ⟨⟨e', he', hs⟩, huD⟩ := hmem
          exact ⟨⟨e', List.mem_cons_of_mem _ he', hs⟩, huD⟩

private lemma startEdge_eq_or_firstUnqueriedInList_true {D : Finset (ℤ × ℤ)}
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {M : ℕ}
    {σ₁ σ₂ : (ℤ × ℤ) → Bool} {Q : Set (ℤ × ℤ)}
    (hagree : ∀ p ∈ D, p ∈ Q → σ₁ p = σ₂ p)
    (W₁ W₂ : List HexDirEdge)
    (hhead1 : W₁ = startEdge D e₀ M σ₁ :: W₁.tail) (hhead2 : startEdge D e₀ M σ₂ ∈ W₂) :
    startEdge D e₀ M σ₁ = startEdge D e₀ M σ₂ ∨
      ∃ u, firstUnqueriedInList D Q W₁ = some u ∧ u ∈ exploredFaces D W₂ := by
  set eb := (bdryNext D)^[M - 1] e₀
  have hebD : hexLeft eb ∈ D := (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (M - 1))).1
  have hebR : hexRight eb ∉ D := (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (M - 1))).2
  have hse_eq : ∀ σ' : (ℤ × ℤ) → Bool,
      startEdge D e₀ M σ' = if σ' (hexLeft eb) = true then eb else hexRev eb := fun _ ↦ rfl
  by_cases hQ : hexLeft eb ∈ Q
  · left
    rw [hse_eq, hse_eq, hagree _ hebD hQ]
  · right
    rw [hhead1]
    refine ⟨hexLeft eb, ?_, ?_⟩
    · simp only [firstUnqueriedInList]
      split_ifs with h1 h2
      · congr 1
        rw [hse_eq] at h1 ⊢
        split_ifs at h1 ⊢
        · rfl
        · exfalso; rw [hexLeft_hexRev] at h1; exact hebR h1.1
      · congr 1
        rw [hse_eq] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢
        · exfalso; exact h1 ⟨hebD, hQ⟩
        · rw [hexRight_hexRev]
      · exfalso
        rw [hse_eq] at h1 h2
        split_ifs at h1 h2
        · exact h1 ⟨hebD, hQ⟩
        · exact h2 ⟨by rw [hexRight_hexRev]; exact hebD, by rw [hexRight_hexRev]; exact hQ⟩
    · refine mem_exploredFaces_iff.mpr ⟨⟨startEdge D e₀ M σ₂, hhead2, ?_⟩, hebD⟩
      rw [hse_eq]
      split_ifs
      · left; rfl
      · right; rw [hexRight_hexRev]

/-- Partial configuration on `boxSet R` agreeing with `vals` on `es` and `false` elsewhere. -/
noncomputable def partialBoxConfig {R : ℕ} {m : ℕ}
    (es : Fin m ↪ boxSet R) (vals : Fin m → Bool) (v : boxSet R) : Bool :=
  @dite _ (∃ i : Fin m, es i = v) (Classical.propDecidable _)
    (fun h ↦ vals (Classical.choose h)) (fun _ ↦ false)

private lemma partialBoxConfig_apply {R : ℕ} {m : ℕ}
    (es : Fin m ↪ boxSet R) (vals : Fin m → Bool) (i : Fin m) :
    partialBoxConfig es vals (es i) = vals i := by
  dsimp only [partialBoxConfig]
  split_ifs with h
  · congr 1; exact es.injective (Classical.choose_spec h)
  · exact absurd ⟨i, rfl⟩ h

/-- Next unexamined site in `boxSet R` selected by the Schramm–Steif boundary-cut exploration. -/
noncomputable def schrammSteifNextSite {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R)
    {m : ℕ} (es : Fin m ↪ boxSet R) (vals : Fin m → Bool) : Option (boxSet R) :=
  let hR1 : 1 ≤ R := by omega
  let n := R - 1
  let D := hexRhombus n
  let Q : Set (ℤ × ℤ) :=
    {p | ∃ hp : p ∈ D, (boxGraphIsoRhombus hR1).symm ⟨p, Finset.mem_coe.mpr hp⟩ ∈ Set.range es}
  let σ := extendBoxConfig hR1 (partialBoxConfig es vals)
  match firstUnqueriedInList D Q (upperCutWalk hR y₀ σ) with
  | some u =>
    if hu : u ∈ D then some ((boxGraphIsoRhombus hR1).symm ⟨u, Finset.mem_coe.mpr hu⟩) else none
  | none =>
    match firstUnqueriedInList D Q (lowerCutWalk hR y₀ σ) with
    | some u =>
      if hu : u ∈ D then some ((boxGraphIsoRhombus hR1).symm ⟨u, Finset.mem_coe.mpr hu⟩) else none
    | none => none

/-- **Schramm–Steif Boundary-Cut Exploration Decision Tree** $T_{R, y_0}$ over `boxSet R`
(Section 3.2): starts at $v_0 = (0, y_0)$ (corresponding to $(R - 1, y_0)$ on `hexRhombus (R - 1)`
under `boxGraphIsoRhombus`) and adaptively queries unexamined vertices along the upper
boundary-cut exploration $\beta_{v_0}$ followed by the dual lower boundary-cut exploration
$\beta'_{v_0}$. -/
noncomputable def schrammSteifTree {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) :
    DecisionTree (boxSet R) where
  first := boxVertex R (⟨0, by omega⟩, y₀)
  next {m} _hm1 hm es vals :=
    let queried : Finset (boxSet R) := Finset.univ.image es
    have hnot_univ : (Finset.univ \ queried).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : Finset.univ ⊆ queried := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, Finset.card_image_of_injective _ es.injective, Finset.card_univ,
        Fintype.card_fin] at hcard
      omega
    match schrammSteifNextSite hR y₀ es vals with
    | some v =>
      if hv : v ∉ queried then
        ⟨v, fun i heq ↦ hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)⟩
      else
        ⟨hnot_univ.choose, fun i heq ↦
          (Finset.mem_sdiff.mp hnot_univ.choose_spec).2
            (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)⟩
    | none =>
      ⟨hnot_univ.choose, fun i heq ↦
        (Finset.mem_sdiff.mp hnot_univ.choose_spec).2
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq.symm⟩)⟩

private lemma exploreWalk_head_cons (D : Finset (ℤ × ℤ)) (β : HexVertex → Bool)
    (σ : (ℤ × ℤ) → Bool) (stop : HexDirEdge → Bool) (e : HexDirEdge) :
    exploreWalk D β σ stop e = e :: (exploreWalk D β σ stop e).tail := by
  change exploreWalkAux D β σ stop (inDomEdges D).card e =
    e :: (exploreWalkAux D β σ stop (inDomEdges D).card e).tail
  have h0 := exploreWalkAux_getElem_zero (D := D) (β := β) (σ := σ) (stop := stop)
    (inDomEdges D).card e
  have hcons := (List.cons_head_tail
    (exploreWalkAux_ne_nil D β σ stop (inDomEdges D).card e)).symm
  rwa [List.head_eq_getElem_zero, h0] at hcons

private lemma startEdge_mem_exploreWalk (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (M : ℕ)
    (σ : (ℤ × ℤ) → Bool) (stop : HexDirEdge → Bool) :
    startEdge D e₀ M σ ∈ exploreWalk D (bdryBeta D e₀ M) σ stop (startEdge D e₀ M σ) := by
  rw [exploreWalk_head_cons]; exact List.mem_cons_self

private lemma startEdge_eq_of_eqOn {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} {M : ℕ}
    {σ₁ σ₂ : (ℤ × ℤ) → Bool}
    (h : σ₁ (hexLeft ((bdryNext D)^[M - 1] e₀)) = σ₂ (hexLeft ((bdryNext D)^[M - 1] e₀))) :
    startEdge D e₀ M σ₁ = startEdge D e₀ M σ₂ := by
  have hse : ∀ σ' : (ℤ × ℤ) → Bool,
      startEdge D e₀ M σ' =
        if σ' (hexLeft ((bdryNext D)^[M - 1] e₀)) = true then
          (bdryNext D)^[M - 1] e₀
        else hexRev ((bdryNext D)^[M - 1] e₀) := fun _ ↦ rfl
  rw [hse, hse, h]

private lemma hexLeft_startEdge_mem_exploredFaces {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge}
    (he₀ : e₀ ∈ bdryEdges D) (M : ℕ) (σ : (ℤ × ℤ) → Bool) (stop : HexDirEdge → Bool) :
    hexLeft ((bdryNext D)^[M - 1] e₀) ∈
      exploredFaces D (exploreWalk D (bdryBeta D e₀ M) σ stop (startEdge D e₀ M σ)) := by
  refine mem_exploredFaces_iff.mpr ⟨⟨startEdge D e₀ M σ,
    startEdge_mem_exploreWalk D e₀ M σ stop, ?_⟩,
    (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ (M - 1))).1⟩
  have hse : startEdge D e₀ M σ =
      if σ (hexLeft ((bdryNext D)^[M - 1] e₀)) = true then
        (bdryNext D)^[M - 1] e₀
      else hexRev ((bdryNext D)^[M - 1] e₀) := rfl
  rw [hse]; split_ifs
  · left; rfl
  · right; rw [hexRight_hexRev]

/-- **Determination and Explored-Face Containment**: for every configuration
$\omega : \mathrm{boxSet}\, R \to \mathrm{Bool}$, `schrammSteifTree hR y₀` determines
`horizCrossingEvent R` at `stoppingTime (horizCrossingEvent R) (schrammSteifTree hR y₀) ω`, and
every revealed site lies in `schrammSteifFaces hR y₀ ω`. -/
theorem determinesAt_and_revealed_subset_schrammSteifTree {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R)
    (ω : boxSet R → Bool) :
    DeterminesAt (horizCrossingEvent R) (schrammSteifTree hR y₀) ω
      (stoppingTime (horizCrossingEvent R) (schrammSteifTree hR y₀) ω) ∧
    ∀ w : boxSet R, IsRevealed (horizCrossingEvent R) (schrammSteifTree hR y₀) ω w →
      w ∈ schrammSteifFaces hR y₀ ω := by
  have hR1 : 1 ≤ R := by omega
  have hcard_pos : 0 < Fintype.card (boxSet R) := by rw [fintypeCard_boxSet]; nlinarith
  set n := R - 1
  set D := hexRhombus n
  set T := schrammSteifTree hR y₀
  set F := schrammSteifFaces hR y₀ ω
  set e₁ := rhombusBaseEdge n (2 * n + 1)
  set M₁ := 2 * y₀.1 + 2
  set e₂ := rhombusBaseEdge n 0
  set M₂ := 2 * n + 2 + 2 * y₀.1 + 1
  have hdet_of_sub : ∀ {t : ℕ}, 1 ≤ t → t ≤ Fintype.card (boxSet R) →
      F ⊆ queriedFinset T ω t → DeterminesAt (horizCrossingEvent R) T ω t := by
    intro t ht1 ht2 hsub
    refine ⟨ht1, ht2, fun ω' heq ↦ ?_⟩
    rw [schrammSteif_crossing_iff hR y₀ ω', schrammSteif_crossing_iff hR y₀ ω]
    have hagree_F : ∀ p ∈ exploredFaces D (upperCutWalk hR y₀ (extendBoxConfig hR1 ω)) ∪
        exploredFaces D (lowerCutWalk hR y₀ (extendBoxConfig hR1 ω)),
        extendBoxConfig hR1 ω' p = extendBoxConfig hR1 ω p := by
      intro p hp
      have hpD : p ∈ D := by
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact (mem_exploredFaces_iff.mp h1).2
        · exact (mem_exploredFaces_iff.mp h2).2
      have hv_mem : (boxGraphIsoRhombus hR1).symm ⟨p, Finset.mem_coe.mpr hpD⟩ ∈ F := by
        have hval := congrArg Subtype.val
          ((boxGraphIsoRhombus hR1).apply_symm_apply ⟨p, Finset.mem_coe.mpr hpD⟩)
        rw [mem_schrammSteifFaces_iff, hval]
        exact hp
      rw [extendBoxConfig_of_mem hR1 ω' hpD, extendBoxConfig_of_mem hR1 ω hpD]
      exact heq _ (hsub hv_mem)
    have hup_eq : upperCutWalk hR y₀ (extendBoxConfig hR1 ω') =
        upperCutWalk hR y₀ (extendBoxConfig hR1 ω) := by
      have hs := startEdge_eq_of_eqOn (D := D) (e₀ := e₁) (M := M₁)
        (hagree_F _ (Finset.mem_union_left _
          (hexLeft_startEdge_mem_exploredFaces (rhombusBaseEdge_mem n _) M₁ _ _)))
      dsimp only [upperCutWalk]
      change exploreWalkAux _ _ _ _ _ _ = exploreWalkAux _ _ _ _ _ _
      rw [hs]
      exact exploreWalkAux_eq_of_eqOn_exploredFaces fun u hu ↦
        hagree_F u (Finset.mem_union_left _ hu)
    have hlow_eq : lowerCutWalk hR y₀ (extendBoxConfig hR1 ω') =
        lowerCutWalk hR y₀ (extendBoxConfig hR1 ω) := by
      have hs := startEdge_eq_of_eqOn (D := D) (e₀ := e₂) (M := M₂)
        (σ₁ := fun p ↦ !extendBoxConfig hR1 ω' p) (σ₂ := fun p ↦ !extendBoxConfig hR1 ω p)
        (congrArg Bool.not (hagree_F _ (Finset.mem_union_right _
          (hexLeft_startEdge_mem_exploredFaces (rhombusBaseEdge_mem n _) M₂ _ _))))
      dsimp only [lowerCutWalk]
      change exploreWalkAux _ _ _ _ _ _ = exploreWalkAux _ _ _ _ _ _
      rw [hs]
      exact exploreWalkAux_eq_of_eqOn_exploredFaces fun u hu ↦
        congrArg Bool.not (hagree_F u (Finset.mem_union_right _ hu))
    simp only [upperCutHits, lowerCutHits, hup_eq, hlow_eq]
  have hstep : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm : m < Fintype.card (boxSet R)),
      ¬ (F ⊆ queriedFinset T ω m) →
      querySeq T ω ⟨m, hm⟩ ∈ F \ queriedFinset T ω m := by
    intro m hm1 hm hnotF
    rw [querySeq_succ T ω hm1 hm]
    set es := queryPrefix T ω m hm.le
    set vals : Fin m → Bool := fun i ↦ ω (es i)
    have hrange_eq : Set.range es = (queriedFinset T ω m : Set (boxSet R)) := by
      ext v; simp only [Set.mem_range, Finset.mem_coe, mem_queriedFinset_iff]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i.1, lt_of_lt_of_le i.2 hm.le⟩, i.2,
          (queryPrefix_apply_eq_querySeq T ω hm.le i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i.1, hi⟩, queryPrefix_apply_eq_querySeq T ω hm.le ⟨i.1, hi⟩⟩
    set Q : Set (ℤ × ℤ) :=
      {p | ∃ hp : p ∈ D, (boxGraphIsoRhombus hR1).symm ⟨p, Finset.mem_coe.mpr hp⟩ ∈ Set.range es}
    have hagree : ∀ p ∈ D, p ∈ Q →
        extendBoxConfig hR1 (partialBoxConfig es vals) p = extendBoxConfig hR1 ω p := by
      rintro p hp ⟨_, i, hi⟩
      rw [extendBoxConfig_of_mem hR1 _ hp, extendBoxConfig_of_mem hR1 _ hp, ← hi,
        partialBoxConfig_apply]
    set σ_m := extendBoxConfig hR1 (partialBoxConfig es vals)
    set σ := extendBoxConfig hR1 ω
    have hstart1 := startEdge_eq_or_firstUnqueriedInList_true (rhombusBaseEdge_mem n (2 * n + 1))
      (M := M₁) (Q := Q) hagree (upperCutWalk hR y₀ σ_m) (upperCutWalk hR y₀ σ)
      (exploreWalk_head_cons _ _ _ _ _) (startEdge_mem_exploreWalk _ _ _ _ _)
    cases h1 : firstUnqueriedInList D Q (upperCutWalk hR y₀ σ_m) with
    | some u =>
      obtain ⟨hu_exp, hu_notQ⟩ := firstUnqueriedInList_some_spec h1
      have huD : u ∈ D := (mem_exploredFaces_iff.mp hu_exp).2
      have hu_true : u ∈ exploredFaces D (upperCutWalk hR y₀ σ) := by
        rcases hstart1 with hs_eq | ⟨u', hu', hu'_true⟩
        · dsimp only [upperCutWalk] at h1 ⊢
          change firstUnqueriedInList D Q (exploreWalkAux _ _ _ _ _ _) = some u at h1
          change u ∈ exploredFaces D (exploreWalkAux _ _ _ _ _ _)
          rw [← hs_eq]
          exact firstUnqueriedInList_some_mem_true hagree h1
        · rw [h1] at hu'; cases hu'; exact hu'_true
      set v := (boxGraphIsoRhombus hR1).symm ⟨u, Finset.mem_coe.mpr huD⟩
      have hv_not_q : v ∉ Finset.univ.image es := by
        intro hv_in; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv_in; exact hu_notQ ⟨huD, i, hi⟩
      have hnext_eq : schrammSteifNextSite hR y₀ es vals = some v := by
        dsimp only [schrammSteifNextSite]; rw [h1]; dsimp only
        split_ifs with h'
        · rfl
        · exact absurd huD h'
      have hTnext : (T.next hm1 hm es vals).1 = v := by
        dsimp only [T, schrammSteifTree]; rw [hnext_eq]; simp [hv_not_q]
      rw [hTnext]
      refine Finset.mem_sdiff.mpr ⟨?_, fun hv_mem ↦ ?_⟩
      · have hv_val := congrArg Subtype.val
          ((boxGraphIsoRhombus hR1).apply_symm_apply ⟨u, Finset.mem_coe.mpr huD⟩)
        rw [mem_schrammSteifFaces_iff, hv_val]
        exact Finset.mem_union_left _ hu_true
      · obtain ⟨i, hi⟩ := (show v ∈ Set.range es by rwa [hrange_eq])
        exact hv_not_q (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    | none =>
      have hup_sub : ∀ u ∈ exploredFaces D (upperCutWalk hR y₀ σ_m), u ∈ Q :=
        firstUnqueriedInList_none_iff.mp h1
      have hs1_eq : startEdge D e₁ M₁ σ_m = startEdge D e₁ M₁ σ := by
        rcases hstart1 with hs_eq | ⟨u', hu', _⟩
        · exact hs_eq
        · rw [h1] at hu'; cases hu'
      have hup_walk_eq : upperCutWalk hR y₀ σ = upperCutWalk hR y₀ σ_m := by
        dsimp only [upperCutWalk]
        change exploreWalkAux _ _ _ _ _ _ = exploreWalkAux _ _ _ _ _ _
        rw [← hs1_eq]
        exact exploreWalkAux_eq_of_eqOn_exploredFaces fun u hu ↦
          (hagree u (mem_exploredFaces_iff.mp hu).2 (hup_sub u hu)).symm
      have hagree_not : ∀ p ∈ D, p ∈ Q → (fun q ↦ !σ_m q) p = (fun q ↦ !σ q) p :=
        fun p hp hQ ↦ congrArg Bool.not (hagree p hp hQ)
      have hstart2 := startEdge_eq_or_firstUnqueriedInList_true
        (rhombusBaseEdge_mem n 0)
        (M := M₂) (Q := Q) hagree_not (lowerCutWalk hR y₀ σ_m) (lowerCutWalk hR y₀ σ)
        (exploreWalk_head_cons _ _ _ _ _) (startEdge_mem_exploreWalk _ _ _ _ _)
      cases h2 : firstUnqueriedInList D Q (lowerCutWalk hR y₀ σ_m) with
      | some u =>
        obtain ⟨hu_exp, hu_notQ⟩ := firstUnqueriedInList_some_spec h2
        have huD : u ∈ D := (mem_exploredFaces_iff.mp hu_exp).2
        have hu_true : u ∈ exploredFaces D (lowerCutWalk hR y₀ σ) := by
          rcases hstart2 with hs_eq | ⟨u', hu', hu'_true⟩
          · dsimp only [lowerCutWalk] at h2 ⊢
            change firstUnqueriedInList D Q (exploreWalkAux _ _ _ _ _ _) = some u at h2
            change u ∈ exploredFaces D (exploreWalkAux _ _ _ _ _ _)
            rw [← hs_eq]
            exact firstUnqueriedInList_some_mem_true hagree_not h2
          · rw [h2] at hu'; cases hu'; exact hu'_true
        set v := (boxGraphIsoRhombus hR1).symm ⟨u, Finset.mem_coe.mpr huD⟩
        have hv_not_q : v ∉ Finset.univ.image es := by
          intro hv_in; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv_in; exact hu_notQ ⟨huD, i, hi⟩
        have hnext_eq : schrammSteifNextSite hR y₀ es vals = some v := by
          dsimp only [schrammSteifNextSite]; rw [h1, h2]; dsimp only
          split_ifs with h'
          · rfl
          · exact absurd huD h'
        have hTnext : (T.next hm1 hm es vals).1 = v := by
          dsimp only [T, schrammSteifTree]; rw [hnext_eq]; simp [hv_not_q]
        rw [hTnext]
        refine Finset.mem_sdiff.mpr ⟨?_, fun hv_mem ↦ ?_⟩
        · have hv_val := congrArg Subtype.val
            ((boxGraphIsoRhombus hR1).apply_symm_apply ⟨u, Finset.mem_coe.mpr huD⟩)
          rw [mem_schrammSteifFaces_iff, hv_val]
          exact Finset.mem_union_right _ hu_true
        · obtain ⟨i, hi⟩ := (show v ∈ Set.range es by rwa [hrange_eq])
          exact hv_not_q (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
      | none =>
        exfalso
        have hlow_sub : ∀ u ∈ exploredFaces D (lowerCutWalk hR y₀ σ_m), u ∈ Q :=
          firstUnqueriedInList_none_iff.mp h2
        have hs2_eq : startEdge D e₂ M₂ (fun q ↦ !σ_m q) = startEdge D e₂ M₂ (fun q ↦ !σ q) := by
          rcases hstart2 with hs_eq | ⟨u', hu', _⟩
          · exact hs_eq
          · rw [h2] at hu'; cases hu'
        have hlow_walk_eq : lowerCutWalk hR y₀ σ = lowerCutWalk hR y₀ σ_m := by
          dsimp only [lowerCutWalk]
          change exploreWalkAux _ _ _ _ _ _ = exploreWalkAux _ _ _ _ _ _
          rw [← hs2_eq]
          exact exploreWalkAux_eq_of_eqOn_exploredFaces fun u hu ↦
            (hagree_not u (mem_exploredFaces_iff.mp hu).2 (hlow_sub u hu)).symm
        apply hnotF; intro w hw
        rw [mem_schrammSteifFaces_iff, hup_walk_eq, hlow_walk_eq] at hw
        have hp_in_Q : (boxGraphIsoRhombus hR1 w).1 ∈ Q := by
          rcases Finset.mem_union.mp hw with hup | hlow
          · exact hup_sub _ hup
          · exact hlow_sub _ hlow
        obtain ⟨_, i, hi⟩ := hp_in_Q
        have hw_eq : w = es i := by
          rw [← (boxGraphIsoRhombus hR1).symm_apply_apply w]; exact hi.symm
        rw [hw_eq, ← Finset.mem_coe, ← hrange_eq]; exact ⟨i, rfl⟩
  have hfirst_mem : T.first ∈ F := by
    rw [mem_schrammSteifFaces_iff]
    refine Finset.mem_union_left _ ?_
    have hbdry_left : hexLeft ((bdryNext (hexRhombus n))^[M₁ - 1] e₁) =
        (boxGraphIsoRhombus hR1 T.first).1 := by
      have hfirst_val : (boxGraphIsoRhombus hR1 T.first).1 = (((R - 1 : ℕ) : ℤ), (y₀.1 : ℤ)) := by
        rw [show T.first = boxVertex R (⟨0, by omega⟩, y₀) from rfl,
          boxGraphIsoRhombus_boxVertex_val]
        exact Prod.ext (by simp) rfl
      rw [hfirst_val]
      dsimp only [M₁, n]
      rw [bdryNext_iterate_rhombusBaseEdge,
        Nat.mod_eq_of_lt (by omega : 2 * (R - 1) + 1 + (2 * y₀.1 + 2 - 1) < 8 * (R - 1) + 6),
        hexLeft_rhombusCycle (by omega)]
      split_ifs
      all_goals first
        | (exfalso; omega)
        | exact Prod.ext rfl (Nat.cast_inj.mpr (by omega))
    rw [← hbdry_left]
    exact hexLeft_startEdge_mem_exploredFaces (rhombusBaseEdge_mem n (2 * n + 1)) M₁ _ _
  have hsub_at_card : F ⊆ queriedFinset T ω F.card := by
    have hcount : ∀ m ≤ F.card, ¬ (F ⊆ queriedFinset T ω m) →
        m ≤ (queriedFinset T ω m ∩ F).card := by
      intro m
      induction m with
      | zero => intro _ _; simp
      | succ k ih =>
        intro hk hnotF
        have hnotF_k : ¬ (F ⊆ queriedFinset T ω k) :=
          fun hsub ↦ hnotF (hsub.trans (queriedFinset_mono T ω (Nat.le_succ k)))
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [queriedFinset_succ T ω hcard_pos, queriedFinset_zero, insert_empty_eq, querySeq_zero]
          exact Finset.one_le_card.mpr ⟨T.first,
            Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hfirst_mem⟩⟩
        · have hle_k := ih (by omega) hnotF_k
          have hk_lt_card : k < Fintype.card (boxSet R) :=
            lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (Finset.card_le_univ F))
          have hq_mem := hstep k hkpos hk_lt_card hnotF_k
          rw [queriedFinset_succ T ω hk_lt_card]
          have hinsert : insert (querySeq T ω ⟨k, hk_lt_card⟩) (queriedFinset T ω k) ∩ F =
              insert (querySeq T ω ⟨k, hk_lt_card⟩) (queriedFinset T ω k ∩ F) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            rcases Finset.mem_sdiff.mp hq_mem with ⟨hxF, _⟩
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun h ↦ Or.inr ⟨h, h2⟩,
              fun h ↦ h.elim (fun r ↦ ⟨Or.inl r, r ▸ hxF⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
          rw [hinsert, Finset.card_insert_of_notMem]
          · omega
          · intro hmem; exact (Finset.mem_sdiff.mp hq_mem).2 (Finset.mem_inter.mp hmem).1
    by_contra hnotF
    have hle := hcount F.card le_rfl hnotF
    have heq : queriedFinset T ω F.card ∩ F = F :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hnotF (fun x hx ↦ (Finset.mem_inter.mp (heq ▸ hx)).1)
  have hF_pos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨T.first, hfirst_mem⟩
  have hF_le : F.card ≤ Fintype.card (boxSet R) := Finset.card_le_univ F
  refine ⟨determinesAt_stoppingTime (horizCrossingEvent R) T ω, fun w hw ↦ ?_⟩
  rw [isRevealed_iff_exists_lt_stoppingTime] at hw
  obtain ⟨i, hi_lt, rfl⟩ := hw
  have hτ_le : stoppingTime (horizCrossingEvent R) T ω ≤ F.card :=
    stoppingTime_le_of_determinesAt (hdet_of_sub hF_pos hF_le hsub_at_card)
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · have hi_eq : i = ⟨0, hcard_pos⟩ := Fin.ext hi0
    rw [hi_eq, querySeq_zero]; exact hfirst_mem
  · have hnotF_i : ¬ (F ⊆ queriedFinset T ω i.1) := fun hsub_i ↦ by
      have := stoppingTime_le_of_determinesAt (hdet_of_sub hipos (le_of_lt i.2) hsub_i); omega
    have hq_mem := hstep i.1 hipos i.2 hnotF_i
    have hfin : (⟨i.1, i.2⟩ : Fin (Fintype.card (boxSet R))) = i := Fin.ext rfl
    rw [hfin] at hq_mem
    exact (Finset.mem_sdiff.mp hq_mem).1

/-- `schrammSteifTree hR y₀` determines `horizCrossingEvent R` at its stopping time. -/
theorem determinesAt_schrammSteifTree {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R) (ω : boxSet R → Bool) :
    DeterminesAt (horizCrossingEvent R) (schrammSteifTree hR y₀) ω
      (stoppingTime (horizCrossingEvent R) (schrammSteifTree hR y₀) ω) :=
  (determinesAt_and_revealed_subset_schrammSteifTree hR y₀ ω).1

/-- Every vertex revealed by `schrammSteifTree hR y₀` lies in `schrammSteifFaces hR y₀ ω`. -/
theorem exploredFaces_of_isRevealed_schrammSteifTree {R : ℕ} (hR : 2 ≤ R) (y₀ : Fin R)
    (ω : boxSet R → Bool) {w : boxSet R}
    (hw : IsRevealed (horizCrossingEvent R) (schrammSteifTree hR y₀) ω w) :
    w ∈ schrammSteifFaces hR y₀ ω :=
  (determinesAt_and_revealed_subset_schrammSteifTree hR y₀ ω).2 w hw

end SchrammSteifTrees

end Papers.arxiv_2210_16100
