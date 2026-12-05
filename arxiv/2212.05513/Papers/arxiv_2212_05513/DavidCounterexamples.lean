module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Dávid Matolcsi, Máté
   Matolcsi, Gábor Somlai, "Tiling and weak tiling in $(\mathbb{Z}_p)^d$", arXiv:2212.05513,
   https://arxiv.org/abs/2212.05513. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05513.DavidDispersive

/-!
# Section 3 (Part 3c): Counterexamples, Witnesses, and Rédei's Property

Formalization of concrete witnesses and boundary counterexamples for Example `\ref{David}` and the
final remark on Rédei's conjecture (`main.tex`, lines 506–546) in Kiss–Matolcsi–Matolcsi–Somlai,
*Tiling and weak tiling in $(\mathbb{Z}_p)^d$* (`arXiv:2212.05513`), built on
`Papers.arxiv_2212_05513.DavidDispersive` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_05513.coordPlane0`, `Papers.arxiv_2212_05513.coordPlane1`,
  `Papers.arxiv_2212_05513.coordPlane2`: the three coordinate planes in
  $(\mathbb{Z}/p\mathbb{Z})^3$, shown non-concurrent
  (`Papers.arxiv_2212_05513.coordPlanes_inf_bot`) and self-dual.
* `Papers.arxiv_2212_05513.david_zmodThree_witness`: concrete non-concurrent
  $(\mathbb{Z}/3\mathbb{Z})^3$ witness jointly satisfying `IsComplementaryQuadruple`, all four
  `IsDispersive` properties, all four `HasDispersiveLineDecomp` decompositions, and non-averaging
  (`≠ aveLeft 3 A`).
* `Papers.arxiv_2212_05513.diagPlane01`,
  `Papers.arxiv_2212_05513.davidH_concurrent_neg`,
  `Papers.arxiv_2212_05513.not_isComplementaryQuadruple_david_concurrent`: disproof of Example
  `David` without the non-concurrency condition $S_1 \sqcap S_2 \sqcap S_3 = \bot$ for every
  prime $p$.
* `Papers.arxiv_2212_05513.david_zmodTwo_counterexample`: counterexample on
  $(\mathbb{Z}/2\mathbb{Z})^3$ where Example `David` yields a complementary 4-tuple in which
  **none** of the four functions is dispersive, and both $f$ and $h$ equal `aveLeft 2` of
  complementary additive tiles.
* `Papers.arxiv_2212_05513.HasRedeiSubgroupProperty`,
  `Papers.arxiv_2212_05513.hasRedeiSubgroupProperty_zmodTwo_three`: formalization of Rédei's
  subgroup-containment property for normalized tilings (`main.tex`, lines 542–546) and its
  verification in $(\mathbb{Z}/2\mathbb{Z})^3$.

## Source correspondence (`main.tex`, `arXiv:2212.05513`)

* Lines 506–521 ( positive $p = 3$ witness):
  `Papers.arxiv_2212_05513.coordPlane0`, `Papers.arxiv_2212_05513.coordPlane1`,
  `Papers.arxiv_2212_05513.coordPlane2`, `Papers.arxiv_2212_05513.david_zmodThree_witness`.
* Lines 506–521 ( concurrent-plane counterexample for all primes $p$):
  `Papers.arxiv_2212_05513.diagPlane01`,
  `Papers.arxiv_2212_05513.davidH_concurrent_neg`,
  `Papers.arxiv_2212_05513.not_isComplementaryQuadruple_david_concurrent`.
* Lines 521, 530 ($p = 2$ non-dispersiveness and averaging counterexample):
  `Papers.arxiv_2212_05513.david_zmodTwo_counterexample`.
* Lines 542–546 (Rédei's conjecture remark):
  `Papers.arxiv_2212_05513.HasRedeiSubgroupProperty`,
  `Papers.arxiv_2212_05513.hasRedeiSubgroupProperty_zmodTwo_three`.

## Formalization Notes

* **Lines 506–521 (, missing non-concurrency hypothesis)**: Taking three distinct
  concurrent planes ($S_1 = \{x_0 = 0\}$, $S_2 = \{x_1 = 0\}$, $S_3 = \{x_0 = x_1\}$) gives
  $h(0, 0, 1) = -3 / (2p - 3) < 0$, refuting `IsComplementaryQuadruple` for every prime $p$
  (`Papers.arxiv_2212_05513.not_isComplementaryQuadruple_david_concurrent`).
* **Lines 521 and 530 (behavior at $p = 2$)**: At $p = 2$ on the three coordinate planes,
  `(f, h, fHat, hHat)` is a complementary 4-tuple in which all four functions fail `IsDispersive`,
  $f = \mathrm{aveLeft}_2(\{(0,0,0), (1,1,1)\})$, and
  $h = \mathrm{aveLeft}_2(\{(0,0,0), (0,1,1), (1,0,1), (1,1,0)\})$
  (`Papers.arxiv_2212_05513.david_zmodTwo_counterexample`), contrasting with odd primes $p \ne 2$
  and clarifying line 521 ("none" vs. "all") and line 530.
-/

public section

namespace Papers.arxiv_2212_05513

open scoped BigOperators Pointwise

/-! ### Coordinate Planes and the Concrete $(\mathbb{Z}/3\mathbb{Z})^3$ Witness -/

section CoordinatePlanesAndZMod3Witness

/-- Coordinate plane $S_1 = \{x \in (\mathbb{Z}/p\mathbb{Z})^3 : x_0 = 0\}$. -/
def coordPlane0 (p : ℕ) : Submodule (ZMod p) (Fin 3 → ZMod p) where
  carrier := {x : Fin 3 → ZMod p | x 0 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change x 0 + y 0 = 0; rw [hx, hy, add_zero]
  smul_mem' c {x} hx := by change c * x 0 = 0; rw [hx, mul_zero]

theorem coordPlane0_def (p : ℕ) :
    (coordPlane0 p : Set (Fin 3 → ZMod p)) = {x : Fin 3 → ZMod p | x 0 = 0} := by rfl

@[simp, grind =]
theorem mem_coordPlane0_iff {p : ℕ} (x : Fin 3 → ZMod p) : x ∈ coordPlane0 p ↔ x 0 = 0 := by
  exact Iff.rfl

/-- Coordinate plane $S_2 = \{x \in (\mathbb{Z}/p\mathbb{Z})^3 : x_1 = 0\}$. -/
def coordPlane1 (p : ℕ) : Submodule (ZMod p) (Fin 3 → ZMod p) where
  carrier := {x : Fin 3 → ZMod p | x 1 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change x 1 + y 1 = 0; rw [hx, hy, add_zero]
  smul_mem' c {x} hx := by change c * x 1 = 0; rw [hx, mul_zero]

theorem coordPlane1_def (p : ℕ) :
    (coordPlane1 p : Set (Fin 3 → ZMod p)) = {x : Fin 3 → ZMod p | x 1 = 0} := by rfl

@[simp, grind =]
theorem mem_coordPlane1_iff {p : ℕ} (x : Fin 3 → ZMod p) : x ∈ coordPlane1 p ↔ x 1 = 0 := by
  exact Iff.rfl

/-- Coordinate plane $S_3 = \{x \in (\mathbb{Z}/p\mathbb{Z})^3 : x_2 = 0\}$. -/
def coordPlane2 (p : ℕ) : Submodule (ZMod p) (Fin 3 → ZMod p) where
  carrier := {x : Fin 3 → ZMod p | x 2 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change x 2 + y 2 = 0; rw [hx, hy, add_zero]
  smul_mem' c {x} hx := by change c * x 2 = 0; rw [hx, mul_zero]

theorem coordPlane2_def (p : ℕ) :
    (coordPlane2 p : Set (Fin 3 → ZMod p)) = {x : Fin 3 → ZMod p | x 2 = 0} := by rfl

@[simp, grind =]
theorem mem_coordPlane2_iff {p : ℕ} (x : Fin 3 → ZMod p) : x ∈ coordPlane2 p ↔ x 2 = 0 := by
  exact Iff.rfl

/-- For every prime $p$, `coordPlane0 p` is a 2-dimensional plane in `planesThree p`. -/
theorem coordPlane0_mem_planesThree (p : ℕ) [Fact p.Prime] :
    coordPlane0 p ∈ planesThree p := by
  rw [mem_planesThree_iff]
  let e : (Fin 2 → ZMod p) ≃ₗ[ZMod p] coordPlane0 p :=
    { toFun := fun y ↦ ⟨![0, y 0, y 1], rfl⟩
      invFun := fun x ↦ ![x.1 1, x.1 2]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ Subtype.ext (by
        ext i; fin_cases i <;> [exact x.2.symm; rfl; rfl])
      map_add' := fun y z ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      map_smul' := fun c y ↦ Subtype.ext (by ext i; fin_cases i <;> simp) }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For every prime $p$, `coordPlane1 p` is a 2-dimensional plane in `planesThree p`. -/
theorem coordPlane1_mem_planesThree (p : ℕ) [Fact p.Prime] :
    coordPlane1 p ∈ planesThree p := by
  rw [mem_planesThree_iff]
  let e : (Fin 2 → ZMod p) ≃ₗ[ZMod p] coordPlane1 p :=
    { toFun := fun y ↦ ⟨![y 0, 0, y 1], rfl⟩
      invFun := fun x ↦ ![x.1 0, x.1 2]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ Subtype.ext (by
        ext i; fin_cases i <;> [rfl; exact x.2.symm; rfl])
      map_add' := fun y z ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      map_smul' := fun c y ↦ Subtype.ext (by ext i; fin_cases i <;> simp) }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For every prime $p$, `coordPlane2 p` is a 2-dimensional plane in `planesThree p`. -/
theorem coordPlane2_mem_planesThree (p : ℕ) [Fact p.Prime] :
    coordPlane2 p ∈ planesThree p := by
  rw [mem_planesThree_iff]
  let e : (Fin 2 → ZMod p) ≃ₗ[ZMod p] coordPlane2 p :=
    { toFun := fun y ↦ ⟨![y 0, y 1, 0], rfl⟩
      invFun := fun x ↦ ![x.1 0, x.1 1]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ Subtype.ext (by
        ext i; fin_cases i <;> [rfl; rfl; exact x.2.symm])
      map_add' := fun y z ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      map_smul' := fun c y ↦ Subtype.ext (by ext i; fin_cases i <;> simp) }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The three coordinate planes are non-concurrent: their triple intersection is $\bot$. -/
theorem coordPlanes_inf_bot (p : ℕ) :
    coordPlane0 p ⊓ coordPlane1 p ⊓ coordPlane2 p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x ⟨⟨hx0, hx1⟩, hx2⟩
  ext i; fin_cases i <;> [exact hx0; exact hx1; exact hx2]

private lemma coordPlane1_inf_coordPlane2_dotOrthogonal (p : ℕ) :
    (coordPlane1 p ⊓ coordPlane2 p).dotOrthogonal = coordPlane0 p := by
  ext t
  rw [Submodule.mem_dotOrthogonal_iff, mem_coordPlane0_iff]
  refine ⟨fun ht ↦ ?_, fun ht x hx ↦ ?_⟩
  · have h := ht ![1, 0, 0] ⟨rfl, rfl⟩
    simpa [dotProduct, Fin.sum_univ_three] using h
  · rcases hx with ⟨hx1, hx2⟩
    have hx1' : x 1 = 0 := hx1
    have hx2' : x 2 = 0 := hx2
    simp [dotProduct, Fin.sum_univ_three, ht, hx1', hx2']

private lemma coordPlane0_inf_coordPlane2_dotOrthogonal (p : ℕ) :
    (coordPlane0 p ⊓ coordPlane2 p).dotOrthogonal = coordPlane1 p := by
  ext t
  rw [Submodule.mem_dotOrthogonal_iff, mem_coordPlane1_iff]
  refine ⟨fun ht ↦ ?_, fun ht x hx ↦ ?_⟩
  · have h := ht ![0, 1, 0] ⟨rfl, rfl⟩
    simpa [dotProduct, Fin.sum_univ_three] using h
  · rcases hx with ⟨hx0, hx2⟩
    have hx0' : x 0 = 0 := hx0
    have hx2' : x 2 = 0 := hx2
    simp [dotProduct, Fin.sum_univ_three, ht, hx0', hx2']

private lemma coordPlane0_inf_coordPlane1_dotOrthogonal (p : ℕ) :
    (coordPlane0 p ⊓ coordPlane1 p).dotOrthogonal = coordPlane2 p := by
  ext t
  rw [Submodule.mem_dotOrthogonal_iff, mem_coordPlane2_iff]
  refine ⟨fun ht ↦ ?_, fun ht x hx ↦ ?_⟩
  · have h := ht ![0, 0, 1] ⟨rfl, rfl⟩
    simpa [dotProduct, Fin.sum_univ_three] using h
  · rcases hx with ⟨hx0, hx1⟩
    have hx0' : x 0 = 0 := hx0
    have hx1' : x 1 = 0 := hx1
    simp [dotProduct, Fin.sum_univ_three, ht, hx0', hx1']

/-- Concrete witness of Example `David` in $(\mathbb{Z}/3\mathbb{Z})^3$ on the coordinate planes:
jointly inhabits `IsComplementaryQuadruple`, all four `IsDispersive` properties, all four
`HasDispersiveLineDecomp` decompositions, and non-averaging (`f ≠ aveLeft 3 A`,
`h ≠ aveLeft 3 A`). -/
theorem david_zmodThree_witness :
    ∃ S₁ S₂ S₃ : Submodule (ZMod 3) (Fin 3 → ZMod 3),
      S₁ ∈ planesThree 3 ∧ S₂ ∈ planesThree 3 ∧ S₃ ∈ planesThree 3 ∧ S₁ ⊓ S₂ ⊓ S₃ = ⊥ ∧
        IsComplementaryQuadruple (davidF S₁ S₂ S₃) (davidH S₁ S₂ S₃)
          (davidFHat S₁ S₂ S₃) (davidHHat S₁ S₂ S₃) ∧
        IsDispersive (davidF S₁ S₂ S₃) ∧ IsDispersive (davidH S₁ S₂ S₃) ∧
        IsDispersive (davidFHat S₁ S₂ S₃) ∧ IsDispersive (davidHHat S₁ S₂ S₃) ∧
        HasDispersiveLineDecomp (davidF S₁ S₂ S₃) ∧
        HasDispersiveLineDecomp (davidH S₁ S₂ S₃) ∧
        HasDispersiveLineDecomp (davidFHat S₁ S₂ S₃) ∧
        HasDispersiveLineDecomp (davidHHat S₁ S₂ S₃) ∧
        (∀ A : Finset (Fin 3 → ZMod 3), davidF S₁ S₂ S₃ ≠ aveLeft 3 A) ∧
        (∀ A : Finset (Fin 3 → ZMod 3), davidH S₁ S₂ S₃ ≠ aveLeft 3 A) := by
  have hS₁ := coordPlane0_mem_planesThree 3
  have hS₂ := coordPlane1_mem_planesThree 3
  have hS₃ := coordPlane2_mem_planesThree 3
  have hinf := coordPlanes_inf_bot 3
  have hp : (3 : ℕ) ≠ 2 := by decide
  obtain ⟨hdF, hdH, hdFH, hdHH⟩ := isDispersive_david_of_ne_two hp hS₁ hS₂ hS₃ hinf
  obtain ⟨hlF, hlH, hlFH, hlHH⟩ := hasDispersiveLineDecomp_david_of_ne_two hp hS₁ hS₂ hS₃ hinf
  exact ⟨coordPlane0 3, coordPlane1 3, coordPlane2 3, hS₁, hS₂, hS₃, hinf,
    isComplementaryQuadruple_david hS₁ hS₂ hS₃ hinf,
    hdF, hdH, hdFH, hdHH, hlF, hlH, hlFH, hlHH,
    fun A ↦ davidF_ne_aveLeft hp hS₁ hS₂ hS₃ hinf A,
    fun A ↦ davidH_ne_aveLeft hp hS₁ hS₂ hS₃ hinf A⟩

end CoordinatePlanesAndZMod3Witness

/-! ### Concurrent-Plane Erratum for Example `David` (`main.tex`, Lines 506–521) -/

section ConcurrentPlanesCounterexample

/-- Diagonal coordinate plane $S_3 = \{x \in (\mathbb{Z}/p\mathbb{Z})^3 : x_0 = x_1\}$, sharing the
$x_2$-axis line with `coordPlane0 p` and `coordPlane1 p`. -/
def diagPlane01 (p : ℕ) : Submodule (ZMod p) (Fin 3 → ZMod p) where
  carrier := {x : Fin 3 → ZMod p | x 0 = x 1}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by change x 0 + y 0 = x 1 + y 1; rw [hx, hy]
  smul_mem' c {x} hx := by change c * x 0 = c * x 1; rw [hx]

theorem diagPlane01_def (p : ℕ) :
    (diagPlane01 p : Set (Fin 3 → ZMod p)) = {x : Fin 3 → ZMod p | x 0 = x 1} := by rfl

@[simp, grind =]
theorem mem_diagPlane01_iff {p : ℕ} (x : Fin 3 → ZMod p) :
    x ∈ diagPlane01 p ↔ x 0 = x 1 := by exact Iff.rfl

/-- For every prime $p$, `diagPlane01 p` is a 2-dimensional plane in `planesThree p`. -/
theorem diagPlane01_mem_planesThree (p : ℕ) [Fact p.Prime] :
    diagPlane01 p ∈ planesThree p := by
  rw [mem_planesThree_iff]
  let e : (Fin 2 → ZMod p) ≃ₗ[ZMod p] diagPlane01 p :=
    { toFun := fun y ↦ ⟨![y 0, y 0, y 1], rfl⟩
      invFun := fun x ↦ ![x.1 0, x.1 2]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ Subtype.ext (by
        ext i; fin_cases i <;> [rfl; exact x.2; rfl])
      map_add' := fun y z ↦ Subtype.ext (by ext i; fin_cases i <;> simp)
      map_smul' := fun c y ↦ Subtype.ext (by ext i; fin_cases i <;> simp) }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- For the three distinct concurrent planes `coordPlane0 p`, `coordPlane1 p`, `diagPlane01 p`,
`davidH` is strictly negative at $(0, 0, 1)$. -/
theorem davidH_concurrent_neg (p : ℕ) [Fact p.Prime] :
    davidH (coordPlane0 p) (coordPlane1 p) (diagPlane01 p) ![0, 0, 1] < 0 := by
  let x : Fin 3 → ZMod p := ![0, 0, 1]
  have hx0 : x ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [x] using congrFun h0 2)
  have hx1 : x ∈ coordPlane0 p := rfl
  have hx2 : x ∈ coordPlane1 p := rfl
  have hx3 : x ∈ diagPlane01 p := rfl
  have hx23 : x ∈ coordPlane1 p ⊓ diagPlane01 p := ⟨hx2, hx3⟩
  have hx13 : x ∈ coordPlane0 p ⊓ diagPlane01 p := ⟨hx1, hx3⟩
  have hx12 : x ∈ coordPlane0 p ⊓ coordPlane1 p := ⟨hx1, hx2⟩
  have hd0 : Set.indicator ({0} : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ) x = 0 :=
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0) _
  have hH0 : davidH0 (coordPlane0 p) (coordPlane1 p) (diagPlane01 p) x = -3 := by
    rw [davidH0_apply,
      Set.indicator_of_mem (show x ∈ (coordPlane0 p : Set _) from hx1),
      Set.indicator_of_mem (show x ∈ (coordPlane1 p : Set _) from hx2),
      Set.indicator_of_mem (show x ∈ (diagPlane01 p : Set _) from hx3),
      Set.indicator_of_mem (show x ∈ ((coordPlane1 p ⊓ diagPlane01 p :
        Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) from hx23),
      Set.indicator_of_mem (show x ∈ ((coordPlane0 p ⊓ diagPlane01 p :
        Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) from hx13),
      Set.indicator_of_mem (show x ∈ ((coordPlane0 p ⊓ coordPlane1 p :
        Submodule (ZMod p) (Fin 3 → ZMod p)) : Set _) from hx12),
      hd0, Pi.one_apply]
    ring
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hden_pos : 0 < 2 * (p : ℝ) - 3 := by linarith
  rw [davidH_apply, hH0]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr hden_pos) (by norm_num)

/-- Disproof of the literal unrestricted Example `David` claim (`main.tex`, lines 506–521): for
every prime $p$, there exist three pairwise distinct 2-dimensional planes $S_1, S_2, S_3$
(sharing a common line) for which $(f, h, \widehat{f}, \widehat{h})$ fails
`IsComplementaryQuadruple`. -/
theorem not_isComplementaryQuadruple_david_concurrent (p : ℕ) [Fact p.Prime] :
    ∃ S₁ S₂ S₃ : Submodule (ZMod p) (Fin 3 → ZMod p),
      S₁ ∈ planesThree p ∧ S₂ ∈ planesThree p ∧ S₃ ∈ planesThree p ∧
        S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃ ∧
        ¬ IsComplementaryQuadruple (davidF S₁ S₂ S₃) (davidH S₁ S₂ S₃)
          (davidFHat S₁ S₂ S₃) (davidHHat S₁ S₂ S₃) := by
  have hne12 : coordPlane0 p ≠ coordPlane1 p := fun h ↦
    (one_ne_zero : (1 : ZMod p) ≠ 0) (by
      have hm : (![(0 : ZMod p), 1, 0] : Fin 3 → ZMod p) ∈ coordPlane1 p := h ▸ rfl
      simp at hm)
  have hne13 : coordPlane0 p ≠ diagPlane01 p := fun h ↦
    (zero_ne_one : (0 : ZMod p) ≠ 1) (by
      have hm : (![(0 : ZMod p), 1, 0] : Fin 3 → ZMod p) ∈ diagPlane01 p := h ▸ rfl
      simp at hm)
  have hne23 : coordPlane1 p ≠ diagPlane01 p := fun h ↦
    (one_ne_zero : (1 : ZMod p) ≠ 0) (by
      have hm : (![(1 : ZMod p), 0, 0] : Fin 3 → ZMod p) ∈ diagPlane01 p := h ▸ rfl
      simp at hm)
  refine ⟨coordPlane0 p, coordPlane1 p, diagPlane01 p,
    coordPlane0_mem_planesThree p, coordPlane1_mem_planesThree p, diagPlane01_mem_planesThree p,
    hne12, hne13, hne23, fun hq ↦ ?_⟩
  linarith [hq.nonneg_right ![0, 0, 1], davidH_concurrent_neg p]

end ConcurrentPlanesCounterexample

/-! ### The $p = 2$ Counterexample (`main.tex`, Lines 521 & 530) -/

section ZModTwoCounterexample

private def diagSumZeroPlane : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {x : Fin 3 → ZMod 2 | x 0 + x 1 + x 2 = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hx' : x 0 + x 1 + x 2 = 0 := hx
    have hy' : y 0 + y 1 + y 2 = 0 := hy
    change (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2) = 0
    calc (x 0 + y 0) + (x 1 + y 1) + (x 2 + y 2)
        = (x 0 + x 1 + x 2) + (y 0 + y 1 + y 2) := by ring
      _ = 0 := by rw [hx', hy', add_zero]
  smul_mem' c {x} hx := by
    have hx' : x 0 + x 1 + x 2 = 0 := hx
    change c * x 0 + c * x 1 + c * x 2 = 0
    calc c * x 0 + c * x 1 + c * x 2 = c * (x 0 + x 1 + x 2) := by ring
      _ = 0 := by rw [hx', mul_zero]

private lemma diagSumZeroPlane_mem_planesThree : diagSumZeroPlane ∈ planesThree 2 := by
  rw [mem_planesThree_iff]
  let e : (Fin 2 → ZMod 2) ≃ₗ[ZMod 2] diagSumZeroPlane :=
    { toFun := fun y ↦ ⟨![y 0, y 1, y 0 + y 1], by
        change y 0 + y 1 + (y 0 + y 1) = 0
        exact (by decide : ∀ a b : ZMod 2, a + b + (a + b) = 0) (y 0) (y 1)⟩
      invFun := fun x ↦ ![x.1 0, x.1 1]
      left_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun x ↦ Subtype.ext (by
        ext i; fin_cases i
        · rfl
        · rfl
        · exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → a + b = c)
            (x.1 0) (x.1 1) (x.1 2) x.2)
      map_add' := fun y z ↦ Subtype.ext (by ext i; fin_cases i <;> simp; ring)
      map_smul' := fun c y ↦ Subtype.ext (by ext i; fin_cases i <;> simp; ring) }
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private lemma aveLeft_zmodTwo_eq (C : Finset (Fin 3 → ZMod 2)) (x : Fin 3 → ZMod 2) :
    aveLeft 2 C x = ((C.filter (fun a ↦ -(x - a) ∈ C)).card : ℝ) / (C.card : ℝ) := by
  rw [aveLeft_apply]
  have hfilt : Finset.univ.filter (fun k : ZMod 2 ↦ k ≠ 0) = {1} := by decide
  have h1C : C.image ((1 : ZMod 2) • ·) = C := by ext a; simp
  rw [hfilt, Finset.sum_singleton, h1C, AddChar.realConv_indicator_left]
  have hsub1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hsub1, inv_one, one_mul, div_eq_inv_mul]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hm : -(x - a) ∈ C
  · have hm' : -(x - a) ∈ (C : Set (Fin 3 → ZMod 2)) := hm
    rw [Set.indicator_of_mem hm', Pi.one_apply]
    simp only [hm, ↓reduceIte, Nat.cast_one]
  · have hm' : -(x - a) ∉ (C : Set (Fin 3 → ZMod 2)) := hm
    rw [Set.indicator_of_notMem hm']
    simp only [hm, ↓reduceIte, Nat.cast_zero]

private lemma zmodTwo_three_enum (x : Fin 3 → ZMod 2) :
    x = ![0, 0, 0] ∨ x = ![1, 0, 0] ∨ x = ![0, 1, 0] ∨ x = ![0, 0, 1] ∨
      x = ![0, 1, 1] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 0] ∨ x = ![1, 1, 1] := by
  revert x; decide

/-- Counterexample at $p = 2$ on the three coordinate planes $S_1, S_2, S_3$:
`(davidF, davidH, davidFHat, davidHHat)` is a complementary 4-tuple in $(\mathbb{Z}/2\mathbb{Z})^3$
in which **none** of the four functions is dispersive, and both $f$ and $h$ arise as `aveLeft 2` of
explicit complementary additive tiles $A \oplus B = (\mathbb{Z}/2\mathbb{Z})^3$, refuting the
unrestricted dispersiveness and non-averaging claims of Example `David` (`main.tex`, lines 521
and 530) at $p = 2$. -/
theorem david_zmodTwo_counterexample :
    ∃ (S₁ S₂ S₃ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (A B : Finset (Fin 3 → ZMod 2)),
      S₁ ∈ planesThree 2 ∧ S₂ ∈ planesThree 2 ∧ S₃ ∈ planesThree 2 ∧ S₁ ⊓ S₂ ⊓ S₃ = ⊥ ∧
        A.IsAddTiling B ∧
        IsComplementaryQuadruple (davidF S₁ S₂ S₃) (davidH S₁ S₂ S₃)
          (davidFHat S₁ S₂ S₃) (davidHHat S₁ S₂ S₃) ∧
        ¬ IsDispersive (davidF S₁ S₂ S₃) ∧ ¬ IsDispersive (davidH S₁ S₂ S₃) ∧
        ¬ IsDispersive (davidFHat S₁ S₂ S₃) ∧ ¬ IsDispersive (davidHHat S₁ S₂ S₃) ∧
        davidF S₁ S₂ S₃ = aveLeft 2 A ∧ davidH S₁ S₂ S₃ = aveLeft 2 B := by
  let S₁ := coordPlane0 2
  let S₂ := coordPlane1 2
  let S₃ := coordPlane2 2
  let A : Finset (Fin 3 → ZMod 2) := {0, ![1, 1, 1]}
  let B : Finset (Fin 3 → ZMod 2) := {0, ![0, 1, 1], ![1, 0, 1], ![1, 1, 0]}
  have hS₁ : S₁ ∈ planesThree 2 := coordPlane0_mem_planesThree 2
  have hS₂ : S₂ ∈ planesThree 2 := coordPlane1_mem_planesThree 2
  have hS₃ : S₃ ∈ planesThree 2 := coordPlane2_mem_planesThree 2
  have hinf : S₁ ⊓ S₂ ⊓ S₃ = ⊥ := coordPlanes_inf_bot 2
  have htil : A.IsAddTiling B := by
    rw [Finset.isAddTiling_iff]
    have hall : ∀ g : Fin 3 → ZMod 2, ∃ a ∈ A, ∃ b ∈ B, a + b = g ∧
        ∀ a' ∈ A, ∀ b' ∈ B, a' + b' = g → a' = a ∧ b' = b := by decide
    intro g
    obtain ⟨a, ha, b, hb, hab, huniq⟩ := hall g
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab' ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := huniq a' ha' b' hb' hab'
    rfl
  have hq := isComplementaryQuadruple_david hS₁ hS₂ hS₃ hinf
  have hf_ndisp : ¬ IsDispersive (davidF S₁ S₂ S₃) := by
    intro hd
    have hf0 : davidF S₁ S₂ S₃ 0 ≠ 0 := by rw [hq.apply_zero_left]; exact one_ne_zero
    obtain ⟨⟨x, hxS₁, hx0, hfx⟩, _⟩ :=
      (isDispersive_iff_of_apply_zero_ne_zero hf0).mp hd S₁ ((mem_planesThree_iff S₁).mp hS₁)
    rcases davidF0_mem_branch hinf hx0 with ⟨_, hF, _⟩ | ⟨_, hF, _⟩ | ⟨hn, _⟩
    · have hp2 : ((2 : ℕ) : ℝ) - 2 = 0 := by norm_num
      exact hfx (by rw [davidF_apply, hF, hp2, mul_zero])
    · exact hfx (by rw [davidF_apply, hF, mul_zero])
    · exact hn.1 hxS₁
  have hh_ndisp : ¬ IsDispersive (davidH S₁ S₂ S₃) := by
    intro hd
    have hh0 : davidH S₁ S₂ S₃ 0 ≠ 0 := by rw [hq.apply_zero_right]; exact one_ne_zero
    obtain ⟨_, ⟨x, hxD, hHx⟩⟩ :=
      (isDispersive_iff_of_apply_zero_ne_zero hh0).mp hd diagSumZeroPlane
        ((mem_planesThree_iff diagSumZeroPlane).mp diagSumZeroPlane_mem_planesThree)
    by_cases hx0 : x = 0
    · subst hx0; exact hh0 hHx
    · have hx_cases : x = ![0, 1, 1] ∨ x = ![1, 0, 1] ∨ x = ![1, 1, 0] := by
        have hsum : x 0 + x 1 + x 2 = 0 := hxD
        rcases zmodTwo_three_enum x with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by decide) hx0
        · simp at hsum
        · simp at hsum
        · simp at hsum
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hsum (by decide)
      rcases hx_cases with rfl | rfl | rfl
      · have hh_eq1 : davidH S₁ S₂ S₃ ![(0 : ZMod 2), 1, 1] = 1 := by
          rw [davidH_apply, davidH0_apply]
          simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
          norm_num
        linarith
      · have hh_eq1 : davidH S₁ S₂ S₃ ![(1 : ZMod 2), 0, 1] = 1 := by
          rw [davidH_apply, davidH0_apply]
          simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
          norm_num
        linarith
      · have hh_eq1 : davidH S₁ S₂ S₃ ![(1 : ZMod 2), 1, 0] = 1 := by
          rw [davidH_apply, davidH0_apply]
          simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
          norm_num
        linarith
  have hfHat_eq : davidFHat S₁ S₂ S₃ = (2 : ℝ) • davidH S₁ S₂ S₃ := by
    rw [davidFHat_def, davidFHat0_eq_dual_davidH0 hS₁ hS₂ hS₃ hinf,
      coordPlane1_inf_coordPlane2_dotOrthogonal, coordPlane0_inf_coordPlane2_dotOrthogonal,
      coordPlane0_inf_coordPlane1_dotOrthogonal, davidH_def]
    ext t
    simp only [Pi.smul_apply, smul_eq_mul]
    norm_num; ring
  have hhHat_eq : davidHHat S₁ S₂ S₃ = (4 : ℝ) • davidF S₁ S₂ S₃ := by
    rw [davidHHat_def, davidHHat0_eq_dual_davidF0 hS₁ hS₂ hS₃ hinf,
      coordPlane1_inf_coordPlane2_dotOrthogonal, coordPlane0_inf_coordPlane2_dotOrthogonal,
      coordPlane0_inf_coordPlane1_dotOrthogonal, davidF_def]
    ext t
    simp only [Pi.smul_apply, smul_eq_mul]
    norm_num; ring
  have hfHat_ndisp : ¬ IsDispersive (davidFHat S₁ S₂ S₃) := by
    rw [hfHat_eq, isDispersive_smul_iff (by norm_num)]; exact hh_ndisp
  have hhHat_ndisp : ¬ IsDispersive (davidHHat S₁ S₂ S₃) := by
    rw [hhHat_eq, isDispersive_smul_iff (by norm_num)]; exact hf_ndisp
  have hF_ave : davidF S₁ S₂ S₃ = aveLeft 2 A := by
    ext x
    rw [aveLeft_zmodTwo_eq]
    have hcardA : A.card = 2 := by decide
    rcases zmodTwo_three_enum x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hc : (A.filter (fun a ↦ -(![(0 : ZMod 2), 0, 0] - a) ∈ A)).card = 2 := by decide
      rw [hc, hcardA, davidF_apply,
        show (![(0 : ZMod 2), 0, 0] : Fin 3 → ZMod 2) = 0 from by decide, davidF0_apply_zero]
      norm_num
    · have hc : (A.filter (fun a ↦ -(![(1 : ZMod 2), 0, 0] - a) ∈ A)).card = 0 := by decide
      rw [hc, hcardA, davidF_apply, davidF0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
    · have hc : (A.filter (fun a ↦ -(![(0 : ZMod 2), 1, 0] - a) ∈ A)).card = 0 := by decide
      rw [hc, hcardA, davidF_apply, davidF0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
    · have hc : (A.filter (fun a ↦ -(![(0 : ZMod 2), 0, 1] - a) ∈ A)).card = 0 := by decide
      rw [hc, hcardA, davidF_apply, davidF0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
    · have hc : (A.filter (fun a ↦ -(![(0 : ZMod 2), 1, 1] - a) ∈ A)).card = 0 := by decide
      rw [hc, hcardA, davidF_apply, davidF0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
    · have hc : (A.filter (fun a ↦ -(![(1 : ZMod 2), 0, 1] - a) ∈ A)).card = 0 := by decide
      rw [hc, hcardA, davidF_apply, davidF0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
    · have hc : (A.filter (fun a ↦ -(![(1 : ZMod 2), 1, 0] - a) ∈ A)).card = 0 := by decide
      rw [hc, hcardA, davidF_apply, davidF0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
    · have hc : (A.filter (fun a ↦ -(![(1 : ZMod 2), 1, 1] - a) ∈ A)).card = 2 := by decide
      rw [hc, hcardA, davidF_apply, davidF0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
  have hH_ave : davidH S₁ S₂ S₃ = aveLeft 2 B := by
    ext x
    rw [aveLeft_zmodTwo_eq]
    have hcardB : B.card = 4 := by decide
    rcases zmodTwo_three_enum x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hc : (B.filter (fun a ↦ -(![(0 : ZMod 2), 0, 0] - a) ∈ B)).card = 4 := by decide
      rw [hc, hcardB, davidH_apply,
        show (![(0 : ZMod 2), 0, 0] : Fin 3 → ZMod 2) = 0 from by decide, davidH0_apply_zero]
      norm_num
    · have hc : (B.filter (fun a ↦ -(![(1 : ZMod 2), 0, 0] - a) ∈ B)).card = 0 := by decide
      rw [hc, hcardB, davidH_apply, davidH0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
    · have hc : (B.filter (fun a ↦ -(![(0 : ZMod 2), 1, 0] - a) ∈ B)).card = 0 := by decide
      rw [hc, hcardB, davidH_apply, davidH0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
    · have hc : (B.filter (fun a ↦ -(![(0 : ZMod 2), 0, 1] - a) ∈ B)).card = 0 := by decide
      rw [hc, hcardB, davidH_apply, davidH0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
    · have hc : (B.filter (fun a ↦ -(![(0 : ZMod 2), 1, 1] - a) ∈ B)).card = 4 := by decide
      rw [hc, hcardB, davidH_apply, davidH0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
    · have hc : (B.filter (fun a ↦ -(![(1 : ZMod 2), 0, 1] - a) ∈ B)).card = 4 := by decide
      rw [hc, hcardB, davidH_apply, davidH0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
    · have hc : (B.filter (fun a ↦ -(![(1 : ZMod 2), 1, 0] - a) ∈ B)).card = 4 := by decide
      rw [hc, hcardB, davidH_apply, davidH0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
      norm_num
    · have hc : (B.filter (fun a ↦ -(![(1 : ZMod 2), 1, 1] - a) ∈ B)).card = 0 := by decide
      rw [hc, hcardB, davidH_apply, davidH0_apply]
      simp [S₁, S₂, S₃, mem_coordPlane0_iff, mem_coordPlane1_iff, mem_coordPlane2_iff]
  exact ⟨S₁, S₂, S₃, A, B, hS₁, hS₂, hS₃, hinf, htil, hq, hf_ndisp, hh_ndisp,
    hfHat_ndisp, hhHat_ndisp, hF_ave, hH_ave⟩

end ZModTwoCounterexample

/-! ### Rédei's Conjecture Property (`main.tex`, Lines 542–546) -/

section RedeiConjectureProperty

/-- Rédei's subgroup-containment property for a finite additive abelian group $G$: in every
normalized tiling $A \oplus B = G$ ($0 \in A$ and $0 \in B$), either $A$ or $B$ is contained in a
proper subgroup $H < G$. -/
def HasRedeiSubgroupProperty (G : Type*) [AddCommGroup G] : Prop :=
  ∀ A B : Finset G, (0 : G) ∈ A → (0 : G) ∈ B → A.IsAddTiling B →
    (∃ H : AddSubgroup G, H ≠ ⊤ ∧ (A : Set G) ⊆ H) ∨
      (∃ H : AddSubgroup G, H ≠ ⊤ ∧ (B : Set G) ⊆ H)

theorem hasRedeiSubgroupProperty_def (G : Type*) [AddCommGroup G] :
    HasRedeiSubgroupProperty G =
      (∀ A B : Finset G, (0 : G) ∈ A → (0 : G) ∈ B → A.IsAddTiling B →
        (∃ H : AddSubgroup G, H ≠ ⊤ ∧ (A : Set G) ⊆ H) ∨
          (∃ H : AddSubgroup G, H ≠ ⊤ ∧ (B : Set G) ⊆ H)) := by rfl

@[simp, grind =]
theorem hasRedeiSubgroupProperty_iff (G : Type*) [AddCommGroup G] :
    HasRedeiSubgroupProperty G ↔
      ∀ A B : Finset G, (0 : G) ∈ A → (0 : G) ∈ B → A.IsAddTiling B →
        (∃ H : AddSubgroup G, H ≠ ⊤ ∧ (A : Set G) ⊆ H) ∨
          (∃ H : AddSubgroup G, H ≠ ⊤ ∧ (B : Set G) ⊆ H) := by exact Iff.rfl

private lemma exists_ne_top_addSubgroup_of_card_le_two {C : Finset (Fin 3 → ZMod 2)}
    (h0 : (0 : Fin 3 → ZMod 2) ∈ C) (hC : C.card ≤ 2) :
    ∃ H : AddSubgroup (Fin 3 → ZMod 2), H ≠ ⊤ ∧ (C : Set (Fin 3 → ZMod 2)) ⊆ H := by
  have hpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨0, h0⟩
  have h12 : C.card = 1 ∨ C.card = 2 := by omega
  rcases h12 with h1 | h2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have ha0 : a = 0 := (Finset.mem_singleton.mp (ha ▸ h0)).symm
    subst ha0
    refine ⟨⊥, fun hbot ↦ ?_, fun x hx ↦ ?_⟩
    · have hmem : (![(1 : ZMod 2), 0, 0] : Fin 3 → ZMod 2) ∈ (⊥ : AddSubgroup (Fin 3 → ZMod 2)) :=
        hbot ▸ AddSubgroup.mem_top _
      exact (by decide : (![(1 : ZMod 2), 0, 0] : Fin 3 → ZMod 2) ≠ 0)
        (AddSubgroup.mem_bot.mp hmem)
    · rw [Finset.mem_coe, ha, Finset.mem_singleton] at hx
      exact hx ▸ (⊥ : AddSubgroup (Fin 3 → ZMod 2)).zero_mem
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h0, h2])
    have hC_eq : C = {0, v} := by rw [← Finset.insert_erase h0, hv]
    let S : Submodule (ZMod 2) (Fin 3 → ZMod 2) := Submodule.span (ZMod 2) {v}
    have hv_ne : v ≠ 0 := (Finset.mem_erase.mp (hv ▸ Finset.mem_singleton_self v)).1
    have hS_fr : Module.finrank (ZMod 2) S ≤ 1 := (Submodule.finrank_span_singleton hv_ne).le
    have hS_ne : S ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fin_fun] at hS_fr; omega
    refine ⟨S.toAddSubgroup, fun heq ↦ hS_ne (Submodule.ext fun y ↦ SetLike.ext_iff.mp heq y),
      fun x hx ↦ ?_⟩
    rw [Finset.mem_coe, hC_eq, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | hx_eq
    · exact S.zero_mem
    · exact hx_eq ▸ Submodule.mem_span_singleton_self v

/-- Concrete verification of Rédei's subgroup property in $(\mathbb{Z}/2\mathbb{Z})^3$: every
normalized tiling $A \oplus B = (\mathbb{Z}/2\mathbb{Z})^3$ has $A$ or $B$ contained in a proper
subgroup. -/
theorem hasRedeiSubgroupProperty_zmodTwo_three :
    HasRedeiSubgroupProperty (Fin 3 → ZMod 2) := by
  intro A B hA0 hB0 hAB
  have hmul : A.card * B.card = 8 := by
    have hm := hAB.card_mul_card
    rwa [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hm
  have hle : A.card ≤ 2 ∨ B.card ≤ 2 := by
    by_contra hnot; push Not at hnot; nlinarith
  rcases hle with hA2 | hB2
  · exact Or.inl (exists_ne_top_addSubgroup_of_card_le_two hA0 hA2)
  · exact Or.inr (exists_ne_top_addSubgroup_of_card_le_two hB0 hB2)

end RedeiConjectureProperty

end Papers.arxiv_2212_05513
