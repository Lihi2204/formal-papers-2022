module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Stevens, "Knots, Braids, and Knot
   Invariants", arXiv:2202.06118 (v1), https://arxiv.org/abs/2202.06118. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.KnotTheory.Braid.AlexanderTheorem
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.KnotTheory.BraidWord.PDCode
public import TauCeti.KnotTheory.Markov.Basic
public import TauCeti.KnotTheory.Markov.Closure
import all TauCeti.KnotTheory.Markov.Basic

/-!
# Braid Groups and Alexander's Theorem

Formalization of Section 2.3 of Matthew Stevens, *Knots, Braids, and Knot Invariants*,
`arXiv:2202.06118v1` (`confusion.tex`, lines 727–792), on the
canonical braid, PD-code, and Markov-braid carriers, concrete braid-closure realizations, and
Alexander's theorem for planar oriented link diagrams.

## Main declarations

- Section 2.3 (Braid Groups): `BraidGrp`, `braidGrp_def`, `braidGen`, `braidGen_def`,
  `braidGen_comm`, `braidGen_braid`, `braidLift`, `braidLift_braidGen`, `braidHom_ext`,
  `braidWordClosure`, `braidWordClosure_def`, `closedBraidComponentCount`,
  `closedBraidComponentCount_def`, `closedBraidWrithe`, `closedBraidWrithe_def`,
  `closedBraidWrithe_one`, `closedBraidWrithe_strandIncl`, `closedBraidWrithe_stabilize`,
  `closedBraidWrithe_stabilizeInv`, `markovEquiv_closure_reidemeisterEquiv`.
- Concrete braid-closure realizations & Alexander's theorem: `unknotWord`, `unknotWord_toBraid`,
  `braidWordClosure_unknotWord`, `closedBraidComponentCount_unknot`, `hopfLinkWord`,
  `hopfLinkWord_toBraid`, `closedBraidComponentCount_hopfLink`, `trefoilWord`,
  `trefoilWord_toBraid`, `closedBraidComponentCount_trefoil`, `figureEightWord`,
  `figureEightWord_toBraid`, `closedBraidComponentCount_figureEight`,
  `exists_reidemeisterEquiv_braidWord_closure`,
  `exists_reidemeisterEquiv_braidWord_closure_pos`, `exists_reidemeisterEquiv_markovBraid_closure`.

## Source correspondence

Correspondence with `confusion.tex` (`arXiv:2202.06118v1`,
Section 2.3, `\subsection{Braid Groups}`, lines 727–792):

- Definition 2.12 (`confusion.tex`, lines 745–763): `BraidGrp`, `braidGen`, `braidGen_comm`,
  `braidGen_braid`, `braidLift`, `braidLift_braidGen`, `braidHom_ext`.
- Definition 2.13 (`confusion.tex`, lines 767–771): `braidWordClosure`,
  `closedBraidComponentCount`, `closedBraidWrithe`, `markovEquiv_closure_reidemeisterEquiv`.
- Theorem 2.14 (Alexander's Theorem, `confusion.tex`, lines 785–791): `unknotWord`,
  `unknotWord_toBraid`, `braidWordClosure_unknotWord`, `closedBraidComponentCount_unknot`,
  `hopfLinkWord`, `hopfLinkWord_toBraid`, `closedBraidComponentCount_hopfLink`, `trefoilWord`,
  `trefoilWord_toBraid`, `closedBraidComponentCount_trefoil`, `figureEightWord`,
  `figureEightWord_toBraid`, `closedBraidComponentCount_figureEight`,
  `exists_reidemeisterEquiv_braidWord_closure`,
  `exists_reidemeisterEquiv_braidWord_closure_pos`, `exists_reidemeisterEquiv_markovBraid_closure`.
  Polygonal-link counterparts in `ℝ³` live in `Papers.arxiv_2202_06118.PolygonalHomfly`.

## Formalization notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2202_06118

open TauCeti

/-! ### Section 2.3: Braid Groups -/

/-- The Artin braid group on `n` strands. -/
abbrev BraidGrp (n : ℕ) : Type := TauCeti.BraidGroup n

/-- Defining equation for `BraidGrp`. -/
theorem braidGrp_def (n : ℕ) : BraidGrp n = TauCeti.BraidGroup n := (rfl)

/-- The `i`-th elementary braid generator crossing strand `i` over strand `i + 1`. -/
def braidGen {n : ℕ} (i : Fin (n - 1)) : BraidGrp n := TauCeti.BraidGroup.sigma i

/-- Defining equation for `braidGen`. -/
theorem braidGen_def {n : ℕ} (i : Fin (n - 1)) :
    braidGen i = TauCeti.BraidGroup.sigma i := (rfl)

/-- Elementary braid generators on disjoint pairs of strands commute. -/
theorem braidGen_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    braidGen i * braidGen j = braidGen j * braidGen i :=
  TauCeti.BraidGroup.sigma_mul_sigma_comm h

/-- Adjacent elementary braid generators satisfy the Artin braid relation. -/
theorem braidGen_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    braidGen i * braidGen j * braidGen i = braidGen j * braidGen i * braidGen j :=
  TauCeti.BraidGroup.sigma_braid h

/-- Universal property of the braid group presentation on `n` strands. -/
def braidLift {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hcomm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      f i * f j * f i = f j * f i * f j) :
    BraidGrp n →* G :=
  TauCeti.BraidGroup.lift f hcomm hbraid

/-- `braidLift` sends each elementary braid generator to its prescribed target value. -/
@[simp]
theorem braidLift_braidGen {n : ℕ} {G : Type*} [Group G] (f : Fin (n - 1) → G)
    (hcomm : ∀ {i j : Fin (n - 1)},
      (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      f i * f j * f i = f j * f i * f j)
    (i : Fin (n - 1)) :
    braidLift f hcomm hbraid (braidGen i) = f i :=
  TauCeti.BraidGroup.lift_sigma f hcomm hbraid i

/-- Two group homomorphisms out of `BraidGrp n` agreeing on all elementary generators are equal. -/
theorem braidHom_ext {n : ℕ} {G : Type*} [Group G] {f g : BraidGrp n →* G}
    (h : ∀ i, f (braidGen i) = g (braidGen i)) : f = g :=
  TauCeti.BraidGroup.hom_ext h

/-- The oriented PD-code obtained by closing a braid word on `n` strands. -/
@[expose] def braidWordClosure {n : ℕ} (w : TauCeti.BraidWord n)
  : TauCeti.OrientedPDCode w.length :=
  w.closure

/-- Defining equation for `braidWordClosure`. -/
theorem braidWordClosure_def {n : ℕ} (w : TauCeti.BraidWord n) :
    braidWordClosure w = w.closure := (rfl)

/-- The number of link components in the closure of a Markov braid. -/
def closedBraidComponentCount (β : TauCeti.MarkovBraid) : ℕ := β.componentCount

/-- Defining equation for `closedBraidComponentCount`. -/
theorem closedBraidComponentCount_def (β : TauCeti.MarkovBraid) :
    closedBraidComponentCount β = β.componentCount := (rfl)

/-- The writhe (signed crossing sum) of a Markov braid. -/
def closedBraidWrithe (β : TauCeti.MarkovBraid) : ℤ :=
  Multiplicative.toAdd (TauCeti.ArtinGroup.exponentSum _ β.braid)

/-- Defining equation for `closedBraidWrithe`. -/
theorem closedBraidWrithe_def (β : TauCeti.MarkovBraid) :
    closedBraidWrithe β = Multiplicative.toAdd (TauCeti.ArtinGroup.exponentSum _ β.braid) :=
  (rfl)

/-- The trivial braid on `n + 1` strands has zero writhe. -/
@[simp]
theorem closedBraidWrithe_one (n : ℕ) : closedBraidWrithe ⟨n, 1⟩ = 0 := by
  simp [closedBraidWrithe_def]

/-- Adding an uncrossed last strand preserves the writhe of a braid. -/
theorem closedBraidWrithe_strandIncl {n : ℕ} (b : BraidGrp (n + 1)) :
    closedBraidWrithe ⟨n + 1, TauCeti.BraidGroup.strandIncl b⟩ = closedBraidWrithe ⟨n, b⟩ := by
  rw [closedBraidWrithe_def, closedBraidWrithe_def, TauCeti.BraidGroup.exponentSum_strandIncl]

/-- Positive stabilization increases the writhe of a braid by `1`. -/
@[simp]
theorem closedBraidWrithe_stabilize {n : ℕ} (b : BraidGrp (n + 1)) :
    closedBraidWrithe ⟨n + 1, TauCeti.BraidGroup.strandIncl b * braidGen (Fin.last n)⟩ =
      closedBraidWrithe ⟨n, b⟩ + 1 := by
  rw [closedBraidWrithe_def, braidGen_def, map_mul, TauCeti.BraidGroup.exponentSum_strandIncl,
    TauCeti.BraidGroup.exponentSum_sigma, toAdd_mul, toAdd_ofAdd, closedBraidWrithe_def]

/-- Negative stabilization decreases the writhe of a braid by `1`. -/
@[simp]
theorem closedBraidWrithe_stabilizeInv {n : ℕ} (b : BraidGrp (n + 1)) :
    closedBraidWrithe ⟨n + 1, TauCeti.BraidGroup.strandIncl b * (braidGen (Fin.last n))⁻¹⟩ =
      closedBraidWrithe ⟨n, b⟩ - 1 := by
  rw [closedBraidWrithe_def, braidGen_def, map_mul, map_inv,
    TauCeti.BraidGroup.exponentSum_strandIncl, TauCeti.BraidGroup.exponentSum_sigma,
    toAdd_mul, toAdd_inv, toAdd_ofAdd, closedBraidWrithe_def, sub_eq_add_neg]

/-- Markov-equivalent braids have Reidemeister-equivalent oriented closures. -/
theorem markovEquiv_closure_reidemeisterEquiv {β γ : TauCeti.MarkovBraid}
    (h : TauCeti.MarkovEquiv β γ)
    {w : TauCeti.BraidWord (β.predStrands + 1)}
    {w' : TauCeti.BraidWord (γ.predStrands + 1)}
    (hw : w.toBraid = β.braid) (hw' : w'.toBraid = γ.braid) :
    TauCeti.OrientedPDCode.ReidemeisterEquiv (braidWordClosure w) (braidWordClosure w') :=
  h.reidemeisterEquiv_closure hw hw'

/-! #### Concrete Braid-Closure Realizations & Alexander's Theorem -/

/-- The empty braid word on one strand, whose closure is the unknot. -/
@[expose] def unknotWord : TauCeti.BraidWord 1 := []

/-- `unknotWord` represents the identity braid `1 ∈ BraidGrp 1`. -/
theorem unknotWord_toBraid : unknotWord.toBraid = (1 : BraidGrp 1) :=
  TauCeti.BraidWord.toBraid_nil

/-- Closing `unknotWord` yields the one-component oriented unlink. -/
theorem braidWordClosure_unknotWord :
    braidWordClosure unknotWord = TauCeti.OrientedPDCode.unlink (Multiset.replicate 1 true) :=
  TauCeti.BraidWord.closure_nil

/-- The one-strand identity braid closes to a `1`-component link (the unknot). -/
theorem closedBraidComponentCount_unknot :
    closedBraidComponentCount ⟨0, (1 : BraidGrp 1)⟩ = 1 := by
  simp [closedBraidComponentCount_def]

/-- The two-strand braid word `σ₀²`, whose closure is the positive Hopf link. -/
def hopfLinkWord : TauCeti.BraidWord 2 := [(0, 1), (0, 1)]

/-- `hopfLinkWord` represents `braidGen 0 ^ 2 ∈ BraidGrp 2`. -/
theorem hopfLinkWord_toBraid : hopfLinkWord.toBraid = braidGen (n := 2) 0 ^ 2 := by
  simp only [hopfLinkWord, TauCeti.BraidWord.toBraid_cons, TauCeti.BraidWord.toBraid_nil,
    braidGen_def, Units.val_one, zpow_one, mul_one, sq]

private theorem markovBraid_componentCount_eq (β : TauCeti.MarkovBraid) :
    β.componentCount =
      TauCeti.orbitCount (TauCeti.BraidGroup.permHom (β.predStrands + 1) β.braid) :=
  (rfl)

/-- The closure of `braidGen 0 ^ 2 ∈ BraidGrp 2` has `2` components (the positive Hopf link). -/
theorem closedBraidComponentCount_hopfLink :
    closedBraidComponentCount ⟨1, braidGen (n := 2) 0 ^ 2⟩ = 2 := by
  rw [closedBraidComponentCount_def, markovBraid_componentCount_eq, braidGen_def]
  have hperm :
      TauCeti.BraidGroup.permHom 2 (TauCeti.BraidGroup.sigma (n := 2) 0 ^ 2) = 1 := by
    rw [sq, map_mul, TauCeti.BraidGroup.permHom_sigma,
      TauCeti.BraidGroup.transposition_mul_self]
  rw [hperm, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The two-strand braid word `σ₀³`, whose closure is the right-handed trefoil knot. -/
def trefoilWord : TauCeti.BraidWord 2 := [(0, 1), (0, 1), (0, 1)]

/-- `trefoilWord` represents `braidGen 0 ^ 3 ∈ BraidGrp 2`. -/
theorem trefoilWord_toBraid : trefoilWord.toBraid = braidGen (n := 2) 0 ^ 3 := by
  simp only [trefoilWord, TauCeti.BraidWord.toBraid_cons, TauCeti.BraidWord.toBraid_nil,
    braidGen_def, Units.val_one, zpow_one, mul_one, pow_succ', pow_zero]

/-- The closure of `braidGen 0 ^ 3 ∈ BraidGrp 2` has `1` component (the right-handed trefoil). -/
theorem closedBraidComponentCount_trefoil :
    closedBraidComponentCount ⟨1, braidGen (n := 2) 0 ^ 3⟩ = 1 := by
  rw [closedBraidComponentCount_def, markovBraid_componentCount_eq, braidGen_def]
  let σ : Equiv.Perm (Fin 2) :=
    TauCeti.BraidGroup.permHom 2 (TauCeti.BraidGroup.sigma (n := 2) 0 ^ 3)
  have hσ : σ = Equiv.swap 0 1 := by
    dsimp [σ]
    rw [pow_succ', sq, map_mul, map_mul, TauCeti.BraidGroup.permHom_sigma,
      TauCeti.BraidGroup.transposition_mul_self, mul_one,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
    rfl
  refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
  have h01 : σ.SameCycle 0 1 := ⟨(1 : ℤ), by rw [zpow_one, hσ]; decide⟩
  have h0 : ∀ z : Fin 2, σ.SameCycle 0 z := fun z ↦ by
    match z with
    | ⟨0, _⟩ => exact Equiv.Perm.SameCycle.rfl
    | ⟨1, _⟩ => exact h01
  exact (h0 x).symm.trans (h0 y)

/-- The three-strand braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹`, whose closure is the figure-eight knot. -/
def figureEightWord : TauCeti.BraidWord 3 := [(0, 1), (1, -1), (0, 1), (1, -1)]

/-- `figureEightWord` represents `braidGen 0 * (braidGen 1)⁻¹ * braidGen 0 * (braidGen 1)⁻¹`. -/
theorem figureEightWord_toBraid :
    figureEightWord.toBraid =
      braidGen (n := 3) 0 * (braidGen 1)⁻¹ * braidGen 0 * (braidGen 1)⁻¹ := by
  simp only [figureEightWord, TauCeti.BraidWord.toBraid_cons, TauCeti.BraidWord.toBraid_nil,
    braidGen_def, Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, mul_one, mul_assoc]

/-- The closure of `braidGen 0 * (braidGen 1)⁻¹ * braidGen 0 * (braidGen 1)⁻¹ ∈ BraidGrp 3`
has `1` component (the figure-eight knot). -/
theorem closedBraidComponentCount_figureEight :
    closedBraidComponentCount
      ⟨2, braidGen (n := 3) 0 * (braidGen 1)⁻¹ * braidGen 0 * (braidGen 1)⁻¹⟩ = 1 := by
  rw [closedBraidComponentCount_def, markovBraid_componentCount_eq, braidGen_def, braidGen_def]
  let σ : Equiv.Perm (Fin 3) :=
    TauCeti.BraidGroup.permHom 3
      (TauCeti.BraidGroup.sigma (n := 3) 0 * (TauCeti.BraidGroup.sigma 1)⁻¹ *
        TauCeti.BraidGroup.sigma 0 * (TauCeti.BraidGroup.sigma 1)⁻¹)
  have hσ :
      σ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by
    dsimp [σ]
    simp only [map_mul, map_inv, TauCeti.BraidGroup.permHom_sigma,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ, Equiv.swap_inv]
    rfl
  have h02 : σ.SameCycle 0 2 := ⟨(1 : ℤ), by rw [zpow_one, hσ]; decide⟩
  have h21 : σ.SameCycle 2 1 := ⟨(1 : ℤ), by rw [zpow_one, hσ]; decide⟩
  have h01 : σ.SameCycle 0 1 := h02.trans h21
  refine TauCeti.orbitCount_eq_one_of_forall_sameCycle fun x y ↦ ?_
  have h0 : ∀ z : Fin 3, σ.SameCycle 0 z := fun z ↦ by
    match z with
    | ⟨0, _⟩ => exact Equiv.Perm.SameCycle.rfl
    | ⟨1, _⟩ => exact h01
    | ⟨2, _⟩ => exact h02
  exact (h0 x).symm.trans (h0 y)

/-- **Alexander's theorem** (Theorem 2.14) for planar oriented link diagrams: every planar
oriented PD-code is Reidemeister equivalent to the closure of some braid word. -/
theorem exists_reidemeisterEquiv_braidWord_closure {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hPlan : D.toPDCode.IsPlanar) :
    ∃ (n : ℕ) (w : TauCeti.BraidWord n),
      TauCeti.OrientedPDCode.ReidemeisterEquiv D (braidWordClosure w) :=
  TauCeti.OrientedPDCode.exists_reidemeisterEquiv_braidWord_closure D hPlan

/-- Positive-component refinement of Alexander's theorem: every nonempty planar oriented PD-code is
Reidemeister equivalent to the closure of a braid word on `n + 1` strands. -/
theorem exists_reidemeisterEquiv_braidWord_closure_pos {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hPlan : D.toPDCode.IsPlanar) (hPos : 0 < D.toPDCode.componentCount) :
    ∃ (n : ℕ) (w : TauCeti.BraidWord (n + 1)),
      TauCeti.OrientedPDCode.ReidemeisterEquiv D (braidWordClosure w) :=
  TauCeti.OrientedPDCode.exists_reidemeisterEquiv_braidWord_closure_pos D hPlan hPos

/-- Every nonempty planar oriented PD-code is Reidemeister equivalent to the closure of some
`TauCeti.MarkovBraid`. -/
theorem exists_reidemeisterEquiv_markovBraid_closure {m : ℕ} (D : TauCeti.OrientedPDCode m)
    (hPlan : D.toPDCode.IsPlanar) (hPos : 0 < D.toPDCode.componentCount) :
    ∃ (β : TauCeti.MarkovBraid) (w : TauCeti.BraidWord (β.predStrands + 1)),
      w.toBraid = β.braid ∧ TauCeti.OrientedPDCode.ReidemeisterEquiv D (braidWordClosure w) :=
  TauCeti.OrientedPDCode.exists_reidemeisterEquiv_markovBraid_closure D hPlan hPos

end Papers.arxiv_2202_06118
