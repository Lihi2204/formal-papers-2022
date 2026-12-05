module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "$\pi$ Flux Phase and
   Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields", arXiv:2205.00835
   (v1), https://arxiv.org/abs/2205.00835. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Hypercubic Lattice, Plaquettes, and Classical Gauge Fields

This module formalizes the finite $d$-dimensional periodic hypercubic lattice
$\Lambda = \{-L+1, \dots, L\}^d$, spin degrees of freedom, nearest-neighbor bonds, elementary unit
square plaquettes $\wp \subset \Lambda$, classical antisymmetric $\mathrm{U}(1)$ gauge fields, and
the $\pi$-flux integer phase function $\theta_i(x)$ from Sections 2 and 3 of Tohru Koma,
*$\pi$ Flux Phase and Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields*
(`arXiv:2205.00835v1`).

## Main declarations

* `Papers.arxiv_2205_00835.Spin`: fermion spin $\sigma \in \{\uparrow, \downarrow\}$, with sign
  `spinSign` ($\eta_\sigma$) and flip involution `Spin.flip`.
* `Papers.arxiv_2205_00835.Site`, `Papers.arxiv_2205_00835.zmodCoord`: periodic lattice sites
  `Fin d → ZMod (2 * L)` and canonical integer coordinates in $\{-L+1, \dots, L\}$.
* `Papers.arxiv_2205_00835.oddSublattice`, `Papers.arxiv_2205_00835.sublatticeSign`: odd
  sublattice $\Lambda_{\mathrm{odd}}$ and parity sign $\upsilon(x) = (-1)^{x^{(1)}+\cdots+x^{(d)}}$.
* `Papers.arxiv_2205_00835.nearestNeighborBonds`: unordered nearest-neighbor bonds
  $\{x, y\} \subset \Lambda$ with $|x - y| = 1$.
* `Papers.arxiv_2205_00835.GaugeField`, `Papers.arxiv_2205_00835.Plaquette`,
  `Papers.arxiv_2205_00835.plaquetteFlux`, `Papers.arxiv_2205_00835.thetaPhase`: classical
  gauge fields $A_{x,y} = -A_{y,x}$, unit square plaquettes $\wp$, field strength $F_\wp$, and
  $\pi$-flux integer phase $\theta_i(x)$.

## Source correspondence

* `main.tex` (`arXiv:2205.00835v1`), Section 2 and Section 3.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_00835

/-! ### Spin degrees of freedom -/

/-- Fermion spin degrees of freedom $\sigma \in \{\uparrow, \downarrow\}$. -/
inductive Spin : Type
  /-- Spin-up state $\uparrow$. -/
  | up : Spin
  /-- Spin-down state $\downarrow$. -/
  | down : Spin
  deriving DecidableEq, Repr, Inhabited

/-- Equivalence between `Bool` and `Spin` (`true ↦ ↑`, `false ↦ ↓`). -/
def Spin.equivBool : Spin ≃ Bool where
  toFun
    | .up => true
    | .down => false
  invFun b := if b then .up else .down
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

instance instFintypeSpin : Fintype Spin :=
  Fintype.ofEquiv Bool Spin.equivBool.symm

/-- Spin sign $\eta_\sigma$ equal to $+1$ for $\sigma = \uparrow$ and $-1$ for
$\sigma = \downarrow$ (`main.tex` Equation (5.9)). -/
def spinSign : Spin → ℝ
  | .up => 1
  | .down => -1

@[simp] theorem spinSign_up : spinSign .up = 1 := by rfl
@[simp] theorem spinSign_down : spinSign .down = -1 := by rfl

theorem spinSign_sq (σ : Spin) : spinSign σ ^ 2 = 1 := by
  cases σ <;> norm_num [spinSign]

/-- Flip spin $\uparrow \leftrightarrow \downarrow$. -/
def Spin.flip : Spin → Spin
  | .up => .down
  | .down => .up

@[simp] theorem Spin.flip_up : Spin.flip .up = .down := by rfl
@[simp] theorem Spin.flip_down : Spin.flip .down = .up := by rfl
@[simp] theorem Spin.flip_flip (σ : Spin) : σ.flip.flip = σ := by cases σ <;> rfl

theorem Spin.flip_ne_self (σ : Spin) : σ.flip ≠ σ := by
  cases σ <;> decide

/-- Equivalence swapping $\uparrow$ and $\downarrow$. -/
def Spin.flipEquiv : Spin ≃ Spin where
  toFun := Spin.flip
  invFun := Spin.flip
  left_inv := Spin.flip_flip
  right_inv := Spin.flip_flip

@[simp] theorem Spin.flipEquiv_apply (σ : Spin) : Spin.flipEquiv σ = σ.flip := by rfl

theorem sum_spin {M : Type*} [AddCommMonoid M] (f : Spin → M) :
    ∑ σ : Spin, f σ = f .up + f .down := by
  rw [← Spin.equivBool.symm.sum_comp]
  exact Fintype.sum_bool (fun b ↦ f (Spin.equivBool.symm b))

/-! ### Periodic hypercubic lattice $\Lambda = \{-L+1, \dots, L\}^d$ -/

/-- A site of the $d$-dimensional periodic hypercubic lattice $\Lambda$ of side length $2L$
(`main.tex` `\label{Lambda}`). -/
abbrev Site (L d : ℕ) : Type := Fin d → ZMod (2 * L)

/-- Unit step vector $e_i \in \Lambda$ with $1$ in coordinate $i$ and $0$ elsewhere. -/
def unitVec (L d : ℕ) (i : Fin d) : Site L d :=
  Pi.single i 1

@[simp]
theorem unitVec_apply (L d : ℕ) (i j : Fin d) :
    unitVec L d i j = if j = i then 1 else 0 := by
  exact Pi.single_apply i (1 : ZMod (2 * L)) j

/-- Canonical integer representative in $\{-L+1, \dots, L\}$ of a residue in `ZMod (2 * L)`. -/
def zmodCoord (L : ℕ) (z : ZMod (2 * L)) : ℤ :=
  if z.val ≤ L then (z.val : ℤ) else (z.val : ℤ) - 2 * (L : ℤ)

theorem zmodCoord_def (L : ℕ) (z : ZMod (2 * L)) :
    zmodCoord L z = if z.val ≤ L then (z.val : ℤ) else (z.val : ℤ) - 2 * (L : ℤ) := by rfl

theorem zmodCoord_mem_Icc (L : ℕ) [NeZero L] (z : ZMod (2 * L)) :
    zmodCoord L z ∈ Set.Icc (-(L : ℤ) + 1) (L : ℤ) := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h2L : NeZero (2 * L) := ⟨by omega⟩
  have hlt : z.val < 2 * L := ZMod.val_lt z
  rw [zmodCoord_def]
  split_ifs with h <;> constructor <;> omega

@[simp]
theorem intCast_zmodCoord (L : ℕ) [NeZero L] (z : ZMod (2 * L)) :
    ((zmodCoord L z : ℤ) : ZMod (2 * L)) = z := by
  have h2L : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  rw [zmodCoord_def]
  split_ifs
  · exact_mod_cast ZMod.natCast_zmod_val z
  · push_cast
    have hval : ((z.val : ℕ) : ZMod (2 * L)) = z := ZMod.natCast_zmod_val z
    have h0 : ((2 * L : ℕ) : ZMod (2 * L)) = 0 := ZMod.natCast_self (2 * L)
    push_cast at h0
    rw [hval, h0, sub_zero]

theorem zmodCoord_intCast_of_mem_Icc (L : ℕ) [NeZero L] {m : ℤ}
    (hm : m ∈ Set.Icc (-(L : ℤ) + 1) (L : ℤ)) :
    zmodCoord L (m : ZMod (2 * L)) = m := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h2L : NeZero (2 * L) := ⟨by omega⟩
  rcases hm with ⟨hlo, hhi⟩
  by_cases h0 : 0 ≤ m
  · lift m to ℕ using h0
    have hmL : m ≤ L := by exact_mod_cast hhi
    have hlt : m < 2 * L := by omega
    rw [zmodCoord_def, Int.cast_natCast, ZMod.val_natCast_of_lt hlt, ite_eq_left hmL]
  · push Not at h0
    set k : ℕ := (m + 2 * (L : ℤ)).toNat
    have hk_eq : (k : ℤ) = m + 2 * (L : ℤ) := Int.toNat_of_nonneg (by omega)
    have hk_lt : k < 2 * L := by omega
    have hk_gt : ¬ k ≤ L := by omega
    have hcast : (m : ZMod (2 * L)) = (k : ZMod (2 * L)) := by
      have hsub : ((k : ℤ) : ZMod (2 * L)) = m + ((2 * L : ℕ) : ZMod (2 * L)) := by
        rw [hk_eq]; push_cast; ring
      simpa [ZMod.natCast_self] using hsub.symm
    rw [hcast, zmodCoord_def, ZMod.val_natCast_of_lt hk_lt, ite_eq_right hk_gt]
    omega

theorem dvd_zmodCoord_add_sub (L : ℕ) [NeZero L] (z w : ZMod (2 * L)) :
    (2 : ℤ) ∣ zmodCoord L (z + w) - (zmodCoord L z + zmodCoord L w) := by
  have hcast : ((zmodCoord L z + zmodCoord L w : ℤ) : ZMod (2 * L)) =
      ((zmodCoord L (z + w) : ℤ) : ZMod (2 * L)) := by
    push_cast
    rw [intCast_zmodCoord, intCast_zmodCoord, intCast_zmodCoord]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hcast
  refine dvd_trans ⟨(L : ℤ), ?_⟩ hcast
  push_cast
  ring

theorem neg_one_zpow_zmodCoord_add (L : ℕ) [NeZero L] {R : Type*} [DivisionRing R]
    (z w : ZMod (2 * L)) :
    (-1 : R) ^ zmodCoord L (z + w) = (-1 : R) ^ zmodCoord L z * (-1 : R) ^ zmodCoord L w := by
  obtain ⟨k, hk⟩ := dvd_zmodCoord_add_sub L z w
  have heq : zmodCoord L (z + w) = zmodCoord L z + zmodCoord L w + 2 * k := by linarith
  have h1 : (-1 : R) ≠ 0 := by norm_num
  have h2 : ((-1 : R) ^ (2 : ℤ)) ^ k = 1 := by
    have hsq : (-1 : R) ^ (2 : ℤ) = 1 := by norm_num
    rw [hsq, one_zpow]
  rw [heq, zpow_add₀ h1, zpow_add₀ h1, zpow_mul, h2, mul_one]

/-- Sum of integer coordinates $x^{(1)} + \cdots + x^{(d)}$ of a lattice site $x \in \Lambda$. -/
def siteCoordSum (L d : ℕ) (x : Site L d) : ℤ :=
  ∑ i : Fin d, zmodCoord L (x i)

theorem siteCoordSum_def (L d : ℕ) (x : Site L d) :
    siteCoordSum L d x = ∑ i : Fin d, zmodCoord L (x i) := by rfl

/-- Sublattice sign $\upsilon(x) = (-1)^{x^{(1)} + \cdots + x^{(d)}} \in \{\pm 1\}$. -/
noncomputable def sublatticeSign (L d : ℕ) (x : Site L d) : ℝ :=
  (-1 : ℝ) ^ siteCoordSum L d x

theorem sublatticeSign_def (L d : ℕ) (x : Site L d) :
    sublatticeSign L d x = (-1 : ℝ) ^ siteCoordSum L d x := by rfl

/-- Odd sublattice predicate $x \in \Lambda_{\mathrm{odd}}$ (`main.tex` Section 4). -/
def IsOddSite (L d : ℕ) (x : Site L d) : Prop :=
  Odd (siteCoordSum L d x)

@[simp]
theorem isOddSite_iff (L d : ℕ) (x : Site L d) :
    IsOddSite L d x ↔ Odd (siteCoordSum L d x) := by rfl

instance instDecidablePredIsOddSite (L d : ℕ) : DecidablePred (IsOddSite L d) :=
  fun x ↦ decidable_of_iff _ (isOddSite_iff L d x).symm

theorem sublatticeSign_eq_ite (L d : ℕ) (x : Site L d) :
    sublatticeSign L d x = if IsOddSite L d x then -1 else 1 := by
  rw [sublatticeSign_def]
  by_cases ho : IsOddSite L d x
  · rw [ite_eq_left ho]
    obtain ⟨k, hk⟩ := (isOddSite_iff L d x).mp ho
    have hsq : (-1 : ℝ) ^ (2 : ℤ) = 1 := by norm_num
    rw [hk, zpow_add₀ (by norm_num), zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  · rw [ite_eq_right ho]
    have he : Even (siteCoordSum L d x) :=
      Int.not_odd_iff_even.mp (mt (isOddSite_iff L d x).mpr ho)
    obtain ⟨k, hk⟩ := he
    have hsq : (-1 : ℝ) ^ (2 : ℤ) = 1 := by norm_num
    rw [hk, ← two_mul, zpow_mul, hsq, one_zpow]

theorem sublatticeSign_sq (L d : ℕ) (x : Site L d) :
    sublatticeSign L d x ^ 2 = 1 := by
  rw [sublatticeSign_eq_ite]
  split_ifs <;> norm_num

theorem sublatticeSign_add_unitVec (L d : ℕ) [NeZero L] (x : Site L d) (i : Fin d) :
    sublatticeSign L d (x + unitVec L d i) = -sublatticeSign L d x := by
  have hL : 1 ≤ (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : zmodCoord L (1 : ZMod (2 * L)) = 1 := by
    simpa using zmodCoord_intCast_of_mem_Icc L (m := 1) ⟨by linarith, hL⟩
  rw [sublatticeSign_def, sublatticeSign_def, siteCoordSum_def, siteCoordSum_def]
  have hprod : ∀ y : Site L d,
      (-1 : ℝ) ^ (∑ j : Fin d, zmodCoord L (y j)) = ∏ j : Fin d, (-1 : ℝ) ^ zmodCoord L (y j) := by
    intro y
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]
  rw [hprod, hprod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have heq : ∏ j ∈ Finset.univ.erase i, (-1 : ℝ) ^ zmodCoord L ((x + unitVec L d i) j) =
      ∏ j ∈ Finset.univ.erase i, (-1 : ℝ) ^ zmodCoord L (x j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [unitVec_apply, hji]
  have hstep : (x + unitVec L d i) i = x i + 1 := by simp [unitVec_apply]
  rw [heq, hstep, neg_one_zpow_zmodCoord_add L, h1]
  ring

theorem isOddSite_add_unitVec_iff (L d : ℕ) [NeZero L] (x : Site L d) (i : Fin d) :
    IsOddSite L d (x + unitVec L d i) ↔ ¬ IsOddSite L d x := by
  have h := sublatticeSign_add_unitVec L d x i
  rw [sublatticeSign_eq_ite, sublatticeSign_eq_ite] at h
  by_cases hx : IsOddSite L d x <;> by_cases hy : IsOddSite L d (x + unitVec L d i)
  · rw [ite_eq_left hy, ite_eq_left hx] at h; norm_num at h
  · exact ⟨fun h' ↦ absurd h' hy, fun h' ↦ absurd hx h'⟩
  · exact ⟨fun _ ↦ hx, fun _ ↦ hy⟩
  · rw [ite_eq_right hy, ite_eq_right hx] at h; norm_num at h

/-- Finite set $\Lambda_{\mathrm{odd}} \subset \Lambda$ of odd-parity sites. -/
def oddSublattice (L d : ℕ) [NeZero L] : Finset (Site L d) :=
  have _ : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  Finset.univ.filter (IsOddSite L d)

@[simp]
theorem mem_oddSublattice_iff (L d : ℕ) [NeZero L] (x : Site L d) :
    x ∈ oddSublattice L d ↔ IsOddSite L d x := by
  have _ : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  simp [oddSublattice]

/-- Nearest-neighbor relation $|x - y| = 1$ on the periodic hypercubic lattice $\Lambda$. -/
def IsNearestNeighbor {L d : ℕ} (x y : Site L d) : Prop :=
  ∃ i : Fin d, y = x + unitVec L d i ∨ x = y + unitVec L d i

@[simp]
theorem isNearestNeighbor_iff {L d : ℕ} (x y : Site L d) :
    IsNearestNeighbor x y ↔ ∃ i : Fin d, y = x + unitVec L d i ∨ x = y + unitVec L d i := by rfl

instance instDecidableRelIsNearestNeighbor (L d : ℕ) :
    DecidableRel (@IsNearestNeighbor L d) :=
  fun x y ↦ decidable_of_iff _ (isNearestNeighbor_iff x y).symm

theorem IsNearestNeighbor.symm {L d : ℕ} {x y : Site L d} (h : IsNearestNeighbor x y) :
    IsNearestNeighbor y x := by
  rcases h with ⟨i, h | h⟩
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

theorem IsNearestNeighbor.ne {L d : ℕ} [NeZero L] {x y : Site L d}
    (h : IsNearestNeighbor x y) : x ≠ y := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h10 : (1 : ZMod (2 * L)) ≠ 0 := by
    intro h0
    have hdvd : 2 * L ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (2 * L)).mp (by simpa using h0)
    have hle : 2 * L ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  rcases h with ⟨i, rfl | rfl⟩ <;> intro heq
  · have := congrFun heq i
    simp [unitVec_apply, h10] at this
  · have := congrFun heq i
    simp [unitVec_apply, h10] at this

/-- Predicate on unordered pairs `Sym2 (Site L d)` selecting nearest-neighbor bonds. -/
def IsNearestNeighborBond {L d : ℕ} : Sym2 (Site L d) → Prop :=
  Sym2.lift ⟨fun x y ↦ IsNearestNeighbor x y, fun _ _ ↦ propext ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩⟩

@[simp]
theorem isNearestNeighborBond_mk {L d : ℕ} (x y : Site L d) :
    IsNearestNeighborBond s(x, y) ↔ IsNearestNeighbor x y := by rfl

instance instDecidablePredIsNearestNeighborBond (L d : ℕ) :
    DecidablePred (@IsNearestNeighborBond L d) :=
  fun b ↦ Sym2.recOnSubsingleton b fun x y ↦
    decidable_of_iff (IsNearestNeighbor x y) (isNearestNeighborBond_mk x y).symm

/-- Finite set of unordered nearest-neighbor bonds $\{x, y\} \subset \Lambda$ with $|x - y| = 1$. -/
def nearestNeighborBonds (L d : ℕ) [NeZero L] : Finset (Sym2 (Site L d)) :=
  have _ : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  let _ : Fintype (Sym2 (Site L d)) := Sym2.instFintype
  Finset.univ.filter IsNearestNeighborBond

@[simp]
theorem mem_nearestNeighborBonds_iff {L d : ℕ} [NeZero L] (b : Sym2 (Site L d)) :
    b ∈ nearestNeighborBonds L d ↔ IsNearestNeighborBond b := by
  have _ : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  let _ : Fintype (Sym2 (Site L d)) := Sym2.instFintype
  simp [nearestNeighborBonds]

/-! ### Classical gauge fields, plaquettes, and $\pi$-flux phase -/

/-- A classical antisymmetric real-valued gauge field on $\Lambda$ satisfying
$A_{y,x} = -A_{x,y}$. -/
@[ext]
structure GaugeField (L d : ℕ) : Type where
  /-- Phase value $A_{x,y} \in \mathbb{R}$ on an ordered pair of sites. -/
  toFun : Site L d → Site L d → ℝ
  /-- Orientation antisymmetry $A_{y,x} = -A_{x,y}$. -/
  map_swap' : ∀ x y : Site L d, toFun y x = -toFun x y

instance instCoeFunGaugeField (L d : ℕ) :
    CoeFun (GaugeField L d) (fun _ ↦ Site L d → Site L d → ℝ) where
  coe := GaugeField.toFun

theorem GaugeField.map_swap {L d : ℕ} (A : GaugeField L d) (x y : Site L d) :
    A y x = -A x y :=
  A.map_swap' x y

@[simp]
theorem GaugeField.apply_self {L d : ℕ} (A : GaugeField L d) (x : Site L d) :
    A x x = 0 := by
  linarith [A.map_swap x x]

instance instZeroGaugeField (L d : ℕ) : Zero (GaugeField L d) where
  zero := ⟨fun _ _ ↦ 0, fun _ _ ↦ by ring⟩

instance instAddGaugeField (L d : ℕ) : Add (GaugeField L d) where
  add A B := ⟨fun x y ↦ A x y + B x y, fun x y ↦ by rw [A.map_swap, B.map_swap]; ring⟩

instance instNegGaugeField (L d : ℕ) : Neg (GaugeField L d) where
  neg A := ⟨fun x y ↦ -A x y, fun x y ↦ by rw [A.map_swap, neg_neg]⟩

instance instSubGaugeField (L d : ℕ) : Sub (GaugeField L d) where
  sub A B := ⟨fun x y ↦ A x y - B x y, fun x y ↦ by rw [A.map_swap, B.map_swap]; ring⟩

instance instSMulNatGaugeField (L d : ℕ) : SMul ℕ (GaugeField L d) where
  smul n A := ⟨fun x y ↦ n • A x y, fun x y ↦ by rw [A.map_swap, smul_neg]⟩

instance instSMulIntGaugeField (L d : ℕ) : SMul ℤ (GaugeField L d) where
  smul z A := ⟨fun x y ↦ z • A x y, fun x y ↦ by rw [A.map_swap, smul_neg]⟩

@[simp] theorem GaugeField.zero_apply {L d : ℕ} (x y : Site L d) :
    (0 : GaugeField L d) x y = 0 := by rfl

@[simp] theorem GaugeField.add_apply {L d : ℕ} (A B : GaugeField L d) (x y : Site L d) :
    (A + B) x y = A x y + B x y := by rfl

@[simp] theorem GaugeField.neg_apply {L d : ℕ} (A : GaugeField L d) (x y : Site L d) :
    (-A) x y = -A x y := by rfl

@[simp] theorem GaugeField.sub_apply {L d : ℕ} (A B : GaugeField L d) (x y : Site L d) :
    (A - B) x y = A x y - B x y := by rfl

instance instAddCommGroupGaugeField (L d : ℕ) : AddCommGroup (GaugeField L d) :=
  Function.Injective.addCommGroup GaugeField.toFun
    (fun _ _ h ↦ GaugeField.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Elementary unit square plaquette $\wp \subset \Lambda$ anchored at $x \in \Lambda$ spanned by
coordinate directions $i < j$. -/
@[ext]
structure Plaquette (L d : ℕ) : Type where
  /-- Base corner site $x \in \Lambda$. -/
  base : Site L d
  /-- First coordinate axis $i$. -/
  dir1 : Fin d
  /-- Second coordinate axis $j$. -/
  dir2 : Fin d
  /-- Strict ordering $i < j$ selecting each unoriented square cell once. -/
  lt_dir : dir1 < dir2
  deriving DecidableEq

/-- Canonical equivalence of `Plaquette L d` with the subtype
`{ p : Site L d × Fin d × Fin d // p.2.1 < p.2.2 }` used to synthesize `Fintype`. -/
def Plaquette.equivSubtype (L d : ℕ) :
    Plaquette L d ≃
      { p : Site L d × Fin d × Fin d // p.2.1 < p.2.2 } where
  toFun p := ⟨(p.base, p.dir1, p.dir2), p.lt_dir⟩
  invFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  left_inv p := by cases p; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _⟩, _⟩; rfl

instance instFintypePlaquette (L d : ℕ) [NeZero L] : Fintype (Plaquette L d) := by
  have _ : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  exact Fintype.ofEquiv _ (Plaquette.equivSubtype L d).symm

/-- The four unordered nearest-neighbor bonds forming a plaquette
$\wp = \{\{x, x+e_i\}, \{x+e_i, x+e_i+e_j\}, \{x+e_i+e_j, x+e_j\}, \{x+e_j, x\}\}$. -/
def Plaquette.bonds {L d : ℕ} (p : Plaquette L d) : Finset (Sym2 (Site L d)) :=
  let x := p.base
  let ei := unitVec L d p.dir1
  let ej := unitVec L d p.dir2
  {s(x, x + ei), s(x + ei, x + ei + ej), s(x + ei + ej, x + ej), s(x + ej, x)}

/-- Plaquette field strength $F_\wp = A_{x, x+e_i} + A_{x+e_i, x+e_i+e_j} +
A_{x+e_i+e_j, x+e_j} + A_{x+e_j, x}$ (`main.tex` `\label{F}`). -/
def plaquetteFlux {L d : ℕ} (A : GaugeField L d) (p : Plaquette L d) : ℝ :=
  let x := p.base
  let ei := unitVec L d p.dir1
  let ej := unitVec L d p.dir2
  A x (x + ei) + A (x + ei) (x + ei + ej) + A (x + ei + ej) (x + ej) + A (x + ej) x

theorem plaquetteFlux_def {L d : ℕ} (A : GaugeField L d) (p : Plaquette L d) :
    plaquetteFlux A p =
      A p.base (p.base + unitVec L d p.dir1) +
        A (p.base + unitVec L d p.dir1)
          (p.base + unitVec L d p.dir1 + unitVec L d p.dir2) +
        A (p.base + unitVec L d p.dir1 + unitVec L d p.dir2)
          (p.base + unitVec L d p.dir2) +
        A (p.base + unitVec L d p.dir2) p.base := by rfl

@[simp]
theorem plaquetteFlux_zero {L d : ℕ} (p : Plaquette L d) :
    plaquetteFlux (0 : GaugeField L d) p = 0 := by
  simp [plaquetteFlux_def]

/-- Integer phase function $\theta_i(x)$ defining the $\pi$-flux gauge transformation with
anti-periodic boundary condition at $x^{(i)} = L$
(`main.tex` `\label{theta1}`). -/
def thetaPhase (L d : ℕ) (i : Fin d) (x : Site L d) : ℤ :=
  (∑ k ∈ Finset.univ.filter (· < i), zmodCoord L (x k)) +
    if zmodCoord L (x i) = (L : ℤ) then 1 else 0

theorem thetaPhase_def (L d : ℕ) (i : Fin d) (x : Site L d) :
    thetaPhase L d i x =
      (∑ k ∈ Finset.univ.filter (· < i), zmodCoord L (x k)) +
        if zmodCoord L (x i) = (L : ℤ) then 1 else 0 := by rfl

@[simp]
theorem thetaPhase_zero {L d : ℕ} (hd : 0 < d) (x : Site L d) :
    thetaPhase L d ⟨0, hd⟩ x = if zmodCoord L (x ⟨0, hd⟩) = (L : ℤ) then 1 else 0 := by
  have hemp : Finset.univ.filter (· < (⟨0, hd⟩ : Fin d)) = ∅ := by
    ext k; simp [Fin.lt_def]
  simp [thetaPhase_def, hemp]

end Papers.arxiv_2205_00835
