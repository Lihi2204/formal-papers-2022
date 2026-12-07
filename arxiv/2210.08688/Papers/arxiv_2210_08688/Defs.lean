module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
J. L. J. Fuentes-Maguiña and A. H. Tomita, "Comfort's question on powers in Q^(2^c) and a Wallace
semigroup whose cube is countably compact", arXiv:2210.08688 (v2),
https://arxiv.org/abs/2210.08688. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Basic Definitions: Supports, Arc Functions, Rational Stacks, and Wallace Semigroups

Foundational algebraic and topological definitions for constructing countably compact group
topologies on $\mathbb{Q}^{(\kappa)}$ and a Wallace semigroup whose cube is countably compact:

- Support submodules $\mathbb{Q}^{(Y)} \subseteq \mathbb{Q}^{(\kappa)}$, denominator clearing
  $\mathbb{Q}^{(\kappa)} \to \mathbb{Z}^{(\kappa)}$, and characteristic elements $\chi_a$
  (using `Filter.Germ` from `Mathlib.Order.Filter.Germ.Basic` for ultrapowers).
- Open arcs in $\mathbb{T} = \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`), arc functions, $\delta$-arc
  functions, the refinement order, scaling, and evaluation on $\mathbb{Z}^{(\kappa)}$.
- Arc equations, $n$-solutions, rational stacks, and additive Wallace semigroups.

## Main declarations

- `Papers.arxiv_2210_08688.suppSubmodule`, `Papers.arxiv_2210_08688.intToRatFinsupp`,
  `Papers.arxiv_2210_08688.ratCommonDenom`, `Papers.arxiv_2210_08688.ratClearDenom`
- `Papers.arxiv_2210_08688.constSeq`, `Papers.arxiv_2210_08688.chi`,
  `Papers.arxiv_2210_08688.chiInt`
- `Papers.arxiv_2210_08688.IsOpenArc`, `Papers.arxiv_2210_08688.IsOpenArcOfLen`,
  `Papers.arxiv_2210_08688.ArcFun`, `Papers.arxiv_2210_08688.ArcFun.IsDelta`,
  `Papers.arxiv_2210_08688.ArcFun.Le`, `Papers.arxiv_2210_08688.ArcFun.scale`,
  `Papers.arxiv_2210_08688.ArcFun.eval`,
  `Papers.arxiv_2210_08688.exists_deltaArcFun_zero_notMem_closure`
- `Papers.arxiv_2210_08688.ArcEquation`, `Papers.arxiv_2210_08688.ArcEquation.IsNSolution`,
  `Papers.arxiv_2210_08688.RationalStack`, `Papers.arxiv_2210_08688.IsAddWallaceSemigroup`,
  `Papers.arxiv_2210_08688.isAddWallaceSemigroup_of_not_exists_addGroup`

## Source correspondence

- `main.tex` (`arXiv:2210.08688v2`):
  - Section 1.2: `suppSubmodule`, `constSeq`, `chi`, `chiInt`
  - Section 3 (Definitions 3.1–3.4): `IsOpenArc`, `IsOpenArcOfLen`, `ArcFun`, `ArcFun.IsDelta`,
    `ArcFun.Le`, `ArcFun.scale`, `ArcFun.eval`, `ArcEquation`, `ArcEquation.IsNSolution`,
    `RationalStack`
  - Section 5: `IsAddWallaceSemigroup`

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2210_08688

/-! ### Supports, Denominator Clearing, and Characteristic Elements -/

section Supports

variable {κ : Type*}

/-- The $\mathbb{Q}$-submodule $\mathbb{Q}^{(Y)} \subseteq \mathbb{Q}^{(\kappa)}$ consisting of
finitely supported functions whose support is contained in `Y`. -/
@[expose] def suppSubmodule (Y : Set κ) : Submodule ℚ (κ →₀ ℚ) where
  carrier := {f : κ →₀ ℚ | (f.support : Set κ) ⊆ Y}
  add_mem' {f g} hf hg := by
    classical
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
    · exact hf h
    · exact hg h
  zero_mem' := by simp
  smul_mem' _ {_} hf _ hx := hf (Finsupp.support_smul hx)

@[simp]
lemma mem_suppSubmodule_iff {Y : Set κ} {f : κ →₀ ℚ} :
    f ∈ suppSubmodule Y ↔ (f.support : Set κ) ⊆ Y := Iff.rfl

/-- The canonical additive group homomorphism embedding $\mathbb{Z}^{(\kappa)}$ into
$\mathbb{Q}^{(\kappa)}$. -/
@[expose] noncomputable def intToRatFinsupp : (κ →₀ ℤ) →+ (κ →₀ ℚ) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

@[simp]
lemma intToRatFinsupp_apply (f : κ →₀ ℤ) (a : κ) : intToRatFinsupp f a = (f a : ℚ) := rfl

lemma intToRatFinsupp_injective : Function.Injective (intToRatFinsupp (κ := κ)) := by
  intro f g h; ext a; have ha : (f a : ℚ) = (g a : ℚ) := DFunLike.congr_fun h a; exact_mod_cast ha

@[simp]
lemma intToRatFinsupp_support (f : κ →₀ ℤ) : (intToRatFinsupp f).support = f.support := by
  ext a; simp

/-- A positive common denominator for `d : κ →₀ ℚ`: the product of its support denominators. -/
@[expose] def ratCommonDenom (d : κ →₀ ℚ) : ℕ := ∏ a ∈ d.support, (d a).den

lemma ratCommonDenom_pos (d : κ →₀ ℚ) : 0 < ratCommonDenom d :=
  Finset.prod_pos fun a _ ↦ (d a).pos

/-- The integer-valued function obtained by clearing denominators of `d : κ →₀ ℚ`. -/
@[expose] noncomputable def ratClearDenom (d : κ →₀ ℚ) : κ →₀ ℤ :=
  Finsupp.onFinset d.support
    (fun a ↦ (d a).num * ((ratCommonDenom d / (d a).den : ℕ) : ℤ))
    (fun a ha ↦ by by_contra h; simp [Finsupp.notMem_support_iff.mp h] at ha)

@[simp]
lemma ratClearDenom_apply (d : κ →₀ ℚ) (a : κ) :
    ratClearDenom d a = (d a).num * ((ratCommonDenom d / (d a).den : ℕ) : ℤ) := rfl

lemma intToRatFinsupp_ratClearDenom (d : κ →₀ ℚ) :
    intToRatFinsupp (ratClearDenom d) = (ratCommonDenom d : ℚ) • d := by
  ext a; simp only [intToRatFinsupp_apply, ratClearDenom_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases ha : a ∈ d.support
  · have hdvd : (d a).den ∣ ratCommonDenom d := Finset.dvd_prod_of_mem _ ha
    have hden_ne : ((d a).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (d a).den_nz
    have hmul : ((ratCommonDenom d / (d a).den : ℕ) : ℚ) * ((d a).den : ℚ) =
        (ratCommonDenom d : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdvd
    have hdiv : ((ratCommonDenom d / (d a).den : ℕ) : ℚ) =
        (ratCommonDenom d : ℚ) / ((d a).den : ℚ) := (eq_div_iff hden_ne).mpr hmul
    calc (((d a).num * ((ratCommonDenom d / (d a).den : ℕ) : ℤ) : ℤ) : ℚ)
        = ((d a).num : ℚ) * ((ratCommonDenom d / (d a).den : ℕ) : ℚ) := by push_cast; rfl
      _ = ((d a).num : ℚ) * ((ratCommonDenom d : ℚ) / ((d a).den : ℚ)) := by rw [hdiv]
      _ = (ratCommonDenom d : ℚ) * (((d a).num : ℚ) / ((d a).den : ℚ)) := by ring
      _ = (ratCommonDenom d : ℚ) * d a := by rw [Rat.num_div_den]
  · simp [Finsupp.notMem_support_iff.mp ha]

lemma ratClearDenom_ne_zero_of_ne_zero {d : κ →₀ ℚ} (hd : d ≠ 0) : ratClearDenom d ≠ 0 := by
  intro h; have h1 := intToRatFinsupp_ratClearDenom d; rw [h, map_zero] at h1
  have hq : (ratCommonDenom d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ratCommonDenom_pos d).ne'
  exact hd ((smul_eq_zero.mp h1.symm).resolve_left hq)

lemma ratClearDenom_support (d : κ →₀ ℚ) : (ratClearDenom d).support = d.support := by
  rw [← intToRatFinsupp_support, intToRatFinsupp_ratClearDenom]
  have hq : (ratCommonDenom d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ratCommonDenom_pos d).ne'
  ext a; simp [hq]

/-- The constant sequence `n ↦ x` in `ℕ → X`. -/
@[expose] def constSeq {X : Type*} (x : X) : ℕ → X := fun _ ↦ x

@[simp]
lemma constSeq_apply {X : Type*} (x : X) (n : ℕ) : constSeq x n = x := rfl

/-- The rational characteristic function $\chi_a \in \mathbb{Q}^{(\kappa)}$. -/
@[expose] noncomputable def chi (a : κ) : κ →₀ ℚ := Finsupp.single a 1

/-- The integer characteristic function $\chi_a \in \mathbb{Z}^{(\kappa)}$. -/
@[expose] noncomputable def chiInt (a : κ) : κ →₀ ℤ := Finsupp.single a 1

@[simp]
lemma intToRatFinsupp_chiInt (a : κ) : intToRatFinsupp (chiInt a) = chi a := by
  ext b; classical simp [chiInt, chi, Finsupp.single_apply]

end Supports

/-! ### Open Arcs in `UnitAddCircle` -/

section OpenArcs

/-- A nonempty open arc in $\mathbb{T} = \mathbb{R} / \mathbb{Z}$, the image of a nonempty
open real interval $(a, b)$ under `ℝ → UnitAddCircle`. -/
@[expose] def IsOpenArc (U : Set UnitAddCircle) : Prop :=
  ∃ a b : ℝ, a < b ∧ U = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b

/-- An open arc of length `δ > 0` in $\mathbb{T} = \mathbb{R} / \mathbb{Z}$, the image of
`(a, a + δ)` under `ℝ → UnitAddCircle`. -/
@[expose] def IsOpenArcOfLen (δ : ℝ) (U : Set UnitAddCircle) : Prop :=
  0 < δ ∧ ∃ a : ℝ, U = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a (a + δ)

lemma IsOpenArc.isOpen {U : Set UnitAddCircle} (hU : IsOpenArc U) : IsOpen U := by
  rcases hU with ⟨_, _, _, rfl⟩
  exact QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo

lemma IsOpenArc.nonempty {U : Set UnitAddCircle} (hU : IsOpenArc U) : U.Nonempty := by
  rcases hU with ⟨_, _, hab, rfl⟩
  exact (Set.nonempty_Ioo.mpr hab).image _

lemma isOpenArc_univ : IsOpenArc (Set.univ : Set UnitAddCircle) := by
  refine ⟨0, 2, by norm_num, ?_⟩
  ext x; simp only [Set.mem_univ, Set.mem_image, Set.mem_Ioo, true_iff]
  have hmem : x ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ico (1 / 2 : ℝ) ((1 / 2 : ℝ) + 1) := by
    rw [AddCircle.coe_image_Ico_eq (1 : ℝ) (1 / 2 : ℝ)]; trivial
  rcases hmem with ⟨t, ⟨ht1, ht2⟩, rfl⟩
  exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩

lemma IsOpenArcOfLen.isOpenArc {δ : ℝ} {U : Set UnitAddCircle} (hU : IsOpenArcOfLen δ U) :
    IsOpenArc U := by rcases hU with ⟨hδ, a, rfl⟩; exact ⟨a, a + δ, by linarith, rfl⟩

lemma IsOpenArcOfLen.isOpen {δ : ℝ} {U : Set UnitAddCircle} (hU : IsOpenArcOfLen δ U) :
    IsOpen U := hU.isOpenArc.isOpen

lemma IsOpenArcOfLen.nonempty {δ : ℝ} {U : Set UnitAddCircle} (hU : IsOpenArcOfLen δ U) :
    U.Nonempty := hU.isOpenArc.nonempty

private lemma closure_coe_image_Ioo {a b : ℝ} (hab : a < b) :
    closure (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) =
      ((↑) : ℝ → UnitAddCircle) '' Set.Icc a b := by
  have hcont : Continuous ((↑) : ℝ → UnitAddCircle) := AddCircle.continuous_mk' (1 : ℝ)
  exact Set.Subset.antisymm
    (closure_minimal (Set.image_mono Set.Ioo_subset_Icc_self) (isCompact_Icc.image hcont).isClosed)
    (by rw [← closure_Ioo hab.ne]; exact image_closure_subset_closure_image hcont)

lemma IsOpenArcOfLen.closure_eq {δ : ℝ} {a : ℝ} (hδ : 0 < δ) :
    closure (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a (a + δ)) =
      ((↑) : ℝ → UnitAddCircle) '' Set.Icc a (a + δ) := closure_coe_image_Ioo (by linarith)

private lemma set_Ioo_add_Ioo {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    Set.Ioo a₁ b₁ + Set.Ioo a₂ b₂ = Set.Ioo (a₁ + a₂) (b₁ + b₂) := by
  ext x; simp only [Set.mem_add, Set.mem_Ioo]; constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, v, ⟨hv1, hv2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hx1, hx2⟩
    have hpos : 0 < (b₁ - a₁) + (b₂ - a₂) := by linarith
    let t : ℝ := (x - (a₁ + a₂)) / ((b₁ - a₁) + (b₂ - a₂))
    have ht0 : 0 < t := div_pos (by linarith) hpos
    have ht1 : t < 1 := (div_lt_one hpos).mpr (by linarith)
    refine ⟨a₁ + t * (b₁ - a₁), ⟨by nlinarith, by nlinarith⟩,
      a₂ + t * (b₂ - a₂), ⟨by nlinarith, by nlinarith⟩, ?_⟩
    have hmul : t * ((b₁ - a₁) + (b₂ - a₂)) = x - (a₁ + a₂) := div_mul_cancel₀ _ hpos.ne'; linarith

private lemma coe_image_add (s t : Set ℝ) :
    ((↑) : ℝ → UnitAddCircle) '' (s + t) =
      ((↑) : ℝ → UnitAddCircle) '' s + ((↑) : ℝ → UnitAddCircle) '' t :=
  Set.image_add (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))

lemma IsOpenArcOfLen.add {δ₁ δ₂ : ℝ} {U₁ U₂ : Set UnitAddCircle}
    (h₁ : IsOpenArcOfLen δ₁ U₁) (h₂ : IsOpenArcOfLen δ₂ U₂) :
    IsOpenArcOfLen (δ₁ + δ₂) (U₁ + U₂) := by
  rcases h₁ with ⟨hδ₁, a₁, rfl⟩; rcases h₂ with ⟨hδ₂, a₂, rfl⟩
  refine ⟨by linarith, a₁ + a₂, ?_⟩
  rw [← coe_image_add, set_Ioo_add_Ioo (by linarith) (by linarith)]; congr 2; ring

private lemma set_neg_add_eq {G : Type*} [AddCommGroup G] (A B : Set G) : -(A + B) = -A + -B := by
  ext x; simp only [Set.mem_neg, Set.mem_add]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨-a, by simpa using ha, -b, by simpa using hb,
      by rw [← neg_add, h, neg_neg]⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨-a, ha, -b, hb, by rw [← neg_add, h]⟩⟩

private lemma set_neg_zero_eq {G : Type*} [AddCommGroup G] : -(0 : Set G) = 0 := by
  ext x; simp [Set.mem_zero]

private lemma nsmul_set_Ioo_eq {n : ℕ} (hn : 0 < n) (a b : ℝ) (hab : a < b) :
    n • Set.Ioo a b = Set.Ioo ((n : ℝ) * a) ((n : ℝ) * b) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      have hk : 0 < k + 1 := Nat.succ_pos k
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hk
      rw [succ_nsmul, ih hk, set_Ioo_add_Ioo (by nlinarith) hab]; congr 1 <;> push_cast <;> ring

private lemma zsmul_set_coe_image (k : ℤ) (s : Set ℝ) :
    k • (((↑) : ℝ → UnitAddCircle) '' s) = ((↑) : ℝ → UnitAddCircle) '' (k • s) := by
  have hnat : ∀ n : ℕ, n • (((↑) : ℝ → UnitAddCircle) '' s) =
      ((↑) : ℝ → UnitAddCircle) '' (n • s) := fun n ↦ by
    induction n with
    | zero => ext x; simp [Set.mem_zero]
    | succ m ih => rw [succ_nsmul, succ_nsmul, ih, coe_image_add]
  have hneg : ∀ t : Set ℝ, -(((↑) : ℝ → UnitAddCircle) '' t) =
      ((↑) : ℝ → UnitAddCircle) '' (-t) := fun t ↦ by
    ext x; simp only [Set.mem_neg, Set.mem_image]
    exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨-r, by simpa using hr, by rw [AddCircle.coe_neg, h, neg_neg]⟩,
      fun ⟨r, hr, h⟩ ↦ ⟨-r, hr, h ▸ AddCircle.coe_neg (1 : ℝ)⟩⟩
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    change -((n + 1) • (((↑) : ℝ → UnitAddCircle) '' s)) =
      ((↑) : ℝ → UnitAddCircle) '' (-((n + 1) • s)); rw [hnat, hneg]

private lemma zsmul_Ioo_symm {k : ℤ} (hk : k ≠ 0) (c r : ℝ) (hr : 0 < r) :
    k • Set.Ioo (c - r) (c + r) =
      Set.Ioo ((k : ℝ) * c - (|k| : ℝ) * r) ((k : ℝ) * c + (|k| : ℝ) * r) := by
  have hneg_Ioo (a b : ℝ) : -Set.Ioo a b = Set.Ioo (-b) (-a) := by
    ext x; simp only [Set.mem_neg, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  cases k with
  | ofNat n =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hk)
    change n • Set.Ioo (c - r) (c + r) =
      Set.Ioo ((n : ℝ) * c - (|(n : ℤ)| : ℝ) * r) ((n : ℝ) * c + (|(n : ℤ)| : ℝ) * r)
    rw [nsmul_set_Ioo_eq hn (c - r) (c + r) (by linarith)]
    have habs : (|(n : ℤ)| : ℝ) = (n : ℝ) := by simp
    rw [habs]; congr 1 <;> ring
  | negSucc n =>
    change -((n + 1) • Set.Ioo (c - r) (c + r)) =
      Set.Ioo ((Int.negSucc n : ℝ) * c - (|(Int.negSucc n)| : ℝ) * r)
        ((Int.negSucc n : ℝ) * c + (|(Int.negSucc n)| : ℝ) * r)
    rw [nsmul_set_Ioo_eq (Nat.succ_pos n) (c - r) (c + r) (by linarith), hneg_Ioo]
    have habs : (|(Int.negSucc n)| : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have h : |Int.negSucc n| = ((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring
      exact_mod_cast h
    have hcast : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [habs, hcast]; congr 1 <;> ring

lemma IsOpenArcOfLen.zsmul {δ : ℝ} {U : Set UnitAddCircle} (hU : IsOpenArcOfLen δ U)
    {k : ℤ} (hk : k ≠ 0) : IsOpenArcOfLen ((|k| : ℝ) * δ) (k • U) := by
  rcases hU with ⟨hδ, a, rfl⟩
  have habs_pos : (0 : ℝ) < (|k| : ℝ) := by exact_mod_cast abs_pos.mpr hk
  have hIoo : Set.Ioo a (a + δ) = Set.Ioo ((a + δ / 2) - δ / 2) ((a + δ / 2) + δ / 2) := by
    congr 1 <;> ring
  refine ⟨mul_pos habs_pos hδ, (k : ℝ) * (a + δ / 2) - (|k| : ℝ) * (δ / 2), ?_⟩
  rw [zsmul_set_coe_image, hIoo, zsmul_Ioo_symm hk (a + δ / 2) (δ / 2) (by linarith)]
  congr 2; ring

lemma IsOpenArcOfLen.nsmul {δ : ℝ} {U : Set UnitAddCircle} (hU : IsOpenArcOfLen δ U)
    {S : ℕ} (hS : 0 < S) : IsOpenArcOfLen ((S : ℝ) * δ) (S • U) := by
  have h := hU.zsmul (k := (S : ℤ)) (Int.natCast_ne_zero.mpr hS.ne')
  have hsmul : (S : ℤ) • U = S • U := rfl
  have habs : (|(S : ℤ)| : ℝ) = (S : ℝ) := by simp
  rwa [hsmul, habs] at h

lemma IsOpenArc.nsmul {U : Set UnitAddCircle} (hU : IsOpenArc U) {S : ℕ} (hS : 0 < S) :
    IsOpenArc (S • U) := by
  rcases hU with ⟨a, b, hab, rfl⟩
  have hlen : IsOpenArcOfLen (b - a) (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) :=
    ⟨by linarith, a, by rw [add_sub_cancel]⟩
  exact (hlen.nsmul hS).isOpenArc

lemma IsOpenArc.zsmul {U : Set UnitAddCircle} (hU : IsOpenArc U) {k : ℤ} (hk : k ≠ 0) :
    IsOpenArc (k • U) := by
  rcases hU with ⟨a, b, hab, rfl⟩
  have hlen : IsOpenArcOfLen (b - a) (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) :=
    ⟨by linarith, a, by rw [add_sub_cancel]⟩
  exact (hlen.zsmul hk).isOpenArc

lemma IsOpenArc.add {U₁ U₂ : Set UnitAddCircle} (h₁ : IsOpenArc U₁) (h₂ : IsOpenArc U₂) :
    IsOpenArc (U₁ + U₂) := by
  rcases h₁ with ⟨a₁, b₁, hab₁, rfl⟩; rcases h₂ with ⟨a₂, b₂, hab₂, rfl⟩
  have hlen₁ : IsOpenArcOfLen (b₁ - a₁) (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a₁ b₁) :=
    ⟨by linarith, a₁, by rw [add_sub_cancel]⟩
  have hlen₂ : IsOpenArcOfLen (b₂ - a₂) (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a₂ b₂) :=
    ⟨by linarith, a₂, by rw [add_sub_cancel]⟩
  exact (hlen₁.add hlen₂).isOpenArc

lemma nsmul_univ_unitAddCircle {S : ℕ} (hS : 0 < S) :
    S • (Set.univ : Set UnitAddCircle) = Set.univ := by
  induction S with
  | zero => exact absurd hS (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [succ_nsmul, ih (Nat.succ_pos k)]; ext x
      simp only [Set.mem_add, Set.mem_univ, true_and, iff_true]; exact ⟨x, 0, add_zero x⟩

lemma IsOpenArcOfLen.diam_closure_le {δ : ℝ} {U : Set UnitAddCircle} (hU : IsOpenArcOfLen δ U)
    {x y : UnitAddCircle} (hx : x ∈ closure U) (hy : y ∈ closure U) : dist x y ≤ δ := by
  rcases hU with ⟨hδ, a, rfl⟩; rw [IsOpenArcOfLen.closure_eq hδ] at hx hy
  rcases hx with ⟨s, ⟨hs1, hs2⟩, rfl⟩; rcases hy with ⟨t, ⟨ht1, ht2⟩, rfl⟩
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  have hle : |s - t - (round (s - t) : ℝ)| ≤ |s - t| := by simpa using round_le (s - t) 0
  exact hle.trans (abs_le.mpr ⟨by linarith, by linarith⟩)

lemma exists_nested_isOpenArcOfLen {δ δ' : ℝ} {U : Set UnitAddCircle}
    (hU : IsOpenArcOfLen δ U) (hδ' : 0 < δ') (hlt : δ' < δ) :
    ∃ V : Set UnitAddCircle, IsOpenArcOfLen δ' V ∧ closure V ⊆ U := by
  rcases hU with ⟨hδ, a, rfl⟩
  refine ⟨((↑) : ℝ → UnitAddCircle) '' Set.Ioo (a + (δ - δ') / 2) (a + (δ - δ') / 2 + δ'),
    ⟨hδ', a + (δ - δ') / 2, rfl⟩, ?_⟩
  rw [IsOpenArcOfLen.closure_eq hδ']
  exact Set.image_mono fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma closure_nsmul_unitAddCircle (S : ℕ) (U : Set UnitAddCircle) :
    closure (S • U) = S • closure U := by
  have hadd (A B : Set UnitAddCircle) : closure (A + B) = closure A + closure B := by
    apply Set.Subset.antisymm
    · exact closure_minimal (Set.add_subset_add subset_closure subset_closure)
        (isClosed_closure.isCompact.add isClosed_closure.isCompact).isClosed
    · have himg := image_closure_subset_closure_image
        (continuous_add (M := UnitAddCircle)) (s := A ×ˢ B)
      rw [closure_prod_eq] at himg
      rintro x ⟨u, hu, v, hv, rfl⟩
      have hprod : (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + p.2) '' (A ×ˢ B) = A + B := by
        ext y; simp only [Set.mem_image, Set.mem_prod, Prod.exists, Set.mem_add]
        exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
          fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩
      simpa [hprod] using himg ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  induction S with
  | zero =>
    change closure (0 : Set UnitAddCircle) = 0
    have h0 : (0 : Set UnitAddCircle) = {0} := rfl; rw [h0, closure_singleton]
  | succ m ih => rw [succ_nsmul, succ_nsmul, hadd, ih]

private lemma zsmul_set_mono_unitAddCircle (k : ℤ) {U V : Set UnitAddCircle} (h : U ⊆ V) :
    k • U ⊆ k • V := by
  have hnat : ∀ n : ℕ, n • U ⊆ n • V := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [succ_nsmul, succ_nsmul]; exact Set.add_subset_add ih h
  cases k with
  | ofNat n => exact hnat n
  | negSucc n => exact Set.neg_subset_neg.mpr (hnat (n + 1))

private lemma zsmul_set_add_subset_unitAddCircle (k₁ k₂ : ℤ) (U : Set UnitAddCircle)
    (hU : U.Nonempty) : (k₁ + k₂) • U ⊆ k₁ • U + k₂ • U := by
  have hsub_zero : (0 : Set UnitAddCircle) ⊆ U + (-U) := by
    rintro x hx; rw [Set.mem_zero] at hx; subst hx
    rcases hU with ⟨u, hu⟩; exact ⟨u, hu, -u, by simpa using hu, add_neg_cancel u⟩
  have hnat_sub (a b : ℕ) : ((a : ℤ) - (b : ℤ)) • U ⊆ a • U + -(b • U) := by
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => simp
      | succ b' =>
        have h : ((0 : ℕ) : ℤ) - ((b' + 1 : ℕ) : ℤ) = -((b' + 1 : ℕ) : ℤ) := by omega
        rw [h, neg_zsmul, zero_smul, zero_add]; rfl
    | succ a' iha =>
      cases b with
      | zero => simp only [Nat.cast_zero, sub_zero, zero_smul, set_neg_zero_eq, add_zero]; rfl
      | succ b' =>
        have heq : ((a' + 1 : ℕ) : ℤ) - ((b' + 1 : ℕ) : ℤ) = (a' : ℤ) - (b' : ℤ) := by omega
        rw [heq]
        calc ((a' : ℤ) - (b' : ℤ)) • U ⊆ a' • U + -(b' • U) := iha b'
          _ = (a' • U + -(b' • U)) + 0 := (add_zero _).symm
          _ ⊆ (a' • U + -(b' • U)) + (U + -U) := Set.add_subset_add Set.Subset.rfl hsub_zero
          _ = (a' • U + U) + (-(b' • U) + -U) := by ac_rfl
          _ = (a' + 1) • U + -((b' + 1) • U) := by rw [succ_nsmul, succ_nsmul, set_neg_add_eq]
  cases k₁ with
  | ofNat m =>
    cases k₂ with
    | ofNat n => change (m + n) • U ⊆ m • U + n • U; rw [add_nsmul]
    | negSucc n =>
      have heq : (m : ℤ) + Int.negSucc n = (m : ℤ) - ((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      change ((m : ℤ) + Int.negSucc n) • U ⊆ m • U + -((n + 1) • U)
      rw [heq]; exact hnat_sub m (n + 1)
  | negSucc m =>
    cases k₂ with
    | ofNat n =>
      have heq : Int.negSucc m + (n : ℤ) = (n : ℤ) - ((m + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq]; push_cast; ring
      have hcomm : -((m + 1) • U) + n • U = n • U + -((m + 1) • U) := add_comm _ _
      change (Int.negSucc m + (n : ℤ)) • U ⊆ -((m + 1) • U) + n • U
      rw [heq, hcomm]; exact hnat_sub n (m + 1)
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = -(((m + 1) + (n + 1) : ℕ) : ℤ) := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
      rw [heq, neg_zsmul]; change -(((m + 1) + (n + 1)) • U) ⊆ -((m + 1) • U) + -((n + 1) • U)
      rw [add_nsmul, set_neg_add_eq]

end OpenArcs

/-! ### Arc Functions -/

section ArcFuns

/-- An arc function $\varphi : \kappa \to \mathbb{B}$ assigning a nonempty open arc in
$\mathbb{T} = \mathbb{R} / \mathbb{Z}$ to each coordinate $\alpha \in \kappa$, equal to
$\mathbb{T}$ outside a finite set of coordinates. -/
structure ArcFun (κ : Type*) where
  /-- The underlying map from coordinates to open arcs in `UnitAddCircle`. -/
  toFun : κ → Set UnitAddCircle
  /-- Every value is a nonempty open arc. -/
  isOpenArc' : ∀ α : κ, IsOpenArc (toFun α)
  /-- Only finitely many coordinates map to a proper subset of `UnitAddCircle`. -/
  finite_support' : {α : κ | toFun α ≠ Set.univ}.Finite

namespace ArcFun

variable {κ : Type*}

/-- Coercion of an arc function to a map `κ → Set UnitAddCircle`. -/
instance instCoeFun : CoeFun (ArcFun κ) (fun _ ↦ κ → Set UnitAddCircle) where coe φ := φ.toFun

@[ext]
lemma ext {φ ψ : ArcFun κ} (h : ∀ α, φ α = ψ α) : φ = ψ := by
  cases φ; cases ψ; congr; exact funext h

lemma isOpenArc (φ : ArcFun κ) (α : κ) : IsOpenArc (φ α) := φ.isOpenArc' α
lemma isOpen (φ : ArcFun κ) (α : κ) : IsOpen (φ α) := (φ.isOpenArc α).isOpen
lemma nonempty (φ : ArcFun κ) (α : κ) : (φ α).Nonempty := (φ.isOpenArc α).nonempty

/-- The finite support $\mathrm{supp}(\varphi) = \{\alpha \in \kappa \mid \varphi(\alpha) \neq
\mathbb{T}\}$ of an arc function `φ`. -/
@[expose] noncomputable def support (φ : ArcFun κ) : Finset κ := φ.finite_support'.toFinset

@[simp]
lemma mem_support_iff (φ : ArcFun κ) (α : κ) : α ∈ φ.support ↔ φ α ≠ Set.univ := by simp [support]

lemma apply_eq_univ_of_notMem_support {φ : ArcFun κ} {α : κ} (h : α ∉ φ.support) :
    φ α = Set.univ := by rw [mem_support_iff, not_not] at h; exact h

/-- A $\delta$-arc function: $\delta \in (0, 1/2)$ and $\varphi(\alpha)$ has length $\delta$
for every $\alpha \in \mathrm{supp}(\varphi)$. -/
@[expose] def IsDelta (δ : ℝ) (φ : ArcFun κ) : Prop :=
  0 < δ ∧ δ < 1 / 2 ∧ ∀ α ∈ φ.support, IsOpenArcOfLen δ (φ α)

/-- The refinement preorder on arc functions: `ψ ≤ φ` iff for every `α`, either `ψ α = φ α` or
`closure (ψ α) ⊆ φ α`. -/
@[expose] def Le (ψ φ : ArcFun κ) : Prop := ∀ α : κ, ψ α = φ α ∨ closure (ψ α) ⊆ φ α

lemma Le.refl (φ : ArcFun κ) : φ.Le φ := fun _ ↦ Or.inl rfl

lemma Le.subset {ψ φ : ArcFun κ} (h : ψ.Le φ) (α : κ) : ψ α ⊆ φ α := by
  rcases h α with heq | hcl
  · exact heq.subset
  · exact subset_closure.trans hcl

lemma Le.trans {χ ψ φ : ArcFun κ} (h₁ : χ.Le ψ) (h₂ : ψ.Le φ) : χ.Le φ := fun α ↦ by
  rcases h₁ α with heq₁ | hcl₁
  · rcases h₂ α with heq₂ | hcl₂
    · exact Or.inl (heq₁.trans heq₂)
    · exact Or.inr (heq₁ ▸ hcl₂)
  · exact Or.inr (hcl₁.trans (h₂.subset α))

lemma Le.support_subset {ψ φ : ArcFun κ} (h : ψ.Le φ) : φ.support ⊆ ψ.support := fun α hα ↦ by
  rw [mem_support_iff] at hα ⊢
  intro hψ; exact hα (Set.univ_subset_iff.mp (hψ ▸ h.subset α))

/-- Scaling an arc function `φ` by a positive integer `S`: `(φ.scale S hS) α = S • φ α`. -/
@[expose] def scale (S : ℕ) (hS : 0 < S) (φ : ArcFun κ) : ArcFun κ where
  toFun α := S • φ α
  isOpenArc' α := (φ.isOpenArc α).nsmul hS
  finite_support' := φ.finite_support'.subset fun α hα ↦ by
    simp only [Set.mem_ofPred_eq] at hα ⊢
    intro huniv; exact hα (by rw [huniv, nsmul_univ_unitAddCircle hS])

@[simp]
lemma scale_apply (S : ℕ) (hS : 0 < S) (φ : ArcFun κ) (α : κ) : φ.scale S hS α = S • φ α := rfl

lemma scale_le_of_le {S : ℕ} (hS : 0 < S) {ψ φ : ArcFun κ} (h : ψ.Le φ) :
    (ψ.scale S hS).Le (φ.scale S hS) := fun α ↦ by
  rcases h α with heq | hcl
  · exact Or.inl (by simp [heq])
  · refine Or.inr ?_
    simp only [scale_apply, closure_nsmul_unitAddCircle]
    exact zsmul_set_mono_unitAddCircle (S : ℤ) hcl

lemma scale_scale {S₁ S₂ : ℕ} (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (φ : ArcFun κ) :
    (φ.scale S₁ hS₁).scale S₂ hS₂ = φ.scale (S₂ * S₁) (Nat.mul_pos hS₂ hS₁) :=
  ArcFun.ext fun α ↦ (mul_nsmul' (φ α) S₂ S₁).symm

lemma scale_one (φ : ArcFun κ) : φ.scale 1 Nat.one_pos = φ := ArcFun.ext fun _ ↦ by simp

/-- Pointwise evaluation of `φ` on $a \in \mathbb{Z}^{(\kappa)}$:
$\varphi(a) = \sum_{\xi \in \mathrm{supp}(a)} a(\xi) \cdot \varphi(\xi)$. -/
@[expose] def eval (φ : ArcFun κ) (a : κ →₀ ℤ) : Set UnitAddCircle := ∑ ξ ∈ a.support, (a ξ) • φ ξ

@[simp]
lemma eval_zero (φ : ArcFun κ) : φ.eval 0 = {0} := rfl

@[simp]
lemma eval_single (φ : ArcFun κ) (α : κ) {k : ℤ} (hk : k ≠ 0) :
    φ.eval (Finsupp.single α k) = k • φ α := by simp [eval, Finsupp.support_single α hk]

lemma eval_mono {ψ φ : ArcFun κ} (h : ψ.Le φ) (a : κ →₀ ℤ) : ψ.eval a ⊆ φ.eval a := by
  classical
  have aux : ∀ s : Finset κ, (∑ ξ ∈ s, (a ξ) • ψ ξ) ⊆ ∑ ξ ∈ s, (a ξ) • φ ξ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.sum_insert hα, Finset.sum_insert hα]
      exact Set.add_subset_add (zsmul_set_mono_unitAddCircle (a α) (h.subset α)) ih
  exact aux a.support

private lemma zsmul_set_sum_finset {ι : Type*} (k : ℤ) (s : Finset ι)
    (F : ι → Set UnitAddCircle) : k • (∑ i ∈ s, F i) = ∑ i ∈ s, k • F i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zsmul_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, zsmul_add, ih]

lemma eval_scale (S : ℕ) (hS : 0 < S) (φ : ArcFun κ) (a : κ →₀ ℤ) :
    (φ.scale S hS).eval a = (S : ℤ) • φ.eval a := by
  unfold eval; rw [zsmul_set_sum_finset]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  change (a ξ) • ((S : ℤ) • φ ξ) = (S : ℤ) • ((a ξ) • φ ξ)
  rw [← mul_zsmul, ← mul_zsmul, mul_comm]

lemma eval_zsmul_eq (S : ℕ) (hS : 0 < S) (φ : ArcFun κ) (a : κ →₀ ℤ) :
    φ.eval ((S : ℤ) • a) = (S : ℤ) • φ.eval a := by
  have hS_ne : S ≠ 0 := hS.ne'
  have hsupp : ((S : ℤ) • a).support = a.support := by ext ξ; simp [hS_ne]
  unfold eval; rw [hsupp, zsmul_set_sum_finset]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_zsmul]

lemma eval_scale_eq_eval_zsmul (S : ℕ) (hS : 0 < S) (φ : ArcFun κ) (a : κ →₀ ℤ) :
    (φ.scale S hS).eval a = φ.eval ((S : ℤ) • a) := by
  rw [eval_scale S hS, eval_zsmul_eq S hS]

private lemma eval_eq_sum_of_support_subset (φ : ArcFun κ) (a : κ →₀ ℤ) {s : Finset κ}
    (hs : a.support ⊆ s) : φ.eval a = ∑ ξ ∈ s, (a ξ) • φ ξ := by
  classical
  unfold eval
  refine Finset.sum_subset hs fun ξ _ hξ ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hξ]; change (0 : ℕ) • φ ξ = 0; simp

lemma eval_add_subset (φ : ArcFun κ) (a b : κ →₀ ℤ) :
    φ.eval (a + b) ⊆ φ.eval a + φ.eval b := by
  classical
  rw [eval_eq_sum_of_support_subset φ (a + b) Finsupp.support_add,
    eval_eq_sum_of_support_subset φ a Finset.subset_union_left,
    eval_eq_sum_of_support_subset φ b Finset.subset_union_right, ← Finset.sum_add_distrib]
  have aux : ∀ t : Finset κ,
      (∑ ξ ∈ t, ((a + b) ξ) • φ ξ) ⊆ ∑ ξ ∈ t, ((a ξ) • φ ξ + (b ξ) • φ ξ) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert α t hα ih =>
      rw [Finset.sum_insert hα, Finset.sum_insert hα]
      refine Set.add_subset_add ?_ ih
      simpa [Finsupp.add_apply] using
        zsmul_set_add_subset_unitAddCircle (a α) (b α) (φ α) (φ.nonempty α)
  exact aux (a.support ∪ b.support)

end ArcFun

/-- Given a nonzero $d \in \mathbb{Z}^{(\kappa)}$, a finite set `F` containing `d.support`, and
`0 < δ < 1/2` small enough that `(∑ ξ ∈ d.support, |d ξ|) * δ < 1`, there exists a $\delta$-arc
function `φ` with `φ.support = F` such that `0 ∉ closure (φ.eval d)`. -/
theorem exists_deltaArcFun_zero_notMem_closure {κ : Type*} {d : κ →₀ ℤ} (hd : d ≠ 0)
    (F : Finset κ) (hF : d.support ⊆ F) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hL : (∑ ξ ∈ d.support, (|d ξ| : ℝ)) * δ < 1) :
    ∃ φ : ArcFun κ, φ.IsDelta δ ∧ φ.support = F ∧ (0 : UnitAddCircle) ∉ closure (φ.eval d) := by
  classical
  obtain ⟨ξ₀, hξ₀⟩ := Finsupp.support_nonempty_iff.mpr hd
  have hd0_ne : (d ξ₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hξ₀)
  let c : κ → ℝ := fun ξ ↦ if ξ = ξ₀ then 1 / (2 * (d ξ₀ : ℝ)) else 0
  have hne_univ (ξ : κ) :
      ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c ξ - δ / 2) (c ξ + δ / 2) ≠ Set.univ := by
    intro hEq
    have hmem : ((c ξ + 1 / 2 : ℝ) : UnitAddCircle) ∈
        ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c ξ - δ / 2) (c ξ + δ / 2) := by rw [hEq]; trivial
    rcases hmem with ⟨t, ⟨ht1, ht2⟩, hcoe⟩
    have hsub : ((t - (c ξ + 1 / 2) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hcoe, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hsub
    rcases hsub with ⟨n, hn⟩; simp only [zsmul_eq_mul, mul_one] at hn
    have hn_lt : n < 0 := by exact_mod_cast (by linarith : (n : ℝ) < 0)
    have hn_gt : -1 < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
    omega
  let φ : ArcFun κ :=
    { toFun := fun ξ ↦
        if ξ ∈ F then ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c ξ - δ / 2) (c ξ + δ / 2)
        else Set.univ
      isOpenArc' := fun ξ ↦ by
        by_cases hξ : ξ ∈ F
        · simp only [ite_eq_left hξ]; exact ⟨c ξ - δ / 2, c ξ + δ / 2, by linarith, rfl⟩
        · simp only [ite_eq_right hξ]; exact isOpenArc_univ
      finite_support' := F.finite_toSet.subset fun ξ hξ ↦ by
        simp only [Set.mem_ofPred_eq] at hξ; by_contra hnot; exact hξ (ite_eq_right hnot) }
  have hsupp : φ.support = F := by
    ext ξ; rw [ArcFun.mem_support_iff]; by_cases hξ : ξ ∈ F <;> simp [φ, hξ, hne_univ ξ]
  have hdelta : φ.IsDelta δ := by
    refine ⟨hδ0, hδ1, fun ξ hξ ↦ ?_⟩
    rw [hsupp] at hξ; refine ⟨hδ0, c ξ - δ / 2, ?_⟩
    change (if ξ ∈ F then ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c ξ - δ / 2) (c ξ + δ / 2)
        else Set.univ) = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c ξ - δ / 2) (c ξ - δ / 2 + δ)
    rw [ite_eq_left hξ]; congr 2; ring
  have hsingle : ∀ ξ ∈ d.support, (d ξ) • φ ξ = ((↑) : ℝ → UnitAddCircle) ''
        Set.Ioo ((d ξ : ℝ) * c ξ - (|d ξ| : ℝ) * (δ / 2))
          ((d ξ : ℝ) * c ξ + (|d ξ| : ℝ) * (δ / 2)) := fun ξ hξ ↦ by
    have hφξ : φ ξ = ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c ξ - δ / 2) (c ξ + δ / 2) := by
      change (if ξ ∈ F then ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (c ξ - δ / 2) (c ξ + δ / 2)
          else Set.univ) = _; rw [ite_eq_left (hF hξ)]
    rw [hφξ, zsmul_set_coe_image,
      zsmul_Ioo_symm (Finsupp.mem_support_iff.mp hξ) (c ξ) (δ / 2) (by linarith)]
  have hsum_eval : ∀ s : Finset κ, s.Nonempty → (∀ ξ ∈ s, d ξ ≠ 0) →
      (∑ ξ ∈ s, ((↑) : ℝ → UnitAddCircle) ''
          Set.Ioo ((d ξ : ℝ) * c ξ - (|d ξ| : ℝ) * (δ / 2))
            ((d ξ : ℝ) * c ξ + (|d ξ| : ℝ) * (δ / 2))) =
        ((↑) : ℝ → UnitAddCircle) ''
          Set.Ioo ((∑ ξ ∈ s, (d ξ : ℝ) * c ξ) - (∑ ξ ∈ s, (|d ξ| : ℝ)) * (δ / 2))
            ((∑ ξ ∈ s, (d ξ : ℝ) * c ξ) + (∑ ξ ∈ s, (|d ξ| : ℝ)) * (δ / 2)) := by
    intro s hs hds
    induction hs using Finset.Nonempty.cons_induction with
    | singleton α => simp
    | cons α t hα ht ih =>
      rw [Finset.sum_cons, ih (fun ξ hξ ↦ hds ξ (Finset.mem_cons_of_mem hξ)), ← coe_image_add]
      have hα_pos : (0 : ℝ) < (|d α| : ℝ) := by
        exact_mod_cast abs_pos.mpr (hds α (Finset.mem_cons_self α t))
      have ht_pos : (0 : ℝ) < ∑ ξ ∈ t, (|d ξ| : ℝ) :=
        Finset.sum_pos (fun ξ hξ ↦ by
          exact_mod_cast abs_pos.mpr (hds ξ (Finset.mem_cons_of_mem hξ))) ht
      rw [set_Ioo_add_Ioo (by nlinarith) (by nlinarith), Finset.sum_cons, Finset.sum_cons]
      congr 2 <;> ring
  have hsum_c : ∑ ξ ∈ d.support, (d ξ : ℝ) * c ξ = 1 / 2 := by
    rw [Finset.sum_eq_single ξ₀]
    · simp only [c, ite_eq_left (rfl : ξ₀ = ξ₀)]; field_simp [hd0_ne]
    · intro ξ _ hne; simp [c, hne]
    · exact fun hnot ↦ absurd hξ₀ hnot
  have heval : φ.eval d = ((↑) : ℝ → UnitAddCircle) ''
        Set.Ioo (1 / 2 - (∑ ξ ∈ d.support, (|d ξ| : ℝ)) * (δ / 2))
          (1 / 2 + (∑ ξ ∈ d.support, (|d ξ| : ℝ)) * (δ / 2)) := by
    change ∑ ξ ∈ d.support, (d ξ) • φ ξ = _
    rw [Finset.sum_congr rfl hsingle,
      hsum_eval d.support (Finsupp.support_nonempty_iff.mpr hd)
        (fun ξ hξ ↦ Finsupp.mem_support_iff.mp hξ), hsum_c]
  have hSpos : (0 : ℝ) < ∑ ξ ∈ d.support, (|d ξ| : ℝ) :=
    Finset.sum_pos (fun ξ hξ ↦ by exact_mod_cast abs_pos.mpr (Finsupp.mem_support_iff.mp hξ))
      ⟨ξ₀, hξ₀⟩
  have hzero : (0 : UnitAddCircle) ∉ closure (φ.eval d) := by
    rw [heval, closure_coe_image_Ioo (by nlinarith)]
    rintro ⟨t, ⟨ht1, ht2⟩, ht0⟩
    rw [AddCircle.coe_eq_zero_iff] at ht0
    rcases ht0 with ⟨n, hn⟩; simp only [zsmul_eq_mul, mul_one] at hn
    have hn_lt : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have hn_gt : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
    omega
  exact ⟨φ, hdelta, hsupp, hzero⟩

end ArcFuns

/-! ### Arc Equations and Rational Stacks -/

section ArcEquationsAndStacks

/-- An arc equation $(\phi, A, \mathcal{A}, S, U)$ over coordinate type `κ`. -/
structure ArcEquation (κ : Type*) where
  /-- The ambient arc function $\phi$. -/ phi : ArcFun κ
  /-- The index set $A \subseteq \mathbb{N}$ of candidate levels. -/ A : Set ℕ
  /-- The family $\mathcal{A}$ of sequences in $\mathbb{Z}^{(\kappa)}$. -/
  mathcalA : Set (ℕ → (κ →₀ ℤ))
  /-- The positive integer scaling factor $S$. -/ S : ℕ
  /-- Positivity of $S$. -/ hS : 0 < S
  /-- Target open arcs $U_f \in \mathbb{B}$ indexed by $f \in \mathcal{A}$. -/
  U : mathcalA → Set UnitAddCircle
  /-- Every target set $U_f$ is a nonempty open arc. -/ hU : ∀ f : mathcalA, IsOpenArc (U f)

/-- An arc function `ψ` is an $n$-solution for the arc equation `E` if `n ∈ E.A`,
`E.S • ψ ≤ E.phi`, and `ψ(f n) ⊆ E.U f` for every `f ∈ E.mathcalA`. -/
@[expose]
def ArcEquation.IsNSolution {κ : Type*} (E : ArcEquation κ) (n : ℕ) (ψ : ArcFun κ) : Prop :=
  n ∈ E.A ∧ (ψ.scale E.S E.hS).Le E.phi ∧ ∀ f : E.mathcalA, ψ.eval (f.1 n) ⊆ E.U f

/-- A rational stack $\langle \mathcal{B}, \nu, \zeta, K, A, k_0, k_1, l, T \rangle$ over
coordinate type `κ`, packaging constant and moving pivot sequences, scaling factors `K`, and
Archimedean sequence layers $\mathcal{B}_{i, j} \subseteq (\mathbb{Z}^{(\kappa)})^{\mathbb{N}}$. -/
structure RationalStack (κ : Type*) where
  /-- The positive integer parameter $T$. -/ T : ℕ
  /-- Positivity of $T$. -/ hT : 0 < T
  /-- The infinite index set $A \subseteq \mathbb{N}$. -/ A : Set ℕ
  /-- Infinitude of $A$. -/ hA : A.Infinite
  /-- The number $k_0$ of constant-pivot levels. -/ k0 : ℕ
  /-- The total number $k_1$ of pivot levels. -/ k1 : ℕ
  /-- Ordering $k_0 \le k_1$. -/ hk01 : k0 ≤ k1
  /-- Positivity $0 < k_1$. -/ hk1 : 0 < k1
  /-- The number of layers $l(i)$ at each level $i < k_1$. -/ l : Fin k1 → ℕ
  /-- Constant pivot coordinates $\nu : \mathrm{Fin}\,k_0 \to \kappa$. -/ nu : Fin k0 → κ
  /-- Pivot coordinate sequences $\zeta : \mathrm{Fin}\,k_1 \to (\mathbb{N} \to \kappa)$. -/
  zeta : Fin k1 → ℕ → κ
  /-- The scaling sequence $K : \mathbb{N} \to \mathbb{N}$. -/ K : ℕ → ℕ
  /-- $K(n) \ge 2$ for every $n \in \mathbb{N}$. -/ hK_ge : ∀ n : ℕ, 2 ≤ K n
  /-- Divisibility $n! \cdot T \mid K(n)$ for every $n \in A$. -/
  hK_dvd : ∀ n ∈ A, Nat.factorial n * T ∣ K n
  /-- Finite families $\mathcal{B}_{i, j} \subseteq (\mathbb{Z}^{(\kappa)})^{\mathbb{N}}$. -/
  B : ∀ i : Fin k1, Fin (l i) → Finset (ℕ → (κ →₀ ℤ))
  /-- (i) Constant pivot coordinates on $A$ for $i < k_0$: $\zeta_i(n) = \nu_i$. -/
  prop_i : ∀ (i : Fin k0) (n : ℕ), n ∈ A → zeta ⟨i.1, lt_of_lt_of_le i.2 hk01⟩ n = nu i
  /-- (ii.a) Pairwise distinctness of $\{\nu_i \mid i < k_0\}$. -/
  prop_ii_nu : Function.Injective nu
  /-- (ii.b) Disjointness of $\{\nu_i \mid i < k_0\}$ and
  $\{\zeta_j(n) \mid k_0 \le j < k_1, n \in A\}$. -/
  prop_ii_disj : ∀ (i : Fin k0) (j : Fin k1), k0 ≤ j.1 → ∀ n ∈ A, nu i ≠ zeta j n
  /-- (ii.c) Pairwise distinctness of $\{\zeta_j(n) \mid k_0 \le j < k_1, n \in A\}$. -/
  prop_ii_zeta : ∀ (j₁ j₂ : Fin k1), k0 ≤ j₁.1 → k0 ≤ j₂.1 → ∀ n₁ ∈ A, ∀ n₂ ∈ A,
    zeta j₁ n₁ = zeta j₂ n₂ → j₁ = j₂ ∧ n₁ = n₂
  /-- (iii) Pivot membership: $\zeta_i(n) \in \mathrm{supp}(h(n))$. -/
  prop_iii : ∀ (i : Fin k1) (j : Fin (l i)) (h : ℕ → (κ →₀ ℤ)),
    h ∈ B i j → ∀ n ∈ A, zeta i n ∈ (h n).support
  /-- (iv) Upper-triangularity: $\zeta_i(n) \notin \mathrm{supp}(h(n))$ for $i < i_* < k_1$. -/
  prop_iv : ∀ (i i_star : Fin k1), i.1 < i_star.1 → ∀ (j : Fin (l i_star)) (h : ℕ → (κ →₀ ℤ)),
    h ∈ B i_star j → ∀ n ∈ A, zeta i n ∉ (h n).support
  /-- (v) Monotone convergence of $(h(n)(\zeta_i(n)) / K_n)_{n \in A}$ to $+\infty$, $-\infty$,
  or a real limit. -/
  prop_v : ∀ (i : Fin k1) (j : Fin (l i)) (h : ℕ → (κ →₀ ℤ)), h ∈ B i j →
    (MonotoneOn (fun n : ℕ ↦ (h n (zeta i n) : ℝ) / (K n : ℝ)) A ∨
      AntitoneOn (fun n : ℕ ↦ (h n (zeta i n) : ℝ) / (K n : ℝ)) A) ∧
    (Filter.Tendsto (fun n : ℕ ↦ (h n (zeta i n) : ℝ) / (K n : ℝ))
        (Filter.atTop ⊓ Filter.principal A) Filter.atTop ∨
      Filter.Tendsto (fun n : ℕ ↦ (h n (zeta i n) : ℝ) / (K n : ℝ))
        (Filter.atTop ⊓ Filter.principal A) Filter.atBot ∨
      ∃ L : ℝ, Filter.Tendsto (fun n : ℕ ↦ (h n (zeta i n) : ℝ) / (K n : ℝ))
        (Filter.atTop ⊓ Filter.principal A) (nhds L))
  /-- (vi) Ratios to a distinguished element `h_* ∈ B i j` converge along `A` to
  $\mathbb{Q}$-linearly independent reals. -/
  prop_vi : ∀ (i : Fin k1) (j : Fin (l i)),
    ∃ h_star : ℕ → (κ →₀ ℤ), h_star ∈ B i j ∧ ∃ θ : B i j → ℝ,
      (∀ h : B i j, Filter.Tendsto
          (fun n : ℕ ↦ (h.1 n (zeta i n) : ℝ) / (h_star n (zeta i n) : ℝ))
          (Filter.atTop ⊓ Filter.principal A) (nhds (θ h))) ∧ LinearIndependent ℚ θ
  /-- (vii) Across layers `j' < j < l i`, ratios converge monotonically to `0`. -/
  prop_vii : ∀ (i : Fin k1) (j' j : Fin (l i)), j'.1 < j.1 → ∀ h ∈ B i j, ∀ h' ∈ B i j',
    (MonotoneOn (fun n : ℕ ↦ (h n (zeta i n) : ℝ) / (h' n (zeta i n) : ℝ)) A ∨
      AntitoneOn (fun n : ℕ ↦ (h n (zeta i n) : ℝ) / (h' n (zeta i n) : ℝ)) A) ∧
    Filter.Tendsto (fun n : ℕ ↦ (h n (zeta i n) : ℝ) / (h' n (zeta i n) : ℝ))
      (Filter.atTop ⊓ Filter.principal A) (nhds 0)
  /-- (viii) For `i < k₀`, some layer `B i j` contains `n ↦ (K n / T) • chiInt (nu i)`. -/
  prop_viii : ∀ i : Fin k0, ∃ j : Fin (l ⟨i.1, lt_of_lt_of_le i.2 hk01⟩),
    (fun n : ℕ ↦ ((K n / T : ℕ) : ℤ) • chiInt (nu i)) ∈ B ⟨i.1, lt_of_lt_of_le i.2 hk01⟩ j
  /-- (ix) Strict monotonicity of `|h(n)(ζ_i(n))|` on `A`. -/
  prop_ix : ∀ (i : Fin k1) (j : Fin (l i)) (h : ℕ → (κ →₀ ℤ)), h ∈ B i j →
    StrictMonoOn (fun n : ℕ ↦ |h n (zeta i n)|) A
  /-- (x) Uniform magnitude trichotomy on `A` for distinct elements of `B i j`. -/
  prop_x : ∀ (i : Fin k1) (j : Fin (l i)) (h h_star : ℕ → (κ →₀ ℤ)),
    h ∈ B i j → h_star ∈ B i j → h ≠ h_star →
    (∀ n ∈ A, |h n (zeta i n)| > |h_star n (zeta i n)|) ∨
    (∀ n ∈ A, |h n (zeta i n)| = |h_star n (zeta i n)|) ∨
    (∀ n ∈ A, |h n (zeta i n)| < |h_star n (zeta i n)|)
  /-- (xi) For `k₀ ≤ i < k₁`, if `μ ∈ supp(g(n))` for infinitely many `n ∈ A`, then
  `g(n)(μ) / K n` is eventually constant on `A`. -/
  prop_xi : ∀ (μ : κ) (i : Fin k1), k0 ≤ i.1 → ∀ (j : Fin (l i)) (g : ℕ → (κ →₀ ℤ)),
    g ∈ B i j → {n : ℕ | n ∈ A ∧ μ ∈ (g n).support}.Infinite →
    ∃ (c : ℚ) (N : ℕ), ∀ n ∈ A, N ≤ n → (g n μ : ℚ) / (K n : ℚ) = c

/-- The literal strict constancy condition for (xi) on all of `A` (which fails for sequences
such as `n ↦ ∑ k ≤ n, χ_k`). -/
@[expose] def RationalStack.HasStrictConstCoord {κ : Type*} (S : RationalStack κ) : Prop :=
  ∀ (μ : κ) (i : Fin S.k1), S.k0 ≤ i.1 → ∀ (j : Fin (S.l i)) (g : ℕ → (κ →₀ ℤ)),
    g ∈ S.B i j → {n : ℕ | n ∈ S.A ∧ μ ∈ (g n).support}.Infinite →
    ∃ c : ℚ, ∀ n ∈ S.A, (g n μ : ℚ) / (S.K n : ℚ) = c

end ArcEquationsAndStacks

/-! ### Wallace Semigroups -/

section Wallace

/-- An additive Wallace semigroup: a nonempty, Hausdorff, both-sided cancellative, countably
compact topological semigroup `(S, +)` that does not admit a continuous additive group
structure. -/
@[expose] def IsAddWallaceSemigroup (S : Type*) [AddSemigroup S] [TopologicalSpace S] : Prop :=
  Nonempty S ∧ T2Space S ∧ ContinuousAdd S ∧ IsCancelAdd S ∧ CountablyCompactSpace S ∧
    ¬ ∃ (e : S) (neg : S → S), Continuous neg ∧
      (∀ x : S, e + x = x ∧ x + e = x) ∧ ∀ x : S, x + neg x = e ∧ neg x + x = e

lemma isAddWallaceSemigroup_def (S : Type*) [AddSemigroup S] [TopologicalSpace S] :
    IsAddWallaceSemigroup S =
      (Nonempty S ∧ T2Space S ∧ ContinuousAdd S ∧ IsCancelAdd S ∧ CountablyCompactSpace S ∧
        ¬ ∃ (e : S) (neg : S → S), Continuous neg ∧
          (∀ x : S, e + x = x ∧ x + e = x) ∧ ∀ x : S, x + neg x = e ∧ neg x + x = e) :=
  rfl

@[grind =]
lemma isAddWallaceSemigroup_iff (S : Type*) [AddSemigroup S] [TopologicalSpace S] :
    IsAddWallaceSemigroup S ↔
      Nonempty S ∧ T2Space S ∧ ContinuousAdd S ∧ IsCancelAdd S ∧ CountablyCompactSpace S ∧
        ¬ ∃ (e : S) (neg : S → S), Continuous neg ∧
          (∀ x : S, e + x = x ∧ x + e = x) ∧ ∀ x : S, x + neg x = e ∧ neg x + x = e :=
  Iff.rfl

/-- Every additive Wallace semigroup is nonempty. -/
theorem IsAddWallaceSemigroup.nonempty {S : Type*} [AddSemigroup S] [TopologicalSpace S]
    (hS : IsAddWallaceSemigroup S) : Nonempty S :=
  hS.1

/-- An empty topological semigroup is not an additive Wallace semigroup. -/
theorem not_isAddWallaceSemigroup_of_isEmpty {S : Type*} [AddSemigroup S] [TopologicalSpace S]
    [IsEmpty S] : ¬ IsAddWallaceSemigroup S :=
  fun h ↦ not_nonempty_iff.mpr ‹IsEmpty S› h.1

/-- Every nonempty, Hausdorff, both-sided cancellative, countably compact additive topological
semigroup that fails to be algebraically a group is an additive Wallace semigroup. -/
theorem isAddWallaceSemigroup_of_not_exists_addGroup {S : Type*} [AddSemigroup S]
    [TopologicalSpace S] [Nonempty S] [T2Space S] [ContinuousAdd S] [IsCancelAdd S]
    [CountablyCompactSpace S]
    (hnot : ¬ ∃ e : S, (∀ x : S, e + x = x ∧ x + e = x) ∧
      ∀ x : S, ∃ y : S, x + y = e ∧ y + x = e) :
    IsAddWallaceSemigroup S :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun ⟨e, neg, _, hid, hinv⟩ ↦ hnot ⟨e, hid, fun x ↦ ⟨neg x, hinv x⟩⟩⟩

end Wallace

end Papers.arxiv_2210_08688
