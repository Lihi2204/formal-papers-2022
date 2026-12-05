module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Hall, Liam P. Shaw, "The logic of
   planetary combination in Vettius Valens", arXiv:2205.07616 (v1),
   https://arxiv.org/abs/2205.07616. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions, Zodiac Ring Geometry, and Horoscope Examples (`arXiv:2205.07616v1`)

Core mathematical definitions and finite examples from Claire Hall and Liam P. Shaw,
*The logic of planetary combination in Vettius Valens* (`arXiv:2205.07616v1`,
`valens.tex`).

## Main declarations

* `Papers.arxiv_2205_07616.Planet`, `planetEquivFin7`: the seven classical planets ordered as
  Saturn, Jupiter, Mars, Sun, Venus, Mercury, Moon (`valens.tex`, lines 114, 145).
* `Papers.arxiv_2205_07616.zodiacDist`, `zodiacDist_eq_min_abs`: circular distance
  $D(a, b) = \min\{|a - b|, 12 - |a - b|\}$ on the 12-sign zodiac ring `ZMod 12`
  (`valens.tex`, line 578).
* `Papers.arxiv_2205_07616.AspectType`, `IsAspectDist`, `IsAspectual`, `IsNonAspectual`:
  classification of pairwise planetary relationships into aspectual distances
  $\{0, 2, 3, 4, 6\}$ and non-aspectual distances $\{1, 5\}$ (`valens.tex`, lines 581–588).
* `Papers.arxiv_2205_07616.aspectGraph`, `nonAspectGraph`, `aspectCount`, `nonAspectCount`,
  `aspectCount_add_nonAspectCount`: simple-graph model of a planetary configuration
  $z : \alpha \to \mathbb{Z}/12\mathbb{Z}$ and the partition identity
  $I_{\mathrm{aspect}} + I_{\mathrm{non\text{-}aspect}} = 21$ (`valens.tex`, lines 590–594).
* `Papers.arxiv_2205_07616.exampleHoroscope`: the worked horoscope `A6300B5`
  (`valens.tex`, lines 358–369; `example_horoscope.png`) with 12 aspectual and 9 non-aspectual
  pairs.
* `Papers.arxiv_2205_07616.sentimentIndex`, `tripleMixCombined_eq`: lexical sentiment index
  $S = (p - n)/(p + n + m) \in [-1, 1]$ (`valens.tex`, lines 233–243) and the algebraic
  relationship among the three triple mixing models (`valens.tex`, lines 318–337).

## Source correspondence

* Section 1.2 (`valens.tex`, line 114) & Section 2.2 (`valens.tex`, lines 143–151): `Planet`,
  `card_powersetCard_two_planet`, `card_powersetCard_three_planet`.
* Section 3.2 (`valens.tex`, lines 233–243): `sentimentIndex`, `sentimentIndex_mem_Icc`,
  `sentimentIndex_saturn`.
* Section 3.3 (`valens.tex`, lines 302–337, 358–369; Figure `example_horoscope.png`):
  `tripleMixCombined_eq`, `exampleHoroscope`, `exampleHoroscope_aspectCount`.
* Appendix (`valens.tex`, lines 575–594): `zodiacDist`, `IsAspectual`, `IsNonAspectual`,
  `aspectGraph`, `nonAspectGraph`, `aspectCount_add_nonAspectCount`.

See `ConjunctionCount.lean` and `Aspects.lean` for formalization notes on Eq. (12), Table 4,
and Appendix Case 1.
-/

public section

open Finset

namespace Papers.arxiv_2205_07616

/-! ### Classical planets and combination counts -/

/-- The seven classical planets in the astrological order used for Z-codes
(`valens.tex`, lines 114, 145): Saturn, Jupiter, Mars, Sun, Venus, Mercury, Moon. -/
inductive Planet : Type
  | saturn
  | jupiter
  | mars
  | sun
  | venus
  | mercury
  | moon
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `Planet`. -/
instance instFintypePlanet : Fintype Planet where
  elems := {.saturn, .jupiter, .mars, .sun, .venus, .mercury, .moon}
  complete p := by cases p <;> simp

/-- Enumeration of `Planet` into `Fin 7` matching the Z-code digit order. -/
def planetToFin (p : Planet) : Fin 7 :=
  match p with
  | .saturn => 0
  | .jupiter => 1
  | .mars => 2
  | .sun => 3
  | .venus => 4
  | .mercury => 5
  | .moon => 6

/-- Inverse map from `Fin 7` to `Planet`. -/
def finToPlanet (i : Fin 7) : Planet :=
  match i with
  | 0 => .saturn
  | 1 => .jupiter
  | 2 => .mars
  | 3 => .sun
  | 4 => .venus
  | 5 => .mercury
  | 6 => .moon

@[simp]
theorem finToPlanet_planetToFin (p : Planet) : finToPlanet (planetToFin p) = p := by
  cases p <;> rfl

@[simp]
theorem planetToFin_finToPlanet (i : Fin 7) : planetToFin (finToPlanet i) = i := by
  fin_cases i <;> rfl

/-- Canonical equivalence between the seven classical planets and `Fin 7`. -/
def planetEquivFin7 : Planet ≃ Fin 7 where
  toFun := planetToFin
  invFun := finToPlanet
  left_inv := finToPlanet_planetToFin
  right_inv := planetToFin_finToPlanet

@[simp]
theorem planetEquivFin7_apply (p : Planet) : planetEquivFin7 p = planetToFin p := by
  rfl

@[simp]
theorem planetEquivFin7_symm_apply (i : Fin 7) : planetEquivFin7.symm i = finToPlanet i := by
  rfl

@[simp]
theorem card_planet : Fintype.card Planet = 7 := by
  decide

/-- There are `21` double combinations (`7.choose 2`) of the seven planets (`valens.tex`,
line 143). -/
theorem card_powersetCard_two_planet :
    #((Finset.univ : Finset Planet).powersetCard 2) = 21 := by
  decide

/-- There are `35` triple combinations (`7.choose 3`) of the seven planets (`valens.tex`,
line 143). -/
theorem card_powersetCard_three_planet :
    #((Finset.univ : Finset Planet).powersetCard 3) = 35 := by
  decide

/-! ### Circular distance on the 12-sign zodiac ring -/

/-- Circular distance $D(a, b)$ on the 12-sign zodiac ring $\mathbb{Z}/12\mathbb{Z}$
(`valens.tex`, line 578), computed as $\min((a - b) \bmod 12, (b - a) \bmod 12)$. -/
@[expose] def zodiacDist (a b : ZMod 12) : ℕ :=
  min (a - b).val (b - a).val

theorem zodiacDist_def (a b : ZMod 12) :
    zodiacDist a b = min (a - b).val (b - a).val := by
  rfl

/-- Equivalence with the paper's explicit formula
$D(a, b) = \min\{|a - b|, 12 - |a - b|\}$ (`valens.tex`, line 578). -/
theorem zodiacDist_eq_min_abs (a b : ZMod 12) :
    zodiacDist a b =
      min (Int.natAbs ((a.val : ℤ) - b.val)) (12 - Int.natAbs ((a.val : ℤ) - b.val)) := by
  fin_cases a <;> fin_cases b <;> rfl

@[simp]
theorem zodiacDist_self (a : ZMod 12) : zodiacDist a a = 0 := by
  simp [zodiacDist_def]

theorem zodiacDist_comm (a b : ZMod 12) : zodiacDist a b = zodiacDist b a := by
  simp [zodiacDist_def, min_comm]

theorem zodiacDist_le_six (a b : ZMod 12) : zodiacDist a b ≤ 6 := by
  fin_cases a <;> fin_cases b <;> decide

@[simp]
theorem zodiacDist_eq_zero_iff {a b : ZMod 12} : zodiacDist a b = 0 ↔ a = b := by
  revert a b
  decide

@[simp]
theorem zodiacDist_add_right (a b c : ZMod 12) :
    zodiacDist (a + c) (b + c) = zodiacDist a b := by
  simp [zodiacDist_def]

@[simp]
theorem zodiacDist_sub_right (a b c : ZMod 12) :
    zodiacDist (a - c) (b - c) = zodiacDist a b := by
  simp [zodiacDist_def]

/-! ### Aspectual and non-aspectual relationships -/

/-- The five classical astrological aspects (`valens.tex`, line 581):
conjunction (`0`), sextile (`2`), square (`3`), trine (`4`), opposition (`6`). -/
inductive AspectType : Type
  | conjunction
  | sextile
  | square
  | trine
  | opposition
  deriving DecidableEq, Repr

/-- Circular zodiac distance corresponding to each `AspectType`. -/
def aspectTypeDist (t : AspectType) : ℕ :=
  match t with
  | .conjunction => 0
  | .sextile => 2
  | .square => 3
  | .trine => 4
  | .opposition => 6

/-- A circular zodiac distance `d` is aspectual iff `d ∈ {0, 2, 3, 4, 6}`
(`valens.tex`, line 586). -/
@[expose] def IsAspectDist (d : ℕ) : Prop :=
  d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6

instance instDecidablePredIsAspectDist : DecidablePred IsAspectDist := fun d ↦
  inferInstanceAs (Decidable (d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6))

theorem isAspectDist_iff (d : ℕ) :
    IsAspectDist d ↔ d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 := Iff.rfl

/-- Two zodiac positions `a` and `b` stand in an aspectual relationship iff `zodiacDist a b` lies
in `{0, 2, 3, 4, 6}` (`valens.tex`, line 586). -/
@[expose] def IsAspectual (a b : ZMod 12) : Prop :=
  IsAspectDist (zodiacDist a b)

instance instDecidableRelIsAspectual : DecidableRel IsAspectual := fun a b ↦
  inferInstanceAs (Decidable (IsAspectDist (zodiacDist a b)))

@[simp]
theorem isAspectual_iff (a b : ZMod 12) :
    IsAspectual a b ↔ IsAspectDist (zodiacDist a b) := Iff.rfl

theorem isAspectual_comm {a b : ZMod 12} : IsAspectual a b ↔ IsAspectual b a := by
  simp [zodiacDist_comm]

theorem isAspectual_refl (a : ZMod 12) : IsAspectual a a := by
  simp [IsAspectDist]

/-- Two zodiac positions `a` and `b` are non-aspectual iff `zodiacDist a b ∈ {1, 5}`
(`valens.tex`, line 587). -/
@[expose] def IsNonAspectual (a b : ZMod 12) : Prop :=
  zodiacDist a b = 1 ∨ zodiacDist a b = 5

instance instDecidableRelIsNonAspectual : DecidableRel IsNonAspectual := fun a b ↦
  inferInstanceAs (Decidable (zodiacDist a b = 1 ∨ zodiacDist a b = 5))

@[simp]
theorem isNonAspectual_iff (a b : ZMod 12) :
    IsNonAspectual a b ↔ zodiacDist a b = 1 ∨ zodiacDist a b = 5 := Iff.rfl

theorem isNonAspectual_comm {a b : ZMod 12} : IsNonAspectual a b ↔ IsNonAspectual b a := by
  simp [zodiacDist_comm]

/-- On `ZMod 12`, non-aspectual pairs are precisely the complement of aspectual pairs
(`valens.tex`, lines 586–588). -/
theorem isNonAspectual_iff_not_isAspectual (a b : ZMod 12) :
    IsNonAspectual a b ↔ ¬ IsAspectual a b := by
  revert a b
  decide

/-- A pair `(a, b)` in `ZMod 12` is non-aspectual iff `b - a ∈ {1, 5, 7, 11}`
(`valens.tex`, line 607). -/
theorem isNonAspectual_iff_sub_mem (a b : ZMod 12) :
    IsNonAspectual a b ↔ b - a = 1 ∨ b - a = 5 ∨ b - a = 7 ∨ b - a = 11 := by
  revert a b
  decide

/-- Every non-aspectual pair connects signs of opposite parity in `{0, …, 11}`. -/
theorem parity_ne_of_isNonAspectual {a b : ZMod 12} (h : IsNonAspectual a b) :
    a.val % 2 ≠ b.val % 2 := by
  revert a b h
  decide

/-! ### Simple graphs of aspectual and non-aspectual pairs -/

section AspectGraphs

variable {α : Type*}

/-- The simple graph on planets `α` whose edges are distinct pairs standing in an aspectual
relationship under configuration `z : α → ZMod 12`. -/
@[expose] def aspectGraph (z : α → ZMod 12) : SimpleGraph α where
  Adj p q := p ≠ q ∧ IsAspectual (z p) (z q)
  symm.symm _ _ h := ⟨h.1.symm, isAspectual_comm.1 h.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- The simple graph on planets `α` whose edges are distinct pairs standing in a non-aspectual
relationship under configuration `z : α → ZMod 12`. -/
@[expose] def nonAspectGraph (z : α → ZMod 12) : SimpleGraph α where
  Adj p q := p ≠ q ∧ IsNonAspectual (z p) (z q)
  symm.symm _ _ h := ⟨h.1.symm, isNonAspectual_comm.1 h.2⟩
  loopless.irrefl _ h := h.1 rfl

@[simp]
theorem aspectGraph_adj (z : α → ZMod 12) (p q : α) :
    (aspectGraph z).Adj p q ↔ p ≠ q ∧ IsAspectual (z p) (z q) := Iff.rfl

@[simp]
theorem nonAspectGraph_adj (z : α → ZMod 12) (p q : α) :
    (nonAspectGraph z).Adj p q ↔ p ≠ q ∧ IsNonAspectual (z p) (z q) := Iff.rfl

instance instDecidableRelAspectGraph [DecidableEq α] (z : α → ZMod 12) :
    DecidableRel (aspectGraph z).Adj := fun p q ↦
  inferInstanceAs (Decidable (p ≠ q ∧ IsAspectual (z p) (z q)))

instance instDecidableRelNonAspectGraph [DecidableEq α] (z : α → ZMod 12) :
    DecidableRel (nonAspectGraph z).Adj := fun p q ↦
  inferInstanceAs (Decidable (p ≠ q ∧ IsNonAspectual (z p) (z q)))

/-- `nonAspectGraph z` is the graph complement of `aspectGraph z`. -/
theorem nonAspectGraph_eq_compl (z : α → ZMod 12) :
    nonAspectGraph z = (aspectGraph z)ᶜ := by
  ext p q
  simp only [nonAspectGraph_adj, SimpleGraph.compl_adj, aspectGraph_adj,
    isNonAspectual_iff_not_isAspectual]
  tauto

variable [Fintype α] [DecidableEq α]

/-- Number of aspectual planet pairs $I_{\mathrm{aspect}}(z)$ (`valens.tex`, line 590). -/
noncomputable def aspectCount (z : α → ZMod 12) : ℕ :=
  by classical exact #(aspectGraph z).edgeFinset

/-- Number of non-aspectual planet pairs $I_{\mathrm{non\text{-}aspect}}(z)$
(`valens.tex`, line 590). -/
noncomputable def nonAspectCount (z : α → ZMod 12) : ℕ :=
  by classical exact #(nonAspectGraph z).edgeFinset

theorem aspectCount_eq_card_edgeFinset (z : α → ZMod 12) :
    aspectCount z = #(aspectGraph z).edgeFinset := by
  classical
  rfl

theorem nonAspectCount_eq_card_edgeFinset (z : α → ZMod 12) :
    nonAspectCount z = #(nonAspectGraph z).edgeFinset := by
  classical
  rfl

/-- Partition identity: every unordered pair of distinct planets is either aspectual or
non-aspectual, so $I_{\mathrm{aspect}}(z) + I_{\mathrm{non\text{-}aspect}}(z) = \binom{|\alpha|}{2}$
(`valens.tex`, line 593). -/
theorem aspectCount_add_nonAspectCount (z : α → ZMod 12) :
    aspectCount z + nonAspectCount z = (Fintype.card α).choose 2 := by
  classical
  rw [aspectCount_eq_card_edgeFinset, nonAspectCount_eq_card_edgeFinset,
    ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := α)]
  have hdisj : Disjoint (aspectGraph z).edgeFinset (nonAspectGraph z).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | _ p q =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he1 he2
      exact (isNonAspectual_iff_not_isAspectual (z p) (z q)).1
        ((nonAspectGraph_adj z p q).1 he2).2 ((aspectGraph_adj z p q).1 he1).2
  have hunion : (aspectGraph z).edgeFinset ∪ (nonAspectGraph z).edgeFinset =
      (⊤ : SimpleGraph α).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ p q =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.top_adj, aspectGraph_adj, nonAspectGraph_adj,
        isNonAspectual_iff_not_isAspectual]
      tauto
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- For seven planets, $I_{\mathrm{aspect}}(z) + I_{\mathrm{non\text{-}aspect}}(z) = 21$
(`valens.tex`, line 593). -/
theorem aspectCount_add_nonAspectCount_of_card_seven (hcard : Fintype.card α = 7)
    (z : α → ZMod 12) :
    aspectCount z + nonAspectCount z = 21 := by
  rw [aspectCount_add_nonAspectCount, hcard]
  decide

end AspectGraphs

/-! ### Example horoscope `A6300B5` (`valens.tex`, lines 358–369) -/

/-- The example horoscope with Z-code `A6300B5` (`valens.tex`, lines 358–369,
`example_horoscope.png`): Saturn in Aquarius (`10`), Jupiter in Libra (`6`), Mars in Cancer (`3`),
Sun in Aries (`0`), Venus in Aries (`0`), Mercury in Pisces (`11`), Moon in Virgo (`5`). -/
def exampleHoroscope (p : Planet) : ZMod 12 :=
  match p with
  | .saturn => 10
  | .jupiter => 6
  | .mars => 3
  | .sun => 0
  | .venus => 0
  | .mercury => 11
  | .moon => 5

@[simp]
theorem exampleHoroscope_saturn : exampleHoroscope .saturn = 10 := by
  rfl

@[simp]
theorem exampleHoroscope_jupiter : exampleHoroscope .jupiter = 6 := by
  rfl

@[simp]
theorem exampleHoroscope_mars : exampleHoroscope .mars = 3 := by
  rfl

@[simp]
theorem exampleHoroscope_sun : exampleHoroscope .sun = 0 := by
  rfl

@[simp]
theorem exampleHoroscope_venus : exampleHoroscope .venus = 0 := by
  rfl

@[simp]
theorem exampleHoroscope_mercury : exampleHoroscope .mercury = 11 := by
  rfl

@[simp]
theorem exampleHoroscope_moon : exampleHoroscope .moon = 5 := by
  rfl

/-- In `exampleHoroscope` (`A6300B5`), the twelve listed aspect pairs from `valens.tex`,
lines 367–369 all hold with their stated aspect types. -/
theorem exampleHoroscope_twelve_aspects :
    zodiacDist (exampleHoroscope .saturn) (exampleHoroscope .jupiter) = 4 ∧
    zodiacDist (exampleHoroscope .saturn) (exampleHoroscope .sun) = 2 ∧
    zodiacDist (exampleHoroscope .saturn) (exampleHoroscope .venus) = 2 ∧
    zodiacDist (exampleHoroscope .jupiter) (exampleHoroscope .mars) = 3 ∧
    zodiacDist (exampleHoroscope .jupiter) (exampleHoroscope .sun) = 6 ∧
    zodiacDist (exampleHoroscope .jupiter) (exampleHoroscope .venus) = 6 ∧
    zodiacDist (exampleHoroscope .mars) (exampleHoroscope .venus) = 3 ∧
    zodiacDist (exampleHoroscope .mars) (exampleHoroscope .sun) = 3 ∧
    zodiacDist (exampleHoroscope .mars) (exampleHoroscope .mercury) = 4 ∧
    zodiacDist (exampleHoroscope .mars) (exampleHoroscope .moon) = 2 ∧
    zodiacDist (exampleHoroscope .sun) (exampleHoroscope .venus) = 0 ∧
    zodiacDist (exampleHoroscope .mercury) (exampleHoroscope .moon) = 6 := by
  decide

/-- The example horoscope `A6300B5` has exactly 12 aspectual pairs (`valens.tex`, line 366). -/
theorem exampleHoroscope_aspectCount : aspectCount exampleHoroscope = 12 := by
  rw [aspectCount_eq_card_edgeFinset]
  decide

/-- The example horoscope `A6300B5` has exactly 9 non-aspectual pairs (`21 - 12 = 9`). -/
theorem exampleHoroscope_nonAspectCount : nonAspectCount exampleHoroscope = 9 := by
  have h := aspectCount_add_nonAspectCount_of_card_seven card_planet exampleHoroscope
  rw [exampleHoroscope_aspectCount] at h
  omega

/-! ### Sentiment index and triple mixing averages (`valens.tex`, lines 233–243, 302–337) -/

/-- Overall lexical sentiment index $S = (p - n)/(p + n + m)$ (`valens.tex`, line 234). -/
def sentimentIndex (p m n : ℕ) : ℚ :=
  ((p : ℚ) - n) / (p + n + m)

theorem sentimentIndex_def (p m n : ℕ) :
    sentimentIndex p m n = ((p : ℚ) - n) / (p + n + m) := by
  rfl

/-- When there is at least one lexical term ($p + n + m > 0$), the sentiment index lies in
$[-1, 1]$ (`valens.tex`, line 237). -/
theorem sentimentIndex_mem_Icc {p m n : ℕ} (htot : 0 < p + n + m) :
    -1 ≤ sentimentIndex p m n ∧ sentimentIndex p m n ≤ 1 := by
  have hden : (0 : ℚ) < (p : ℚ) + n + m := by exact_mod_cast htot
  rw [sentimentIndex_def, le_div_iff₀ hden, div_le_iff₀ hden]
  have hp : (0 : ℚ) ≤ p := Nat.cast_nonneg p
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  constructor <;> linarith

/-- Table 1 / Eq. (2) example (`valens.tex`, line 242): Saturn's sentiment index is
$(4 - 50) / (4 + 21 + 50) = -46 / 75$. -/
theorem sentimentIndex_saturn : sentimentIndex 4 21 50 = -46 / 75 := by
  norm_num [sentimentIndex_def]

/-- Algebraic identity connecting the three triple mixing models (`valens.tex`, lines 318–337):
averaging the three `(2/3) * S_{pair} + (1/3) * S_{single}` terms equals `(2/3)` times the
double-mean model plus `(1/3)` times the single-mean model. -/
theorem tripleMixCombined_eq (sp sq sr spq sqr spr : ℚ) :
    ((2 / 3 * spq + 1 / 3 * sr) + (2 / 3 * sqr + 1 / 3 * sp) +
      (2 / 3 * spr + 1 / 3 * sq)) / 3 =
      2 / 3 * ((spq + sqr + spr) / 3) + 1 / 3 * ((sp + sq + sr) / 3) := by
  ring

end Papers.arxiv_2205_07616
