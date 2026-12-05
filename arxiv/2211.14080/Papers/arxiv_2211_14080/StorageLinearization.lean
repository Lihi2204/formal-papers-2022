module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrik Schönfeldt, Sunke Schlüters, and
   Keno Oltmanns, "MTRESS 3.0 -- Modell Template for Residential Energy Supply Systems",
   arXiv:2211.14080, https://arxiv.org/abs/2211.14080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Order.Fin.Basic

import Mathlib.Tactic.Linarith

/-!
# Linearized Formulation of Energy Storage (`arXiv:2211.14080`, Section 3)

Formalization of the discrete-level MILP linearization of pressure- and temperature-dependent
energy storage from Schönfeldt–Schlüters–Oltmanns (`arXiv:2211.14080`, Section 3, lines 280–348):
linear energy–pressure conversion at discrete levels, the ideal piecewise binary level-activation
status `y` and inverse status `1 - y`, and the ratio-based linear relaxation with complementary
inverse constraint `1 = y + yBar`.

## Main declarations

- **Energy–pressure relation**: `Papers.arxiv_2211_14080.storageEnergy`,
  `Papers.arxiv_2211_14080.levelEnergy`, `Papers.arxiv_2211_14080.levelEnergy_monotone`,
  `Papers.arxiv_2211_14080.levelEnergy_strictMono`,
  `Papers.arxiv_2211_14080.storageEnergy_lt_levelEnergy_iff`,
  `Papers.arxiv_2211_14080.levelEnergy_le_storageEnergy_iff`.
- **Ideal piecewise binary status**: `Papers.arxiv_2211_14080.idealStatus`,
  `Papers.arxiv_2211_14080.idealInvStatus`, `Papers.arxiv_2211_14080.IsIdealStatus`,
  `Papers.arxiv_2211_14080.isIdealStatus_iff_eq_idealStatus`,
  `Papers.arxiv_2211_14080.idealStatus_add_idealInvStatus`,
  `Papers.arxiv_2211_14080.idealStatus_monotone_energy`,
  `Papers.arxiv_2211_14080.idealStatus_antitone_level`.
- **MILP ratio linearization and exactness**:
  `Papers.arxiv_2211_14080.IsLinearStatusRelaxed`,
  `Papers.arxiv_2211_14080.IsLinearStatusFull`,
  `Papers.arxiv_2211_14080.IsLinearStatusComplementary`,
  `Papers.arxiv_2211_14080.not_isLinearStatusRelaxed_of_neg`,
  `Papers.arxiv_2211_14080.IsLinearStatusRelaxed.eq_zero_of_lt`,
  `Papers.arxiv_2211_14080.exists_zero_isLinearStatusFull_of_le`,
  `Papers.arxiv_2211_14080.IsLinearStatusFull.yHat_eq_one_and_yBar_eq_zero_of_gt`,
  `Papers.arxiv_2211_14080.IsLinearStatusComplementary.yHat_eq_y`,
  `Papers.arxiv_2211_14080.IsLinearStatusComplementary.isBinary_yHat`,
  `Papers.arxiv_2211_14080.IsLinearStatusComplementary.isBinary_yBar`,
  `Papers.arxiv_2211_14080.IsLinearStatusComplementary.toFull`,
  `Papers.arxiv_2211_14080.isLinearStatusComplementary_iff_cases`,
  `Papers.arxiv_2211_14080.IsLinearStatusComplementary.eq_idealStatus_of_ne`,
  `Papers.arxiv_2211_14080.existsUnique_isLinearStatusComplementary_of_ne`,
  `Papers.arxiv_2211_14080.existsUnique_isLinearStatusComplementary_storageEnergy_of_ne`.
- **Benchmark and sharpness witnesses**: concrete numerical witnesses on
  `(maxEnergy = 10, level = 3)` across below-threshold (`energy = 2`), above-threshold
  (`energy = 6`), at-threshold ambiguity (`energy = 3`, both `(1, 1, 0)` and `(0, 0, 1)`, plus
  `(1, 0, 1)` without complementarity), negative-energy infeasibility, and multi-level storage
  energies.

## Source correspondence

- `osmses_2022-mtress_3.tex` (Section 3, Linearized Formulation of Energy Storage, lines 280–348):
  - Eqs. (1)–(2) (lines 295–308): `storageEnergy`, `levelEnergy`, `levelEnergy_monotone`,
    `levelEnergy_strictMono`, `storageEnergy_lt_levelEnergy_iff`,
    `levelEnergy_le_storageEnergy_iff`.
  - Eqs. (3a)–(3b) (lines 310–321):
    `idealStatus`, `idealInvStatus`, `IsIdealStatus`, `isIdealStatus_iff_eq_idealStatus`,
    `idealStatus_add_idealInvStatus`, `idealStatus_monotone_energy`,
    `idealStatus_antitone_level`.
  - Eqs. (4a)–(4d) (lines 325–348): `IsLinearStatusRelaxed`, `IsLinearStatusFull`,
    `IsLinearStatusComplementary`, `IsLinearStatusRelaxed.eq_zero_of_lt`,
    `exists_zero_isLinearStatusFull_of_le`, `IsLinearStatusFull.yHat_eq_one_and_yBar_eq_zero_of_gt`,
    `IsLinearStatusComplementary.yHat_eq_y`, `IsLinearStatusComplementary.isBinary_yHat`,
    `IsLinearStatusComplementary.isBinary_yBar`, `IsLinearStatusComplementary.toFull`,
    `isLinearStatusComplementary_iff_cases`, `existsUnique_isLinearStatusComplementary_of_ne`,
    `IsLinearStatusComplementary.eq_idealStatus_of_ne`, `not_isLinearStatusRelaxed_of_neg`.
-/

@[expose] public section

namespace Papers.arxiv_2211_14080

/-! ### Energy–pressure relation -/

section EnergyPressure

/-- Energy content `cE * pressure` of a storage unit with capacity coefficient `cE` and internal
pressure `pressure`. -/
noncomputable def storageEnergy (cE pressure : ℝ) : ℝ := cE * pressure

lemma storageEnergy_def (cE pressure : ℝ) :
    storageEnergy cE pressure = cE * pressure := rfl

@[simp, grind =]
lemma storageEnergy_zero_left (pressure : ℝ) : storageEnergy 0 pressure = 0 :=
  zero_mul pressure

@[simp, grind =]
lemma storageEnergy_zero_right (cE : ℝ) : storageEnergy cE 0 = 0 :=
  mul_zero cE

/-- Storage energy is nonnegative whenever `0 ≤ cE` and `0 ≤ pressure`. -/
theorem storageEnergy_nonneg {cE pressure : ℝ} (hcE : 0 ≤ cE) (hp : 0 ≤ pressure) :
    0 ≤ storageEnergy cE pressure :=
  mul_nonneg hcE hp

/-- Storage energy is strictly positive whenever `0 < cE` and `0 < pressure`. -/
theorem storageEnergy_pos {cE pressure : ℝ} (hcE : 0 < cE) (hp : 0 < pressure) :
    0 < storageEnergy cE pressure :=
  mul_pos hcE hp

/-- `storageEnergy cE` is monotone in pressure whenever `0 ≤ cE`. -/
theorem storageEnergy_monotone {cE : ℝ} (hcE : 0 ≤ cE) : Monotone (storageEnergy cE) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_left h hcE

/-- `storageEnergy cE` is strictly monotone in pressure whenever `0 < cE`. -/
theorem storageEnergy_strictMono {cE : ℝ} (hcE : 0 < cE) : StrictMono (storageEnergy cE) :=
  fun _ _ h ↦ mul_lt_mul_of_pos_left h hcE

/-- Threshold energy content `cE * pressures n` associated with discrete pressure level `n`. -/
noncomputable def levelEnergy {N : ℕ} (cE : ℝ) (pressures : Fin N → ℝ) (n : Fin N) : ℝ :=
  cE * pressures n

lemma levelEnergy_def {N : ℕ} (cE : ℝ) (pressures : Fin N → ℝ) (n : Fin N) :
    levelEnergy cE pressures n = cE * pressures n := rfl

lemma levelEnergy_eq_storageEnergy {N : ℕ} (cE : ℝ) (pressures : Fin N → ℝ) (n : Fin N) :
    levelEnergy cE pressures n = storageEnergy cE (pressures n) := rfl

/-- Level threshold energy is strictly positive whenever `0 < cE` and `0 < pressures n`. -/
theorem levelEnergy_pos {N : ℕ} {cE : ℝ} {pressures : Fin N → ℝ} {n : Fin N}
    (hcE : 0 < cE) (hp : 0 < pressures n) : 0 < levelEnergy cE pressures n :=
  mul_pos hcE hp

/-- Monotonicity of level energies when `0 ≤ cE` and `pressures` is monotone. -/
theorem levelEnergy_monotone {N : ℕ} {cE : ℝ} {pressures : Fin N → ℝ}
    (hcE : 0 ≤ cE) (hp : Monotone pressures) : Monotone (levelEnergy cE pressures) :=
  fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hp hij) hcE

/-- Strict monotonicity of level energies when `0 < cE` and `pressures` is strictly monotone. -/
theorem levelEnergy_strictMono {N : ℕ} {cE : ℝ} {pressures : Fin N → ℝ}
    (hcE : 0 < cE) (hp : StrictMono pressures) : StrictMono (levelEnergy cE pressures) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_left (hp hij) hcE

/-- For `0 < cE`, `storageEnergy cE pressure < levelEnergy cE pressures n` iff
`pressure < pressures n`. -/
theorem storageEnergy_lt_levelEnergy_iff {N : ℕ} {cE pressure : ℝ} {pressures : Fin N → ℝ}
    {n : Fin N} (hcE : 0 < cE) :
    storageEnergy cE pressure < levelEnergy cE pressures n ↔ pressure < pressures n :=
  mul_lt_mul_iff_right₀ hcE

/-- For `0 < cE`, `levelEnergy cE pressures n ≤ storageEnergy cE pressure` iff
`pressures n ≤ pressure`. -/
theorem levelEnergy_le_storageEnergy_iff {N : ℕ} {cE pressure : ℝ} {pressures : Fin N → ℝ}
    {n : Fin N} (hcE : 0 < cE) :
    levelEnergy cE pressures n ≤ storageEnergy cE pressure ↔ pressures n ≤ pressure :=
  mul_le_mul_iff_right₀ hcE

end EnergyPressure

/-! ### Ideal piecewise binary status -/

section IdealStatus

/-- Ideal binary activation indicator of threshold `level`, evaluating to `1` if `level ≤ energy`
and `0` if `energy < level`. -/
noncomputable def idealStatus (energy level : ℝ) : ℝ :=
  if level ≤ energy then 1 else 0

lemma idealStatus_def (energy level : ℝ) :
    idealStatus energy level = if level ≤ energy then 1 else 0 := rfl

@[simp, grind =]
lemma idealStatus_eq_one_iff (energy level : ℝ) :
    idealStatus energy level = 1 ↔ level ≤ energy := by
  rw [idealStatus_def]
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma idealStatus_eq_zero_iff (energy level : ℝ) :
    idealStatus energy level = 0 ↔ energy < level := by
  rw [idealStatus_def]
  split_ifs with h
  · exact ⟨fun h10 ↦ by norm_num at h10, fun hlt ↦ by linarith⟩
  · exact ⟨fun _ ↦ not_le.mp h, fun _ ↦ rfl⟩

lemma idealStatus_of_le {energy level : ℝ} (h : level ≤ energy) :
    idealStatus energy level = 1 :=
  (idealStatus_eq_one_iff energy level).mpr h

lemma idealStatus_of_lt {energy level : ℝ} (h : energy < level) :
    idealStatus energy level = 0 :=
  (idealStatus_eq_zero_iff energy level).mpr h

/-- `idealStatus energy level` is always binary (`0` or `1`). -/
theorem isBinary_idealStatus (energy level : ℝ) :
    Optimization.IsBinary (idealStatus energy level) :=
  Optimization.isBinary_ite (level ≤ energy)

lemma idealStatus_nonneg (energy level : ℝ) : 0 ≤ idealStatus energy level :=
  (isBinary_idealStatus energy level).nonneg

lemma idealStatus_le_one (energy level : ℝ) : idealStatus energy level ≤ 1 :=
  (isBinary_idealStatus energy level).le_one

/-- `idealStatus` is monotone in `energy` for any fixed threshold `level`. -/
theorem idealStatus_monotone_energy (level : ℝ) :
    Monotone (fun energy ↦ idealStatus energy level) := by
  intro e₁ e₂ he
  dsimp only
  rw [idealStatus_def, idealStatus_def]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans he) h2
  · exact zero_le_one
  · exact le_rfl

/-- `idealStatus` is antitone in `level` for any fixed `energy`. -/
theorem idealStatus_antitone_level (energy : ℝ) :
    Antitone (fun level ↦ idealStatus energy level) := by
  intro l₁ l₂ hl
  dsimp only
  rw [idealStatus_def, idealStatus_def]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hl.trans h1) h2
  · exact zero_le_one
  · exact le_rfl

/-- Ideal inverse binary status `1 - idealStatus energy level`. -/
noncomputable def idealInvStatus (energy level : ℝ) : ℝ :=
  1 - idealStatus energy level

lemma idealInvStatus_def (energy level : ℝ) :
    idealInvStatus energy level = 1 - idealStatus energy level := rfl

@[simp, grind =]
lemma idealInvStatus_eq_zero_iff (energy level : ℝ) :
    idealInvStatus energy level = 0 ↔ level ≤ energy := by
  rw [idealInvStatus_def, sub_eq_zero, eq_comm, idealStatus_eq_one_iff]

@[simp, grind =]
lemma idealInvStatus_eq_one_iff (energy level : ℝ) :
    idealInvStatus energy level = 1 ↔ energy < level := by
  rw [idealInvStatus_def, sub_eq_self, idealStatus_eq_zero_iff]

lemma idealInvStatus_of_le {energy level : ℝ} (h : level ≤ energy) :
    idealInvStatus energy level = 0 :=
  (idealInvStatus_eq_zero_iff energy level).mpr h

lemma idealInvStatus_of_lt {energy level : ℝ} (h : energy < level) :
    idealInvStatus energy level = 1 :=
  (idealInvStatus_eq_one_iff energy level).mpr h

/-- `idealInvStatus energy level` is always binary (`0` or `1`). -/
theorem isBinary_idealInvStatus (energy level : ℝ) :
    Optimization.IsBinary (idealInvStatus energy level) :=
  (isBinary_idealStatus energy level).one_sub

/-- Complementarity identity `idealStatus energy level + idealInvStatus energy level = 1`. -/
@[simp, grind =]
theorem idealStatus_add_idealInvStatus (energy level : ℝ) :
    idealStatus energy level + idealInvStatus energy level = 1 := by
  rw [idealInvStatus_def, add_sub_cancel]

/-- Piecewise specification of an active level status `y`: `y ∈ {0, 1}`, `y = 0` when
`energy < level`, and `y = 1` when `level ≤ energy`. -/
def IsIdealStatus (energy level y : ℝ) : Prop :=
  Optimization.IsBinary y ∧ (energy < level → y = 0) ∧ (level ≤ energy → y = 1)

lemma isIdealStatus_def (energy level y : ℝ) :
    IsIdealStatus energy level y =
      (Optimization.IsBinary y ∧ (energy < level → y = 0) ∧ (level ≤ energy → y = 1)) := rfl

@[simp, grind =]
lemma isIdealStatus_iff (energy level y : ℝ) :
    IsIdealStatus energy level y ↔
      Optimization.IsBinary y ∧ (energy < level → y = 0) ∧ (level ≤ energy → y = 1) := Iff.rfl

/-- `IsIdealStatus energy level y` holds if and only if `y = idealStatus energy level`. -/
theorem isIdealStatus_iff_eq_idealStatus (energy level y : ℝ) :
    IsIdealStatus energy level y ↔ y = idealStatus energy level := by
  constructor
  · rintro ⟨_, hlt, hle⟩
    rcases lt_or_ge energy level with h | h
    · rw [hlt h, idealStatus_of_lt h]
    · rw [hle h, idealStatus_of_le h]
  · rintro rfl
    exact ⟨isBinary_idealStatus energy level,
      fun h ↦ idealStatus_of_lt h, fun h ↦ idealStatus_of_le h⟩

/-- For every `energy` and `level`, there exists a unique `y` satisfying `IsIdealStatus`. -/
theorem existsUnique_isIdealStatus (energy level : ℝ) :
    ∃! y : ℝ, IsIdealStatus energy level y :=
  ⟨idealStatus energy level, (isIdealStatus_iff_eq_idealStatus _ _ _).mpr rfl,
    fun _ hy ↦ (isIdealStatus_iff_eq_idealStatus _ _ _).mp hy⟩

/-- For `0 < cE`, `idealStatus` evaluated on `storageEnergy` and `levelEnergy` reduces directly to
the pressure comparison `pressures n ≤ pressure`. -/
theorem idealStatus_storageEnergy_levelEnergy {N : ℕ} {cE pressure : ℝ}
    {pressures : Fin N → ℝ} {n : Fin N} (hcE : 0 < cE) :
    idealStatus (storageEnergy cE pressure) (levelEnergy cE pressures n) =
      if pressures n ≤ pressure then 1 else 0 := by
  rw [idealStatus_def]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((levelEnergy_le_storageEnergy_iff hcE).mp h1) h2
  · exact absurd ((levelEnergy_le_storageEnergy_iff hcE).mpr h2) h1
  · rfl

end IdealStatus

/-! ### MILP ratio linearization -/

section LinearStatus

/-- Relaxed MILP ratio linearization of storage level status: `y` is binary,
`y ≤ energy / level`, `(energy - level) / maxEnergy ≤ yHat`, and `yBar = 1 - yHat`. -/
def IsLinearStatusRelaxed (energy level maxEnergy y yHat yBar : ℝ) : Prop :=
  Optimization.IsBinary y ∧
    y ≤ energy / level ∧
    (energy - level) / maxEnergy ≤ yHat ∧
    yBar = 1 - yHat

lemma isLinearStatusRelaxed_def (energy level maxEnergy y yHat yBar : ℝ) :
    IsLinearStatusRelaxed energy level maxEnergy y yHat yBar =
      (Optimization.IsBinary y ∧
        y ≤ energy / level ∧
        (energy - level) / maxEnergy ≤ yHat ∧
        yBar = 1 - yHat) := rfl

@[simp, grind =]
lemma isLinearStatusRelaxed_iff (energy level maxEnergy y yHat yBar : ℝ) :
    IsLinearStatusRelaxed energy level maxEnergy y yHat yBar ↔
      Optimization.IsBinary y ∧
        y ≤ energy / level ∧
        (energy - level) / maxEnergy ≤ yHat ∧
        yBar = 1 - yHat := Iff.rfl

/-- Full binary-variable MILP ratio linearization requiring both `y` and `yHat` to be binary. -/
def IsLinearStatusFull (energy level maxEnergy y yHat yBar : ℝ) : Prop :=
  IsLinearStatusRelaxed energy level maxEnergy y yHat yBar ∧ Optimization.IsBinary yHat

lemma isLinearStatusFull_def (energy level maxEnergy y yHat yBar : ℝ) :
    IsLinearStatusFull energy level maxEnergy y yHat yBar =
      (IsLinearStatusRelaxed energy level maxEnergy y yHat yBar ∧
        Optimization.IsBinary yHat) := rfl

@[simp, grind =]
lemma isLinearStatusFull_iff (energy level maxEnergy y yHat yBar : ℝ) :
    IsLinearStatusFull energy level maxEnergy y yHat yBar ↔
      IsLinearStatusRelaxed energy level maxEnergy y yHat yBar ∧
        Optimization.IsBinary yHat := Iff.rfl

/-- Complementary MILP ratio linearization adding `1 = y + yBar` to the relaxed ratio system. -/
def IsLinearStatusComplementary (energy level maxEnergy y yHat yBar : ℝ) : Prop :=
  IsLinearStatusRelaxed energy level maxEnergy y yHat yBar ∧ 1 = y + yBar

lemma isLinearStatusComplementary_def (energy level maxEnergy y yHat yBar : ℝ) :
    IsLinearStatusComplementary energy level maxEnergy y yHat yBar =
      (IsLinearStatusRelaxed energy level maxEnergy y yHat yBar ∧ 1 = y + yBar) := rfl

@[simp, grind =]
lemma isLinearStatusComplementary_iff (energy level maxEnergy y yHat yBar : ℝ) :
    IsLinearStatusComplementary energy level maxEnergy y yHat yBar ↔
      IsLinearStatusRelaxed energy level maxEnergy y yHat yBar ∧ 1 = y + yBar := Iff.rfl

/-- Infeasibility of `IsLinearStatusRelaxed` for negative storage energy: whenever `energy < 0`
and `0 < level`, `y ≤ energy / level < 0` contradicts `0 ≤ y`. -/
theorem not_isLinearStatusRelaxed_of_neg {energy level maxEnergy y yHat yBar : ℝ}
    (henergy : energy < 0) (hlevel : 0 < level) :
    ¬ IsLinearStatusRelaxed energy level maxEnergy y yHat yBar := by
  rintro ⟨hy, hdiv, _, _⟩
  have hy0 : 0 ≤ y := hy.nonneg
  have hneg : energy / level < 0 := div_neg_of_neg_of_pos henergy hlevel
  linarith

/-- Soundness below threshold: when `0 < level` and `energy < level`, the upper-ratio inequality
`y ≤ energy / level` with binary `y` enforces `y = 0`. -/
theorem IsLinearStatusRelaxed.eq_zero_of_lt {energy level maxEnergy y yHat yBar : ℝ}
    (hlevel : 0 < level) (hlt : energy < level)
    (h : IsLinearStatusRelaxed energy level maxEnergy y yHat yBar) :
    y = 0 := by
  have hlt1 : energy / level < 1 := (div_lt_one hlevel).mpr hlt
  exact h.1.eq_zero_of_ne_one fun hy1 ↦ by linarith [h.2.1]

/-- Relaxation gap without complementarity: for `0 < level`, `0 < maxEnergy`, `energy ≤ maxEnergy`,
and `level ≤ energy`, setting `y = 0`, `yHat = 1`, `yBar = 0` always satisfies
`IsLinearStatusFull`. -/
theorem exists_zero_isLinearStatusFull_of_le {energy level maxEnergy : ℝ}
    (hlevel : 0 < level) (hmax : 0 < maxEnergy)
    (hEmax : energy ≤ maxEnergy) (hle : level ≤ energy) :
    ∃ yHat yBar, IsLinearStatusFull energy level maxEnergy 0 yHat yBar := by
  refine ⟨1, 0, ⟨Optimization.isBinary_zero, ?_, ?_, by norm_num⟩, Optimization.isBinary_one⟩
  · exact div_nonneg (hlevel.le.trans hle) hlevel.le
  · exact (div_le_one hmax).mpr (by linarith)

/-- Above-threshold forcing of `yHat` and `yBar`: when `0 < maxEnergy` and `level < energy`,
`IsLinearStatusFull` forces `yHat = 1 ∧ yBar = 0`. -/
theorem IsLinearStatusFull.yHat_eq_one_and_yBar_eq_zero_of_gt
    {energy level maxEnergy y yHat yBar : ℝ}
    (hmax : 0 < maxEnergy) (hlt : level < energy)
    (h : IsLinearStatusFull energy level maxEnergy y yHat yBar) :
    yHat = 1 ∧ yBar = 0 := by
  have hpos : 0 < (energy - level) / maxEnergy := div_pos (sub_pos.mpr hlt) hmax
  have hyHat : yHat = 1 := h.2.eq_one_of_ne_zero fun hy0 ↦ by linarith [h.1.2.2.1]
  refine ⟨hyHat, ?_⟩
  rw [h.1.2.2.2, hyHat, sub_self]

/-- Together with `yBar = 1 - yHat`, complementarity `1 = y + yBar` forces `yHat = y`. -/
theorem IsLinearStatusComplementary.yHat_eq_y {energy level maxEnergy y yHat yBar : ℝ}
    (h : IsLinearStatusComplementary energy level maxEnergy y yHat yBar) :
    yHat = y := by
  linarith [h.1.2.2.2, h.2]

/-- Together with `yBar = 1 - yHat`, complementarity `1 = y + yBar` forces `yBar = 1 - y`. -/
theorem IsLinearStatusComplementary.yBar_eq_one_sub_y {energy level maxEnergy y yHat yBar : ℝ}
    (h : IsLinearStatusComplementary energy level maxEnergy y yHat yBar) :
    yBar = 1 - y := by
  linarith [h.2]

/-- Complementarity automatically enforces binary integrality of `yHat` from
`Optimization.IsBinary y` without an explicit integrality constraint on `yHat`. -/
theorem IsLinearStatusComplementary.isBinary_yHat {energy level maxEnergy y yHat yBar : ℝ}
    (h : IsLinearStatusComplementary energy level maxEnergy y yHat yBar) :
    Optimization.IsBinary yHat := by
  rw [h.yHat_eq_y]
  exact h.1.1

/-- Complementarity automatically enforces binary integrality of `yBar`. -/
theorem IsLinearStatusComplementary.isBinary_yBar {energy level maxEnergy y yHat yBar : ℝ}
    (h : IsLinearStatusComplementary energy level maxEnergy y yHat yBar) :
    Optimization.IsBinary yBar := by
  rw [h.yBar_eq_one_sub_y]
  exact h.1.1.one_sub

/-- Every solution of `IsLinearStatusComplementary` is automatically a solution of
`IsLinearStatusFull`. -/
theorem IsLinearStatusComplementary.toFull {energy level maxEnergy y yHat yBar : ℝ}
    (h : IsLinearStatusComplementary energy level maxEnergy y yHat yBar) :
    IsLinearStatusFull energy level maxEnergy y yHat yBar :=
  ⟨h.1, h.isBinary_yHat⟩

/-- Exact below-threshold characterization of `IsLinearStatusComplementary` when `0 ≤ energy`,
`0 < level`, `0 < maxEnergy`, and `energy < level`. -/
theorem isLinearStatusComplementary_iff_of_lt {energy level maxEnergy y yHat yBar : ℝ}
    (henergy : 0 ≤ energy) (hlevel : 0 < level) (hmax : 0 < maxEnergy) (hlt : energy < level) :
    IsLinearStatusComplementary energy level maxEnergy y yHat yBar ↔
      y = 0 ∧ yHat = 0 ∧ yBar = 1 := by
  constructor
  · intro h
    have hy0 : y = 0 := h.1.eq_zero_of_lt hlevel hlt
    have hyHat0 : yHat = 0 := by linarith [h.yHat_eq_y]
    have hyBar1 : yBar = 1 := by linarith [h.yBar_eq_one_sub_y]
    exact ⟨hy0, hyHat0, hyBar1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨Optimization.isBinary_zero, ?_, ?_, by norm_num⟩, by norm_num⟩
    · exact div_nonneg henergy hlevel.le
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) hmax.le

/-- Exact above-threshold characterization of `IsLinearStatusComplementary` when `0 < level`,
`0 < maxEnergy`, `energy ≤ maxEnergy`, and `level < energy`. -/
theorem isLinearStatusComplementary_iff_of_gt {energy level maxEnergy y yHat yBar : ℝ}
    (hlevel : 0 < level) (hmax : 0 < maxEnergy) (hEmax : energy ≤ maxEnergy)
    (hlt : level < energy) :
    IsLinearStatusComplementary energy level maxEnergy y yHat yBar ↔
      y = 1 ∧ yHat = 1 ∧ yBar = 0 := by
  constructor
  · intro h
    obtain ⟨hyHat1, hyBar0⟩ := h.toFull.yHat_eq_one_and_yBar_eq_zero_of_gt hmax hlt
    have hy1 : y = 1 := by linarith [h.yHat_eq_y]
    exact ⟨hy1, hyHat1, hyBar0⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨Optimization.isBinary_one, ?_, ?_, by norm_num⟩, by norm_num⟩
    · exact (one_le_div hlevel).mpr hlt.le
    · exact (div_le_one hmax).mpr (by linarith)

/-- Exact at-threshold characterization of `IsLinearStatusComplementary` when `0 < level` and
`energy = level`: both `(1, 1, 0)` and `(0, 0, 1)` are feasible. -/
theorem isLinearStatusComplementary_iff_of_eq {energy level maxEnergy y yHat yBar : ℝ}
    (hlevel : 0 < level) (heq : energy = level) :
    IsLinearStatusComplementary energy level maxEnergy y yHat yBar ↔
      (y = 1 ∧ yHat = 1 ∧ yBar = 0) ∨ (y = 0 ∧ yHat = 0 ∧ yBar = 1) := by
  subst heq
  constructor
  · intro h
    have hyHat : yHat = y := h.yHat_eq_y
    have hyBar : yBar = 1 - y := h.yBar_eq_one_sub_y
    rcases h.1.1 with hy0 | hy1
    · exact Or.inr ⟨hy0, by linarith, by linarith⟩
    · exact Or.inl ⟨hy1, by linarith, by linarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨⟨Optimization.isBinary_one, ?_, ?_, by norm_num⟩, by norm_num⟩
      · exact (one_le_div hlevel).mpr le_rfl
      · simp
    · refine ⟨⟨Optimization.isBinary_zero, ?_, ?_, by norm_num⟩, by norm_num⟩
      · exact (div_nonneg hlevel.le hlevel.le)
      · simp

/-- Complete three-regime characterization of `IsLinearStatusComplementary` under `0 ≤ energy`,
`energy ≤ maxEnergy`, `0 < level`, and `0 < maxEnergy`. -/
theorem isLinearStatusComplementary_iff_cases {energy level maxEnergy y yHat yBar : ℝ}
    (henergy : 0 ≤ energy) (hEmax : energy ≤ maxEnergy)
    (hlevel : 0 < level) (hmax : 0 < maxEnergy) :
    (energy < level →
      (IsLinearStatusComplementary energy level maxEnergy y yHat yBar ↔
        y = 0 ∧ yHat = 0 ∧ yBar = 1)) ∧
    (level < energy →
      (IsLinearStatusComplementary energy level maxEnergy y yHat yBar ↔
        y = 1 ∧ yHat = 1 ∧ yBar = 0)) ∧
    (energy = level →
      (IsLinearStatusComplementary energy level maxEnergy y yHat yBar ↔
        (y = 1 ∧ yHat = 1 ∧ yBar = 0) ∨ (y = 0 ∧ yHat = 0 ∧ yBar = 1))) :=
  ⟨fun hlt ↦ isLinearStatusComplementary_iff_of_lt henergy hlevel hmax hlt,
   fun hgt ↦ isLinearStatusComplementary_iff_of_gt hlevel hmax hEmax hgt,
   fun heq ↦ isLinearStatusComplementary_iff_of_eq hlevel heq⟩

/-- Unconditional agreement with `idealStatus` and `idealInvStatus` away from the threshold:
whenever `0 < level`, `0 < maxEnergy`, and `energy ≠ level`, any solution to
`IsLinearStatusComplementary` satisfies `y = idealStatus energy level`,
`yHat = idealStatus energy level`, and `yBar = idealInvStatus energy level`. -/
theorem IsLinearStatusComplementary.eq_idealStatuses_of_ne
    {energy level maxEnergy y yHat yBar : ℝ}
    (hlevel : 0 < level) (hmax : 0 < maxEnergy) (hne : energy ≠ level)
    (h : IsLinearStatusComplementary energy level maxEnergy y yHat yBar) :
    y = idealStatus energy level ∧
      yHat = idealStatus energy level ∧
      yBar = idealInvStatus energy level := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hy0 : y = 0 := h.1.eq_zero_of_lt hlevel hlt
    have hyHat0 : yHat = 0 := by linarith [h.yHat_eq_y]
    have hyBar1 : yBar = 1 := by linarith [h.yBar_eq_one_sub_y]
    rw [idealStatus_of_lt hlt, idealInvStatus_of_lt hlt]
    exact ⟨hy0, hyHat0, hyBar1⟩
  · obtain ⟨hyHat1, hyBar0⟩ := h.toFull.yHat_eq_one_and_yBar_eq_zero_of_gt hmax hgt
    have hy1 : y = 1 := by linarith [h.yHat_eq_y]
    rw [idealStatus_of_le hgt.le, idealInvStatus_of_le hgt.le]
    exact ⟨hy1, hyHat1, hyBar0⟩

/-- Unconditional agreement of `y` with `idealStatus energy level` whenever `0 < level`,
`0 < maxEnergy`, and `energy ≠ level`. -/
theorem IsLinearStatusComplementary.eq_idealStatus_of_ne
    {energy level maxEnergy y yHat yBar : ℝ}
    (hlevel : 0 < level) (hmax : 0 < maxEnergy) (hne : energy ≠ level)
    (h : IsLinearStatusComplementary energy level maxEnergy y yHat yBar) :
    y = idealStatus energy level :=
  (h.eq_idealStatuses_of_ne hlevel hmax hne).1

/-- Exact equivalence between `IsLinearStatusComplementary` and the ideal statuses away from the
threshold under `0 ≤ energy ≤ maxEnergy`, `0 < level`, `0 < maxEnergy`, and `energy ≠ level`. -/
theorem isLinearStatusComplementary_iff_eq_idealStatuses_of_ne
    {energy level maxEnergy y yHat yBar : ℝ}
    (henergy : 0 ≤ energy) (hEmax : energy ≤ maxEnergy)
    (hlevel : 0 < level) (hmax : 0 < maxEnergy) (hne : energy ≠ level) :
    IsLinearStatusComplementary energy level maxEnergy y yHat yBar ↔
      y = idealStatus energy level ∧
        yHat = idealStatus energy level ∧
        yBar = idealInvStatus energy level := by
  constructor
  · exact IsLinearStatusComplementary.eq_idealStatuses_of_ne hlevel hmax hne
  · rintro ⟨rfl, rfl, rfl⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [idealStatus_of_lt hlt, idealInvStatus_of_lt hlt,
        isLinearStatusComplementary_iff_of_lt henergy hlevel hmax hlt]
      exact ⟨rfl, rfl, rfl⟩
    · rw [idealStatus_of_le hgt.le, idealInvStatus_of_le hgt.le,
        isLinearStatusComplementary_iff_of_gt hlevel hmax hEmax hgt]
      exact ⟨rfl, rfl, rfl⟩

/-- Exact existence and uniqueness of a solution triple `(y, yHat, yBar)` to
`IsLinearStatusComplementary` whenever `0 ≤ energy ≤ maxEnergy`, `0 < level`, `0 < maxEnergy`,
and `energy ≠ level`. -/
theorem existsUnique_isLinearStatusComplementary_of_ne {energy level maxEnergy : ℝ}
    (henergy : 0 ≤ energy) (hEmax : energy ≤ maxEnergy)
    (hlevel : 0 < level) (hmax : 0 < maxEnergy) (hne : energy ≠ level) :
    ∃! p : ℝ × ℝ × ℝ, IsLinearStatusComplementary energy level maxEnergy p.1 p.2.1 p.2.2 := by
  refine ⟨(idealStatus energy level, idealStatus energy level, idealInvStatus energy level),
    (isLinearStatusComplementary_iff_eq_idealStatuses_of_ne
      henergy hEmax hlevel hmax hne).mpr ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨y, yHat, yBar⟩ hsat
  obtain ⟨hy, hyHat, hyBar⟩ :=
    (isLinearStatusComplementary_iff_eq_idealStatuses_of_ne
      henergy hEmax hlevel hmax hne).mp hsat
  exact Prod.ext hy (Prod.ext hyHat hyBar)

/-- End-to-end storage existence and uniqueness in terms of capacity coefficient `cE`, pressure
`pressure`, maximum pressure `maxPressure`, and discrete pressure level `pressures n` when
`0 < cE`, `0 ≤ pressure ≤ maxPressure`, `0 < pressures n`, `0 < maxPressure`, and
`pressure ≠ pressures n`. -/
theorem existsUnique_isLinearStatusComplementary_storageEnergy_of_ne {N : ℕ}
    {cE pressure maxPressure : ℝ} {pressures : Fin N → ℝ} {n : Fin N}
    (hcE : 0 < cE) (hp0 : 0 ≤ pressure) (hpMax : pressure ≤ maxPressure)
    (hpn : 0 < pressures n) (hmaxP : 0 < maxPressure) (hne : pressure ≠ pressures n) :
    ∃! p : ℝ × ℝ × ℝ,
      IsLinearStatusComplementary (storageEnergy cE pressure) (levelEnergy cE pressures n)
        (storageEnergy cE maxPressure) p.1 p.2.1 p.2.2 := by
  apply existsUnique_isLinearStatusComplementary_of_ne
  · exact storageEnergy_nonneg hcE.le hp0
  · exact storageEnergy_monotone hcE.le hpMax
  · exact levelEnergy_pos hcE hpn
  · exact storageEnergy_pos hcE hmaxP
  · exact fun heq ↦ hne ((storageEnergy_strictMono hcE).injective heq)

end LinearStatus

/-! ### Benchmark and sharpness witnesses -/

section Witnesses

/-- Concrete benchmark witnesses on `(maxEnergy = 10, level = 3)` across all three regimes:
below threshold (`energy = 2` uniquely `(0, 0, 1)`), above threshold (`energy = 6` uniquely
`(1, 1, 0)`), and at-threshold ambiguity (`energy = 3`, where both `(1, 1, 0)` and `(0, 0, 1)`
satisfy complementarity). -/
theorem storage_linearization_benchmark_witnesses :
    IsLinearStatusComplementary 2 3 10 0 0 1 ∧
      idealStatus 2 3 = 0 ∧
      IsLinearStatusComplementary 6 3 10 1 1 0 ∧
      idealStatus 6 3 = 1 ∧
      IsLinearStatusComplementary 3 3 10 1 1 0 ∧
      IsLinearStatusComplementary 3 3 10 0 0 1 := by
  simp only [isLinearStatusComplementary_iff, isLinearStatusRelaxed_iff,
    Optimization.isBinary_iff, idealStatus_eq_zero_iff, idealStatus_eq_one_iff]
  norm_num

/-- Sharpness witnesses showing why complementarity `1 = y + yBar` is required on top of
`IsLinearStatusFull`: on `(maxEnergy = 10, level = 3)`, `(0, 1, 0)` is full-feasible at
`energy = 6` while violating complementarity, and `(1, 0, 1)` (`y = yBar = 1`) is full-feasible
at `energy = 3` while violating complementarity. -/
theorem storage_linearization_gap_witnesses :
    (IsLinearStatusFull 6 3 10 0 1 0 ∧ ¬ IsLinearStatusComplementary 6 3 10 0 1 0) ∧
      (IsLinearStatusFull 3 3 10 1 0 1 ∧ ¬ IsLinearStatusComplementary 3 3 10 1 0 1) := by
  simp only [isLinearStatusFull_iff, isLinearStatusComplementary_iff,
    isLinearStatusRelaxed_iff, Optimization.isBinary_iff]
  norm_num

/-- Negative-energy infeasibility witness: at `energy = -1` and `level = 3`, no variables
`(y, yHat, yBar)` satisfy `IsLinearStatusRelaxed`. -/
theorem not_isLinearStatusRelaxed_neg_witness (maxEnergy y yHat yBar : ℝ) :
    ¬ IsLinearStatusRelaxed (-1) 3 maxEnergy y yHat yBar :=
  not_isLinearStatusRelaxed_of_neg (by norm_num) (by norm_num)

/-- Multi-level energy-pressure witness with `cE = 2` and `pressures i = i + 1` on `Fin 3`,
certifying strict monotonicity of `levelEnergy` and active/inactive threshold statuses at
`pressure = 5 / 2`. -/
theorem levelEnergy_and_idealStatus_witness :
    StrictMono (levelEnergy 2 (fun i : Fin 3 ↦ (i : ℝ) + 1)) ∧
      idealStatus (storageEnergy 2 (5 / 2)) (levelEnergy 2 (fun i : Fin 3 ↦ (i : ℝ) + 1) 1) = 1 ∧
      idealStatus (storageEnergy 2 (5 / 2))
        (levelEnergy 2 (fun i : Fin 3 ↦ (i : ℝ) + 1) 2) = 0 := by
  refine ⟨levelEnergy_strictMono (by norm_num) fun i j hij ↦ ?_, ?_, ?_⟩
  · have hlt : (i : ℝ) < j := Nat.cast_lt.mpr hij
    linarith
  · rw [idealStatus_eq_one_iff, levelEnergy_def, storageEnergy_def]
    norm_num
  · rw [idealStatus_eq_zero_iff, levelEnergy_def, storageEnergy_def]
    norm_num

end Witnesses

end Papers.arxiv_2211_14080
