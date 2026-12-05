module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Krebs, Howard Straubing, "Regular
   languages defined by first-order formulas without quantifier alternation", arXiv:2208.10480,
   https://arxiv.org/abs/2208.10480. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10480.Regularity
import Mathlib.Data.Fintype.Pi

/-!
# The `Π_1`-Ceiling Operator and the `Π_1` / `Σ_1` Case (Section 3)

This module formalizes Section 3 (`\label{section.pi1}`, `main.tex:135-192`) of Andreas Krebs
and Howard Straubing, *Regular languages defined by first-order formulas without quantifier
alternation* (`arXiv:2208.10480`).

## Main definitions

* `Papers.arxiv_2208_10480.ceilingFormula`: the quantifier-free formula `⌈L⌉_d`
  (`⋁_{a ∈ A^d} (a(x) ∧ R_a^L(x))`, `main.tex:141-142`).

## Main results

* `Papers.arxiv_2208_10480.le_ceiling_closeAll`: Proposition 3(1), `L ⊆ ∀ x ⌈L⌉_d`.
* `Papers.arxiv_2208_10480.eq_ceiling_closeAll_of_pi1`: Proposition 3(2), if `L` is defined by
  a `Π_1` sentence of block size `d`, then `L = ∀ x ⌈L⌉_d`.
* `Papers.arxiv_2208_10480.ceilingFormula_mono`: Proposition 3(3), monotonicity of `⌈·⌉_d`.
* `Papers.arxiv_2208_10480.ceilingFormula_usesPreds_reg` and
  `Papers.arxiv_2208_10480.isRegular_extLanguage_ceilingFormula`: Proposition 3(4), regularity
  preservation for `⌈L⌉_d`.
* `Papers.arxiv_2208_10480.proposition_ceiling_properties`: bundled statement of Proposition 3
  (`\label{proposition.ceilingproperties}`, `main.tex:145-154`).
* `Papers.arxiv_2208_10480.corollary_pi1_case`: Corollary 4 (`\label{corollary.pi1case}`,
  `main.tex:184-187`), `Π_1[𝒩] ∩ Reg = Π_1[Reg]` and `Σ_1[𝒩] ∩ Reg = Σ_1[Reg]`.
-/

public section

namespace Papers.arxiv_2208_10480

universe u

variable {A : Type u}

/-- The quantifier-free formula `⌈L⌉_d := ⋁_{a ∈ A^d} (a(x) ∧ R_a^L(x))` defined in Section 3
(`main.tex:141-142`) over a finite alphabet `A`. -/
noncomputable def ceilingFormula [Finite A] (L : Language A) (d : ℕ) : FOFormula A d := by
  classical
  let := Fintype.ofFinite A
  exact FOFormula.disj ((Finset.univ : Finset (Fin d → A)).toList.map fun a ↦
    (FOFormula.letterTuple a).and (.num (ceilingPred L a) id))

/-- `⌈L⌉_d` is always quantifier-free. -/
@[simp]
theorem isQF_ceilingFormula [Finite A] (L : Language A) (d : ℕ) :
    (ceilingFormula L d).IsQF := by
  classical
  unfold ceilingFormula
  rw [FOFormula.isQF_disj]
  intro φ hφ
  rw [List.mem_map] at hφ
  obtain ⟨a, _, rfl⟩ := hφ
  simp

/-- Satisfaction characterization of `⌈L⌉_d`. -/
theorem realize_ceilingFormula [Finite A] (L : Language A) (d : ℕ) (w : List A)
    (pos : Fin d → Fin w.length) :
    (ceilingFormula L d).Realize w pos ↔
      ∃ a : Fin d → A, (∀ j : Fin d, w[pos j] = a j) ∧ ceilingPred L a w.length pos := by
  classical
  let := Fintype.ofFinite A
  unfold ceilingFormula
  simp only [FOFormula.realize_disj, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hsat⟩
    simp only [FOFormula.realize_and, FOFormula.realize_letterTuple, FOFormula.realize_num,
      Function.comp_id] at hsat
    exact ⟨a, hsat.1, hsat.2⟩
  · rintro ⟨a, ha, hpred⟩
    refine ⟨_, ⟨a, rfl⟩, ?_⟩
    simp only [FOFormula.realize_and, FOFormula.realize_letterTuple, FOFormula.realize_num,
      Function.comp_id]
    exact ⟨ha, hpred⟩

/-- Direct witness characterization of `(ceilingFormula L d).Realize w pos`: there is a word
`v ∈ L` of the same length as `w` agreeing with `w` on all positions `pos j`. -/
theorem realize_ceilingFormula_iff [Finite A] (L : Language A) (d : ℕ) (w : List A)
    (pos : Fin d → Fin w.length) :
    (ceilingFormula L d).Realize w pos ↔
      ∃ (v : List A) (hv : v.length = w.length), v ∈ L ∧
        ∀ j : Fin d, v[(pos j).cast hv.symm] = w[pos j] := by
  rw [realize_ceilingFormula]
  constructor
  · rintro ⟨a, ha, hpred⟩
    obtain ⟨v, hv, hvL, hva⟩ := ceilingPred_iff.mp hpred
    exact ⟨v, hv, hvL, fun j ↦ (hva j).trans (ha j).symm⟩
  · rintro ⟨v, hv, hvL, hvw⟩
    exact ⟨fun j ↦ w[pos j], fun _ ↦ rfl, ceilingPred_iff.mpr ⟨v, hv, hvL, hvw⟩⟩

/-- Proposition 3(1) (`main.tex:148`): `L ⊆ ∀ x ⌈L⌉_d`. -/
theorem le_ceiling_closeAll [Finite A] (L : Language A) (d : ℕ) :
    L ≤ (ceilingFormula L d).closeAll.language := by
  intro w hw
  refine (FOFormula.mem_language_closeAll (ceilingFormula L d) w).mpr fun pos ↦ ?_
  rw [realize_ceilingFormula_iff]
  exact ⟨w, rfl, hw, fun _ ↦ rfl⟩

/-- Proposition 3(2) (`main.tex:149`): if `L` is defined by a `Π_1` sentence `∀ x φ` with block
size `d`, then `L = ∀ x ⌈L⌉_d`. -/
theorem eq_ceiling_closeAll_of_pi1 [Finite A] {d : ℕ} {φ : FOFormula A d} (hφ : φ.IsQF)
    {L : Language A} (hL : L = φ.closeAll.language) :
    L = (ceilingFormula L d).closeAll.language := by
  refine le_antisymm (le_ceiling_closeAll L d) fun w hw ↦ ?_
  have hw' : ∀ pos : Fin d → Fin w.length, (ceilingFormula L d).Realize w pos :=
    (FOFormula.mem_language_closeAll (ceilingFormula L d) w).mp hw
  rw [hL]
  refine (FOFormula.mem_language_closeAll φ w).mpr fun pos ↦ ?_
  obtain ⟨v, hv, hvL, hvw⟩ := (realize_ceilingFormula_iff L d w pos).mp (hw' pos)
  rw [hL] at hvL
  have hv' : ∀ pos' : Fin d → Fin v.length, φ.Realize v pos' :=
    (FOFormula.mem_language_closeAll φ v).mp hvL
  exact (hφ.realize_congr hv pos hvw).mp (hv' (fun j ↦ (pos j).cast hv.symm))

/-- Proposition 3(3) (`main.tex:150`) at the formula level: if `L₁ ⊆ L₂`, then
`⌈L₁⌉_d ⊆ ⌈L₂⌉_d` (as sets of valid `d`-structures). -/
theorem ceilingFormula_mono [Finite A] {L₁ L₂ : Language A} (hL : L₁ ≤ L₂) (d : ℕ) :
    (ceilingFormula L₁ d).extLanguage ≤ (ceilingFormula L₂ d).extLanguage := by
  intro u hu
  obtain ⟨pos, hpos, hsat⟩ := FOFormula.mem_extLanguage_iff.mp hu
  refine FOFormula.mem_extLanguage_iff.mpr ⟨pos, hpos, ?_⟩
  obtain ⟨a, ha, hpred⟩ := (realize_ceilingFormula L₁ d _ _).mp hsat
  exact (realize_ceilingFormula L₂ d _ _).mpr ⟨a, ha, ceilingPred_mono hL a hpred⟩

/-- Monotonicity of the universally closed `Π_1`-ceiling `∀ x ⌈L⌉_d`. -/
theorem ceiling_closeAll_mono [Finite A] {L₁ L₂ : Language A} (hL : L₁ ≤ L₂) (d : ℕ) :
    (ceilingFormula L₁ d).closeAll.language ≤ (ceilingFormula L₂ d).closeAll.language := by
  intro w hw
  have hw' : ∀ pos : Fin d → Fin w.length, (ceilingFormula L₁ d).Realize w pos :=
    (FOFormula.mem_language_closeAll (ceilingFormula L₁ d) w).mp hw
  refine (FOFormula.mem_language_closeAll (ceilingFormula L₂ d) w).mpr fun pos ↦ ?_
  obtain ⟨a, ha, hpred⟩ := (realize_ceilingFormula L₁ d w pos).mp (hw' pos)
  exact (realize_ceilingFormula L₂ d w pos).mpr ⟨a, ha, ceilingPred_mono hL a hpred⟩

/-- Proposition 3(4) (`main.tex:151`): if `L` is regular, then `⌈L⌉_d` uses only regular
numerical predicates. -/
theorem ceilingFormula_usesPreds_reg [Finite A] {L : Language A} (hL : L.IsRegular) (d : ℕ) :
    (ceilingFormula L d).UsesPreds (regNumPreds A) := by
  classical
  unfold ceilingFormula
  rw [FOFormula.usesPreds_disj]
  intro φ hφ
  rw [List.mem_map] at hφ
  obtain ⟨a, _, rfl⟩ := hφ
  simp only [FOFormula.usesPreds_and, FOFormula.usesPreds_letterTuple, FOFormula.usesPreds_num,
    mem_regNumPreds, true_and]
  exact isRegular_ceilingPred hL a

/-- Corollary of Proposition 3(4) (`main.tex:181`): if `L` is regular, the extended language of
`⌈L⌉_d` over `A × Finset (Fin d)` is regular. -/
theorem isRegular_extLanguage_ceilingFormula [Finite A] {L : Language A} (hL : L.IsRegular)
    (d : ℕ) :
    (ceilingFormula L d).extLanguage.IsRegular :=
  (ceilingFormula L d).isRegular_extLanguage (ceilingFormula_usesPreds_reg hL d)

/-- **Proposition 3** (`\label{proposition.ceilingproperties}`, `main.tex:145-154`): all four
basic properties of the `Π_1`-ceiling operator `⌈L⌉_d`. -/
theorem proposition_ceiling_properties [Finite A] (d : ℕ) :
    (∀ L : Language A, L ≤ (ceilingFormula L d).closeAll.language) ∧
    (∀ (L : Language A) (φ : FOFormula A d),
      φ.IsQF → L = φ.closeAll.language → L = (ceilingFormula L d).closeAll.language) ∧
    (∀ L₁ L₂ : Language A, L₁ ≤ L₂ →
      (ceilingFormula L₁ d).extLanguage ≤ (ceilingFormula L₂ d).extLanguage) ∧
    (∀ L : Language A, L.IsRegular → (ceilingFormula L d).UsesPreds (regNumPreds A)) :=
  ⟨fun L ↦ le_ceiling_closeAll L d,
   fun _ _ hφ hL ↦ eq_ceiling_closeAll_of_pi1 hφ hL,
   fun _ _ hL ↦ ceilingFormula_mono hL d,
   fun _ hL ↦ ceilingFormula_usesPreds_reg hL d⟩

/-- First part of Corollary 4 (`main.tex:185`): `Π_1[𝒩] ∩ Reg = Π_1[Reg]`. -/
theorem pi1_inter_reg_eq [Finite A] :
    PiLang A allNumPreds 1 ∩ {L | L.IsRegular} = PiLang A (regNumPreds A) 1 := by
  refine Set.Subset.antisymm ?_ (piLang_reg_subset A 1)
  rintro L ⟨hPi, hReg⟩
  obtain ⟨d, φ, hφ, _, hL⟩ := mem_piLang_one.mp hPi
  rw [mem_piLang_one]
  exact ⟨d, ceilingFormula L d, isQF_ceilingFormula L d, ceilingFormula_usesPreds_reg hReg d,
    eq_ceiling_closeAll_of_pi1 hφ hL⟩

/-- Second part of Corollary 4 (`main.tex:186`): `Σ_1[𝒩] ∩ Reg = Σ_1[Reg]`. -/
theorem sigma1_inter_reg_eq [Finite A] :
    SigmaLang A allNumPreds 1 ∩ {L | L.IsRegular} = SigmaLang A (regNumPreds A) 1 := by
  ext L
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_sigmaLang_iff_compl_mem_piLang le_rfl]
  have hreg : L.IsRegular ↔ Lᶜ.IsRegular := Language.IsRegular_compl.symm
  rw [hreg]
  exact Set.ext_iff.mp (pi1_inter_reg_eq (A := A)) Lᶜ

/-- **Corollary 4** (`\label{corollary.pi1case}`, `main.tex:184-187`):
`Π_1[𝒩] ∩ Reg = Π_1[Reg]` and `Σ_1[𝒩] ∩ Reg = Σ_1[Reg]`. -/
theorem corollary_pi1_case [Finite A] :
    (PiLang A allNumPreds 1 ∩ {L | L.IsRegular} = PiLang A (regNumPreds A) 1) ∧
    (SigmaLang A allNumPreds 1 ∩ {L | L.IsRegular} = SigmaLang A (regNumPreds A) 1) :=
  ⟨pi1_inter_reg_eq, sigma1_inter_reg_eq⟩

end Papers.arxiv_2208_10480
