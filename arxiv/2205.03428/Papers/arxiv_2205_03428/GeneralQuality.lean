module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v1), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.CompositeAxion
public import Papers.arxiv_2205_03428.GeneralFlavor

/-!
# General `ν ≥ 3` Composite Axion Quality Protection and Table 3 Models

Formalizes the remainder of Section 5.2 (`\label{eq:n3si}`–`\label{eq:clm2}`, lines 683–761) of
Podo and Revello (`arXiv:2205.03428v1`), under standard Lean axioms:

1. **Universal single-insertion system & corrected Bézout parametrization**
   (`\label{eq:general_system_kappa}`, `\label{eq:gs1}`–`\label{eq:gs2}`):
   `generalOperatorJ_eq_det_comb`, `generalOperatorJ_eq_zero_iff`, `generalPQBezoutKappa`,
   `general_pq_bezout_sound`, and `general_pq_bezout_complete`.
2. **Generic local operators & corrected reduced neutrality** (`\label{eq:ng}`–`\label{eq:kep}`):
   `IsGenericOperatorNeutral`, `genericOperatorDim`, `generalRaw_generic_neutral_iff`, and
   `generalSol_generic_neutral_iff` with the missing `D_{ν-1, ν}` factor restored.
3. **Constructive maximal-quality existence** (`\label{eq:clm1}`–`\label{eq:clm2}`):
   `geomDomSeq`, `descending_domination_vanish`, `exists_max_quality_charge_assignment`, and
   `exists_max_quality_with_single_insertion_bound` for every `ν ≥ 3`.
4. **Concrete Table 3 models & dimension-18 headline theorem**:
   `table3_concrete_chiral_multiplets` covering all 7 models of Table 3 with genuine `𝔰𝔲(3)` /
   `𝔰𝔲(5)` unitary representations, and `su5_1_10_15_exists_quality_18` realizing quality
   protection up to dimension 18 for `SU(5)_GUT` `(1, 10, 15)`.

## Source correspondence

- `integers.tex`, Section 5.2 (lines 683–761):
  `\label{eq:n3si}`, and Table 3.

## Formalization Notes

- Section 5.2, eqs. (710)–(725) (`\label{eq:gs1}`–`\label{eq:gs2}`): uses `D_{ν-1, ν}` in place
  of printed `D_{ν, ν-1}` (except in the symmetric gcd `E_ν`).
- Section 5.2, eq. (744): includes the missing factor `D_{ν-1, ν}` on
  `d_ν ∑_{i=1}^ν ε_i ℓ_i` (see `Papers/arxiv_2205_03428/README.md`, `## Formalization Notes`).
- Minor typos: eqs. (701)–(705) print `k_i` for `κ_i`; line 758 prints `d_ν ∑ ε_i ℓ_i` without
  `D_{ν-1, ν}`.
-/

public section

namespace Papers.arxiv_2205_03428

open scoped BigOperators

private abbrev finCastQ {ν : ℕ} (i : Fin (ν - 1)) : Fin ν := ⟨i.1, by omega⟩
private abbrev finCast2Q {ν : ℕ} (i : Fin (ν - 2)) : Fin ν := ⟨i.1, by omega⟩
private abbrev finCast12Q {ν : ℕ} (i : Fin (ν - 2)) : Fin (ν - 1) := ⟨i.1, by omega⟩
private abbrev finLastQ {ν : ℕ} (hν : 0 < ν) : Fin ν := ⟨ν - 1, by omega⟩
private abbrev finPenultQ {ν : ℕ} (hν : 0 < ν) : Fin ν := ⟨ν - 2, by omega⟩
private abbrev finLastSubQ {ν : ℕ} (hν : 2 ≤ ν) : Fin (ν - 1) := ⟨ν - 2, by omega⟩

private lemma sum_fin_split_lastQ {ν : ℕ} (hν : 0 < ν) (f : Fin ν → ℤ) :
    (∑ i : Fin ν, f i) = (∑ i : Fin (ν - 1), f (finCastQ i)) + f (finLastQ hν) := by
  rcases Nat.exists_eq_succ_of_ne_zero hν.ne' with ⟨m, rfl⟩; rw [Fin.sum_univ_castSucc]; rfl

private lemma sum_fin_sub_split_lastQ {ν : ℕ} (hν : 2 ≤ ν) (f : Fin (ν - 1) → ℤ) :
    (∑ i : Fin (ν - 1), f i) =
      (∑ i : Fin (ν - 2), f (finCast12Q i)) + f (finLastSubQ hν) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hν; have hν_eq : ν = m + 2 := by omega
  subst hν_eq; exact Fin.sum_univ_castSucc f

private lemma sum_fin_eq_init_add_at {ν r : ℕ} (hr : r < ν) (f : Fin ν → ℤ)
    (hzero : ∀ j : Fin ν, r < j.1 → f j = 0) :
    (∑ j : Fin ν, f j) = (∑ j : Fin r, f ⟨j.1, by omega⟩) + f ⟨r, hr⟩ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp only [Fin.sum_univ_zero, zero_add]
    exact Finset.sum_eq_single ⟨0, hr⟩
      (fun j _ hj ↦ hzero j (Nat.pos_of_ne_zero (fun h0 ↦ hj (Fin.ext h0))))
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
  · have hsub : (∑ j : Fin ν, f j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin ν ↦ j.1 ≤ r), f j := by
      refine (Finset.sum_subset
        (Finset.filter_subset (fun j : Fin ν ↦ j.1 ≤ r) Finset.univ) fun j _ hj ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      exact hzero j hj
    rw [hsub, ← Finset.add_sum_erase (Finset.univ.filter fun j : Fin ν ↦ j.1 ≤ r) f
        (a := (⟨r, hr⟩ : Fin ν)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩),
      add_comm (f ⟨r, hr⟩)]
    congr 1
    refine (Finset.sum_nbij' (fun j : Fin r ↦ (⟨j.1, by omega⟩ : Fin ν))
      (fun j : Fin ν ↦ if hj : j.1 < r then ⟨j.1, hj⟩ else ⟨0, hr0⟩)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp only; omega),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ by simp [j.2])
      (fun j hj ↦ by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hne : j.1 ≠ r := Fin.val_ne_of_ne hj.1
        have hlt : j.1 < r := by omega
        simp [hlt])
      (fun _ _ ↦ rfl)).symm

/-! ### 1. Universal single-insertion system and corrected Bézout parametrization -/

section UniversalSingleInsertion

/-- Determinant identity (`\label{eq:general_system_kappa}`, eqs. (699)–(706)):
`J_i(κ) = d_ν (κ_i D_{ν-1, ν} + κ_{ν-1} D_{ν, i} + κ_ν D_{i, ν-1})`. -/
theorem generalOperatorJ_eq_det_comb {ν : ℕ} (d T : Fin ν → ℤ) (hν2 : 2 ≤ ν)
    (κ : Fin ν → ℤ) (i : Fin (ν - 2)) :
    let hν : 0 < ν := by omega
    generalOperatorJ d T hν κ i = d ⟨ν - 1, by omega⟩ *
      (κ ⟨i.1, by omega⟩ * dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) +
        κ ⟨ν - 2, by omega⟩ * dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
          (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩) +
        κ ⟨ν - 1, by omega⟩ * dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
          (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)) := by
  intro hν
  rw [generalOperatorJ_apply]
  have hcyc := dynkinDet_cyclic (d ⟨i.1, by omega⟩) (d ⟨ν - 2, by omega⟩) (d ⟨ν - 1, by omega⟩)
    (T ⟨i.1, by omega⟩) (T ⟨ν - 2, by omega⟩) (T ⟨ν - 1, by omega⟩)
  simp only [dynkinDet_apply] at hcyc ⊢
  linear_combination κ ⟨ν - 1, by omega⟩ * hcyc

/-- Equivalence `J_i(κ) = 0 ↔ κ_i D_{ν-1, ν} + κ_{ν-1} D_{ν, i} + κ_ν D_{i, ν-1} = 0` when
`d_ν ≠ 0`. -/
theorem generalOperatorJ_eq_zero_iff {ν : ℕ} (d T : Fin ν → ℤ) (hν2 : 2 ≤ ν)
    (hd_last : d ⟨ν - 1, by omega⟩ ≠ 0) (κ : Fin ν → ℤ) (i : Fin (ν - 2)) :
    generalOperatorJ d T (by omega) κ i = 0 ↔
      κ ⟨i.1, by omega⟩ * dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) +
        κ ⟨ν - 2, by omega⟩ * dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
          (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩) +
        κ ⟨ν - 1, by omega⟩ * dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
          (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩) = 0 := by
  rw [generalOperatorJ_eq_det_comb d T hν2 κ i, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hd_last, fun h ↦ Or.inr h⟩

/-- Corrected Bézout parametrization (`\label{eq:gs1}`–`\label{eq:gs2}`, lines 710–725) of
`\label{eq:general_system_kappa}` using `D_{ν-1, ν}` in place of printed `D_{ν, ν-1}`:
- `κ_i = D_{ν, i} D_{1, ν-1} (y₀ h₁ - D_{ν-1, ν} h₂) - D_{i, ν-1} E_ν h₁` (`0 ≤ i < ν - 2`),
- `κ_{ν-1} = -D_{ν-1, ν} D_{1, ν-1} (y₀ h₁ - D_{ν-1, ν} h₂)`,
- `κ_ν = D_{ν-1, ν} E_ν h₁`, where `E_ν = gcd(D_{ν-1, ν}, D_{ν, 1})`. -/
def generalPQBezoutKappa {ν : ℕ} (d T : Fin ν → ℤ) (hν3 : 3 ≤ ν)
    (y₀ h₁ h₂ : ℤ) (i : Fin ν) : ℤ :=
  let pen := ⟨ν - 2, by omega⟩
  let last := ⟨ν - 1, by omega⟩
  let fst := ⟨0, by omega⟩
  let Dpen := dynkinDet (d pen) (T pen) (d last) (T last)
  let D1pen := dynkinDet (d fst) (T fst) (d pen) (T pen)
  let Dlast1 := dynkinDet (d last) (T last) (d fst) (T fst)
  let E := (Int.gcd Dpen Dlast1 : ℤ)
  if i.1 = ν - 2 then
    -Dpen * D1pen * (y₀ * h₁ - Dpen * h₂)
  else if i.1 = ν - 1 then
    Dpen * E * h₁
  else
    dynkinDet (d last) (T last) (d i) (T i) * D1pen * (y₀ * h₁ - Dpen * h₂) -
      dynkinDet (d i) (T i) (d pen) (T pen) * E * h₁

@[simp, grind =]
theorem generalPQBezoutKappa_apply {ν : ℕ} (d T : Fin ν → ℤ) (hν3 : 3 ≤ ν)
    (y₀ h₁ h₂ : ℤ) (i : Fin ν) :
    generalPQBezoutKappa d T hν3 y₀ h₁ h₂ i =
      let pen := ⟨ν - 2, by omega⟩
      let last := ⟨ν - 1, by omega⟩
      let fst := ⟨0, by omega⟩
      let Dpen := dynkinDet (d pen) (T pen) (d last) (T last)
      let D1pen := dynkinDet (d fst) (T fst) (d pen) (T pen)
      let Dlast1 := dynkinDet (d last) (T last) (d fst) (T fst)
      let E := (Int.gcd Dpen Dlast1 : ℤ)
      if i.1 = ν - 2 then
        -Dpen * D1pen * (y₀ * h₁ - Dpen * h₂)
      else if i.1 = ν - 1 then
        Dpen * E * h₁
      else
        dynkinDet (d last) (T last) (d i) (T i) * D1pen * (y₀ * h₁ - Dpen * h₂) -
          dynkinDet (d i) (T i) (d pen) (T pen) * E * h₁ := by
  rw [generalPQBezoutKappa]

/-- Compatibility with `\label{eq:gs1}` at `i = 0` (`κ₁`): when `D_{ν-1, ν} x₀ + D_{ν, 1} y₀ = E_ν`,
`generalPQBezoutKappa ... 0 = D_{ν-1, ν} * (-D_{1, ν-1} * (x₀ * h₁ + D_{ν, 1} * h₂))`. -/
theorem generalPQBezoutKappa_zero_eq {ν : ℕ} (d T : Fin ν → ℤ) (hν3 : 3 ≤ ν)
    {x₀ y₀ : ℤ} (hbez :
      dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) * x₀ +
        dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
          (d ⟨0, by omega⟩) (T ⟨0, by omega⟩) * y₀ =
      (Int.gcd
        (dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩))
        (dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
          (d ⟨0, by omega⟩) (T ⟨0, by omega⟩)) : ℤ))
    (h₁ h₂ : ℤ) :
    generalPQBezoutKappa d T hν3 y₀ h₁ h₂ ⟨0, by omega⟩ =
      dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) *
        (-dynkinDet (d ⟨0, by omega⟩) (T ⟨0, by omega⟩)
            (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩) *
          (x₀ * h₁ + dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
            (d ⟨0, by omega⟩) (T ⟨0, by omega⟩) * h₂)) := by
  rw [generalPQBezoutKappa_apply]
  split_ifs with h1 h2
  · exfalso; dsimp only at h1; omega
  · exfalso; dsimp only at h2; omega
  · linear_combination dynkinDet (d ⟨0, by omega⟩) (T ⟨0, by omega⟩)
        (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩) * h₁ * hbez

/-- Soundness of `generalPQBezoutKappa` (`\label{eq:gs1}`–`\label{eq:gs2}`): it satisfies every
equation of `\label{eq:general_system_kappa}` identically for all `y₀, h₁, h₂ : ℤ`. -/
theorem general_pq_bezout_sound {ν : ℕ} (d T : Fin ν → ℤ) (hν3 : 3 ≤ ν)
    (y₀ h₁ h₂ : ℤ) (i : Fin (ν - 2)) :
    let κ := generalPQBezoutKappa d T hν3 y₀ h₁ h₂
    κ ⟨i.1, by omega⟩ * dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
        (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) +
      κ ⟨ν - 2, by omega⟩ * dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
        (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩) +
      κ ⟨ν - 1, by omega⟩ * dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
        (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩) = 0 := by
  intro κ
  dsimp only [κ]
  rw [generalPQBezoutKappa_apply, generalPQBezoutKappa_apply, generalPQBezoutKappa_apply]
  have hi₁ : (⟨i.1, by omega⟩ : Fin ν).1 ≠ ν - 2 := by dsimp only; omega
  have hi₂ : (⟨i.1, by omega⟩ : Fin ν).1 ≠ ν - 1 := by dsimp only; omega
  have hp1 : (⟨ν - 1, by omega⟩ : Fin ν).1 ≠ ν - 2 := by dsimp only; omega
  simp only [hi₁, hi₂, hp1, ↓reduceIte]
  ring

/-- Projective completeness of `generalPQBezoutKappa` (`\label{eq:gs1}`–`\label{eq:gs2}`): every
solution `κ` to `\label{eq:general_system_kappa}` satisfies
`D_{ν-1, ν} E_ν D_{1, ν-1} κ_i = generalPQBezoutKappa ... i` for all `i : Fin ν` when
`h₁ = D_{1, ν-1} κ_ν` and `h₂ = x₀ κ_{ν-1} - y₀ κ_1`. -/
theorem general_pq_bezout_complete {ν : ℕ} (d T κ : Fin ν → ℤ) (hν3 : 3 ≤ ν) {x₀ y₀ : ℤ}
    (hbez :
      dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) * x₀ +
        dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
          (d ⟨0, by omega⟩) (T ⟨0, by omega⟩) * y₀ =
      (Int.gcd
        (dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩))
        (dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
          (d ⟨0, by omega⟩) (T ⟨0, by omega⟩)) : ℤ))
    (hsys : ∀ i : Fin (ν - 2),
      κ ⟨i.1, by omega⟩ * dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
          (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) +
        κ ⟨ν - 2, by omega⟩ * dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
          (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩) +
        κ ⟨ν - 1, by omega⟩ * dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
          (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩) = 0) :
    let Dpen := dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
    let D1pen := dynkinDet (d ⟨0, by omega⟩) (T ⟨0, by omega⟩)
      (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
    let Dlast1 := dynkinDet (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
      (d ⟨0, by omega⟩) (T ⟨0, by omega⟩)
    let E := (Int.gcd Dpen Dlast1 : ℤ)
    let h₁ := D1pen * κ ⟨ν - 1, by omega⟩
    let h₂ := x₀ * κ ⟨ν - 2, by omega⟩ - y₀ * κ ⟨0, by omega⟩
    ∀ i : Fin ν, Dpen * E * D1pen * κ i = generalPQBezoutKappa d T hν3 y₀ h₁ h₂ i := by
  intro Dpen D1pen Dlast1 E h₁ h₂ i
  have h0 := hsys ⟨0, by omega⟩
  rw [generalPQBezoutKappa_apply]
  by_cases hi2 : i.1 = ν - 2
  · have hi_eq : i = ⟨ν - 2, by omega⟩ := Fin.ext hi2
    rw [hi_eq]
    simp only [↓reduceIte]
    dsimp only [h₁, h₂]
    linear_combination -Dpen * D1pen * κ ⟨ν - 2, by omega⟩ * hbez + Dpen * D1pen * y₀ * h0
  · by_cases hi1 : i.1 = ν - 1
    · have hi_eq : i = ⟨ν - 1, by omega⟩ := Fin.ext hi1
      have hne : (⟨ν - 1, by omega⟩ : Fin ν).1 ≠ ν - 2 := by dsimp only; omega
      rw [hi_eq]
      simp only [hne, ↓reduceIte]
      dsimp only [h₁]
      ring
    · have hi_lt : i.1 < ν - 2 := by omega
      have hsi := hsys ⟨i.1, hi_lt⟩
      simp only [hi2, hi1, ↓reduceIte]
      dsimp only [h₁, h₂]
      linear_combination
        D1pen * κ ⟨ν - 2, by omega⟩ * dynkinDet (d ⟨ν - 1, by omega⟩)
          (T ⟨ν - 1, by omega⟩) (d i) (T i) * hbez -
        D1pen * y₀ * dynkinDet (d ⟨ν - 1, by omega⟩)
          (T ⟨ν - 1, by omega⟩) (d i) (T i) * h0 +
        E * D1pen * hsi

end UniversalSingleInsertion

/-! ### 2. Generic local operators and corrected reduced neutrality
(`\label{eq:ng}`–`\label{eq:kep}`) -/

section GenericOperators

/-- `G × U(1)` gauge neutrality (`\label{eq:ng}`, eq. (736)) of a generic scalar fermion operator
`𝒪_ε = ∏_{i=1}^ν ψ_i^{κ_i + ε_i} χ_i^{κ_i}`: `∑_{i=1}^ν ε_i = 0` (`G`-singlet for arbitrary `G`)
and `∑_{i=1}^ν (κ_i (p_i + q_i) + ε_i p_i) = 0` (`U(1)` neutrality). -/
def IsGenericOperatorNeutral {ν : ℕ} (p q κ ε : Fin ν → ℤ) : Prop :=
  (∑ i : Fin ν, ε i = 0) ∧ (∑ i : Fin ν, (κ i * (p i + q i) + ε i * p i) = 0)

@[simp, grind =]
theorem isGenericOperatorNeutral_iff {ν : ℕ} (p q κ ε : Fin ν → ℤ) :
    IsGenericOperatorNeutral p q κ ε ↔
      (∑ i : Fin ν, ε i = 0) ∧ (∑ i : Fin ν, (κ i * (p i + q i) + ε i * p i) = 0) := by
  rw [IsGenericOperatorNeutral]

/-- Twice the scaling dimension `2 Δ(𝒪_ε) = 3 (∑ |κ_i| + ∑ |κ_i + ε_i|)` (eq. (740)). -/
def twiceGenericOperatorDim {ν : ℕ} (κ ε : Fin ν → ℤ) : ℤ :=
  3 * (∑ i : Fin ν, |κ i| + ∑ i : Fin ν, |κ i + ε i|)

@[simp, grind =]
theorem twiceGenericOperatorDim_apply {ν : ℕ} (κ ε : Fin ν → ℤ) :
    twiceGenericOperatorDim κ ε = 3 * (∑ i : Fin ν, |κ i| + ∑ i : Fin ν, |κ i + ε i|) := by
  rw [twiceGenericOperatorDim]

/-- Evenness `2 ∣ 3 (∑ |κ_i| + ∑ |κ_i + ε_i|)` whenever `∑ ε_i = 0`. -/
theorem two_dvd_twiceGenericOperatorDim {ν : ℕ} {κ ε : Fin ν → ℤ}
    (hε : ∑ i : Fin ν, ε i = 0) :
    2 ∣ twiceGenericOperatorDim κ ε := by
  rw [twiceGenericOperatorDim_apply]
  refine dvd_mul_of_dvd_right ?_ 3
  have hmod : ∀ x : ℤ, x % 2 = |x| % 2 := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]; omega
  rw [Int.dvd_iff_emod_eq_zero]
  have hterm : ∀ i : Fin ν, 2 ∣ (|κ i| + |κ i + ε i| - ε i) := fun i ↦ by
    have h1 := hmod (κ i); have h2 := hmod (κ i + ε i); omega
  have hsum : 2 ∣ ∑ i : Fin ν, (|κ i| + |κ i + ε i| - ε i) :=
    Finset.dvd_sum fun i _ ↦ hterm i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hε, sub_zero] at hsum
  exact Int.emod_eq_zero_of_dvd hsum

/-- Integer classical scaling dimension `Δ(𝒪_ε) = (3/2)(∑ |κ_i| + ∑ |κ_i + ε_i|)` (eq. (740)). -/
def genericOperatorDim {ν : ℕ} (κ ε : Fin ν → ℤ) : ℤ :=
  twiceGenericOperatorDim κ ε / 2

@[simp, grind =]
theorem genericOperatorDim_apply {ν : ℕ} (κ ε : Fin ν → ℤ) :
    genericOperatorDim κ ε = twiceGenericOperatorDim κ ε / 2 := by rw [genericOperatorDim]

/-- Exact doubling identity `2 * genericOperatorDim κ ε = twiceGenericOperatorDim κ ε` whenever
`∑ ε_i = 0`. -/
theorem two_mul_genericOperatorDim {ν : ℕ} {κ ε : Fin ν → ℤ} (hε : ∑ i : Fin ν, ε i = 0) :
    2 * genericOperatorDim κ ε = twiceGenericOperatorDim κ ε := by
  rw [genericOperatorDim_apply]
  exact Int.mul_ediv_cancel' (two_dvd_twiceGenericOperatorDim hε)

/-- Specialization to single-insertion operators `ε = 0`:
`genericOperatorDim κ 0 = singleInsertionDim κ`. -/
theorem genericOperatorDim_zero_eps {ν : ℕ} (κ : Fin ν → ℤ) :
    genericOperatorDim κ 0 = singleInsertionDim κ := by
  have h0 : ∑ i : Fin ν, (0 : Fin ν → ℤ) i = 0 := by simp
  have h := two_mul_genericOperatorDim (κ := κ) h0
  rw [twiceGenericOperatorDim_apply] at h
  rw [singleInsertionDim_apply]
  simp only [Pi.zero_apply, add_zero] at h
  omega

private lemma generalRaw_sum_linQ {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    (∀ i : Fin (ν - 1),
      generalRawP d hν l m (finCastQ i) + generalRawQ d hν l m (finCastQ i) =
        -generalCubicA₁ d hν l m * (l (finCastQ i) + m i)) ∧
    generalRawP d hν l m (finLastQ hν) + generalRawQ d hν l m (finLastQ hν) =
      (generalCubicA₁ d hν l m / d (finLastQ hν)) *
        (∑ i : Fin (ν - 1), d (finCastQ i) * (l (finCastQ i) + m i)) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [generalRawP_apply, generalRawQ_apply]
    split_ifs with h
    · ring
    · exact absurd i.2 h
  · have hdiv : d (finLastQ hν) * (generalCubicA₁ d hν l m / d (finLastQ hν)) =
        generalCubicA₁ d hν l m :=
      Int.mul_ediv_cancel' (d_last_dvd_generalCubicA₁ d hν l m)
    rw [generalRawP_apply, generalRawQ_apply]
    split_ifs with h
    · exact absurd h (lt_irrefl _)
    · set S₁ := ∑ j : Fin (ν - 1), d (finCastQ j) * (l (finCastQ j) + m j)
      calc
        generalCubicA₂ d hν l m - generalCubicA₁ d hν l m * l (finLastQ hν) +
            (-generalCubicA₂ d hν l m +
              generalCubicA₁ d hν l m / d (finLastQ hν) *
                (S₁ + d (finLastQ hν) * l (finLastQ hν))) =
          generalCubicA₁ d hν l m / d (finLastQ hν) * S₁ +
            (d (finLastQ hν) * (generalCubicA₁ d hν l m / d (finLastQ hν)) -
              generalCubicA₁ d hν l m) * l (finLastQ hν) := by ring
        _ = _ := by rw [hdiv, sub_self, zero_mul, add_zero]

private lemma generic_elim_identity {ν : ℕ} (d T l : Fin ν → ℤ) (hν2 : 2 ≤ ν)
    (m : Fin (ν - 1) → ℤ)
    (hDynkin : ∑ i : Fin (ν - 1), dynkinDet (d (finCastQ i)) (T (finCastQ i))
      (d (finLastQ (by omega))) (T (finLastQ (by omega))) * (l (finCastQ i) + m i) = 0)
    (κ ε : Fin ν → ℤ) (hε : ∑ i : Fin ν, ε i = 0) :
    let hν : 0 < ν := by omega
    let Dpen := dynkinDet (d (finPenultQ hν)) (T (finPenultQ hν))
      (d (finLastQ hν)) (T (finLastQ hν))
    Dpen * d (finLastQ hν) *
      (∑ i : Fin ν, (κ i * (generalRawP d hν l m i + generalRawQ d hν l m i) +
        ε i * generalRawP d hν l m i)) =
    -generalCubicA₁ d hν l m *
      ((∑ i : Fin (ν - 2), (l (finCast2Q i) + m (finCast12Q i)) *
          generalOperatorJ d T hν κ i) +
        Dpen * d (finLastQ hν) * (∑ i : Fin ν, ε i * l i)) := by
  intro hν Dpen
  set A₁ := generalCubicA₁ d hν l m
  set A₂ := generalCubicA₂ d hν l m
  rcases generalRaw_sum_linQ d hν l m with ⟨hsum_i, hsum_last⟩
  have heps : (∑ i : Fin ν, ε i * generalRawP d hν l m i) =
      -A₁ * (∑ i : Fin ν, ε i * l i) := by
    have hsplit : (∑ i : Fin ν, ε i * generalRawP d hν l m i) =
        A₂ * (∑ i : Fin ν, ε i) - A₁ * (∑ i : Fin ν, ε i * l i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [generalRawP_apply]; dsimp only [A₁, A₂]; ring
    rw [hsplit, hε, mul_zero, zero_sub, neg_mul]
  have hdiv : d (finLastQ hν) * (A₁ / d (finLastQ hν)) = A₁ :=
    Int.mul_ediv_cancel' (d_last_dvd_generalCubicA₁ d hν l m)
  have hsingle : d (finLastQ hν) *
      (∑ i : Fin ν, κ i * (generalRawP d hν l m i + generalRawQ d hν l m i)) =
      -A₁ * (∑ i : Fin (ν - 1), (l (finCastQ i) + m i) *
        (κ (finCastQ i) * d (finLastQ hν) - d (finCastQ i) * κ (finLastQ hν))) := by
    rw [sum_fin_split_lastQ hν, mul_add]
    have hfront : d (finLastQ hν) * (∑ i : Fin (ν - 1),
        κ (finCastQ i) * (generalRawP d hν l m (finCastQ i) +
          generalRawQ d hν l m (finCastQ i))) =
        -A₁ * (∑ i : Fin (ν - 1), (l (finCastQ i) + m i) * (κ (finCastQ i) * d (finLastQ hν))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsum_i i]; dsimp only [A₁]; ring
    have hback : d (finLastQ hν) * (κ (finLastQ hν) *
        (generalRawP d hν l m (finLastQ hν) + generalRawQ d hν l m (finLastQ hν))) =
        -A₁ * (∑ i : Fin (ν - 1),
          (l (finCastQ i) + m i) * (-d (finCastQ i) * κ (finLastQ hν))) := by
      rw [hsum_last]
      calc
        _ = (d (finLastQ hν) * (A₁ / d (finLastQ hν))) * κ (finLastQ hν) *
              (∑ i : Fin (ν - 1), d (finCastQ i) * (l (finCastQ i) + m i)) := by ring
        _ = A₁ * κ (finLastQ hν) *
              (∑ i : Fin (ν - 1), d (finCastQ i) * (l (finCastQ i) + m i)) := by rw [hdiv]
        _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfront, hback, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (-A₁ * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hdyn_id : Dpen * (∑ i : Fin (ν - 1), (l (finCastQ i) + m i) *
        (κ (finCastQ i) * d (finLastQ hν) - d (finCastQ i) * κ (finLastQ hν))) =
      ∑ i : Fin (ν - 2), (l (finCast2Q i) + m (finCast12Q i)) * generalOperatorJ d T hν κ i := by
    have hpen : Dpen * (l (finPenultQ hν) + m (finLastSubQ hν2)) = -(∑ i : Fin (ν - 2),
        dynkinDet (d (finCast2Q i)) (T (finCast2Q i)) (d (finLastQ hν)) (T (finLastQ hν)) *
          (l (finCast2Q i) + m (finCast12Q i))) := by
      have h := hDynkin; rw [sum_fin_sub_split_lastQ hν2] at h; dsimp only [Dpen]; linarith
    rw [sum_fin_sub_split_lastQ hν2, mul_add]
    change _ + Dpen * ((l (finPenultQ hν) + m (finLastSubQ hν2)) *
      (κ (finPenultQ hν) * d (finLastQ hν) - d (finPenultQ hν) * κ (finLastQ hν))) = _
    rw [← mul_assoc Dpen, hpen, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Dpen]; rw [generalOperatorJ_apply]; ring
  rw [Finset.sum_add_distrib, heps]
  calc
    Dpen * d (finLastQ hν) *
        ((∑ i : Fin ν, κ i * (generalRawP d hν l m i + generalRawQ d hν l m i)) +
          -A₁ * (∑ i : Fin ν, ε i * l i)) =
      Dpen * (d (finLastQ hν) *
        (∑ i : Fin ν, κ i * (generalRawP d hν l m i + generalRawQ d hν l m i))) +
        (-A₁) * (Dpen * d (finLastQ hν) * (∑ i : Fin ν, ε i * l i)) := by ring
    _ = -A₁ * (Dpen * (∑ i : Fin (ν - 1), (l (finCastQ i) + m i) *
          (κ (finCastQ i) * d (finLastQ hν) - d (finCastQ i) * κ (finLastQ hν)))) +
          (-A₁) * (Dpen * d (finLastQ hν) * (∑ i : Fin ν, ε i * l i)) := by rw [hsingle]; ring
    _ = _ := by rw [hdyn_id]; ring

/-- Corrected reduced generic-operator neutrality equation (`\label{eq:kep}`, eq. (744)):
under `d_ν ≠ 0`, `D_{ν-1, ν} ≠ 0`, `A₁ ≠ 0`, and the Dynkin constraint, `generalRawP` /
`generalRawQ` is neutral under `(κ, ε)` iff `∑ ε_i = 0` and
`∑_{i=1}^{ν-2} (ℓ_i + m_i) J_i(κ) + D_{ν-1, ν} d_ν ∑_{i=1}^ν ε_i ℓ_i = 0`. -/
theorem generalRaw_generic_neutral_iff {ν : ℕ} (d T l : Fin ν → ℤ) (hν2 : 2 ≤ ν)
    (m : Fin (ν - 1) → ℤ)
    (hd_last : d ⟨ν - 1, by omega⟩ ≠ 0)
    (hD_last : dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) ≠ 0)
    (hA1 : generalCubicA₁ d (by omega) l m ≠ 0)
    (hDynkin : ∑ i : Fin (ν - 1), dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) * (l ⟨i.1, by omega⟩ + m i) = 0)
    (κ ε : Fin ν → ℤ) :
    let hν : 0 < ν := by omega
    let Dpen := dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
    IsGenericOperatorNeutral (generalRawP d hν l m) (generalRawQ d hν l m) κ ε ↔
      (∑ i : Fin ν, ε i = 0) ∧
      ((∑ i : Fin (ν - 2), (l ⟨i.1, by omega⟩ + m ⟨i.1, by omega⟩) *
        generalOperatorJ d T hν κ i) + Dpen * d ⟨ν - 1, by omega⟩ * (∑ i : Fin ν, ε i * l i) =
          0) := by
  intro hν Dpen
  rw [isGenericOperatorNeutral_iff]
  refine and_congr_right fun hε ↦ ?_
  have hid := generic_elim_identity d T l hν2 m hDynkin κ ε hε
  have hpreL : Dpen * d (finLastQ hν) ≠ 0 := mul_ne_zero hD_last hd_last
  have hpreR : -generalCubicA₁ d hν l m ≠ 0 := neg_ne_zero.mpr hA1
  exact ⟨fun h0 ↦ (mul_eq_zero.mp (by rw [← hid, h0, mul_zero])).resolve_left hpreR,
    fun hred ↦ (mul_eq_zero.mp (by rw [hid, hred, mul_zero])).resolve_left hpreL⟩

/-- Corrected reduced generic-operator neutrality for normalized charges
`generalSolP` and `generalSolQ` when `n ≠ 0` and `μ_ν ≠ 0`. -/
theorem generalSol_generic_neutral_iff {ν : ℕ} (d T l : Fin ν → ℤ) (hν2 : 2 ≤ ν)
    (m : Fin (ν - 1) → ℤ) (n : ℤ)
    (hd_last : d ⟨ν - 1, by omega⟩ ≠ 0)
    (hD_last : dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) ≠ 0)
    (hA1 : generalCubicA₁ d (by omega) l m ≠ 0)
    (hn : n ≠ 0) (hμ : generalMu d (by omega) l m ≠ 0)
    (hDynkin : ∑ i : Fin (ν - 1), dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) * (l ⟨i.1, by omega⟩ + m i) = 0)
    (κ ε : Fin ν → ℤ) :
    let hν : 0 < ν := by omega
    let Dpen := dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩)
    IsGenericOperatorNeutral (generalSolP d hν l m n) (generalSolQ d hν l m n) κ ε ↔
      (∑ i : Fin ν, ε i = 0) ∧
      ((∑ i : Fin (ν - 2), (l ⟨i.1, by omega⟩ + m ⟨i.1, by omega⟩) *
        generalOperatorJ d T hν κ i) + Dpen * d ⟨ν - 1, by omega⟩ * (∑ i : Fin ν, ε i * l i) =
          0) := by
  intro hν Dpen
  set μ := generalMu d hν l m
  have hid : μ * (∑ i : Fin ν, (κ i * (generalSolP d hν l m n i + generalSolQ d hν l m n i) +
        ε i * generalSolP d hν l m n i)) =
      n * (∑ i : Fin ν, (κ i * (generalRawP d hν l m i + generalRawQ d hν l m i) +
        ε i * generalRawP d hν l m i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [generalSolP_apply, generalSolQ_apply]
    have hP := Int.mul_ediv_cancel' (generalMu_dvd_generalRawP d hν l m i)
    have hQ := Int.mul_ediv_cancel' (generalMu_dvd_generalRawQ d hν l m i)
    calc
      μ * (κ i * (n * (generalRawP d hν l m i / μ) + n * (generalRawQ d hν l m i / μ)) +
          ε i * (n * (generalRawP d hν l m i / μ))) =
        n * (κ i * (μ * (generalRawP d hν l m i / μ) + μ * (generalRawQ d hν l m i / μ)) +
          ε i * (μ * (generalRawP d hν l m i / μ))) := by ring
      _ = n * (κ i * (generalRawP d hν l m i + generalRawQ d hν l m i) +
          ε i * generalRawP d hν l m i) := by rw [hP, hQ]
  have hraw := generalRaw_generic_neutral_iff d T l hν2 m hd_last hD_last hA1 hDynkin κ ε
  dsimp only at hraw
  rw [isGenericOperatorNeutral_iff]
  refine and_congr_right fun hε ↦ ?_
  have hsol_raw :
      (∑ i : Fin ν, (κ i * (generalSolP d hν l m n i + generalSolQ d hν l m n i) +
        ε i * generalSolP d hν l m n i) = 0) ↔
      (∑ i : Fin ν, (κ i * (generalRawP d hν l m i + generalRawQ d hν l m i) +
        ε i * generalRawP d hν l m i) = 0) :=
    ⟨fun h0 ↦ (mul_eq_zero.mp (by rw [← hid, h0, mul_zero])).resolve_left hn,
     fun h0 ↦ (mul_eq_zero.mp (by rw [hid, h0, mul_zero])).resolve_left hμ⟩
  exact hsol_raw.trans ⟨fun h0 ↦ (hraw.mp ⟨hε, h0⟩).2, fun hred ↦ (hraw.mpr ⟨hε, hred⟩).2⟩

end GenericOperators

/-! ### 3. Geometric domination and constructive maximal-quality existence
(`\label{eq:clm1}`–`\label{eq:clm2}`) -/

section MaximalQuality

/-- Geometric super-increasing sequence `(B + 1)^j` dominating bounded linear combinations
`∑_{i < j} ε_i (B + 1)^i` when `|ε_i| ≤ B` and `B ≥ 1`. -/
def geomDomSeq (B : ℤ) (j : ℕ) : ℤ := (B + 1) ^ j

@[simp, grind =]
theorem geomDomSeq_apply (B : ℤ) (j : ℕ) : geomDomSeq B j = (B + 1) ^ j := by rw [geomDomSeq]

private lemma geomDomSeq_sum_lt (B : ℤ) (k : ℕ) :
    (∑ i : Fin k, B * geomDomSeq B i.1) < geomDomSeq B k := by
  induction k with
  | zero => simp [geomDomSeq_apply]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, geomDomSeq_apply] at ih ⊢
    have hpow : (B + 1) ^ (k + 1) = (B + 1) * (B + 1) ^ k := by ring
    linarith

/-- Descending geometric domination lemma: if `|ε_i| ≤ B` (`B ≥ 1`), `l i = geomDomSeq B i.1`
for `i < ν - 1`, `geomDomSeq B (ν - 1) ≤ l (ν - 1)`, and `∑ i, ε i * l i = 0`, then `ε = 0`. -/
theorem descending_domination_vanish {ν : ℕ} (hν : 0 < ν) {B : ℤ} (hB : 1 ≤ B)
    (l ε : Fin ν → ℤ) (hε_bd : ∀ i : Fin ν, |ε i| ≤ B)
    (hl_init : ∀ i : Fin ν, i.1 < ν - 1 → l i = geomDomSeq B i.1)
    (hl_last : geomDomSeq B (ν - 1) ≤ l ⟨ν - 1, by omega⟩)
    (hsum : ∑ i : Fin ν, ε i * l i = 0) :
    ∀ i : Fin ν, ε i = 0 := by
  have hl_ge : ∀ i : Fin ν, geomDomSeq B i.1 ≤ l i := fun i ↦ by
    by_cases hi : i.1 < ν - 1
    · rw [hl_init i hi]
    · have hi_lt := i.2
      have hi_val : i.1 = ν - 1 := by omega
      have hi_eq : i = ⟨ν - 1, by omega⟩ := Fin.ext hi_val
      rw [hi_eq]; dsimp only; exact hl_last
  have hzero : ∀ k : ℕ, k ≤ ν → ∀ i : Fin ν, ν - k ≤ i.1 → ε i = 0 := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      by_cases hi_prev : ν - k ≤ i.1
      · exact ih (by omega) i hi_prev
      · have hi_val : i.1 = ν - 1 - k := by omega
        have hi_lt : ν - 1 - k < ν := by omega
        have hlt_rest : (∑ j : Fin (ν - 1 - k), |ε ⟨j.1, by omega⟩ * l ⟨j.1, by omega⟩|) <
            l ⟨ν - 1 - k, hi_lt⟩ := by
          have hle_sum : (∑ j : Fin (ν - 1 - k), |ε ⟨j.1, by omega⟩ * l ⟨j.1, by omega⟩|) ≤
              ∑ j : Fin (ν - 1 - k), B * geomDomSeq B j.1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hlj : 0 ≤ l ⟨j.1, by omega⟩ := by
              have hpos := pow_pos (by omega : (0 : ℤ) < B + 1) j.1
              have := hl_ge ⟨j.1, by omega⟩
              dsimp only at this
              rw [geomDomSeq_apply] at this; omega
            have hlj_eq : l ⟨j.1, by omega⟩ = geomDomSeq B j.1 :=
              hl_init _ (by dsimp only; omega)
            rw [abs_mul, abs_of_nonneg hlj, hlj_eq]
            exact mul_le_mul_of_nonneg_right (hε_bd _) (by rw [geomDomSeq_apply]; positivity)
          have hlt := geomDomSeq_sum_lt B (ν - 1 - k)
          have := hl_ge ⟨ν - 1 - k, hi_lt⟩
          dsimp only at this
          omega
        have hsplit := sum_fin_eq_init_add_at hi_lt (fun j ↦ ε j * l j)
          (fun j hj ↦ by rw [ih (by omega) j (by omega), zero_mul])
        rw [hsum] at hsplit
        have hi_eq : i = ⟨ν - 1 - k, hi_lt⟩ := Fin.ext hi_val
        rw [hi_eq]
        by_contra hεi
        have h1 : 1 ≤ |ε ⟨ν - 1 - k, hi_lt⟩| := Int.one_le_abs hεi
        have hli_pos : 0 < l ⟨ν - 1 - k, hi_lt⟩ := by
          have := pow_pos (by omega : (0 : ℤ) < B + 1) (ν - 1 - k)
          have := hl_ge ⟨ν - 1 - k, hi_lt⟩
          rw [geomDomSeq_apply] at this; dsimp only at this; omega
        have hmul_eq : ε ⟨ν - 1 - k, hi_lt⟩ * l ⟨ν - 1 - k, hi_lt⟩ =
            -(∑ j : Fin (ν - 1 - k), ε ⟨j.1, by omega⟩ * l ⟨j.1, by omega⟩) := by linarith
        have habs_eq := congrArg abs hmul_eq
        rw [abs_neg, abs_mul, abs_of_pos hli_pos] at habs_eq
        have hle_abs := Finset.abs_sum_le_sum_abs
          (fun j : Fin (ν - 1 - k) ↦ ε ⟨j.1, by omega⟩ * l ⟨j.1, by omega⟩) Finset.univ
        nlinarith
  exact fun i ↦ hzero ν le_rfl i (by omega)

private lemma descending_J_vanish {m : ℕ} (u J : Fin m → ℤ) (C M_J epsBound : ℤ)
    (hJ_bd : ∀ i : Fin m, |J i| ≤ M_J)
    (hu_dom : ∀ j : Fin m, (∑ i : Fin j.1, |u ⟨i.1, by omega⟩|) * M_J + epsBound < |u j|)
    (heq : (∑ i : Fin m, u i * J i) + C = 0) (hC_bd : |C| ≤ epsBound) :
    ∀ i : Fin m, J i = 0 := by
  have hzero : ∀ k : ℕ, k ≤ m → ∀ i : Fin m, m - k ≤ i.1 → J i = 0 := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      by_cases hi_prev : m - k ≤ i.1
      · exact ih (by omega) i hi_prev
      · have hi_val : i.1 = m - 1 - k := by omega
        have hi_lt : m - 1 - k < m := by omega
        have hsplit := sum_fin_eq_init_add_at hi_lt (fun r ↦ u r * J r)
          (fun r hr ↦ by rw [ih (by omega) r (by omega), mul_zero])
        rw [hsplit] at heq
        have hi_eq : i = ⟨m - 1 - k, hi_lt⟩ := Fin.ext hi_val
        rw [hi_eq]
        by_contra hJi
        have h1 : 1 ≤ |J ⟨m - 1 - k, hi_lt⟩| := Int.one_le_abs hJi
        have hmul_eq : u ⟨m - 1 - k, hi_lt⟩ * J ⟨m - 1 - k, hi_lt⟩ =
            -((∑ r : Fin (m - 1 - k), u ⟨r.1, by omega⟩ * J ⟨r.1, by omega⟩) + C) := by
          linarith
        have habs_eq := congrArg abs hmul_eq
        rw [abs_neg, abs_mul] at habs_eq
        have htri : |(∑ r : Fin (m - 1 - k), u ⟨r.1, by omega⟩ * J ⟨r.1, by omega⟩) + C| ≤
            (∑ r : Fin (m - 1 - k), |u ⟨r.1, by omega⟩|) * M_J + epsBound := by
          have h1' := abs_add_le (∑ r : Fin (m - 1 - k), u ⟨r.1, by omega⟩ * J ⟨r.1, by omega⟩) C
          have h2' := Finset.abs_sum_le_sum_abs
            (fun r : Fin (m - 1 - k) ↦ u ⟨r.1, by omega⟩ * J ⟨r.1, by omega⟩) Finset.univ
          have h3' : (∑ r : Fin (m - 1 - k), |u ⟨r.1, by omega⟩ * J ⟨r.1, by omega⟩|) ≤
              (∑ r : Fin (m - 1 - k), |u ⟨r.1, by omega⟩|) * M_J := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hJ_bd _) (abs_nonneg _)
          omega
        have hdom := hu_dom ⟨m - 1 - k, hi_lt⟩
        dsimp only at hdom
        have hle_mul : |u ⟨m - 1 - k, hi_lt⟩| ≤
            |u ⟨m - 1 - k, hi_lt⟩| * |J ⟨m - 1 - k, hi_lt⟩| :=
          le_mul_of_one_le_right (abs_nonneg _) h1
        omega
  exact fun i ↦ hzero m le_rfl i (by omega)

private noncomputable def domCoeffSeq (Dpen_abs : ℤ) (M_J epsBound : ℤ) : ℕ → ℤ
  | 0 => epsBound + 1
  | j + 1 =>
    (∑ i : Fin (j + 1), Dpen_abs * domCoeffSeq Dpen_abs M_J epsBound i.1) * M_J + epsBound + 1

private lemma domCoeffSeq_pos {Dpen_abs M_J epsBound : ℤ} (hMJ : 0 ≤ M_J) (heps : 0 ≤ epsBound)
    (hD : 0 ≤ Dpen_abs) : ∀ j : ℕ, 1 ≤ domCoeffSeq Dpen_abs M_J epsBound j
  | 0 => by rw [domCoeffSeq]; omega
  | j + 1 => by
    rw [domCoeffSeq]
    have hsum : 0 ≤ ∑ i : Fin (j + 1), Dpen_abs * domCoeffSeq Dpen_abs M_J epsBound i.1 :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg hD (le_trans (by norm_num) (domCoeffSeq_pos hMJ heps hD i.1))
    have := mul_nonneg hsum hMJ
    omega

private lemma domCoeffSeq_dom {Dpen_abs M_J epsBound : ℤ} (hMJ : 0 ≤ M_J) (heps : 0 ≤ epsBound)
    (hD1 : 1 ≤ Dpen_abs) (j : ℕ) :
    (∑ i : Fin j, Dpen_abs * domCoeffSeq Dpen_abs M_J epsBound i.1) * M_J + epsBound <
      Dpen_abs * domCoeffSeq Dpen_abs M_J epsBound j := by
  cases j with
  | zero =>
    simp only [Fin.sum_univ_zero, zero_mul, zero_add, domCoeffSeq]
    have : epsBound + 1 ≤ Dpen_abs * (epsBound + 1) :=
      le_mul_of_one_le_left (by omega) hD1
    omega
  | succ j =>
    rw [domCoeffSeq]
    have hpos := domCoeffSeq_pos (Dpen_abs := Dpen_abs) hMJ heps (by omega) (j + 1)
    have hle : domCoeffSeq Dpen_abs M_J epsBound (j + 1) ≤
        Dpen_abs * domCoeffSeq Dpen_abs M_J epsBound (j + 1) :=
      le_mul_of_one_le_left (le_trans zero_le_one hpos) hD1
    rw [domCoeffSeq] at hle
    omega

private lemma generalCubicA₁_split {ν : ℕ} (d : Fin ν → ℤ) (hν : 0 < ν)
    (l : Fin ν → ℤ) (m : Fin (ν - 1) → ℤ) :
    let S₁ := ∑ i : Fin (ν - 1), d (finCastQ i) * (l (finCastQ i) + m i)
    let S₂ := ∑ i : Fin (ν - 1), d (finCastQ i) * (l (finCastQ i) ^ 2 - m i ^ 2)
    generalCubicA₁ d hν l m =
      3 * d (finLastQ hν) *
        (d (finLastQ hν) * S₂ - S₁ ^ 2 - 2 * d (finLastQ hν) * S₁ * l (finLastQ hν)) := by
  rw [generalCubicA₁_apply]
  ring

/-- Constructive existence of maximal-quality chiral anomaly-free charge assignments
(`\label{eq:clm1}`–`\label{eq:clm2}`, lines 732–761) for arbitrary `ν ≥ 3`:
for any positive `G_SM` dimensions `d i > 0` with `D_{ν-1, ν} ≠ 0` and any quality threshold
`Δstar : ℤ`, there exist anomaly-cancelled charges `(p, q)` with `p₁ + q₁ ≠ 0` such that every
neutral generic local operator `(κ, ε)` (`∑ ε_i = 0`) of dimension `≤ Δstar` must have `ε = 0`
and satisfy the single-insertion kernel equations `J_i(κ) = 0` for all `i < ν - 2`. -/
theorem exists_max_quality_charge_assignment {ν : ℕ} (d T : Fin ν → ℤ) (hν3 : 3 ≤ ν)
    (hd_pos : ∀ i : Fin ν, 0 < d i)
    (hD_last : dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) ≠ 0)
    (Δstar : ℤ) :
    let hν : 0 < ν := by omega
    ∃ p q : Fin ν → ℤ,
      IsAnomalyCancelled d T p q ∧
      p ⟨0, hν⟩ + q ⟨0, hν⟩ ≠ 0 ∧
      ∀ κ ε : Fin ν → ℤ, IsGenericOperatorNeutral p q κ ε →
        twiceGenericOperatorDim κ ε ≤ 2 * Δstar →
        (∀ i : Fin ν, ε i = 0) ∧ (∀ j : Fin (ν - 2), generalOperatorJ d T hν κ j = 0) := by
  intro hν
  have hν2 : 2 ≤ ν := by omega
  set B : ℤ := max (2 * Δstar.natAbs) 1
  have hB : 1 ≤ B := le_max_right _ _
  set last : Fin ν := finLastQ hν
  set pen : Fin ν := finPenultQ hν
  set Dpen : ℤ := dynkinDet (d pen) (T pen) (d last) (T last)
  have hDpen_pos : 1 ≤ |Dpen| := Int.one_le_abs hD_last
  have hd_last_ne : d last ≠ 0 := (hd_pos last).ne'
  set l₀ : Fin ν → ℤ := fun i ↦ geomDomSeq B i.1
  set l₁ : Fin ν → ℤ := fun i ↦ if i.1 = ν - 1 then geomDomSeq B (ν - 1) + 1 else geomDomSeq B i.1
  set M_J : ℤ := ∑ i : Fin (ν - 2),
    (|Dpen| * (B * |d last| + |d ⟨i.1, by omega⟩| * B) +
      |dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩) (d last) (T last)| *
        (B * |d last| + |d pen| * B))
  have hMJ_nonneg : 0 ≤ M_J := Finset.sum_nonneg fun i _ ↦ add_nonneg
    (mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (by omega) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (by omega))))
    (mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (by omega) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (by omega))))
  have hJ_bound : ∀ κ : Fin ν → ℤ, (∀ r : Fin ν, |κ r| ≤ B) →
      ∀ i : Fin (ν - 2), |generalOperatorJ d T hν κ i| ≤ M_J := by
    intro κ hκ i
    have hterm : |generalOperatorJ d T hν κ i| ≤
        |Dpen| * (B * |d last| + |d ⟨i.1, by omega⟩| * B) +
          |dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩) (d last) (T last)| *
            (B * |d last| + |d pen| * B) := by
      rw [generalOperatorJ_apply]
      have h1 := abs_sub
        (Dpen * (κ ⟨i.1, by omega⟩ * d last - d ⟨i.1, by omega⟩ * κ last))
        (dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩) (d last) (T last) *
          (κ pen * d last - d pen * κ last))
      rw [abs_mul, abs_mul] at h1
      have h2 := abs_sub (κ ⟨i.1, by omega⟩ * d last) (d ⟨i.1, by omega⟩ * κ last)
      have h3 := abs_sub (κ pen * d last) (d pen * κ last)
      rw [abs_mul, abs_mul] at h2 h3
      have h2' : |κ ⟨i.1, by omega⟩ * d last - d ⟨i.1, by omega⟩ * κ last| ≤
          B * |d last| + |d ⟨i.1, by omega⟩| * B :=
        le_trans h2 (add_le_add
          (mul_le_mul_of_nonneg_right (hκ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hκ _) (abs_nonneg _)))
      have h3' : |κ pen * d last - d pen * κ last| ≤ B * |d last| + |d pen| * B :=
        le_trans h3 (add_le_add
          (mul_le_mul_of_nonneg_right (hκ _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hκ _) (abs_nonneg _)))
      exact le_trans h1 (add_le_add
        (mul_le_mul_of_nonneg_left h2' (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h3' (abs_nonneg _)))
    refine le_trans hterm (Finset.single_le_sum (f := fun j : Fin (ν - 2) ↦
      |Dpen| * (B * |d last| + |d ⟨j.1, by omega⟩| * B) +
        |dynkinDet (d ⟨j.1, by omega⟩) (T ⟨j.1, by omega⟩) (d last) (T last)| *
          (B * |d last| + |d pen| * B)) (fun j _ ↦ ?_) (Finset.mem_univ i))
    exact add_nonneg
      (mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (by omega) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (by omega))))
      (mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (by omega) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (by omega))))
  set M_eps : ℤ := ∑ i : Fin ν, B * (geomDomSeq B i.1 + 1)
  set epsBound : ℤ := |Dpen * d last| * M_eps
  have hepsBound_nonneg : 0 ≤ epsBound := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (by omega) (by rw [geomDomSeq_apply]; positivity))
  set cBase := domCoeffSeq |Dpen| M_J epsBound
  set c_rest := -∑ i : Fin (ν - 3),
    dynkinDet (d ⟨i.1, by omega⟩) (T ⟨i.1, by omega⟩) (d last) (T last) * cBase i.1
  set D3 := dynkinDet (d ⟨ν - 3, by omega⟩) (T ⟨ν - 3, by omega⟩) (d last) (T last)
  set C_front : ℤ := ∑ i : Fin (ν - 3),
    d ⟨i.1, by omega⟩ * (2 * l₀ ⟨i.1, by omega⟩ * (Dpen * cBase i.1) - (Dpen * cBase i.1) ^ 2)
  set A_c : ℤ := d ⟨ν - 3, by omega⟩ * Dpen ^ 2 + d pen * D3 ^ 2
  set B_c : ℤ := 2 * d ⟨ν - 3, by omega⟩ * l₀ ⟨ν - 3, by omega⟩ * Dpen -
    2 * d pen * l₀ pen * D3 + 2 * d pen * c_rest * D3
  set C_c : ℤ := C_front + 2 * d pen * l₀ pen * c_rest - d pen * c_rest ^ 2
  set cLast : ℤ := max (cBase (ν - 3)) (|B_c| + |C_c| + 1)
  have hcLast_ge_base : cBase (ν - 3) ≤ cLast := le_max_left _ _
  have hcLast_ge_quad : |B_c| + |C_c| + 1 ≤ cLast := le_max_right _ _
  have hAc_pos : 1 ≤ A_c := by
    have h1 : 1 ≤ d ⟨ν - 3, by omega⟩ := hd_pos _
    have h2 : 1 ≤ Dpen ^ 2 := sq_pos_of_ne_zero hD_last
    have h3 : 0 ≤ d pen * D3 ^ 2 := mul_nonneg (hd_pos _).le (sq_nonneg _)
    dsimp only [A_c]; nlinarith
  have hS2_neg : -A_c * cLast ^ 2 + B_c * cLast + C_c < 0 := by
    have hcLast_pos : 1 ≤ cLast := by
      have := abs_nonneg B_c; have := abs_nonneg C_c; omega
    have h1 : B_c * cLast ≤ |B_c| * cLast :=
      mul_le_mul_of_nonneg_right (le_abs_self B_c) (by omega)
    have h2 : C_c ≤ |C_c| * cLast :=
      le_trans (le_abs_self C_c) (le_mul_of_one_le_right (abs_nonneg _) hcLast_pos)
    have h3 : (|B_c| + |C_c| + 1) * cLast ≤ A_c * cLast ^ 2 := by nlinarith
    linarith
  let c : Fin (ν - 2) → ℤ := fun i ↦ if i.1 = ν - 3 then cLast else cBase i.1
  let u : Fin (ν - 1) → ℤ := fun i ↦
    if h : i.1 < ν - 2 then Dpen * c ⟨i.1, h⟩
    else -∑ j : Fin (ν - 2),
      dynkinDet (d (finCast2Q j)) (T (finCast2Q j)) (d last) (T last) * c j
  let m : Fin (ν - 1) → ℤ := fun i ↦ u i - l₀ (finCastQ i)
  have hu_sum : ∀ l' : Fin ν → ℤ,
      (∀ i : Fin (ν - 1), l' (finCastQ i) = l₀ (finCastQ i)) →
      ∀ i : Fin (ν - 1), l' (finCastQ i) + m i = u i := by
    intro l' hl' i; rw [hl' i]; dsimp only [m]; ring
  have hDynkin : ∑ i : Fin (ν - 1), dynkinDet (d (finCastQ i)) (T (finCastQ i))
      (d last) (T last) * u i = 0 := by
    rw [sum_fin_sub_split_lastQ hν2]
    have hfront : (∑ i : Fin (ν - 2), dynkinDet (d (finCast2Q i)) (T (finCast2Q i))
        (d last) (T last) * u (finCast12Q i)) =
        Dpen * ∑ i : Fin (ν - 2), dynkinDet (d (finCast2Q i)) (T (finCast2Q i))
          (d last) (T last) * c i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (finCast12Q i).1 < ν - 2 := i.2
      simp only [u, hi, ↓reduceDIte]; ring
    have hback : dynkinDet (d (finCastQ (finLastSubQ hν2))) (T (finCastQ (finLastSubQ hν2)))
        (d last) (T last) * u (finLastSubQ hν2) =
        -Dpen * ∑ i : Fin (ν - 2), dynkinDet (d (finCast2Q i)) (T (finCast2Q i))
          (d last) (T last) * c i := by
      have hnot : ¬ (finLastSubQ hν2).1 < ν - 2 := by dsimp only; omega
      have hcast_pen : finCastQ (finLastSubQ hν2) = pen := by ext; rfl
      rw [hcast_pen]; simp only [u, hnot, ↓reduceDIte]; change Dpen * _ = _; ring
    rw [hfront, hback]; ring
  have hS2_eq : (∑ i : Fin (ν - 1), d (finCastQ i) * (l₀ (finCastQ i) ^ 2 - m i ^ 2)) =
      -A_c * cLast ^ 2 + B_c * cLast + C_c := by
    have hsub : ∀ i : Fin (ν - 1), l₀ (finCastQ i) ^ 2 - m i ^ 2 =
        2 * l₀ (finCastQ i) * u i - u i ^ 2 := fun i ↦ by dsimp only [m]; ring
    simp_rw [hsub]
    rw [sum_fin_sub_split_lastQ hν2]
    have hfront_split : ∀ g : Fin (ν - 2) → ℤ,
        (∑ i : Fin (ν - 2), g i) =
          (∑ i : Fin (ν - 3), g ⟨i.1, by omega⟩) + g ⟨ν - 3, by omega⟩ := by
      intro g
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hν3
      have hν_eq : ν - 2 = k + 1 := by omega
      have hfun : ∀ (n : ℕ) (hn : n = k + 1) (g' : Fin n → ℤ),
          (∑ i : Fin n, g' i) = (∑ i : Fin (n - 1), g' ⟨i.1, by omega⟩) + g' ⟨n - 1, by omega⟩ := by
        rintro _ rfl g'; exact Fin.sum_univ_castSucc g'
      exact hfun (ν - 2) hν_eq g
    rw [hfront_split]
    have h1 : (∑ i : Fin (ν - 3), d (finCast2Q ⟨i.1, by omega⟩) *
        (2 * l₀ (finCast2Q ⟨i.1, by omega⟩) * u (finCast12Q ⟨i.1, by omega⟩) -
          u (finCast12Q ⟨i.1, by omega⟩) ^ 2)) = C_front := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : (finCast12Q ⟨i.1, by omega⟩ : Fin (ν - 1)).1 < ν - 2 := by dsimp only; omega
      have hi2 : (⟨i.1, by omega⟩ : Fin (ν - 2)).1 ≠ ν - 3 := by dsimp only; omega
      simp only [u, c, hi1, hi2, ↓reduceDIte, ↓reduceIte]
    have h2 : u (finCast12Q ⟨ν - 3, by omega⟩) = Dpen * cLast := by
      have hi1 : (finCast12Q ⟨ν - 3, by omega⟩ : Fin (ν - 1)).1 < ν - 2 := by dsimp only; omega
      simp only [u, c, hi1, ↓reduceDIte, ↓reduceIte]
    have h3 : u (finLastSubQ hν2) = c_rest - D3 * cLast := by
      have hnot : ¬ (finLastSubQ hν2).1 < ν - 2 := by dsimp only; omega
      simp only [u, hnot, ↓reduceDIte]
      rw [hfront_split]
      have hc_front : (∑ i : Fin (ν - 3),
          dynkinDet (d (finCast2Q ⟨i.1, by omega⟩)) (T (finCast2Q ⟨i.1, by omega⟩))
            (d last) (T last) * c ⟨i.1, by omega⟩) = -c_rest := by
        dsimp only [c_rest]
        rw [neg_neg]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi2 : (⟨i.1, by omega⟩ : Fin (ν - 2)).1 ≠ ν - 3 := by dsimp only; omega
        simp only [c, hi2, ↓reduceIte]
      have hc_last : c ⟨ν - 3, by omega⟩ = cLast := by simp only [c, ↓reduceIte]
      rw [hc_front, hc_last]
      dsimp only [D3]
      ring
    have hp_eq : finCastQ (finLastSubQ hν2) = pen := by ext; rfl
    have h3_eq : finCastQ (ν := ν) (finCast12Q (ν := ν) ⟨ν - 3, by omega⟩) =
        ⟨ν - 3, by omega⟩ := by ext; rfl
    rw [h1, h2, h3, hp_eq, h3_eq]
    dsimp only [A_c, B_c, C_c]
    ring
  have hS2_ne : (∑ i : Fin (ν - 1), d (finCastQ i) * (l₀ (finCastQ i) ^ 2 - m i ^ 2)) ≠ 0 := by
    rw [hS2_eq]; exact hS2_neg.ne
  have hl_init0 : ∀ i : Fin (ν - 1), l₀ (finCastQ i) = l₀ (finCastQ i) := fun _ ↦ rfl
  have hl_init1 : ∀ i : Fin (ν - 1), l₁ (finCastQ i) = l₀ (finCastQ i) := fun i ↦ by
    have hi : (finCastQ i).1 ≠ ν - 1 := by dsimp only; omega
    simp only [l₁, l₀, hi, ↓reduceIte]
  have hA1_exists : ∃ l : Fin ν → ℤ, (∀ i : Fin ν, i.1 < ν - 1 → l i = geomDomSeq B i.1) ∧
      geomDomSeq B (ν - 1) ≤ l last ∧ (∀ i : Fin ν, 0 ≤ l i ∧ l i ≤ geomDomSeq B i.1 + 1) ∧
      generalCubicA₁ d hν l m ≠ 0 := by
    set S₁ := ∑ i : Fin (ν - 1), d (finCastQ i) * u i
    set S₂ := ∑ i : Fin (ν - 1), d (finCastQ i) * (l₀ (finCastQ i) ^ 2 - m i ^ 2)
    by_cases hS₁ : S₁ = 0
    · refine ⟨l₀, fun _ _ ↦ rfl, le_rfl, fun i ↦
        ⟨by dsimp only [l₀]; rw [geomDomSeq_apply]; positivity, le_add_of_nonneg_right zero_le_one⟩,
        ?_⟩
      rw [generalCubicA₁_split]
      have h1 : (∑ i : Fin (ν - 1), d (finCastQ i) * (l₀ (finCastQ i) + m i)) = S₁ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hu_sum l₀ hl_init0 i]
      have h2 : (∑ i : Fin (ν - 1), d (finCastQ i) * (l₀ (finCastQ i) ^ 2 - m i ^ 2)) = S₂ := rfl
      rw [h1, h2, hS₁]
      change 3 * d last * (d last * S₂ - 0 ^ 2 - 2 * d last * 0 * l₀ last) ≠ 0
      rw [show 3 * d last * (d last * S₂ - 0 ^ 2 - 2 * d last * 0 * l₀ last) =
        3 * d last ^ 2 * S₂ by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_last_ne)) hS2_ne
    · by_cases hA1₀ : generalCubicA₁ d hν l₀ m ≠ 0
      · exact ⟨l₀, fun _ _ ↦ rfl, le_rfl, fun i ↦
          ⟨by dsimp only [l₀]; rw [geomDomSeq_apply]; positivity,
            le_add_of_nonneg_right zero_le_one⟩,
          hA1₀⟩
      · push Not at hA1₀
        refine ⟨l₁, fun i hi ↦ by simp only [l₁, hi.ne, ↓reduceIte],
          by dsimp only [l₁, last, finLastQ]; split_ifs <;> omega, fun i ↦ by
            dsimp only [l₁]
            split_ifs with hi
            · rw [hi]
              exact ⟨by rw [geomDomSeq_apply]; positivity, le_rfl⟩
            · exact ⟨by rw [geomDomSeq_apply]; positivity, le_add_of_nonneg_right zero_le_one⟩,
          ?_⟩
        have hdiff : generalCubicA₁ d hν l₀ m - generalCubicA₁ d hν l₁ m =
            6 * d last ^ 2 * S₁ := by
          rw [generalCubicA₁_split, generalCubicA₁_split]
          have h1₀ : (∑ i : Fin (ν - 1), d (finCastQ i) * (l₀ (finCastQ i) + m i)) = S₁ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hu_sum l₀ hl_init0 i]
          have h1₁ : (∑ i : Fin (ν - 1), d (finCastQ i) * (l₁ (finCastQ i) + m i)) = S₁ :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hu_sum l₁ hl_init1 i]
          have h2₁ : (∑ i : Fin (ν - 1), d (finCastQ i) * (l₁ (finCastQ i) ^ 2 - m i ^ 2)) =
              S₂ := Finset.sum_congr rfl fun i _ ↦ by rw [hl_init1 i]
          have hl1_last : l₁ last = l₀ last + 1 := by simp [l₁, l₀, last]
          change _ - 3 * d last * _ = _
          rw [h1₀, h1₁, h2₁, hl1_last]
          ring
        rw [hA1₀, zero_sub] at hdiff
        have hne : -generalCubicA₁ d hν l₁ m ≠ 0 := by
          rw [hdiff]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd_last_ne)) hS₁
        exact neg_ne_zero.mp hne
  rcases hA1_exists with ⟨l, hl_init, hl_last, hl_bd, hA1_ne⟩
  have hl_fin : ∀ i : Fin (ν - 1), l (finCastQ i) = l₀ (finCastQ i) := fun i ↦
    hl_init (finCastQ i) i.2
  have hDynkin_l : ∑ i : Fin (ν - 1), dynkinDet (d (finCastQ i)) (T (finCastQ i))
      (d last) (T last) * (l (finCastQ i) + m i) = 0 := by
    simpa only [hu_sum l hl_fin] using hDynkin
  have hraw0_ne : generalRawP d hν l m ⟨0, hν⟩ + generalRawQ d hν l m ⟨0, hν⟩ ≠ 0 := by
    have hlin0 := (generalRaw_sum_linQ d hν l m).1 ⟨0, by omega⟩
    have h0_lt : (0 : ℕ) < ν - 2 := by omega
    have hu0 : u ⟨0, by omega⟩ = Dpen * c ⟨0, h0_lt⟩ := by
      simp only [u, h0_lt, ↓reduceDIte]
    have hc0_pos : 1 ≤ c ⟨0, h0_lt⟩ := by
      have hcBase0 : 1 ≤ cBase 0 := domCoeffSeq_pos hMJ_nonneg hepsBound_nonneg (abs_nonneg _) 0
      dsimp only [c]
      split_ifs with h0
      · have hν3_eq : ν - 3 = 0 := h0.symm
        calc
          (1 : ℤ) ≤ cBase 0 := hcBase0
          _ = cBase (ν - 3) := by rw [hν3_eq]
          _ ≤ cLast := hcLast_ge_base
      · exact hcBase0
    have hu0_ne : u ⟨0, by omega⟩ ≠ 0 := by rw [hu0]; exact mul_ne_zero hD_last (by omega)
    rw [show (⟨0, hν⟩ : Fin ν) = finCastQ ⟨0, by omega⟩ from rfl, hlin0, hu_sum l hl_fin]
    exact mul_ne_zero (neg_ne_zero.mpr hA1_ne) hu0_ne
  have hμ_ne : generalMu d hν l m ≠ 0 := by
    intro hμ0
    have hP0 : generalRawP d hν l m ⟨0, hν⟩ = 0 := by
      have hdvd := generalMu_dvd_generalRawP d hν l m ⟨0, hν⟩
      rwa [hμ0, zero_dvd_iff] at hdvd
    have hQ0 : generalRawQ d hν l m ⟨0, hν⟩ = 0 := by
      have hdvd := generalMu_dvd_generalRawQ d hν l m ⟨0, hν⟩
      rwa [hμ0, zero_dvd_iff] at hdvd
    exact hraw0_ne (by rw [hP0, hQ0, add_zero])
  refine ⟨generalSolP d hν l m 1, generalSolQ d hν l m 1,
    isAnomalyCancelled_generalSol d T hν hd_last_ne l m 1 hDynkin_l, ?_, ?_⟩
  · intro h0
    apply hraw0_ne
    have hP := Int.mul_ediv_cancel' (generalMu_dvd_generalRawP d hν l m ⟨0, hν⟩)
    have hQ := Int.mul_ediv_cancel' (generalMu_dvd_generalRawQ d hν l m ⟨0, hν⟩)
    rw [generalSolP_apply, generalSolQ_apply, one_mul, one_mul] at h0
    have := congrArg (generalMu d hν l m * ·) h0
    rw [mul_add, hP, hQ, mul_zero] at this
    exact this
  · intro κ ε hneut hdim
    have hred := (generalSol_generic_neutral_iff d T l hν2 m 1 hd_last_ne hD_last hA1_ne
      one_ne_zero hμ_ne hDynkin_l κ ε).mp hneut
    rcases hred with ⟨hε_sum, hred_eq⟩
    rw [twiceGenericOperatorDim_apply] at hdim
    have hsum_bd : ∑ i : Fin ν, |κ i| + ∑ i : Fin ν, |κ i + ε i| ≤ B := by
      have h2Δ : 2 * Δstar ≤ 3 * B := by
        have : Δstar ≤ (Δstar.natAbs : ℤ) := Int.le_natAbs
        have : (2 * Δstar.natAbs : ℤ) ≤ B := le_max_left _ _
        omega
      omega
    have hκ_bd : ∀ i : Fin ν, |κ i| ≤ B := fun i ↦ by
      have h1 := Finset.single_le_sum (f := fun j : Fin ν ↦ |κ j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j : Fin ν, |κ j + ε j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      omega
    have hε_bd : ∀ i : Fin ν, |ε i| ≤ B := fun i ↦ by
      have h1 := Finset.single_le_sum (f := fun j : Fin ν ↦ |κ j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
      have h2 := Finset.single_le_sum (f := fun j : Fin ν ↦ |κ j + ε j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
      have h1' : 0 ≤ ∑ j ∈ Finset.univ.erase i, |κ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2' : 0 ≤ ∑ j ∈ Finset.univ.erase i, |κ j + ε j| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum_bd
      have htri : |ε i| ≤ |κ i + ε i| + |κ i| := by
        have := abs_sub (κ i + ε i) (κ i)
        rwa [add_sub_cancel_left] at this
      omega
    have heps_le : |Dpen * d last * (∑ i : Fin ν, ε i * l i)| ≤ epsBound := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine le_trans (Finset.abs_sum_le_sum_abs (fun i : Fin ν ↦ ε i * l i) Finset.univ)
        (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hl_bd i).1]
      exact mul_le_mul (hε_bd i) (hl_bd i).2 (hl_bd i).1 (by omega)
    let u2 : Fin (ν - 2) → ℤ := fun j ↦ u (finCast12Q j)
    let Jvec : Fin (ν - 2) → ℤ := fun j ↦ generalOperatorJ d T hν κ j
    have hu_dom : ∀ j : Fin (ν - 2),
        (∑ i : Fin j.1, |u2 ⟨i.1, by omega⟩|) * M_J + epsBound < |u2 j| := by
      intro j
      have hu2_eq : ∀ i : Fin (ν - 2), u2 i = Dpen * c i := fun i ↦ by
        simp only [u2, u, finCast12Q, i.2, ↓reduceDIte]
      have hsum_le : (∑ i : Fin j.1, |u2 ⟨i.1, by omega⟩|) ≤
          ∑ i : Fin j.1, |Dpen| * cBase i.1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [hu2_eq, abs_mul]
        have hi_lt : i.1 < ν - 3 := by omega
        have hi_ne : (⟨i.1, by omega⟩ : Fin (ν - 2)).1 ≠ ν - 3 := hi_lt.ne
        simp only [c, hi_ne, ↓reduceIte]
        rw [abs_of_nonneg (le_trans (by norm_num) (domCoeffSeq_pos hMJ_nonneg hepsBound_nonneg
          (abs_nonneg _) i.1))]
      have hj_ge : |Dpen| * cBase j.1 ≤ |u2 j| := by
        rw [hu2_eq, abs_mul]
        have hc_pos : 0 ≤ c j := by
          dsimp only [c]
          split_ifs
          · exact le_trans (le_trans (by norm_num) (domCoeffSeq_pos hMJ_nonneg hepsBound_nonneg
              (abs_nonneg _) (ν - 3))) hcLast_ge_base
          · exact le_trans (by norm_num) (domCoeffSeq_pos hMJ_nonneg hepsBound_nonneg
              (abs_nonneg _) j.1)
        rw [abs_of_nonneg hc_pos]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp only [c]
        split_ifs with hjn
        · rw [hjn]; exact hcLast_ge_base
        · exact le_rfl
      have hdom := domCoeffSeq_dom hMJ_nonneg hepsBound_nonneg hDpen_pos j.1
      have hmul_le := mul_le_mul_of_nonneg_right hsum_le hMJ_nonneg
      dsimp only [cBase] at hj_ge hmul_le
      omega
    have hred_eq' : (∑ i : Fin (ν - 2), u2 i * Jvec i) +
        Dpen * d last * (∑ i : Fin ν, ε i * l i) = 0 := by
      have hl_sum : (∑ i : Fin (ν - 2), u2 i * Jvec i) =
          ∑ i : Fin (ν - 2), (l (finCast2Q i) + m (finCast12Q i)) *
            generalOperatorJ d T hν κ i :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [u2, Jvec]; rw [hu_sum l hl_fin (finCast12Q i)]
      rw [hl_sum]
      exact hred_eq
    have hJ0 := descending_J_vanish u2 Jvec (Dpen * d last * (∑ i : Fin ν, ε i * l i))
      M_J epsBound (hJ_bound κ hκ_bd) hu_dom hred_eq' heps_le
    have hsum_eps : ∑ i : Fin ν, ε i * l i = 0 := by
      have hsumJ : (∑ i : Fin (ν - 2), (l (finCast2Q i) + m (finCast12Q i)) *
          generalOperatorJ d T hν κ i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [show generalOperatorJ d T hν κ i = Jvec i from rfl,
          hJ0 i, mul_zero]
      rw [hsumJ, zero_add, mul_eq_zero] at hred_eq
      exact hred_eq.resolve_left (mul_ne_zero hD_last hd_last_ne)
    exact ⟨descending_domination_vanish hν hB l ε hε_bd hl_init hl_last hsum_eps, hJ0⟩

/-- Corollary: when every nonzero solution `κ` of `J_i(κ) = 0` (`i < ν - 2`)
has `singleInsertionDim κ ≥ Δmax` (`Δmax ≥ 4`), `exists_max_quality_charge_assignment` yields
chiral anomaly-free charges `(p, q)` protecting all local neutral operators `(κ, ε)` up to
`genericOperatorDim κ ε ≥ Δmax` and all nonlocal multiple insertions
`nonlocalEffDim dims ≥ Δmax`. -/
theorem exists_max_quality_with_single_insertion_bound {ν : ℕ} (d T : Fin ν → ℤ) (hν3 : 3 ≤ ν)
    (hd_pos : ∀ i : Fin ν, 0 < d i)
    (hD_last : dynkinDet (d ⟨ν - 2, by omega⟩) (T ⟨ν - 2, by omega⟩)
      (d ⟨ν - 1, by omega⟩) (T ⟨ν - 1, by omega⟩) ≠ 0)
    (Δmax : ℤ) (hΔ4 : 4 ≤ Δmax)
    (hmin_J : ∀ κ : Fin ν → ℤ, κ ≠ 0 →
      (∀ j : Fin (ν - 2), generalOperatorJ d T (by omega) κ j = 0) →
      Δmax ≤ singleInsertionDim κ) :
    let hν : 0 < ν := by omega
    ∃ p q : Fin ν → ℤ,
      IsAnomalyCancelled d T p q ∧
      p ⟨0, hν⟩ + q ⟨0, hν⟩ ≠ 0 ∧
      (∀ κ ε : Fin ν → ℤ, (κ ≠ 0 ∨ ε ≠ 0) → IsGenericOperatorNeutral p q κ ε →
        Δmax ≤ genericOperatorDim κ ε) ∧
      (∀ dims : List ℤ, dims ≠ [] →
        (∀ δ ∈ dims, ∃ κ ε : Fin ν → ℤ, (κ ≠ 0 ∨ ε ≠ 0) ∧
          IsGenericOperatorNeutral p q κ ε ∧ δ = genericOperatorDim κ ε) →
        Δmax ≤ nonlocalEffDim dims) := by
  intro hν
  rcases exists_max_quality_charge_assignment d T hν3 hd_pos hD_last Δmax with
    ⟨p, q, hcan, hch, hprot⟩
  have hgen : ∀ κ ε : Fin ν → ℤ, (κ ≠ 0 ∨ ε ≠ 0) → IsGenericOperatorNeutral p q κ ε →
      Δmax ≤ genericOperatorDim κ ε := by
    intro κ ε hne hneut
    by_contra hlt
    push Not at hlt
    have hmul : twiceGenericOperatorDim κ ε ≤ 2 * Δmax := by
      rw [← two_mul_genericOperatorDim hneut.1]; omega
    rcases hprot κ ε hneut hmul with ⟨hε0, hJ0⟩
    have hε_eq : ε = 0 := funext hε0
    have hκ_ne : κ ≠ 0 := hne.resolve_right (fun h ↦ h hε_eq)
    have hmin := hmin_J κ hκ_ne hJ0
    rw [hε_eq, genericOperatorDim_zero_eps] at hlt
    omega
  refine ⟨p, q, hcan, hch, hgen, fun dims hne hdims ↦ ?_⟩
  refine nonlocalEffDim_ge_of_four_le hne hΔ4 fun δ hδ ↦ ?_
  rcases hdims δ hδ with ⟨κ, ε, hne_op, hneut, rfl⟩
  exact hgen κ ε hne_op hneut

end MaximalQuality

end Papers.arxiv_2205_03428
