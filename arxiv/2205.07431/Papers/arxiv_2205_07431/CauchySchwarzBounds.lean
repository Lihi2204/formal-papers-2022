module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Lund, Thang Pham, Vu Thu, "Radial
   projection theorems in finite spaces", arXiv:2205.07431, https://arxiv.org/abs/2205.07431,
   DOI: https://doi.org/10.1090/proc/17195. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2205_07431.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy–Schwarz Radial Projection Bounds

Elementary Cauchy–Schwarz and collinear-triple counting bounds for discrete radial projections
$\pi^y(E)$ over arbitrary fields and division rings under standard Lean axioms, formalizing
Section 3 and Introduction Theorems 1.5, 1.7, and 1.8 of Ben Lund, Thang Pham, and Vu Thi Huong
Thu, *Radial projection theorems in finite spaces* (`arXiv:2205.07431v2`).

## Main declarations

- **Off-a-line & finite-field bounds**: `card_lt_of_radialProj_lt_of_pointCount_le`,
  `finite_of_card_radialProj_lt_of_pointCount_le`, `ncard_lt_of_radialProj_lt_of_inter_le`,
  `ncard_le_of_radialProj_lt_of_inter_lt`, `card_radialExceptionalLt_lt_div`.
- **On-a-line & quadratic bounds**: `card_le_two_mul_of_disjoint_line`,
  `finite_inter_radialExceptionalLeSet_of_disjoint`,
  `ncard_inter_radialExceptionalLeSet_le_two_mul`,
  `finite_radialExceptionalLtSet_of_pointCount_le_half`,
  `ncard_radialExceptionalLtSet_lt_four_mul_sq`, `ncard_radialExceptionalLtSet_lt_four_mul_sq_nat`,
  `card_radialExceptionalLt_lt_four_mul_sq`, `card_radialExceptionalLt_lt_four_mul_sq_nat`.
- **Subfield subplane sharpness, threshold bound & non-vacuity**: `subfieldPlane`,
  `mem_subfieldPlane_iff`, `card_subfieldPlane`, `pointCount_subfieldPlane_le`,
  `pointCount_subfieldPlane_le_half`, `card_radialProj_subfieldPlane_eq`,
  `subsingleton_radialExceptionalLtSet_half_sqrt`, `ncard_radialExceptionalLtSet_half_sqrt_le_one`,
  `card_radialExceptionalLt_half_sqrt_le_one`, `parabola`, `parabola17`, `card_parabola`,
  `cauchySchwarzBounds_nonvacuity_witness`, `cauchySchwarzBounds_nonvacuity_parabola17`.

## Source correspondence

- `main.tex` (`arXiv:2205.07431v2`):
  - Lemma 3.1 (`\label{lem:TOffALine}`, lines 301–329): `card_lt_of_radialProj_lt_of_pointCount_le`,
    `finite_of_card_radialProj_lt_of_pointCount_le`, `ncard_lt_of_radialProj_lt_of_inter_le`,
    `ncard_le_of_radialProj_lt_of_inter_lt`.
  - Theorem 1.5 (`\label{th:justCS-intro}`, lines 176–181 & 332–335):
    `card_radialExceptionalLt_lt_div`.
  - Lemma 3.2 (`\label{lem:TOnALine}`, lines 342–362): `card_le_two_mul_of_disjoint_line`,
    `finite_inter_radialExceptionalLeSet_of_disjoint`,
    `ncard_inter_radialExceptionalLeSet_le_two_mul`.
  - Theorem 1.8 (`\label{th:3.3intro}`, lines 217–220 & 366–371) & lines 222–223 (subfield
    subplane sharpness): `finite_radialExceptionalLtSet_of_pointCount_le_half`,
    `ncard_radialExceptionalLtSet_lt_four_mul_sq`,
    `ncard_radialExceptionalLtSet_lt_four_mul_sq_nat`,
    `card_radialExceptionalLt_lt_four_mul_sq`, `card_radialExceptionalLt_lt_four_mul_sq_nat`,
    `subfieldPlane`, `card_subfieldPlane`, `pointCount_subfieldPlane_le_half`,
    `card_radialProj_subfieldPlane_eq`.
  - Theorem 1.7 (`\label{prop1.6}`, lines 205–211 & 376–387):
    `subsingleton_radialExceptionalLtSet_half_sqrt`,
    `ncard_radialExceptionalLtSet_half_sqrt_le_one`, `card_radialExceptionalLt_half_sqrt_le_one`.

## Formalization Notes

None.
-/

public section
open scoped Affine
namespace Papers.arxiv_2205_07431

section OffALine
variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

private theorem finite_and_ncard_lt_of_finset_bound {α : Type*} {S : Set α} {B : ℝ}
    (hfin : ∀ T₀ : Finset α, (T₀ : Set α) ⊆ S → (T₀.card : ℝ) < B) :
    S.Finite ∧ (S.ncard : ℝ) < B := by
  have hSfin : S.Finite := by
    by_contra hinf
    obtain ⟨T₀, hT₀S, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊B⌋₊ + 1)
    linarith [hcard ▸ hfin T₀ hT₀S, show B < ((⌊B⌋₊ + 1 : ℕ) : ℝ) by
      push_cast; exact Nat.lt_floor_add_one B]
  exact ⟨hSfin, by rw [← hSfin.coe_toFinset, Set.ncard_coe_finset]; exact hfin _ (by simp)⟩

private theorem sum_radialProj_mul_sub_one_eq_offDiag [DecidableEq V] (E T : Finset V) :
    ∑ y ∈ T, ∑ ℓ ∈ AffineSubspace.radialProjFinset F y E,
        ℓ.pointCount (E.erase y) * (ℓ.pointCount (E.erase y) - 1) =
      ∑ p ∈ E.offDiag, line[F, p.1, p.2].pointCount ((T.erase p.1).erase p.2) := by
  classical
  have hrow : ∀ y ∈ T, ∑ ℓ ∈ AffineSubspace.radialProjFinset F y E,
      ℓ.pointCount (E.erase y) * (ℓ.pointCount (E.erase y) - 1) =
      (E.offDiag.filter fun p ↦ y ≠ p.1 ∧ y ≠ p.2 ∧ y ∈ line[F, p.1, p.2]).card := fun y _ ↦ by
    let S := E.offDiag.filter fun p ↦ y ≠ p.1 ∧ y ≠ p.2 ∧ y ∈ line[F, p.1, p.2]
    have hmap : Set.MapsTo (fun p : V × V ↦ line[F, y, p.1])
        (S : Set (V × V))
        (AffineSubspace.radialProjFinset F y E : Set (AffineSubspace F V)) := by
      intro p hp; simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_offDiag] at hp ⊢
      rw [AffineSubspace.radialProjFinset_def]
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_erase.mpr ⟨hp.2.1.symm, hp.1.1⟩, rfl⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    obtain ⟨hLine, hyℓ, _⟩ := (AffineSubspace.mem_radialProjFinset_iff F y E ℓ).mp hℓ
    rw [AffineSubspace.pointCount_def, Nat.mul_sub_left_distrib, mul_one, ← Finset.offDiag_card]
    refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
    simp only [S, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_erase]
    exact ⟨fun ⟨⟨⟨hp1y, hp1E⟩, hp1ℓ⟩, ⟨⟨hp2y, hp2E⟩, hp2ℓ⟩, h12⟩ ↦
      ⟨⟨⟨hp1E, hp2E, h12⟩, hp1y.symm, hp2y.symm,
        (hLine.eq_affineSpan_pair hp1ℓ hp2ℓ h12).symm ▸ hyℓ⟩,
        hLine.eq_affineSpan_pair hyℓ hp1ℓ hp1y.symm⟩,
      fun ⟨⟨⟨hx₁E, hx₂E, h12⟩, hy1, hy2, hy_in⟩, hline1⟩ ↦ by
        have hspan := (AffineSubspace.isLine_affineSpan_pair h12).eq_affineSpan_pair
          hy_in (left_mem_affineSpan_pair F p.1 p.2) hy1
        exact ⟨⟨⟨hy1.symm, hx₁E⟩, hline1 ▸ right_mem_affineSpan_pair F y p.1⟩,
          ⟨⟨hy2.symm, hx₂E⟩, hline1 ▸ hspan.symm ▸ right_mem_affineSpan_pair F p.1 p.2⟩, h12⟩⟩
  rw [Finset.sum_congr rfl hrow]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.card_filter, AffineSubspace.pointCount_def]
  congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto

private theorem radialProj_pos_of_two_le_card {E : Finset V} (hE2 : 2 ≤ E.card) (y : V) :
    1 ≤ (AffineSubspace.radialProjFinset F y E).card := by
  classical
  obtain ⟨x, hx⟩ : (E.erase y).Nonempty := Finset.card_pos.mp (by
    by_cases hyE : y ∈ E
    · rw [Finset.card_erase_of_mem hyE]; omega
    · rw [Finset.erase_eq_self.mpr hyE]; omega)
  rw [AffineSubspace.radialProjFinset_def, Finset.one_le_card]
  exact ⟨line[F, y, x], Finset.mem_image_of_mem _ hx⟩

private theorem single_center_radialProj_sq_gt [DecidableEq V] {E : Finset V} {C : ℝ}
    (hC1 : 1 < C) (hCE : C < (E.card : ℝ)) {y : V}
    (hy : ((AffineSubspace.radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / C) :
    C * (E.card : ℝ) - (if y ∈ E then 2 * (E.card : ℝ) - (E.card : ℝ) / C else 0) <
      ∑ ℓ ∈ AffineSubspace.radialProjFinset F y E, ((ℓ.pointCount (E.erase y) : ℝ)) ^ 2 := by
  set M : ℝ := (E.card : ℝ) / C; set m : ℕ := (AffineSubspace.radialProjFinset F y E).card
  have hCpos : 0 < C := by linarith
  have hE2 : 2 ≤ E.card := by exact_mod_cast (show (1 : ℝ) < (E.card : ℝ) by linarith)
  have hMpos : 0 < M := div_pos (by linarith) hCpos
  have hm1_nat : 1 ≤ m := radialProj_pos_of_two_le_card hE2 y
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1_nat
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (AffineSubspace.radialProjFinset F y E)
    (fun _ ↦ (1 : ℝ)) (fun ℓ ↦ (ℓ.pointCount (E.erase y) : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hpart : (∑ ℓ ∈ AffineSubspace.radialProjFinset F y E,
      (ℓ.pointCount (E.erase y) : ℝ)) = ((E.erase y).card : ℝ) := by
    exact_mod_cast AffineSubspace.sum_pointCount_erase_radialProjFinset F y E
  rw [hpart] at hcs; refine lt_of_lt_of_le ?_ ((div_le_iff₀' hmpos).mpr hcs); rw [lt_div_iff₀ hmpos]
  split_ifs with hyE
  · rw [Finset.card_erase_of_mem hyE, Nat.cast_sub (by omega : 1 ≤ E.card), Nat.cast_one]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1_nat
    have hME : M < (E.card : ℝ) := div_lt_self (by linarith) hC1
    have hEm : (m : ℝ) < (E.card : ℝ) := lt_trans hy hME
    refine lt_of_lt_of_le ?_ (show ((E.card : ℝ) - (m : ℝ)) ^ 2 ≤ ((E.card : ℝ) - 1) ^ 2 by
      nlinarith)
    rw [show C * (E.card : ℝ) = (E.card : ℝ) ^ 2 / M by dsimp [M]; field_simp]
    have hdiff : ((E.card : ℝ) - (m : ℝ)) ^ 2 -
        ((E.card : ℝ) ^ 2 / M - (2 * (E.card : ℝ) - M)) * (m : ℝ) =
        (M - (m : ℝ)) * ((E.card : ℝ) ^ 2 - (m : ℝ) * M) / M := by field_simp; ring
    have hpos : 0 < (M - (m : ℝ)) * ((E.card : ℝ) ^ 2 - (m : ℝ) * M) / M :=
      div_pos (mul_pos (by linarith) (by nlinarith)) hMpos
    linarith
  · rw [Finset.erase_eq_self.mpr hyE, sub_zero]
    nlinarith [show C * (m : ℝ) < (E.card : ℝ) by
      simpa [M, mul_div_cancel₀ _ hCpos.ne'] using mul_lt_mul_of_pos_left hy hCpos]

/-- **Off-a-line Cauchy–Schwarz bound (finite version)**: if `1 < C < |E|`, `1 ≤ k`, every `y ∈ T`
has `|π^y_F(E)| < |E| / C`, and every line meets `T` in `≤ k` points, `|T| < (C - 1)⁻¹ * k * |E|`.
-/
theorem card_lt_of_radialProj_lt_of_pointCount_le {E T : Finset V} {C : ℝ} {k : ℕ}
    (hC1 : 1 < C) (hCE : C < (E.card : ℝ)) (hk : 1 ≤ k)
    (hproj : ∀ y ∈ T, ((AffineSubspace.radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / C)
    (hline : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → ℓ.pointCount T ≤ k) :
    (T.card : ℝ) < (C - 1)⁻¹ * (k : ℝ) * (E.card : ℝ) := by
  classical
  have hCpos : 0 < C := by linarith
  have hCm1 : 0 < C - 1 := by linarith
  have hEpos : (0 : ℝ) < (E.card : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  by_cases hT : T.Nonempty
  · by_cases hk1_eq : k = 1
    · subst hk1_eq
      have hT_r : (T.card : ℝ) ≤ 1 := by
        exact_mod_cast Finset.card_le_one.mpr fun a ha b hb ↦ by
          by_contra hab
          have hle := hline line[F, a, b] (AffineSubspace.isLine_affineSpan_pair hab)
          have h2 := (AffineSubspace.two_le_pointCount_iff T line[F, a, b]).mpr
            ⟨a, ha, b, hb, hab, left_mem_affineSpan_pair F a b, right_mem_affineSpan_pair F a b⟩
          omega
      simpa using lt_of_le_of_lt hT_r (show (1 : ℝ) < (C - 1)⁻¹ * (1 : ℝ) * (E.card : ℝ) by
        rw [mul_one, show (C - 1)⁻¹ * (E.card : ℝ) = (E.card : ℝ) / (C - 1) by ring,
          lt_div_iff₀ hCm1]; linarith)
    · have hk2 : 2 ≤ k := by omega
      set M : ℝ := (E.card : ℝ) / C
      have hMpos : 0 < M := div_pos hEpos hCpos
      have hTE : T.filter (· ∈ E) = E ∩ T := by ext x; simp [and_comm]
      have hlb : C * (T.card : ℝ) * (E.card : ℝ) -
          2 * (E.card : ℝ) * ((E ∩ T).card : ℝ) + M * ((E ∩ T).card : ℝ) <
          ∑ y ∈ T, ∑ ℓ ∈ AffineSubspace.radialProjFinset F y E,
            ((ℓ.pointCount (E.erase y) : ℝ)) ^ 2 := by
        have hsum_lt := Finset.sum_lt_sum_of_nonempty hT fun y hyT ↦
          single_center_radialProj_sq_gt (F := F) hC1 hCE (hproj y hyT)
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, hTE] at hsum_lt; linarith
      have hub_nat : ∑ y ∈ T, ∑ ℓ ∈ AffineSubspace.radialProjFinset F y E,
          (ℓ.pointCount (E.erase y)) ^ 2 ≤ (∑ y ∈ T, (E.erase y).card) +
            ∑ p ∈ E.offDiag, (k - (if p.1 ∈ T then 1 else 0) - (if p.2 ∈ T then 1 else 0)) := by
        have hsq_split : ∑ y ∈ T, ∑ ℓ ∈ AffineSubspace.radialProjFinset F y E,
            (ℓ.pointCount (E.erase y)) ^ 2 = (∑ y ∈ T, (E.erase y).card) +
              ∑ p ∈ E.offDiag, line[F, p.1, p.2].pointCount ((T.erase p.1).erase p.2) := by
          rw [← sum_radialProj_mul_sub_one_eq_offDiag (F := F) E T, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [← AffineSubspace.sum_pointCount_erase_radialProjFinset F y E,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rcases ℓ.pointCount (E.erase y) with _ | n
          · simp
          · simp; ring
        rw [hsq_split]; refine Nat.add_le_add_left (Finset.sum_le_sum fun p hp ↦ ?_) _
        rcases Finset.mem_offDiag.mp hp with ⟨_, _, hne⟩
        rw [AffineSubspace.pointCount_erase_eq_sub_ite (K := F)
            (right_mem_affineSpan_pair F p.1 p.2) (T.erase p.1),
          AffineSubspace.pointCount_erase_eq_sub_ite (K := F)
            (left_mem_affineSpan_pair F p.1 p.2) T,
          show (if p.2 ∈ T.erase p.1 then 1 else 0) = if p.2 ∈ T then 1 else 0 by
            simp [Finset.mem_erase, hne.symm]]
        have hle := hline line[F, p.1, p.2] (AffineSubspace.isLine_affineSpan_pair hne); omega
      have hdiag_real : (∑ y ∈ T, ((E.erase y).card : ℝ)) =
          (T.card : ℝ) * (E.card : ℝ) - ((E ∩ T).card : ℝ) := by
        have hpt : ∀ y ∈ T, ((E.erase y).card : ℝ) = (E.card : ℝ) - (if y ∈ E then 1 else 0) :=
          fun y _ ↦ by
            split_ifs with hyE
            · rw [Finset.card_erase_of_mem hyE, Nat.cast_sub (Finset.one_le_card.mpr ⟨y, hyE⟩),
                Nat.cast_one]
            · rw [Finset.erase_eq_self.mpr hyE, sub_zero]
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hTE]
      have hE1 : 1 ≤ E.card := by exact_mod_cast hEpos
      have hsum1 : (∑ p ∈ E.offDiag, if p.1 ∈ T then (1 : ℝ) else 0) =
          ((E.card : ℝ) - 1) * ((E ∩ T).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hbij : (E.offDiag.filter fun p ↦ p.1 ∈ T).card =
            ((E ∩ T).sigma fun x ↦ E.erase x).card :=
          Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
            (fun p hp ↦ by
              rcases Finset.mem_filter.mp hp with ⟨hp0, hpT⟩
              rcases Finset.mem_offDiag.mp hp0 with ⟨hp1, hp2, hne⟩
              exact Finset.mem_sigma.mpr ⟨Finset.mem_inter.mpr ⟨hp1, hpT⟩,
                Finset.mem_erase.mpr ⟨hne.symm, hp2⟩⟩)
            (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.mp h).2))
            (fun q hq ↦ ⟨(q.1, q.2), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
              ⟨(Finset.mem_inter.mp (Finset.mem_sigma.mp hq).1).1,
                (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).2,
                (Finset.mem_erase.mp (Finset.mem_sigma.mp hq).2).1.symm⟩,
              (Finset.mem_inter.mp (Finset.mem_sigma.mp hq).1).2⟩, rfl⟩)
        rw [hbij, Finset.card_sigma, Finset.sum_congr rfl fun x hx ↦
          Finset.card_erase_of_mem (Finset.mem_inter.mp hx).1, Finset.sum_const, smul_eq_mul,
          Nat.cast_mul, Nat.cast_sub hE1, Nat.cast_one, mul_comm]
      have hsum2 : (∑ p ∈ E.offDiag, if p.2 ∈ T then (1 : ℝ) else 0) =
          ((E.card : ℝ) - 1) * ((E ∩ T).card : ℝ) := by
        rw [← hsum1]; exact Finset.sum_equiv (Equiv.prodComm V V)
          (fun p ↦ by simp [Finset.mem_offDiag, and_left_comm, eq_comm]) (fun _ _ ↦ rfl)
      have hoff_real :
          (∑ p ∈ E.offDiag,
            ((k - (if p.1 ∈ T then 1 else 0) - (if p.2 ∈ T then 1 else 0) : ℕ) : ℝ)) =
          (k : ℝ) * (E.card : ℝ) * ((E.card : ℝ) - 1) -
            2 * ((E.card : ℝ) - 1) * ((E ∩ T).card : ℝ) := by
        have hpt : ∀ p ∈ E.offDiag,
            ((k - (if p.1 ∈ T then 1 else 0) - (if p.2 ∈ T then 1 else 0) : ℕ) : ℝ) =
              (k : ℝ) - (if p.1 ∈ T then 1 else 0) - (if p.2 ∈ T then 1 else 0) := fun p _ ↦ by
          split_ifs <;> · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
          Nat.cast_sub (by nlinarith : E.card ≤ E.card * E.card), Nat.cast_mul, hsum1, hsum2]; ring
      have hcast : ∑ y ∈ T, ∑ ℓ ∈ AffineSubspace.radialProjFinset F y E,
          ((ℓ.pointCount (E.erase y) : ℝ)) ^ 2 ≤ (∑ y ∈ T, ((E.erase y).card : ℝ)) +
            ∑ p ∈ E.offDiag,
              ((k - (if p.1 ∈ T then 1 else 0) - (if p.2 ∈ T then 1 else 0) : ℕ) : ℝ) := by
        exact_mod_cast hub_nat
      have hET_le_E : ((E ∩ T).card : ℝ) ≤ (E.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : 0 ≤ M * ((E ∩ T).card : ℝ) := by positivity
      have h2 : ((E ∩ T).card : ℝ) ≤ (k : ℝ) * (E.card : ℝ) := by nlinarith
      have hcomb : (C - 1) * (T.card : ℝ) * (E.card : ℝ) < (k : ℝ) * (E.card : ℝ) ^ 2 := by linarith
      rw [show (C - 1)⁻¹ * (k : ℝ) * (E.card : ℝ) = ((k : ℝ) * (E.card : ℝ)) / (C - 1) by ring,
        lt_div_iff₀' hCm1]; nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.card_empty, Nat.cast_zero]; positivity

private theorem finite_and_ncard_lt_of_radialProj_lt_of_inter_le {E : Finset V} {C : ℝ} {k : ℕ}
    (hC1 : 1 < C) (hCE : C < (E.card : ℝ)) (hk : 1 ≤ k) {T : Set V}
    (hproj : ∀ y ∈ T, ((AffineSubspace.radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / C)
    (hline : ∀ ℓ : AffineSubspace F V, ℓ.IsLine →
      ((ℓ : Set V) ∩ T).Finite ∧ ((ℓ : Set V) ∩ T).ncard ≤ k) :
    T.Finite ∧ (T.ncard : ℝ) < (C - 1)⁻¹ * (k : ℝ) * (E.card : ℝ) := by
  refine finite_and_ncard_lt_of_finset_bound fun T₀ hT₀ ↦
    card_lt_of_radialProj_lt_of_pointCount_le (F := F) hC1 hCE hk
      (fun y hy ↦ hproj y (hT₀ hy)) fun ℓ hℓ ↦ ?_
  classical
  have hsub : ((T₀.filter (· ∈ ℓ) : Finset V) : Set V) ⊆ (ℓ : Set V) ∩ T := fun x hx ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at hx; exact ⟨hx.2, hT₀ hx.1⟩
  rw [AffineSubspace.pointCount_def, ← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (hline ℓ hℓ).1).trans (hline ℓ hℓ).2

/-- **Automatic finiteness for the off-a-line Cauchy–Schwarz bound**. -/
theorem finite_of_card_radialProj_lt_of_pointCount_le {E : Finset V} {C : ℝ} {k : ℕ}
    (hC1 : 1 < C) (hCE : C < (E.card : ℝ)) (hk : 1 ≤ k) {T : Set V}
    (hproj : ∀ y ∈ T, ((AffineSubspace.radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / C)
    (hline : ∀ ℓ : AffineSubspace F V, ℓ.IsLine →
      ((ℓ : Set V) ∩ T).Finite ∧ ((ℓ : Set V) ∩ T).ncard ≤ k) : T.Finite :=
  (finite_and_ncard_lt_of_radialProj_lt_of_inter_le hC1 hCE hk hproj hline).1

/-- **Off-a-line Cauchy–Schwarz bound (`Set V` form, strict conclusion)**. -/
theorem ncard_lt_of_radialProj_lt_of_inter_le {E : Finset V} {C : ℝ} {k : ℕ}
    (hC1 : 1 < C) (hCE : C < (E.card : ℝ)) (hk : 1 ≤ k) {T : Set V}
    (hproj : ∀ y ∈ T, ((AffineSubspace.radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / C)
    (hline : ∀ ℓ : AffineSubspace F V, ℓ.IsLine →
      ((ℓ : Set V) ∩ T).Finite ∧ ((ℓ : Set V) ∩ T).ncard ≤ k) :
    (T.ncard : ℝ) < (C - 1)⁻¹ * (k : ℝ) * (E.card : ℝ) :=
  (finite_and_ncard_lt_of_radialProj_lt_of_inter_le hC1 hCE hk hproj hline).2

/-- **Off-a-line Cauchy–Schwarz bound (`Set V` literal `< k` / `≤` form)**. -/
theorem ncard_le_of_radialProj_lt_of_inter_lt {E : Finset V} {C : ℝ} {k : ℕ}
    (hC1 : 1 < C) (hCE : C < (E.card : ℝ)) (hk : 1 ≤ k) {T : Set V}
    (hproj : ∀ y ∈ T, ((AffineSubspace.radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / C)
    (hline : ∀ ℓ : AffineSubspace F V, ℓ.IsLine →
      ((ℓ : Set V) ∩ T).Finite ∧ ((ℓ : Set V) ∩ T).ncard < k) :
    T.Finite ∧ (T.ncard : ℝ) ≤ (C - 1)⁻¹ * (k : ℝ) * (E.card : ℝ) :=
  let h := finite_and_ncard_lt_of_radialProj_lt_of_inter_le (F := F) hC1 hCE hk hproj
    fun ℓ hℓ ↦ ⟨(hline ℓ hℓ).1, le_of_lt (hline ℓ hℓ).2⟩
  ⟨h.1, le_of_lt h.2⟩

end OffALine

/-- **Finite-field Cauchy–Schwarz exceptional-set bound**: in a finite vector space `V` over a
finite field `F`, for `1 < C < |E|`, `|{y ∈ V | |π^y_F(E)| < |E| / C}| < (C - 1)⁻¹ * |F| * |E|`. -/
theorem card_radialExceptionalLt_lt_div {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] {E : Finset V} {C : ℝ} (hC1 : 1 < C) (hCE : C < (E.card : ℝ)) :
    ((radialExceptionalLt F E ((E.card : ℝ) / C)).card : ℝ) <
      (C - 1)⁻¹ * (Fintype.card F : ℝ) * (E.card : ℝ) :=
  card_lt_of_radialProj_lt_of_pointCount_le (F := F) hC1 hCE Fintype.card_pos
    (fun y hy ↦ (mem_radialExceptionalLt_iff F E ((E.card : ℝ) / C) y).mp hy) fun ℓ hℓ ↦
    (AffineSubspace.pointCount_mono (Finset.subset_univ _) ℓ).trans_eq
      (AffineSubspace.pointCount_univ_of_isLine hℓ)

section OnALine
variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- **On-a-line Cauchy–Schwarz bound (finite subset form)**: if a line `ℓ` is disjoint from `E`,
`0 ≤ M < |E| / 2`, and `S ⊆ ℓ ∩ {y | |π^y_F(E)| ≤ M}`, then `(S.card : ℝ) ≤ 2 * M`. -/
theorem card_le_two_mul_of_disjoint_line {E S : Finset V} {ℓ : AffineSubspace F V}
    (hℓ : ℓ.IsLine) (hdisj : Disjoint (ℓ : Set V) (E : Set V)) {M : ℝ} (hM0 : 0 ≤ M)
    (hME : M < (E.card : ℝ) / 2)
    (hS : (S : Set V) ⊆ (ℓ : Set V) ∩ radialExceptionalLeSet F E M) : (S.card : ℝ) ≤ 2 * M := by
  classical
  have hEpos : (0 : ℝ) < (E.card : ℝ) := by linarith
  have hE1 : 1 ≤ E.card := by exact_mod_cast hEpos
  by_cases hS_ne : S.Nonempty
  · by_cases hMpos : 0 < M
    · have hR_eq := sum_radialProj_mul_sub_one_eq_offDiag (F := F) E S
      have hle_one : ∀ p ∈ E.offDiag,
          line[F, p.1, p.2].pointCount ((S.erase p.1).erase p.2) ≤ 1 := fun p hp ↦ by
        rcases Finset.mem_offDiag.mp hp with ⟨hp1, _, hne⟩
        rw [AffineSubspace.pointCount_def, Finset.card_le_one]
        intro a ha b hb; simp only [Finset.mem_filter, Finset.mem_erase] at ha hb
        exact AffineSubspace.subsingleton_inter_of_isLine_ne hℓ
          (AffineSubspace.isLine_affineSpan_pair hne)
          (fun heq ↦ Set.disjoint_left.mp hdisj (heq ▸ left_mem_affineSpan_pair F p.1 p.2) hp1)
          ⟨(hS ha.1.2.2).1, ha.2⟩ ⟨(hS hb.1.2.2).1, hb.2⟩
      have hR_ub : ∑ p ∈ E.offDiag, line[F, p.1, p.2].pointCount ((S.erase p.1).erase p.2) ≤
          E.card * (E.card - 1) :=
        (Finset.sum_le_sum hle_one).trans_eq (by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.offDiag_card,
            Nat.mul_sub_left_distrib, mul_one])
      have hper : ∀ y ∈ S, (1 / 2 : ℝ) * (E.card : ℝ) ^ 2 / M <
          ((∑ ℓ' ∈ AffineSubspace.radialProjFinset F y E,
            ℓ'.pointCount (E.erase y) * (ℓ'.pointCount (E.erase y) - 1) : ℕ) : ℝ) :=
        fun y hyS ↦ by
        have hy_notE : y ∉ E := fun hyE ↦ Set.disjoint_left.mp hdisj (hS hyS).1 hyE
        rw [Finset.erase_eq_self.mpr hy_notE]
        have hyM := (mem_radialExceptionalLeSet_iff F E M y).mp (hS hyS).2
        have hpart : ∑ ℓ' ∈ AffineSubspace.radialProjFinset F y E, (ℓ'.pointCount E : ℝ) =
            (E.card : ℝ) := by
          have h0 := AffineSubspace.sum_pointCount_erase_radialProjFinset F y E
          rw [Finset.erase_eq_self.mpr hy_notE] at h0; exact_mod_cast h0
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (AffineSubspace.radialProjFinset F y E)
          (fun _ ↦ (1 : ℝ)) (fun ℓ' ↦ (ℓ'.pointCount E : ℝ))
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hpart] at hcs
        have hsq : (E.card : ℝ) ^ 2 / M ≤
            ∑ ℓ' ∈ AffineSubspace.radialProjFinset F y E, (ℓ'.pointCount E : ℝ) ^ 2 :=
          (div_le_iff₀' hMpos).mpr (hcs.trans (mul_le_mul_of_nonneg_right hyM
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
        have hcast_eq :
            ((∑ ℓ' ∈ AffineSubspace.radialProjFinset F y E,
              ℓ'.pointCount E * (ℓ'.pointCount E - 1) : ℕ) : ℝ) =
            (∑ ℓ' ∈ AffineSubspace.radialProjFinset F y E, (ℓ'.pointCount E : ℝ) ^ 2) -
              (E.card : ℝ) := by
          rw [← hpart, Nat.cast_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ℓ' hℓ' ↦ ?_
          obtain ⟨_, _, x, hxE, _, hxℓ'⟩ :=
            (AffineSubspace.mem_radialProjFinset_iff F y E ℓ').mp hℓ'
          have h1 : 1 ≤ ℓ'.pointCount E := by
            rw [AffineSubspace.pointCount_def, Finset.one_le_card]
            exact ⟨x, Finset.mem_filter.mpr ⟨hxE, hxℓ'⟩⟩
          rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one]; ring
        rw [hcast_eq]
        have hhalf : (1 / 2 : ℝ) * (E.card : ℝ) ^ 2 / M = (E.card : ℝ) ^ 2 / M / 2 := by ring
        have hdiff : (E.card : ℝ) < (E.card : ℝ) ^ 2 / M / 2 := by
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2), lt_div_iff₀ hMpos]; nlinarith
        linarith
      have hR_lb : (1 / 2 : ℝ) * (S.card : ℝ) * (E.card : ℝ) ^ 2 / M <
          ((∑ y ∈ S, ∑ ℓ' ∈ AffineSubspace.radialProjFinset F y E,
            ℓ'.pointCount (E.erase y) * (ℓ'.pointCount (E.erase y) - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]; have hsum_lt := Finset.sum_lt_sum_of_nonempty hS_ne hper
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
        rwa [show (S.card : ℝ) * ((1 / 2 : ℝ) * (E.card : ℝ) ^ 2 / M) =
          (1 / 2 : ℝ) * (S.card : ℝ) * (E.card : ℝ) ^ 2 / M by ring] at hsum_lt
      have hR_ub_real : ((∑ y ∈ S, ∑ ℓ' ∈ AffineSubspace.radialProjFinset F y E,
          ℓ'.pointCount (E.erase y) * (ℓ'.pointCount (E.erase y) - 1) : ℕ) : ℝ) <
          (E.card : ℝ) ^ 2 := by
        rw [hR_eq]; have h1 := (Nat.cast_le (α := ℝ)).mpr hR_ub
        rw [Nat.cast_mul, Nat.cast_sub hE1, Nat.cast_one] at h1; nlinarith
      have hlt := (div_lt_iff₀ hMpos).mp (lt_trans hR_lb hR_ub_real)
      nlinarith [show (0 : ℝ) < (E.card : ℝ) ^ 2 by positivity]
    · obtain ⟨y, hyS⟩ := hS_ne; obtain ⟨x, hxE⟩ := Finset.card_pos.mp hE1
      have hxy : x ≠ y := fun h ↦ Set.disjoint_left.mp hdisj (hS hyS).1 (h ▸ hxE)
      have h1 : (1 : ℝ) ≤ ((AffineSubspace.radialProjFinset F y E).card : ℝ) := by
        exact_mod_cast (show 1 ≤ (AffineSubspace.radialProjFinset F y E).card by
          rw [AffineSubspace.radialProjFinset_def, Finset.one_le_card]
          exact ⟨line[F, y, x], Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxy, hxE⟩)⟩)
      have h0 : ((AffineSubspace.radialProjFinset F y E).card : ℝ) ≤ 0 := by
        simpa [le_antisymm (not_lt.mp hMpos) hM0] using
          (mem_radialExceptionalLeSet_iff F E M y).mp (hS hyS).2
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS_ne, Finset.card_empty, Nat.cast_zero]; linarith

/-- **Automatic finiteness for the on-a-line Cauchy–Schwarz bound**. -/
theorem finite_inter_radialExceptionalLeSet_of_disjoint {E : Finset V} {ℓ : AffineSubspace F V}
    (hℓ : ℓ.IsLine) (hdisj : Disjoint (ℓ : Set V) (E : Set V)) {M : ℝ} (hM0 : 0 ≤ M)
    (hME : M < (E.card : ℝ) / 2) : ((ℓ : Set V) ∩ radialExceptionalLeSet F E M).Finite :=
  (finite_and_ncard_lt_of_finset_bound (B := 2 * M + 1) fun S hS ↦ by
    linarith [card_le_two_mul_of_disjoint_line hℓ hdisj hM0 hME hS]).1

/-- **On-a-line Cauchy–Schwarz bound**: for a line `ℓ` disjoint from `E` and `0 ≤ M < |E| / 2`,
`ℓ ∩ {y | |π^y_F(E)| ≤ M}` has cardinality at most `2 * M`. -/
theorem ncard_inter_radialExceptionalLeSet_le_two_mul {E : Finset V} {ℓ : AffineSubspace F V}
    (hℓ : ℓ.IsLine) (hdisj : Disjoint (ℓ : Set V) (E : Set V)) {M : ℝ} (hM0 : 0 ≤ M)
    (hME : M < (E.card : ℝ) / 2) :
    (((ℓ : Set V) ∩ radialExceptionalLeSet F E M).ncard : ℝ) ≤ 2 * M := by
  have hfin := finite_inter_radialExceptionalLeSet_of_disjoint hℓ hdisj hM0 hME
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact card_le_two_mul_of_disjoint_line hℓ hdisj hM0 hME (by simp)

end OnALine

section QuadraticBound
variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

private theorem finite_and_ncard_radialExceptionalLtSet_lt_four_mul_sq [Nontrivial V]
    {E : Finset V}
    (hE : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → (ℓ.pointCount E : ℝ) ≤ (E.card : ℝ) / 2)
    {M : ℝ} (hM0 : 0 < M) (hME : M < (E.card : ℝ) / 4) :
    (radialExceptionalLtSet F E M).Finite ∧
      ((radialExceptionalLtSet F E M).ncard : ℝ) < 4 * M ^ 2 := by
  classical
  have hE_pos : 0 < E.card := by
    by_contra h0
    have hEc : E.card = 0 := by omega
    rw [hEc, Nat.cast_zero, zero_div] at hME
    linarith
  have hE2 : 2 ≤ E.card := by
    by_contra hlt
    have hE1 : E.card = 1 := by omega
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hE1
    obtain ⟨y, hyx⟩ := exists_ne x
    have hle := hE line[F, x, y] (AffineSubspace.isLine_affineSpan_pair hyx.symm)
    have hpc : line[F, x, y].pointCount {x} = 1 := by
      rw [AffineSubspace.pointCount_def, Finset.filter_singleton]
      simp [left_mem_affineSpan_pair F x y]
    rw [hpc, Finset.card_singleton, Nat.cast_one] at hle
    linarith
  by_cases hM_le : M ≤ 1
  · have hempty : radialExceptionalLtSet F E M = ∅ := by
      ext y; simp only [mem_radialExceptionalLtSet_iff, Set.mem_empty_iff_false, iff_false, not_lt]
      have hpos : (1 : ℝ) ≤ ((AffineSubspace.radialProjFinset F y E).card : ℝ) := by
        exact_mod_cast radialProj_pos_of_two_le_card (F := F) hE2 y
      exact hM_le.trans hpos
    rw [hempty]; exact ⟨Set.finite_empty, by rw [Set.ncard_empty, Nat.cast_zero]; positivity⟩
  · push Not at hM_le
    have hMgt1 : 1 < M := hM_le
    set C : ℝ := (E.card : ℝ) / M
    have hC4 : 4 < C := by rw [lt_div_iff₀ hM0]; linarith
    have hC1 : 1 < C := by linarith
    have hCE : C < (E.card : ℝ) := by rw [div_lt_iff₀ hM0]; nlinarith
    have hk_ge : 1 ≤ ⌊2 * M⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
    have hproj : ∀ y ∈ radialExceptionalLtSet F E M,
        ((AffineSubspace.radialProjFinset F y E).card : ℝ) < (E.card : ℝ) / C :=
      fun y hy ↦ by
      rw [show (E.card : ℝ) / C = M by
        dsimp [C]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by linarith : (E.card : ℝ) ≠ 0)]]
      exact (mem_radialExceptionalLtSet_iff F E M y).mp hy
    have hline : ∀ ℓ : AffineSubspace F V, ℓ.IsLine →
        ((ℓ : Set V) ∩ radialExceptionalLtSet F E M).Finite ∧
          ((ℓ : Set V) ∩ radialExceptionalLtSet F E M).ncard ≤ ⌊2 * M⌋₊ := fun ℓ hℓ ↦ by
      let E' : Finset V := E.filter fun x ↦ x ∉ ℓ
      have hdisj : Disjoint (ℓ : Set V) (E' : Set V) :=
        Set.disjoint_left.mpr fun x hxℓ hxE' ↦ (Finset.mem_filter.mp hxE').2 hxℓ
      have hE'_card : (E'.card : ℝ) = (E.card : ℝ) - (ℓ.pointCount E : ℝ) := by
        have hsum := Finset.card_filter_add_card_filter_not (s := E) (p := (· ∈ ℓ))
        rw [← AffineSubspace.pointCount_def] at hsum
        rw [show E'.card = E.card - ℓ.pointCount E by dsimp [E']; omega,
          Nat.cast_sub (AffineSubspace.pointCount_le_card E ℓ)]
      have hME' : M < (E'.card : ℝ) / 2 := by linarith [hE ℓ hℓ]
      have hsub : (ℓ : Set V) ∩ radialExceptionalLtSet F E M ⊆
          (ℓ : Set V) ∩ radialExceptionalLeSet F E' M := fun y hy ↦ ⟨hy.1, by
        rw [mem_radialExceptionalLeSet_iff]
        exact (show ((AffineSubspace.radialProjFinset F y E').card : ℝ) ≤
            ((AffineSubspace.radialProjFinset F y E).card : ℝ) by
          exact_mod_cast Finset.card_le_card
            (AffineSubspace.radialProjFinset_mono F y (Finset.filter_subset _ _))).trans
          (le_of_lt ((mem_radialExceptionalLtSet_iff F E M y).mp hy.2))⟩
      have hfin' := finite_inter_radialExceptionalLeSet_of_disjoint hℓ hdisj (by linarith) hME'
      have hnc' := ncard_inter_radialExceptionalLeSet_le_two_mul hℓ hdisj (by linarith) hME'
      exact ⟨hfin'.subset hsub, (Nat.le_floor_iff (by linarith : (0 : ℝ) ≤ 2 * M)).mpr
        ((Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin')).trans hnc')⟩
    have ⟨hfin, hlt⟩ :=
      finite_and_ncard_lt_of_radialProj_lt_of_inter_le (F := F) hC1 hCE hk_ge hproj hline
    have hCm1 : 0 < C - 1 := by linarith
    refine ⟨hfin, lt_trans hlt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (inv_nonneg.mpr hCm1.le))
      (Nat.cast_nonneg _)) ?_)⟩
    rw [show (C - 1)⁻¹ * (2 * M) * (E.card : ℝ) = (2 * M * (E.card : ℝ)) / (C - 1) by ring,
      div_lt_iff₀ hCm1]; nlinarith [show C * M = (E.card : ℝ) from div_mul_cancel₀ _ hM0.ne']

/-- **Automatic finiteness for the general quadratic radial projection bound**. -/
theorem finite_radialExceptionalLtSet_of_pointCount_le_half [Nontrivial V] {E : Finset V}
    (hE : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → (ℓ.pointCount E : ℝ) ≤ (E.card : ℝ) / 2)
    {M : ℝ} (hM0 : 0 < M) (hME : M < (E.card : ℝ) / 4) : (radialExceptionalLtSet F E M).Finite :=
  (finite_and_ncard_radialExceptionalLtSet_lt_four_mul_sq hE hM0 hME).1

/-- **General quadratic radial projection bound (real threshold, `Set V` form)**. -/
theorem ncard_radialExceptionalLtSet_lt_four_mul_sq [Nontrivial V] {E : Finset V}
    (hE : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → (ℓ.pointCount E : ℝ) ≤ (E.card : ℝ) / 2)
    {M : ℝ} (hM0 : 0 < M) (hME : M < (E.card : ℝ) / 4) :
    ((radialExceptionalLtSet F E M).ncard : ℝ) < 4 * M ^ 2 :=
  (finite_and_ncard_radialExceptionalLtSet_lt_four_mul_sq hE hM0 hME).2

/-- **General quadratic radial projection bound (integer threshold, `Set V` form)**. -/
theorem ncard_radialExceptionalLtSet_lt_four_mul_sq_nat {E : Finset V}
    (hE : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → (ℓ.pointCount E : ℝ) ≤ (E.card : ℝ) / 2)
    {M : ℕ} (hM1 : 1 ≤ M) (hME : (M : ℝ) < (E.card : ℝ) / 4) :
    (radialExceptionalLtSet F E (M : ℝ)).ncard < 4 * M ^ 2 := by
  have hE4 : 4 < E.card := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    exact_mod_cast (by linarith : (4 : ℝ) < (E.card : ℝ))
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  let _ : Nontrivial V := ⟨⟨a, b, hab⟩⟩
  exact_mod_cast ncard_radialExceptionalLtSet_lt_four_mul_sq hE (by exact_mod_cast hM1) hME

/-- **General quadratic radial projection bound (real threshold, `Finset` form)**. -/
theorem card_radialExceptionalLt_lt_four_mul_sq [Nontrivial V] [Fintype V] {E : Finset V}
    (hE : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → (ℓ.pointCount E : ℝ) ≤ (E.card : ℝ) / 2)
    {M : ℝ} (hM0 : 0 < M) (hME : M < (E.card : ℝ) / 4) :
    ((radialExceptionalLt F E M).card : ℝ) < 4 * M ^ 2 := by
  have h := ncard_radialExceptionalLtSet_lt_four_mul_sq hE hM0 hME
  rwa [← coe_radialExceptionalLt F E M, Set.ncard_coe_finset] at h

/-- **General quadratic radial projection bound (integer threshold, `Finset` form)**. -/
theorem card_radialExceptionalLt_lt_four_mul_sq_nat [Fintype V] {E : Finset V}
    (hE : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → (ℓ.pointCount E : ℝ) ≤ (E.card : ℝ) / 2)
    {M : ℕ} (hM1 : 1 ≤ M) (hME : (M : ℝ) < (E.card : ℝ) / 4) :
    (radialExceptionalLt F E (M : ℝ)).card < 4 * M ^ 2 := by
  have h := ncard_radialExceptionalLtSet_lt_four_mul_sq_nat hE hM1 hME
  rwa [← coe_radialExceptionalLt F E (M : ℝ), Set.ncard_coe_finset] at h

end QuadraticBound

section SubfieldSharpness

private noncomputable def embedSubfieldPlane (p : ℕ) [Fact p.Prime] (x : Fin 2 → ZMod p) :
    Fin 2 → GaloisField p 2 := fun i ↦ algebraMap (ZMod p) (GaloisField p 2) (x i)

private theorem embedSubfieldPlane_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (embedSubfieldPlane p) := fun _ _ h ↦
  funext fun i ↦ (algebraMap (ZMod p) (GaloisField p 2)).injective (congrFun h i)

private theorem embedSubfieldPlane_mem_span_iff (p : ℕ) [Fact p.Prime]
    {u v w : Fin 2 → ZMod p} (huv : u ≠ v) :
    embedSubfieldPlane p w ∈
        line[GaloisField p 2, embedSubfieldPlane p u, embedSubfieldPlane p v] ↔
      w ∈ line[ZMod p, u, v] := by
  let ι := algebraMap (ZMod p) (GaloisField p 2)
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hdir := AffineSubspace.vsub_mem_direction hw (right_mem_affineSpan_pair _ _ _)
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
    obtain ⟨c, hc⟩ := hdir
    have ⟨i₀, hi₀⟩ : ∃ i : Fin 2, u i ≠ v i := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    have hdiff_ne : u i₀ - v i₀ ≠ 0 := sub_ne_zero.mpr hi₀
    have hc_i : ∀ i : Fin 2, c * ι (u i - v i) = ι (w i - v i) := fun i ↦ by
      simpa [embedSubfieldPlane, ι, map_sub] using congrFun hc i
    let t : ZMod p := (w i₀ - v i₀) * (u i₀ - v i₀)⁻¹
    have hc_eq : c = ι t := mul_right_cancel₀
      (fun h0 ↦ hdiff_ne (ι.injective (h0.trans (map_zero ι).symm)))
      (by rw [hc_i i₀]; dsimp [t]; rw [← map_mul, mul_assoc, inv_mul_cancel₀ hdiff_ne, mul_one])
    have hw_dir : w -ᵥ v ∈ (line[ZMod p, u, v]).direction := by
      rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
      refine ⟨t, funext fun i ↦ ι.injective ?_⟩
      change ι (t * (u i - v i)) = ι (w i - v i); rw [map_mul, ← hc_eq]; exact hc_i i
    simpa [vsub_vadd] using
      AffineSubspace.vadd_mem_of_mem_direction hw_dir (right_mem_affineSpan_pair _ _ _)
  · have hdir := AffineSubspace.vsub_mem_direction hw (right_mem_affineSpan_pair _ _ _)
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
    obtain ⟨t, ht⟩ := hdir
    have hw_dir : embedSubfieldPlane p w -ᵥ embedSubfieldPlane p v ∈
        (line[GaloisField p 2, embedSubfieldPlane p u, embedSubfieldPlane p v]).direction := by
      rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
      exact ⟨ι t, funext fun i ↦ by
        simpa [embedSubfieldPlane, ι, map_sub, map_mul] using congrArg ι (congrFun ht i)⟩
    simpa [vsub_vadd] using
      AffineSubspace.vadd_mem_of_mem_direction hw_dir (right_mem_affineSpan_pair _ _ _)

/-- The embedded `𝔽_p`-subplane inside `𝔽_{p²}² = (Fin 2 → GaloisField p 2)`. -/
noncomputable def subfieldPlane (p : ℕ) [Fact p.Prime] : Finset (Fin 2 → GaloisField p 2) := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  classical exact Finset.univ.image (embedSubfieldPlane p)

/-- Membership characterization for `subfieldPlane p`. -/
@[simp, grind =]
theorem mem_subfieldPlane_iff (p : ℕ) [Fact p.Prime] (x : Fin 2 → GaloisField p 2) :
    x ∈ subfieldPlane p ↔ ∃ u : Fin 2 → ZMod p,
      (fun i ↦ algebraMap (ZMod p) (GaloisField p 2) (u i)) = x := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  classical change x ∈ Finset.univ.image (embedSubfieldPlane p) ↔ _
  simp only [Finset.mem_image, Finset.mem_univ, true_and]; rfl

/-- The embedded subplane `subfieldPlane p` has cardinality `p ^ 2`. -/
theorem card_subfieldPlane (p : ℕ) [Fact p.Prime] : (subfieldPlane p).card = p ^ 2 := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  classical
  change (Finset.univ.image (embedSubfieldPlane p)).card = p ^ 2
  rw [Finset.card_image_of_injective _ (embedSubfieldPlane_injective p), Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Every affine line in `(Fin 2 → GaloisField p 2)` meets `subfieldPlane p` in `≤ p` points. -/
theorem pointCount_subfieldPlane_le (p : ℕ) [Fact p.Prime]
    (ℓ : AffineSubspace (GaloisField p 2) (Fin 2 → GaloisField p 2)) (hℓ : ℓ.IsLine) :
    ℓ.pointCount (subfieldPlane p) ≤ p := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  classical
  by_cases h2 : 2 ≤ ℓ.pointCount (subfieldPlane p)
  · obtain ⟨x, hxE, y, hyE, hxy, hxℓ, hyℓ⟩ :=
      (AffineSubspace.two_le_pointCount_iff (subfieldPlane p) ℓ).mp h2
    obtain ⟨u, rfl⟩ := (mem_subfieldPlane_iff p x).mp hxE
    obtain ⟨v, rfl⟩ := (mem_subfieldPlane_iff p y).mp hyE
    have huv : u ≠ v := fun h ↦ hxy (by rw [h])
    have hℓ_eq := hℓ.eq_affineSpan_pair hxℓ hyℓ hxy
    have hsub : (subfieldPlane p).filter (· ∈ ℓ) ⊆
        (Finset.univ.filter (· ∈ line[ZMod p, u, v])).image (embedSubfieldPlane p) := fun z hz ↦ by
      rcases Finset.mem_filter.mp hz with ⟨hzE, hzℓ⟩
      obtain ⟨w, rfl⟩ := (mem_subfieldPlane_iff p z).mp hzE
      exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        (embedSubfieldPlane_mem_span_iff p huv).mp (hℓ_eq ▸ hzℓ)⟩, rfl⟩
    have h0 := AffineSubspace.pointCount_univ_of_isLine
      (AffineSubspace.isLine_affineSpan_pair (K := ZMod p) huv)
    rw [AffineSubspace.pointCount_def, ZMod.card] at h0; rw [AffineSubspace.pointCount_def]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq h0)
  · have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le; omega

/-- Every affine line in `(Fin 2 → GaloisField p 2)` contains `≤ |E| / 2` points of
`subfieldPlane p`. -/
theorem pointCount_subfieldPlane_le_half (p : ℕ) [Fact p.Prime]
    (ℓ : AffineSubspace (GaloisField p 2) (Fin 2 → GaloisField p 2)) (hℓ : ℓ.IsLine) :
    (ℓ.pointCount (subfieldPlane p) : ℝ) ≤ ((subfieldPlane p).card : ℝ) / 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).two_le
  have hle : (ℓ.pointCount (subfieldPlane p) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast pointCount_subfieldPlane_le p ℓ hℓ
  rw [card_subfieldPlane, Nat.cast_pow]; nlinarith

/-- **Subfield subplane sharpness**: for every `y ∈ E = subfieldPlane p ⊆ 𝔽_{p²}²`,
`|π^y(E)| = p + 1` (hence `> √|E| = p`, while all `p ^ 2` points of `E` satisfy `|π^y(E)| < p + 2`).
-/
theorem card_radialProj_subfieldPlane_eq (p : ℕ) [Fact p.Prime]
    {y : Fin 2 → GaloisField p 2} (hy : y ∈ subfieldPlane p) :
    (AffineSubspace.radialProjFinset (GaloisField p 2) y (subfieldPlane p)).card = p + 1 := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  classical
  obtain ⟨u, rfl⟩ := (mem_subfieldPlane_iff p y).mp hy
  let lines_u := AffineSubspace.linesThrough (ZMod p) u
  have hcard_lines : lines_u.card = p + 1 := by
    have h0 := AffineSubspace.card_linesThrough_eq_qBinom (F := ZMod p) (V := Fin 2 → ZMod p) u
    rw [Module.finrank_fin_fun, ZMod.card, qBinom_one_right, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, add_comm] at h0; exact h0
  rw [← hcard_lines]
  let f : AffineSubspace (ZMod p) (Fin 2 → ZMod p) →
      AffineSubspace (GaloisField p 2) (Fin 2 → GaloisField p 2) := fun m ↦
    affineSpan (GaloisField p 2) (embedSubfieldPlane p '' (m : Set (Fin 2 → ZMod p)))
  have hf_span : ∀ {z : Fin 2 → ZMod p}, z ≠ u → f line[ZMod p, u, z] =
      line[GaloisField p 2, embedSubfieldPlane p u, embedSubfieldPlane p z] := fun {z} hzu ↦
    le_antisymm
      (affineSpan_le.mpr (by
        rintro _ ⟨a, ha, rfl⟩
        exact (embedSubfieldPlane_mem_span_iff p hzu.symm).mpr ha))
      (affineSpan_le.mpr (Set.pair_subset
        (subset_affineSpan _ _ ⟨u, left_mem_affineSpan_pair _ _ _, rfl⟩)
        (subset_affineSpan _ _ ⟨z, right_mem_affineSpan_pair _ _ _, rfl⟩)))
  have hex_z : ∀ m ∈ lines_u, ∃ z : Fin 2 → ZMod p, z ≠ u ∧ line[ZMod p, u, z] = m := fun m hm ↦ by
    simp only [lines_u, AffineSubspace.mem_linesThrough_iff] at hm
    have hcard_m : m.pointCount Finset.univ = p := by
      rw [AffineSubspace.pointCount_univ_of_isLine hm.1, ZMod.card]
    have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
    obtain ⟨v, _, w, _, hvw, hvm, hwm⟩ :=
      (AffineSubspace.two_le_pointCount_iff Finset.univ m).mp (by omega)
    by_cases hvu : v = u
    · exact ⟨w, fun h ↦ hvw (hvu.trans h.symm),
        hm.1.eq_affineSpan_pair hm.2 hwm (fun h ↦ hvw (hvu.trans h))⟩
    · exact ⟨v, hvu, hm.1.eq_affineSpan_pair hm.2 hvm (Ne.symm hvu)⟩
  refine (Finset.card_bij (fun m _ ↦ f m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    fun ℓ hℓ ↦ ?_).symm
  · obtain ⟨z, hzu, rfl⟩ := hex_z m hm
    rw [hf_span hzu, AffineSubspace.mem_radialProjFinset_iff]
    have hne : embedSubfieldPlane p z ≠ embedSubfieldPlane p u := fun h ↦
      hzu (embedSubfieldPlane_injective p h)
    exact ⟨AffineSubspace.isLine_affineSpan_pair hne.symm, left_mem_affineSpan_pair _ _ _,
      embedSubfieldPlane p z, (mem_subfieldPlane_iff p _).mpr ⟨z, rfl⟩, hne,
      right_mem_affineSpan_pair _ _ _⟩
  · obtain ⟨z₁, hz₁, rfl⟩ := hex_z m₁ hm₁; obtain ⟨z₂, hz₂, rfl⟩ := hex_z m₂ hm₂
    rw [hf_span hz₁, hf_span hz₂] at heq; ext a
    rw [← embedSubfieldPlane_mem_span_iff p hz₁.symm, ← embedSubfieldPlane_mem_span_iff p hz₂.symm,
      heq]
  · obtain ⟨hLine, hyℓ, x, hxE, hxy, hxℓ⟩ :=
      (AffineSubspace.mem_radialProjFinset_iff (GaloisField p 2) _ _ ℓ).mp hℓ
    obtain ⟨z, rfl⟩ := (mem_subfieldPlane_iff p x).mp hxE
    have hzu : z ≠ u := fun h ↦ hxy (by rw [h])
    exact ⟨line[ZMod p, u, z], AffineSubspace.mem_linesThrough_iff.mpr
      ⟨AffineSubspace.isLine_affineSpan_pair hzu.symm, left_mem_affineSpan_pair _ _ _⟩,
      (hf_span hzu).trans (hLine.eq_affineSpan_pair hyℓ hxℓ hxy.symm)⟩

end SubfieldSharpness

section SingleExceptionalPoint
variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- **Single-exceptional-point threshold bound (subsingleton form)**: if `E : Finset V` has at most
`(3 / 4) * |E|` points on every line, at most one `y ∈ V` satisfies `|π^y_F(E)| < 2⁻¹ * √|E|`. -/
theorem subsingleton_radialExceptionalLtSet_half_sqrt {E : Finset V}
    (hE : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → (ℓ.pointCount E : ℝ) ≤ (3 / 4 : ℝ) * (E.card : ℝ)) :
    (radialExceptionalLtSet F E ((1 / 2 : ℝ) * Real.sqrt (E.card : ℝ))).Subsingleton := by
  classical
  intro y hy z hz; by_contra hyz
  have hy_lt := (mem_radialExceptionalLtSet_iff F E _ y).mp hy
  have hz_lt := (mem_radialExceptionalLtSet_iff F E _ z).mp hz
  let ℓyz : AffineSubspace F V := line[F, y, z]
  let E_out : Finset V := E.filter fun x ↦ x ∉ ℓyz
  have hmaps : Set.MapsTo (fun x : V ↦ line[F, y, x]) (E_out : Set V)
      ((AffineSubspace.radialProjFinset F y E).erase ℓyz : Set (AffineSubspace F V)) :=
    fun x hx ↦ by
    simp only [Finset.mem_coe, E_out, Finset.mem_filter] at hx
    refine Finset.mem_erase.mpr ⟨fun h ↦ hx.2 (h ▸ right_mem_affineSpan_pair F y x), ?_⟩
    rw [AffineSubspace.radialProjFinset_def]; exact Finset.mem_image.mpr
      ⟨x, Finset.mem_erase.mpr ⟨fun h ↦ hx.2 (h ▸ left_mem_affineSpan_pair F y z), hx.1⟩, rfl⟩
  have hfib_le : ∀ ℓ ∈ (AffineSubspace.radialProjFinset F y E).erase ℓyz,
      (E_out.filter fun x ↦ line[F, y, x] = ℓ).card ≤
        (AffineSubspace.radialProjFinset F z E).card :=
    fun ℓ hℓ ↦ by
      rcases Finset.mem_erase.mp hℓ with ⟨hℓ_ne, hℓ_rad⟩
      obtain ⟨hℓ_line, hyℓ, _⟩ := (AffineSubspace.mem_radialProjFinset_iff F y E ℓ).mp hℓ_rad
      have hz_notℓ : z ∉ ℓ := fun hzℓ ↦
        hℓ_ne (hℓ_line.eq_affineSpan_pair hyℓ hzℓ hyz).symm
      refine Finset.card_le_card_of_injOn (fun x ↦ line[F, z, x]) (fun x hx ↦ ?_)
        fun x₁ hx₁ x₂ hx₂ heq ↦ ?_
      · simp only [Finset.mem_coe, E_out, Finset.mem_filter] at hx ⊢
        rw [AffineSubspace.radialProjFinset_def]; exact Finset.mem_image.mpr
          ⟨x, Finset.mem_erase.mpr ⟨fun h ↦ hx.1.2 (h ▸ right_mem_affineSpan_pair F y z), hx.1.1⟩,
            rfl⟩
      · simp only [Finset.mem_coe, E_out, Finset.mem_filter] at hx₁ hx₂
        have hx₁z : x₁ ≠ z := fun h ↦ hx₁.1.2 (h ▸ right_mem_affineSpan_pair F y z)
        exact AffineSubspace.subsingleton_inter_of_isLine_ne hℓ_line
          (AffineSubspace.isLine_affineSpan_pair hx₁z.symm)
          (fun h ↦ hz_notℓ (h ▸ left_mem_affineSpan_pair F z x₁))
          ⟨hx₁.2 ▸ right_mem_affineSpan_pair F y x₁, right_mem_affineSpan_pair F z x₁⟩
          ⟨hx₂.2 ▸ right_mem_affineSpan_pair F y x₂, by
            dsimp only at heq; rw [heq]; exact right_mem_affineSpan_pair F z x₂⟩
  have hEout_le : (E_out.card : ℝ) ≤ ((AffineSubspace.radialProjFinset F y E).card : ℝ) *
      ((AffineSubspace.radialProjFinset F z E).card : ℝ) := by
    exact_mod_cast (show E_out.card ≤
        (AffineSubspace.radialProjFinset F y E).card *
          (AffineSubspace.radialProjFinset F z E).card by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      exact (Finset.sum_le_sum hfib_le).trans
        (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ Finset.card_erase_le))
  have hEout_lt : (E_out.card : ℝ) < (1 / 4 : ℝ) * (E.card : ℝ) := by
    have hy0 : (0 : ℝ) ≤ ((AffineSubspace.radialProjFinset F y E).card : ℝ) := Nat.cast_nonneg _
    have hz0 : (0 : ℝ) ≤ ((AffineSubspace.radialProjFinset F z E).card : ℝ) := Nat.cast_nonneg _
    have hsq : ((1 / 2 : ℝ) * Real.sqrt (E.card : ℝ)) * ((1 / 2 : ℝ) * Real.sqrt (E.card : ℝ)) =
        (1 / 4 : ℝ) * (E.card : ℝ) := by
      rw [show ((1 / 2 : ℝ) * Real.sqrt (E.card : ℝ)) * ((1 / 2 : ℝ) * Real.sqrt (E.card : ℝ)) =
        (1 / 4 : ℝ) * (Real.sqrt (E.card : ℝ) * Real.sqrt (E.card : ℝ)) by ring,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    nlinarith
  have hpart : (ℓyz.pointCount E : ℝ) + (E_out.card : ℝ) = (E.card : ℝ) := by
    have h0 := Finset.card_filter_add_card_filter_not (s := E) (p := (· ∈ ℓyz))
    rw [← AffineSubspace.pointCount_def] at h0; exact_mod_cast h0
  linarith [hE ℓyz (AffineSubspace.isLine_affineSpan_pair hyz)]

/-- **Single-exceptional-point threshold bound (`Set V` / `ncard` form)**. -/
theorem ncard_radialExceptionalLtSet_half_sqrt_le_one {E : Finset V}
    (hE : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → (ℓ.pointCount E : ℝ) ≤ (3 / 4 : ℝ) * (E.card : ℝ)) :
    (radialExceptionalLtSet F E ((1 / 2 : ℝ) * Real.sqrt (E.card : ℝ))).Finite ∧
      (radialExceptionalLtSet F E ((1 / 2 : ℝ) * Real.sqrt (E.card : ℝ))).ncard ≤ 1 :=
  let hsub := subsingleton_radialExceptionalLtSet_half_sqrt hE
  ⟨hsub.finite, (Set.ncard_le_one hsub.finite).mpr hsub⟩

/-- **Single-exceptional-point threshold bound (`Finset` form)**. -/
theorem card_radialExceptionalLt_half_sqrt_le_one [Fintype V] {E : Finset V}
    (hE : ∀ ℓ : AffineSubspace F V, ℓ.IsLine → (ℓ.pointCount E : ℝ) ≤ (3 / 4 : ℝ) * (E.card : ℝ)) :
    (radialExceptionalLt F E ((1 / 2 : ℝ) * Real.sqrt (E.card : ℝ))).card ≤ 1 := by
  have h := (ncard_radialExceptionalLtSet_half_sqrt_le_one hE).2
  rwa [← coe_radialExceptionalLt F E _, Set.ncard_coe_finset] at h

end SingleExceptionalPoint

section NonVacuity

/-- The parabola `{(x, x^2) | x ∈ 𝔽_p}` inside `𝔽_p^2 = (Fin 2 → ZMod p)`. -/
def parabola (p : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  Finset.univ.image fun x : ZMod p ↦ ![x, x ^ 2]

/-- Specialization of `parabola` at `p = 17` on `Fin 2 → ZMod 17`. -/
abbrev parabola17 : Finset (Fin 2 → ZMod 17) := parabola 17

/-- The parabola `parabola p` has cardinality `p`. -/
theorem card_parabola (p : ℕ) [NeZero p] : (parabola p).card = p := by
  rw [parabola, Finset.card_image_of_injective _ (fun _ _ h ↦ congrFun h 0), Finset.card_univ,
    ZMod.card]

private theorem pointCount_parabola_le_two (p : ℕ) [Fact p.Prime] [NeZero p]
    (ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p)) (hℓ : ℓ.IsLine) :
    ℓ.pointCount (parabola p) ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := Finset.two_lt_card_iff.mp
    (show 2 < ((parabola p).filter (· ∈ ℓ)).card by
      rw [AffineSubspace.pointCount_def] at hgt; omega)
  simp only [Finset.mem_filter, parabola, Finset.mem_image, Finset.mem_univ, true_and] at hu hv hw
  rcases hu, hv, hw with ⟨⟨⟨a, rfl⟩, haℓ⟩, ⟨⟨b, rfl⟩, hbℓ⟩, ⟨⟨c, rfl⟩, hcℓ⟩⟩
  rw [← hℓ.eq_affineSpan_pair haℓ hbℓ huv] at hcℓ
  have hdir := AffineSubspace.vsub_mem_direction hcℓ (left_mem_affineSpan_pair _ _ _)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
  obtain ⟨t, ht⟩ := hdir
  have h0 : t * (a - b) = c - a := by simpa using congrFun ht 0
  have h1 : t * (a ^ 2 - b ^ 2) = c ^ 2 - a ^ 2 := by simpa using congrFun ht 1
  have hca : c - a ≠ 0 := sub_ne_zero.mpr fun h : c = a ↦ huw (by rw [h])
  have hmul : (c - a) * (a + b) = (c - a) * (c + a) := by
    calc (c - a) * (a + b)
      _ = t * (a - b) * (a + b) := by rw [← h0]
      _ = t * (a ^ 2 - b ^ 2) := by ring
      _ = c ^ 2 - a ^ 2 := h1
      _ = (c - a) * (c + a) := by ring
  have hbc : b = c := add_left_cancel ((mul_left_cancel₀ hca hmul).trans (add_comm c a))
  exact hvw (by rw [hbc])

/-- **Joint intended-domain non-vacuity witness**: for every prime `p ≥ 17`, `E = parabola p`
jointly satisfies all hypotheses and conclusions of the finite-field Cauchy–Schwarz bound (`C = 2`),
the general quadratic bound (`M = 4 < p / 4`), and the single-exceptional-point threshold bound. -/
theorem cauchySchwarzBounds_nonvacuity_witness (p : ℕ) [Fact p.Prime] [NeZero p] (hp17 : 17 ≤ p) :
    (1 : ℝ) < 2 ∧ (2 : ℝ) < ((parabola p).card : ℝ) ∧
    (∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p), ℓ.IsLine →
      (ℓ.pointCount (parabola p) : ℝ) ≤ ((parabola p).card : ℝ) / 2 ∧
      (ℓ.pointCount (parabola p) : ℝ) ≤ (3 / 4 : ℝ) * ((parabola p).card : ℝ)) ∧
    (1 ≤ (4 : ℕ) ∧ ((4 : ℕ) : ℝ) < ((parabola p).card : ℝ) / 4) ∧
    ((radialExceptionalLt (ZMod p) (parabola p) (((parabola p).card : ℝ) / 2)).card : ℝ) <
      ((2 : ℝ) - 1)⁻¹ * (Fintype.card (ZMod p) : ℝ) * ((parabola p).card : ℝ) ∧
    (radialExceptionalLt (ZMod p) (parabola p) ((4 : ℕ) : ℝ)).card < 4 * 4 ^ 2 ∧
    (radialExceptionalLt (ZMod p) (parabola p)
      ((1 / 2 : ℝ) * Real.sqrt ((parabola p).card : ℝ))).card ≤ 1 := by
  have hp_r : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp17
  have hcard : ((parabola p).card : ℝ) = (p : ℝ) := by exact_mod_cast card_parabola p
  have hline_half : ∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p), ℓ.IsLine →
      (ℓ.pointCount (parabola p) : ℝ) ≤ ((parabola p).card : ℝ) / 2 := fun ℓ hℓ ↦ by
    linarith [show (ℓ.pointCount (parabola p) : ℝ) ≤ 2 by
      exact_mod_cast pointCount_parabola_le_two p ℓ hℓ]
  have hline_tq : ∀ ℓ : AffineSubspace (ZMod p) (Fin 2 → ZMod p), ℓ.IsLine →
      (ℓ.pointCount (parabola p) : ℝ) ≤ (3 / 4 : ℝ) * ((parabola p).card : ℝ) := fun ℓ hℓ ↦ by
    linarith [hline_half ℓ hℓ]
  have hC1 : (1 : ℝ) < 2 := by norm_num
  have hCE : (2 : ℝ) < ((parabola p).card : ℝ) := by linarith
  have hM4 : ((4 : ℕ) : ℝ) < ((parabola p).card : ℝ) / 4 := by push_cast; linarith
  exact ⟨hC1, hCE, fun ℓ hℓ ↦ ⟨hline_half ℓ hℓ, hline_tq ℓ hℓ⟩, ⟨by omega, hM4⟩,
    card_radialExceptionalLt_lt_div hC1 hCE,
    card_radialExceptionalLt_lt_four_mul_sq_nat hline_half (by omega) hM4,
    card_radialExceptionalLt_half_sqrt_le_one hline_tq⟩

/-- Concrete ground-term instantiation on `Fin 2 → ZMod 17` with zero hypotheses. -/
theorem cauchySchwarzBounds_nonvacuity_parabola17 :
    parabola17.card = 17 ∧
    ∃ inst : Fact (Nat.Prime 17),
      let _ := inst
      ((radialExceptionalLt (ZMod 17) parabola17 ((parabola17.card : ℝ) / 2)).card : ℝ) <
        ((2 : ℝ) - 1)⁻¹ * (Fintype.card (ZMod 17) : ℝ) * (parabola17.card : ℝ) ∧
      (radialExceptionalLt (ZMod 17) parabola17 ((4 : ℕ) : ℝ)).card < 4 * 4 ^ 2 ∧
      (radialExceptionalLt (ZMod 17) parabola17
        ((1 / 2 : ℝ) * Real.sqrt (parabola17.card : ℝ))).card ≤ 1 := by
  refine ⟨card_parabola 17, ⟨by decide⟩, ?_⟩
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h := cauchySchwarzBounds_nonvacuity_witness 17 (by omega)
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end NonVacuity

end Papers.arxiv_2205_07431
