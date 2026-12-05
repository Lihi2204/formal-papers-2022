module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09341.LocalAgreement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Literal Counterexample to Lemma `lm: pxsig` (`main4.tex:422-424`)

Constructs an explicit degree-`1` cubes table `T : CubesTable (ZMod 2) 6 1` over $\mathbb{F}_2^6$
refuting the literal statement of Lemma `lm: pxsig` (`main4.tex:422-424`): for any
$\varepsilon \le 1$, the pair $(0, 0)$ is not excellent
(`seqLineDisagreeProb T 0 0 = 17/16500 > 1/1000 = \gamma`), yet
$\mu_0(\mathcal{C}_{0,0}) = 1100 / 1395 \ge \varepsilon / 5$ AND
$p_{0,0} = 34 / 42625 < \gamma (1 - \Phi_0(\mathcal{C}_{0,0}))$.

This justifies the $G_2$ spectral repair (`pxsig_repair`, `pxsig_of_not_excellent`) proved in
`Papers/arxiv_2211_09341/LocalAgreement.lean`.

## Main results

- `Papers.arxiv_2211_09341.pxsig_literal_counterexample`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

section PxsigCounterexample

/-- Coordinate hyperplane `H₁ = {v | v 0 = 0}` in `(ZMod 2)^6`. -/
private noncomputable def pxsigH1 : Submodule (ZMod 2) (Fin 6 → ZMod 2) where
  carrier := {v | v 0 = 0}
  add_mem' := fun {a b} ha hb ↦ by
    change (a + b) 0 = 0
    have ha' : a 0 = 0 := ha
    have hb' : b 0 = 0 := hb
    simp only [Pi.add_apply, ha', hb', add_zero]
  zero_mem' := rfl
  smul_mem' := fun c {v} hv ↦ by
    change (c • v) 0 = 0
    have hv' : v 0 = 0 := hv
    simp only [Pi.smul_apply, smul_eq_mul, hv', mul_zero]

/-- Coordinate hyperplane `H₂ = {v | v 1 = 0}` in `(ZMod 2)^6`. -/
private noncomputable def pxsigH2 : Submodule (ZMod 2) (Fin 6 → ZMod 2) where
  carrier := {v | v 1 = 0}
  add_mem' := fun {a b} ha hb ↦ by
    change (a + b) 1 = 0
    have ha' : a 1 = 0 := ha
    have hb' : b 1 = 0 := hb
    simp only [Pi.add_apply, ha', hb', add_zero]
  zero_mem' := rfl
  smul_mem' := fun c {v} hv ↦ by
    change (c • v) 1 = 0
    have hv' : v 1 = 0 := hv
    simp only [Pi.smul_apply, smul_eq_mul, hv', mul_zero]

/-- The distinguished linear 3-cube `C* = {v | v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0}` in `(ZMod 2)^6`. -/
private noncomputable def pxsigCStarDir : Submodule (ZMod 2) (Fin 6 → ZMod 2) where
  carrier := {v | v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0}
  add_mem' := fun {a b} ha hb ↦
    ⟨by change (a + b) 3 = 0; simp only [Pi.add_apply, ha.1, hb.1, add_zero],
      by change (a + b) 4 = 0; simp only [Pi.add_apply, ha.2.1, hb.2.1, add_zero],
      by change (a + b) 5 = 0; simp only [Pi.add_apply, ha.2.2, hb.2.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' := fun c {v} hv ↦
    ⟨by change (c • v) 3 = 0; simp only [Pi.smul_apply, smul_eq_mul, hv.1, mul_zero],
      by change (c • v) 4 = 0; simp only [Pi.smul_apply, smul_eq_mul, hv.2.1, mul_zero],
      by change (c • v) 5 = 0; simp only [Pi.smul_apply, smul_eq_mul, hv.2.2, mul_zero]⟩

private lemma finrank_pxsigH1 : Module.finrank (ZMod 2) pxsigH1 = 5 := by
  let e : pxsigH1 ≃ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
    { toFun := fun v i ↦ v.1 i.succ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ ⟨Fin.cons 0 w, rfl⟩
      left_inv := fun v ↦ Subtype.ext <| by
        ext j; refine Fin.cases ?_ (fun i ↦ rfl) j; exact v.2.symm
      right_inv := fun w ↦ by ext i; rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_pxsigH2 : Module.finrank (ZMod 2) pxsigH2 = 5 := by
  let e : pxsigH2 ≃ₗ[ZMod 2] (Fin 5 → ZMod 2) :=
    { toFun := fun v i ↦ if i.1 = 0 then v.1 0 else v.1 i.succ
      map_add' := fun u v ↦ by
        ext i; dsimp only [Pi.add_apply]; split_ifs <;> rfl
      map_smul' := fun c v ↦ by
        ext i; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
      invFun := fun w ↦
        ⟨fun j ↦ if h0 : j.1 = 0 then w 0 else if h1 : j.1 = 1 then 0 else w ⟨j.1 - 1, by omega⟩,
          by change (if (1 : ℕ) = 0 then w 0 else if (1 : ℕ) = 1 then 0 else _) = 0; simp⟩
      left_inv := fun v ↦ Subtype.ext <| by
        ext j
        have hj : j.1 < 6 := j.2
        interval_cases h : j.1
        · have hj0 : j = 0 := Fin.ext h; subst hj0; simp
        · have hj1 : j = 1 := Fin.ext h; subst hj1; simpa using v.2.symm
        · have hj2 : j = 2 := Fin.ext h; subst hj2; simp
        · have hj3 : j = 3 := Fin.ext h; subst hj3; simp
        · have hj4 : j = 4 := Fin.ext h; subst hj4; simp
        · have hj5 : j = 5 := Fin.ext h; subst hj5; simp
      right_inv := fun w ↦ by
        ext i
        have hi : i.1 < 5 := i.2
        interval_cases h : i.1
        · have hi0 : i = 0 := Fin.ext h; subst hi0; simp
        · have hi1 : i = 1 := Fin.ext h; subst hi1; simp
        · have hi2 : i = 2 := Fin.ext h; subst hi2; simp
        · have hi3 : i = 3 := Fin.ext h; subst hi3; simp
        · have hi4 : i = 4 := Fin.ext h; subst hi4; simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_pxsigH1_inf_H2 :
    Module.finrank (ZMod 2) ↥(pxsigH1 ⊓ pxsigH2) = 4 := by
  let e : ↥(pxsigH1 ⊓ pxsigH2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
    { toFun := fun v i ↦ v.1 ⟨i.1 + 2, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦
        ⟨fun j ↦ if h : j.1 < 2 then 0 else w ⟨j.1 - 2, by omega⟩,
          ⟨by change (fun j : Fin 6 ↦ if h : j.1 < 2 then 0 else w ⟨j.1 - 2, by omega⟩) 0 = 0
              simp,
           by change (fun j : Fin 6 ↦ if h : j.1 < 2 then 0 else w ⟨j.1 - 2, by omega⟩) 1 = 0
              simp⟩⟩
      left_inv := fun v ↦ Subtype.ext <| by
        ext j
        have hj : j.1 < 6 := j.2
        interval_cases h : j.1
        · have hj0 : j = 0 := Fin.ext h; subst hj0; simpa using v.2.1.symm
        · have hj1 : j = 1 := Fin.ext h; subst hj1; simpa using v.2.2.symm
        · have hj2 : j = 2 := Fin.ext h; subst hj2; simp
        · have hj3 : j = 3 := Fin.ext h; subst hj3; simp
        · have hj4 : j = 4 := Fin.ext h; subst hj4; simp
        · have hj5 : j = 5 := Fin.ext h; subst hj5; simp
      right_inv := fun w ↦ by ext i; simp }
  rw [e.finrank_eq, Module.finrank_fin_fun]

private lemma finrank_pxsigCStarDir : Module.finrank (ZMod 2) pxsigCStarDir = 3 := by
  let e : pxsigCStarDir ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun v i ↦ v.1 ⟨i.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦
        ⟨fun j ↦ if h : j.1 < 3 then w ⟨j.1, h⟩ else 0,
          ⟨by change (fun j : Fin 6 ↦ if h : j.1 < 3 then w ⟨j.1, h⟩ else 0) 3 = 0; simp,
           by change (fun j : Fin 6 ↦ if h : j.1 < 3 then w ⟨j.1, h⟩ else 0) 4 = 0; simp,
           by change (fun j : Fin 6 ↦ if h : j.1 < 3 then w ⟨j.1, h⟩ else 0) 5 = 0; simp⟩⟩
      left_inv := fun v ↦ Subtype.ext <| by
        ext j
        have hj : j.1 < 6 := j.2
        interval_cases h : j.1
        · have hj0 : j = 0 := Fin.ext h; subst hj0; simp
        · have hj1 : j = 1 := Fin.ext h; subst hj1; simp
        · have hj2 : j = 2 := Fin.ext h; subst hj2; simp
        · have hj3 : j = 3 := Fin.ext h; subst hj3; simpa using v.2.1.symm
        · have hj4 : j = 4 := Fin.ext h; subst hj4; simpa using v.2.2.1.symm
        · have hj5 : j = 5 := Fin.ext h; subst hj5; simpa using v.2.2.2.symm
      right_inv := fun w ↦ by ext i; simp [i.2] }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- The distinguished affine 3-cube `C*` through `0` in `(ZMod 2)^6`. -/
private noncomputable def pxsigCStar : AffSubspace (ZMod 2) (Fin 6 → ZMod 2) 3 :=
  ⟨AffineSubspace.mk' (0 : Fin 6 → ZMod 2) pxsigCStarDir,
    ⟨0, AffineSubspace.self_mem_mk' _ _⟩,
    by rw [AffineSubspace.direction_mk', finrank_pxsigCStarDir]⟩

private lemma pxsigCStar_zero_mem : (0 : Fin 6 → ZMod 2) ∈ pxsigCStar.carrier :=
  AffineSubspace.self_mem_mk' (0 : Fin 6 → ZMod 2) pxsigCStarDir

private lemma pxsigCStar_not_le_H1 : ¬ pxsigCStar.carrier.direction ≤ pxsigH1 := by
  intro hle
  have hv : Pi.single (0 : Fin 6) (1 : ZMod 2) ∈ pxsigCStar.carrier.direction := by
    change Pi.single (0 : Fin 6) (1 : ZMod 2) ∈
      (AffineSubspace.mk' (0 : Fin 6 → ZMod 2) pxsigCStarDir).direction
    rw [AffineSubspace.direction_mk']
    exact ⟨by simp, by simp, by simp⟩
  have h0 : (Pi.single (0 : Fin 6) (1 : ZMod 2)) 0 = 0 := hle hv
  simp at h0

private lemma pxsigCStar_not_le_H2 : ¬ pxsigCStar.carrier.direction ≤ pxsigH2 := by
  intro hle
  have hv : Pi.single (1 : Fin 6) (1 : ZMod 2) ∈ pxsigCStar.carrier.direction := by
    change Pi.single (1 : Fin 6) (1 : ZMod 2) ∈
      (AffineSubspace.mk' (0 : Fin 6 → ZMod 2) pxsigCStarDir).direction
    rw [AffineSubspace.direction_mk']
    exact ⟨by simp, by simp, by simp⟩
  have h1 : (Pi.single (1 : Fin 6) (1 : ZMod 2)) 1 = 0 := hle hv
  simp at h1

/-- Counterexample cubes table on `(ZMod 2)^6` of degree `1`. -/
private noncomputable def pxsigCounterTable : CubesTable (ZMod 2) 6 1 where
  fn C := by
    classical
    exact if C = pxsigCStar then fun v ↦ v.1 0 + v.1 1
    else if (0 : Fin 6 → ZMod 2) ∈ C.carrier ∧
        (C.carrier.direction ≤ pxsigH1 ∨ C.carrier.direction ≤ pxsigH2) then fun _ ↦ 1
    else fun _ ↦ 0
  isDegLe C := by
    classical
    split_ifs
    · refine (isDegLeOnAffSubspace_iff C.carrier 1 _).mpr
        ⟨MvPolynomial.X 0 + MvPolynomial.X 1, ?_, fun v ↦ by simp⟩
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (MvPolynomial.totalDegree_X 0).le (MvPolynomial.totalDegree_X 1).le)
    · exact (isDegLeOnAffSubspace_iff C.carrier 1 _).mpr
        ⟨MvPolynomial.C 1, by simp, fun _ ↦ by simp⟩
    · exact (isDegLeOnAffSubspace_iff C.carrier 1 _).mpr ⟨0, by simp, fun _ ↦ by simp⟩

private lemma pxsig_card_lin {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {m k : ℕ} (hm : Module.finrank (ZMod 2) V = m) :
    Fintype.card (LinSubspace (ZMod 2) V k) * linFrameCount 2 k k = linFrameCount 2 m k := by
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have h := card_linSubspace_mul_linFrameCount (F := ZMod 2) (V := V) k
  simpa [hq2, hm] using h

private lemma pxsig_card6_3 : Fintype.card (LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3) = 1395 := by
  have h := pxsig_card_lin (V := Fin 6 → ZMod 2) (k := 3) (Module.finrank_fin_fun (ZMod 2))
  have h1 : linFrameCount 2 3 3 = 168 := by simp [linFrameCount_succ, linFrameCount_zero]
  have h2 : linFrameCount 2 6 3 = 234360 := by simp [linFrameCount_succ, linFrameCount_zero]
  rw [h1, h2] at h; omega

private lemma pxsig_card5_3 {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hm : Module.finrank (ZMod 2) V = 5) :
    Fintype.card (LinSubspace (ZMod 2) V 3) = 155 := by
  have h := pxsig_card_lin (V := V) (k := 3) hm
  have h1 : linFrameCount 2 3 3 = 168 := by simp [linFrameCount_succ, linFrameCount_zero]
  have h2 : linFrameCount 2 5 3 = 26040 := by simp [linFrameCount_succ, linFrameCount_zero]
  rw [h1, h2] at h; omega

private lemma pxsig_card4_3 {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hm : Module.finrank (ZMod 2) V = 4) :
    Fintype.card (LinSubspace (ZMod 2) V 3) = 15 := by
  have h := pxsig_card_lin (V := V) (k := 3) hm
  have h1 : linFrameCount 2 3 3 = 168 := by simp [linFrameCount_succ, linFrameCount_zero]
  have h2 : linFrameCount 2 4 3 = 2520 := by simp [linFrameCount_succ, linFrameCount_zero]
  rw [h1, h2] at h; omega

private lemma pxsig_card5_2 {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hm : Module.finrank (ZMod 2) V = 5) :
    Fintype.card (LinSubspace (ZMod 2) V 2) = 155 := by
  have h := pxsig_card_lin (V := V) (k := 2) hm
  have h1 : linFrameCount 2 2 2 = 6 := by simp [linFrameCount_succ, linFrameCount_zero]
  have h2 : linFrameCount 2 5 2 = 930 := by simp [linFrameCount_succ, linFrameCount_zero]
  rw [h1, h2] at h; omega

private lemma pxsig_card4_2 {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (hm : Module.finrank (ZMod 2) V = 4) :
    Fintype.card (LinSubspace (ZMod 2) V 2) = 35 := by
  have h := pxsig_card_lin (V := V) (k := 2) hm
  have h1 : linFrameCount 2 2 2 = 6 := by simp [linFrameCount_succ, linFrameCount_zero]
  have h2 : linFrameCount 2 4 2 = 210 := by simp [linFrameCount_succ, linFrameCount_zero]
  rw [h1, h2] at h; omega

private lemma pxsig_mem_S (C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2)) :
    C ∈ cubesWithVal pxsigCounterTable 0 0 ↔
      ¬ (C.1.carrier.direction ≤ pxsigH1 ∨ C.1.carrier.direction ≤ pxsigH2) := by
  rw [mem_cubesWithVal]
  unfold pxsigCounterTable
  dsimp only
  by_cases hC : C.1 = pxsigCStar
  · have hC' : C = ⟨pxsigCStar, pxsigCStar_zero_mem⟩ := Subtype.ext hC
    subst hC'
    simp [pxsigCStar_not_le_H1, pxsigCStar_not_le_H2]
  · simp only [hC, ↓reduceIte]
    split_ifs with hH
    · simp only [one_ne_zero, false_iff, not_not]
      exact hH.2
    · simp only [true_iff]
      exact fun h ↦ hH ⟨C.2, h⟩

private lemma pxsig_mem_A (W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3)
    [DecidableEq (LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3)] :
    W ∈ (cubesWithVal pxsigCounterTable 0 0).image
        (affThroughEquivLin (0 : Fin 6 → ZMod 2) 3) ↔
      ¬ (W.carrier ≤ pxsigH1 ∨ W.carrier ≤ pxsigH2) := by
  classical
  let eC := affThroughEquivLin (F := ZMod 2) (V := Fin 6 → ZMod 2) 0 3
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨C, hCS, rfl⟩
    simpa only [affThroughEquivLin_carrier] using (pxsig_mem_S C).mp hCS
  · intro hW
    refine ⟨eC.symm W, (pxsig_mem_S (eC.symm W)).mpr ?_, eC.apply_symm_apply W⟩
    have heq : (eC.symm W).1.carrier.direction = W.carrier := by
      simpa only [eC, affThroughEquivLin_carrier] using
        congrArg LinSubspace.carrier (eC.apply_symm_apply W)
    rwa [heq]

private lemma pxsig_cards [DecidableEq (LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3)] :
    let S := cubesWithVal pxsigCounterTable 0 0
    let A := S.image (affThroughEquivLin (0 : Fin 6 → ZMod 2) 3)
    S.card = 1100 ∧ A.card = 1100 ∧ Aᶜ.card = 295 ∧
      muThrough (0 : Fin 6 → ZMod 2) S = 1100 / 1395 := by
  classical
  let eC := affThroughEquivLin (F := ZMod 2) (V := Fin 6 → ZMod 2) 0 3
  set S := cubesWithVal pxsigCounterTable 0 0
  set A := S.image eC
  set B1 := Finset.univ.filter fun W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3 ↦ W.carrier ≤ pxsigH1
  set B2 := Finset.univ.filter fun W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3 ↦ W.carrier ≤ pxsigH2
  have hAc_eq : Aᶜ = B1 ∪ B2 := by
    ext W; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, pxsig_mem_A, A, S, eC, B1, B2]; tauto
  have hB1_card : B1.card = 155 := by
    rw [← Fintype.card_subtype, Fintype.card_congr (linBelowEquiv pxsigH1 3)]
    exact pxsig_card5_3 finrank_pxsigH1
  have hB2_card : B2.card = 155 := by
    rw [← Fintype.card_subtype, Fintype.card_congr (linBelowEquiv pxsigH2 3)]
    exact pxsig_card5_3 finrank_pxsigH2
  have hB12_card : (B1 ∩ B2).card = 15 := by
    have heq : B1 ∩ B2 = Finset.univ.filter fun W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3 ↦
        W.carrier ≤ pxsigH1 ⊓ pxsigH2 := by
      ext W; simp [B1, B2, le_inf_iff]
    rw [heq, ← Fintype.card_subtype, Fintype.card_congr (linBelowEquiv (pxsigH1 ⊓ pxsigH2) 3)]
    exact pxsig_card4_3 finrank_pxsigH1_inf_H2
  have hAc_card : Aᶜ.card = 295 := by
    rw [hAc_eq]
    have hiu := Finset.card_union_add_card_inter B1 B2
    omega
  have hA_card : A.card = 1100 := by
    have hcompl := Finset.card_compl A
    rw [pxsig_card6_3] at hcompl
    omega
  have hS_card : S.card = 1100 := by
    rw [← hA_card]; exact (Finset.card_image_of_injective S eC.injective).symm
  have hNC_card : Fintype.card (cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2)) = 1395 := by
    rw [Fintype.card_congr eC, pxsig_card6_3]
  have hμ_val : muThrough (0 : Fin 6 → ZMod 2) S = 1100 / 1395 := by
    rw [muThrough_eq, hS_card, hNC_card]; norm_num
  exact ⟨hS_card, hA_card, hAc_card, hμ_val⟩

private noncomputable def pxsigBadLines :
    Finset (linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2)) := by
  classical
  exact Finset.univ.filter fun L ↦
    L.1.carrier ≤ pxsigCStar.carrier ∧ ∃ y ∈ L.1.carrier, y 0 + y 1 ≠ 0

private lemma pxsig_badLines_card : pxsigBadLines.card = 4 := by
  classical
  let mkVec : (Fin 3 → ZMod 2) → (Fin 6 → ZMod 2) := fun w j ↦
    if h : j.1 < 3 then w ⟨j.1, h⟩ else 0
  let badW : Finset (Fin 3 → ZMod 2) := Finset.univ.filter fun w ↦ w 0 + w 1 ≠ 0
  have hbadW_card : badW.card = 4 := by decide
  have hmk_nz : ∀ w ∈ badW, mkVec w ≠ 0 := fun w hw h0 ↦ by
    have hne := (Finset.mem_filter.mp hw).2
    have h00 : mkVec w 0 = 0 := congrFun h0 0
    have h01 : mkVec w 1 = 0 := congrFun h0 1
    simp only [mkVec, Fin.val_zero, Fin.val_one] at h00 h01
    norm_num at h00 h01
    exact hne (by rw [h00, h01, add_zero])
  let mkLine : (w : Fin 3 → ZMod 2) → w ∈ badW → linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) :=
    fun w hw ↦
      ⟨⟨AffineSubspace.mk' (0 : Fin 6 → ZMod 2) (Submodule.span (ZMod 2) {mkVec w}),
          ⟨0, AffineSubspace.self_mem_mk' _ _⟩,
          by rw [AffineSubspace.direction_mk', finrank_span_singleton (hmk_nz w hw)]⟩,
        AffineSubspace.self_mem_mk' _ _⟩
  rw [← hbadW_card]
  refine (Finset.card_bij (fun w hw ↦ mkLine w hw) (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun L hL ↦ ?_)).symm
  · unfold pxsigBadLines
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, mkVec w, ?_, ?_⟩
    · intro y hy
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero] at hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      change c • mkVec w ∈ AffineSubspace.mk' (0 : Fin 6 → ZMod 2) pxsigCStarDir
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
      exact pxsigCStarDir.smul_mem c ⟨by simp [mkVec], by simp [mkVec], by simp [mkVec]⟩
    · change mkVec w ∈ AffineSubspace.mk' (0 : Fin 6 → ZMod 2) (Submodule.span (ZMod 2) {mkVec w})
      rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
      exact Submodule.subset_span (Set.mem_singleton _)
    · have hne := (Finset.mem_filter.mp hw).2
      simpa [mkVec] using hne
  · have hdir : Submodule.span (ZMod 2) {mkVec w₁} = Submodule.span (ZMod 2) {mkVec w₂} := by
      have h1 := congrArg (fun L : linesThrough (ZMod 2) 0 ↦ L.1.carrier.direction) heq
      simpa only [mkLine, AffineSubspace.direction_mk'] using h1
    have hmem : mkVec w₁ ∈ Submodule.span (ZMod 2) {mkVec w₂} := by
      rw [← hdir]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hc1 : c = 1 := by
      fin_cases c
      · change (0 : ZMod 2) • mkVec w₂ = mkVec w₁ at hc
        rw [zero_smul] at hc
        exact absurd hc.symm (hmk_nz w₁ hw₁)
      · rfl
    subst hc1; simp only [one_smul] at hc
    ext i
    have hi := congrFun hc ⟨i.1, by omega⟩
    simpa [mkVec, i.2] using hi.symm
  · unfold pxsigBadLines at hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL
    obtain ⟨hLC0, y, hyL, hyne⟩ := hL
    have hyC0 : y ∈ pxsigCStarDir := by
      have hy' := hLC0 hyL
      change y ∈ AffineSubspace.mk' (0 : Fin 6 → ZMod 2) pxsigCStarDir at hy'
      simpa [AffineSubspace.mem_mk'] using hy'
    let w : Fin 3 → ZMod 2 := fun i ↦ y ⟨i.1, by omega⟩
    have hw : w ∈ badW := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by simpa [w] using hyne⟩
    have hmk_eq : mkVec w = y := by
      ext j
      have hj : j.1 < 6 := j.2
      interval_cases h : j.1
      · have hj0 : j = 0 := Fin.ext h; subst hj0; rfl
      · have hj1 : j = 1 := Fin.ext h; subst hj1; rfl
      · have hj2 : j = 2 := Fin.ext h; subst hj2; rfl
      · have hj3 : j = 3 := Fin.ext h; subst hj3; simpa [mkVec] using hyC0.1.symm
      · have hj4 : j = 4 := Fin.ext h; subst hj4; simpa [mkVec] using hyC0.2.1.symm
      · have hj5 : j = 5 := Fin.ext h; subst hj5; simpa [mkVec] using hyC0.2.2.symm
    refine ⟨w, hw, Subtype.ext (AffSubspace.ext ?_)⟩
    rw [← AffineSubspace.mk'_eq L.2]
    change AffineSubspace.mk' (0 : Fin 6 → ZMod 2) (Submodule.span (ZMod 2) {mkVec w}) =
      AffineSubspace.mk' (0 : Fin 6 → ZMod 2) L.1.carrier.direction
    congr 1
    have hle : Submodule.span (ZMod 2) {mkVec w} ≤ L.1.carrier.direction := by
      rw [Submodule.span_singleton_le_iff_mem, hmk_eq]
      simpa using AffineSubspace.vsub_mem_direction hyL L.2
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_singleton (hmk_nz w hw), L.1.direction_finrank_eq])

private lemma pxsig_card_above_line (L : linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2))
    [Fintype {C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) // L.1.carrier ≤ C.1.carrier}] :
    Fintype.card {C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) // L.1.carrier ≤ C.1.carrier} =
      155 := by
  classical
  let eC := affThroughEquivLin (F := ZMod 2) (V := Fin 6 → ZMod 2) 0 3
  let eL0 := affThroughEquivLin (F := ZMod 2) (V := Fin 6 → ZMod 2) 0 1
  let e1 : {C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) // L.1.carrier ≤ C.1.carrier} ≃
      {W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3 // (eL0 L).carrier ≤ W.carrier} :=
    { toFun := fun C ↦ ⟨eC C.1, (affThrough_le_iff L C.1).mp C.2⟩
      invFun := fun W ↦ ⟨eC.symm W.1, (affThrough_le_iff L (eC.symm W.1)).mpr (by
        change (eL0 L).carrier ≤ (eC (eC.symm W.1)).carrier
        rw [eC.apply_symm_apply]; exact W.2)⟩
      left_inv := fun C ↦ Subtype.ext (eC.symm_apply_apply C.1)
      right_inv := fun W ↦ Subtype.ext (eC.apply_symm_apply W.1) }
  rw [Fintype.card_congr e1, Fintype.card_congr (linAboveEquivQuot (by omega : 1 ≤ 3) (eL0 L))]
  have hdimQ : Module.finrank (ZMod 2) ((Fin 6 → ZMod 2) ⧸ (eL0 L).carrier) = 5 := by
    have h1 := Submodule.finrank_quotient_add_finrank (eL0 L).carrier
    rw [(eL0 L).finrank_eq, Module.finrank_fin_fun] at h1; omega
  exact pxsig_card5_2 hdimQ

private lemma pxsig_k_bad (L : linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2))
    (hL : L ∈ pxsigBadLines)
    [DecidablePred fun C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) ↦
      L.1.carrier ≤ C.1.carrier] :
    #((cubesWithVal pxsigCounterTable 0 0).filter fun C ↦ L.1.carrier ≤ C.1.carrier) = 120 := by
  classical
  set S := cubesWithVal pxsigCounterTable 0 0
  unfold pxsigBadLines at hL
  obtain ⟨_, y, hyL, hyne⟩ := (Finset.mem_filter.mp hL).2
  have hyDir : y ∈ L.1.carrier.direction := by
    simpa using AffineSubspace.vsub_mem_direction hyL L.2
  have hspan : L.1.carrier.direction = Submodule.span (ZMod 2) {y} := by
    have hy0 : y ≠ 0 := fun h0 ↦ hyne (by simp [h0])
    exact (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hyDir)
      (by rw [finrank_span_singleton hy0, L.1.direction_finrank_eq])).symm
  have hcount_in_H : ∀ (H : Submodule (ZMod 2) (Fin 6 → ZMod 2)),
      Module.finrank (ZMod 2) H = 5 → L.1.carrier.direction ≤ H →
      #(Finset.univ.filter fun C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) ↦
        L.1.carrier ≤ C.1.carrier ∧ C.1.carrier.direction ≤ H) = 35 := by
    intro H hH5 hLH
    let LH : LinSubspace (ZMod 2) H 1 :=
      ⟨L.1.carrier.direction.comap H.subtype, by
        rw [(Submodule.comapSubtypeEquivOfLe hLH).finrank_eq, L.1.direction_finrank_eq]⟩
    let eH : {C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) //
          L.1.carrier ≤ C.1.carrier ∧ C.1.carrier.direction ≤ H} ≃
        {W : LinSubspace (ZMod 2) H 3 // LH.carrier ≤ W.carrier} :=
      { toFun := fun C ↦
          ⟨⟨C.1.1.carrier.direction.comap H.subtype, by
              rw [(Submodule.comapSubtypeEquivOfLe C.2.2).finrank_eq,
                C.1.1.direction_finrank_eq]⟩,
            fun v hv ↦ AffineSubspace.direction_le C.2.1 hv⟩
        invFun := fun W ↦
          let Wdir : Submodule (ZMod 2) (Fin 6 → ZMod 2) := W.1.carrier.map H.subtype
          have hWdim : Module.finrank (ZMod 2) Wdir = 3 := by
            rw [← (Submodule.equivMapOfInjective H.subtype H.injective_subtype
              W.1.carrier).finrank_eq, W.1.finrank_eq]
          let C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) :=
            ⟨⟨AffineSubspace.mk' (0 : Fin 6 → ZMod 2) Wdir, ⟨0, AffineSubspace.self_mem_mk' _ _⟩,
              by rw [AffineSubspace.direction_mk', hWdim]⟩, AffineSubspace.self_mem_mk' _ _⟩
          ⟨C,
            (affThrough_le_iff L C).mpr (by
              rw [affThroughEquivLin_carrier, affThroughEquivLin_carrier]
              change L.1.carrier.direction ≤ (AffineSubspace.mk' (0 : Fin 6 →
                ZMod 2) Wdir).direction
              rw [AffineSubspace.direction_mk']
              intro v hv
              exact ⟨⟨v, hLH hv⟩, W.2 hv, rfl⟩),
            by
              change (AffineSubspace.mk' (0 : Fin 6 → ZMod 2) Wdir).direction ≤ H
              rw [AffineSubspace.direction_mk']
              exact Submodule.map_subtype_le H W.1.carrier⟩
        left_inv := fun C ↦ Subtype.ext <| Subtype.ext <| AffSubspace.ext <| by
          dsimp only
          have hdir : (C.1.1.carrier.direction.comap H.subtype).map H.subtype =
              C.1.1.carrier.direction := by
            rw [Submodule.map_comap_subtype, inf_eq_right.mpr C.2.2]
          rw [hdir, AffineSubspace.mk'_eq C.1.2]
        right_inv := fun W ↦ Subtype.ext <| LinSubspace.ext <| by
          dsimp only
          change (AffineSubspace.mk' (0 : Fin 6 → ZMod 2)
            (W.1.carrier.map H.subtype)).direction.comap H.subtype = W.1.carrier
          rw [AffineSubspace.direction_mk',
            Submodule.comap_map_eq_of_injective H.injective_subtype] }
    rw [← Fintype.card_subtype, Fintype.card_congr eH,
      Fintype.card_congr (linAboveEquivQuot (by omega : 1 ≤ 3) LH)]
    have hdimQ : Module.finrank (ZMod 2) (H ⧸ LH.carrier) = 4 := by
      have h1 := Submodule.finrank_quotient_add_finrank LH.carrier
      rw [LH.finrank_eq, hH5] at h1; omega
    exact pxsig_card4_2 hdimQ
  have hcase : (y 0 = 0 ∧ y 1 = 1) ∨ (y 0 = 1 ∧ y 1 = 0) := by
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have ha : y 0 = 0 ∨ y 0 = 1 := h01 (y 0)
    have hb : y 1 = 0 ∨ y 1 = 1 := h01 (y 1)
    rcases ha with h0 | h0 <;> rcases hb with h1 | h1
    · exfalso; apply hyne; rw [h0, h1]; decide
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exfalso; apply hyne; rw [h0, h1]; decide
  have hpart : ∀ (H : Submodule (ZMod 2) (Fin 6 → ZMod 2)),
      (∀ C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2),
        L.1.carrier ≤ C.1.carrier → (C ∈ S ↔ ¬ C.1.carrier.direction ≤ H)) →
      Module.finrank (ZMod 2) H = 5 → L.1.carrier.direction ≤ H →
      #(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) = 120 := by
    intro H hiff hH5 hLH
    have htot : #(Finset.univ.filter fun C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) ↦
        L.1.carrier ≤ C.1.carrier) = 155 := by
      rw [← Fintype.card_subtype]; exact pxsig_card_above_line L
    have hdisj : Disjoint (S.filter fun C ↦ L.1.carrier ≤ C.1.carrier)
        (Finset.univ.filter fun C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) ↦
          L.1.carrier ≤ C.1.carrier ∧ C.1.carrier.direction ≤ H) := by
      rw [Finset.disjoint_left]
      intro C hC1 hC2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC1 hC2
      exact ((hiff C hC1.2).mp hC1.1) hC2.2
    have hunion : (S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) ∪
        (Finset.univ.filter fun C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) ↦
          L.1.carrier ≤ C.1.carrier ∧ C.1.carrier.direction ≤ H) =
        Finset.univ.filter fun C : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) ↦
          L.1.carrier ≤ C.1.carrier := by
      ext C
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, hL⟩ | ⟨hL, _⟩) <;> exact hL
      · intro hLC
        by_cases hH : C.1.carrier.direction ≤ H
        · exact Or.inr ⟨hLC, hH⟩
        · exact Or.inl ⟨(hiff C hLC).mpr hH, hLC⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, htot, hcount_in_H H hH5 hLH] at hsum
    omega
  have h120 : #(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) = 120 := by
    rcases hcase with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩
    · refine hpart pxsigH1 (fun C hLC ↦ ?_) finrank_pxsigH1 ?_
      · rw [pxsig_mem_S C]
        have hnot2 : ¬ C.1.carrier.direction ≤ pxsigH2 := fun hle ↦ by
          have : y 1 = 0 := hle (AffineSubspace.direction_le hLC hyDir)
          rw [hy1] at this; exact one_ne_zero this
        simp [hnot2]
      · rw [hspan, Submodule.span_singleton_le_iff_mem]; exact hy0
    · refine hpart pxsigH2 (fun C hLC ↦ ?_) finrank_pxsigH2 ?_
      · rw [pxsig_mem_S C]
        have hnot1 : ¬ C.1.carrier.direction ≤ pxsigH1 := fun hle ↦ by
          have : y 0 = 0 := hle (AffineSubspace.direction_le hLC hyDir)
          rw [hy0] at this; exact one_ne_zero this
        simp [hnot1]
      · rw [hspan, Submodule.span_singleton_le_iff_mem]; exact hy1
  rw [Finset.filter_congr fun _ _ ↦ Iff.rfl]
  exact h120

private noncomputable def pxsigDis (L : linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2)) : ℝ := by
  classical
  exact ∑ C₁ ∈ cubesWithVal pxsigCounterTable 0 0 with L.1.carrier ≤ C₁.1.carrier,
    (#((cubesWithVal pxsigCounterTable 0 0).filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
        ∃ (y : Fin 6 → ZMod 2) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
          y ∈ L.1.carrier ∧
            pxsigCounterTable.fn C₁.1 ⟨y, h₁⟩ ≠ pxsigCounterTable.fn C₂.1 ⟨y, h₂⟩) : ℝ)

private lemma pxsig_dis_vals :
    (∀ L ∈ pxsigBadLines, pxsigDis L = 238) ∧
      (∀ L ∉ pxsigBadLines, pxsigDis L = 0) := by
  classical
  set S := cubesWithVal pxsigCounterTable 0 0
  let C0 : cubesThrough (ZMod 2) (0 : Fin 6 → ZMod 2) := ⟨pxsigCStar, pxsigCStar_zero_mem⟩
  have hC0_mem : C0 ∈ S := (pxsig_mem_S C0).mpr (by
    simp only [C0]; push Not; exact ⟨pxsigCStar_not_le_H1, pxsigCStar_not_le_H2⟩)
  have hfn_other : ∀ C ∈ S, C ≠ C0 → ∀ y : C.1.carrier, pxsigCounterTable.fn C.1 y = 0 := by
    intro C hCS hne y
    have hCne : C.1 ≠ pxsigCStar := fun h ↦ hne (Subtype.ext h)
    have hnotH := (pxsig_mem_S C).mp hCS
    unfold pxsigCounterTable
    simp [hCne, hnotH]
  have hfn_C0 : ∀ y : C0.1.carrier, pxsigCounterTable.fn C0.1 y = y.1 0 + y.1 1 := fun y ↦ by
    change pxsigCounterTable.fn pxsigCStar y = y.1 0 + y.1 1
    unfold pxsigCounterTable
    simp
  have hdis_eq : ∀ L : linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2),
      pxsigDis L = ∑ C₁ ∈ S with L.1.carrier ≤ C₁.1.carrier,
        (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (y : Fin 6 → ZMod 2) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
              y ∈ L.1.carrier ∧
                pxsigCounterTable.fn C₁.1 ⟨y, h₁⟩ ≠ pxsigCounterTable.fn C₂.1 ⟨y, h₂⟩) : ℝ) :=
    fun L ↦ by
      unfold pxsigDis
      refine Finset.sum_congr (Finset.filter_congr fun _ _ ↦ Iff.rfl) fun C₁ _ ↦ ?_
      exact congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl))
  constructor
  · intro L hL
    rw [hdis_eq L]
    have hL' : L ∈ pxsigBadLines := hL
    unfold pxsigBadLines at hL'
    obtain ⟨hLC0, y₀, hy₀L, hy₀ne⟩ := (Finset.mem_filter.mp hL').2
    set SL := S.filter fun C ↦ L.1.carrier ≤ C.1.carrier
    have hC0_SL : C0 ∈ SL := Finset.mem_filter.mpr ⟨hC0_mem, hLC0⟩
    have hSL_card : SL.card = 120 := by
      have hk := pxsig_k_bad L hL
      simpa only [SL, Finset.filter_congr fun _ _ ↦ Iff.rfl] using hk
    have hterm_C0 : #(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
        ∃ (y : Fin 6 → ZMod 2) (h₁ : y ∈ C0.1.carrier) (h₂ : y ∈ C₂.1.carrier),
          y ∈ L.1.carrier ∧
            pxsigCounterTable.fn C0.1 ⟨y, h₁⟩ ≠ pxsigCounterTable.fn C₂.1 ⟨y, h₂⟩) = 119 := by
      have heq : (S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
          ∃ (y : Fin 6 → ZMod 2) (h₁ : y ∈ C0.1.carrier) (h₂ : y ∈ C₂.1.carrier),
            y ∈ L.1.carrier ∧
              pxsigCounterTable.fn C0.1 ⟨y, h₁⟩ ≠ pxsigCounterTable.fn C₂.1 ⟨y, h₂⟩) =
          SL.erase C0 := by
        ext C₂
        simp only [Finset.mem_filter, Finset.mem_erase, SL]
        constructor
        · rintro ⟨hC₂S, hLC₂, y, h₁, h₂, _, hneq⟩
          refine ⟨fun heq ↦ hneq (by subst heq; rfl), hC₂S, hLC₂⟩
        · rintro ⟨hne, hC₂S, hLC₂⟩
          refine ⟨hC₂S, hLC₂, y₀, hLC0 hy₀L, hLC₂ hy₀L, hy₀L, ?_⟩
          rw [hfn_C0, hfn_other C₂ hC₂S hne]
          exact hy₀ne
      rw [heq, Finset.card_erase_of_mem hC0_SL, hSL_card]
    have hterm_other : ∀ C₁ ∈ SL.erase C0,
        #(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
          ∃ (y : Fin 6 → ZMod 2) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
            y ∈ L.1.carrier ∧
              pxsigCounterTable.fn C₁.1 ⟨y, h₁⟩ ≠ pxsigCounterTable.fn C₂.1 ⟨y, h₂⟩) = 1 := by
      intro C₁ hC₁
      have h1 := Finset.mem_erase.mp hC₁
      have hne₁ : C₁ ≠ C0 := h1.1
      have hC₁S : C₁ ∈ S := (Finset.mem_filter.mp h1.2).1
      have hLC₁ : L.1.carrier ≤ C₁.1.carrier := (Finset.mem_filter.mp h1.2).2
      have heq : (S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
          ∃ (y : Fin 6 → ZMod 2) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
            y ∈ L.1.carrier ∧
              pxsigCounterTable.fn C₁.1 ⟨y, h₁⟩ ≠ pxsigCounterTable.fn C₂.1 ⟨y, h₂⟩) = {C0} := by
        ext C₂
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hC₂S, _, y, h₁, h₂, _, hneq⟩
          by_contra hne₂
          rw [hfn_other C₁ hC₁S hne₁, hfn_other C₂ hC₂S hne₂] at hneq
          exact hneq rfl
        · rintro rfl
          refine ⟨hC0_mem, hLC0, y₀, hLC₁ hy₀L, hLC0 hy₀L, hy₀L, ?_⟩
          rw [hfn_other C₁ hC₁S hne₁, hfn_C0]
          exact hy₀ne.symm
      rw [heq, Finset.card_singleton]
    change ∑ C₁ ∈ SL, _ = 238
    rw [← Finset.add_sum_erase SL _ hC0_SL, hterm_C0]
    have hsum_o : ∑ C₁ ∈ SL.erase C0,
        (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
          ∃ (y : Fin 6 → ZMod 2) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
            y ∈ L.1.carrier ∧
              pxsigCounterTable.fn C₁.1 ⟨y, h₁⟩ ≠ pxsigCounterTable.fn C₂.1 ⟨y, h₂⟩) : ℝ) =
        119 := by
      rw [Finset.sum_congr rfl fun C₁ hC₁ ↦ by rw [hterm_other C₁ hC₁], Finset.sum_const,
        Finset.card_erase_of_mem hC0_SL, hSL_card]
      norm_num
    rw [hsum_o]; norm_num
  · intro L hL
    rw [hdis_eq L]
    refine Finset.sum_eq_zero fun C₁ hC₁ ↦ ?_
    have ⟨hC₁S, hLC₁⟩ := Finset.mem_filter.mp hC₁
    have hemp : (S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
        ∃ (y : Fin 6 → ZMod 2) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
          y ∈ L.1.carrier ∧
            pxsigCounterTable.fn C₁.1 ⟨y, h₁⟩ ≠ pxsigCounterTable.fn C₂.1 ⟨y, h₂⟩) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C₂ hC₂
      obtain ⟨hC₂S, hLC₂, y, h₁, h₂, hyL, hneq⟩ := Finset.mem_filter.mp hC₂
      have hzero : ∀ C ∈ S, L.1.carrier ≤ C.1.carrier → ∀ (h : y ∈ C.1.carrier),
          pxsigCounterTable.fn C.1 ⟨y, h⟩ = 0 := by
        intro C hCS hLC hyC
        by_cases hC0 : C = C0
        · subst hC0
          rw [hfn_C0]
          by_contra hyne
          apply hL
          unfold pxsigBadLines
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ L, hLC, y, hyL, hyne⟩
        · exact hfn_other C hCS hC0 ⟨y, hyC⟩
      exact hneq ((hzero C₁ hC₁S hLC₁ h₁).trans (hzero C₂ hC₂S hLC₂ h₂).symm)
    rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma pxsig_seq_prob :
    seqLineDisagreeProb pxsigCounterTable 0 0 = 17 / 16500 := by
  classical
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hS_card : (cubesWithVal pxsigCounterTable 0 0).card = 1100 := pxsig_cards.1
  have hBad_card : pxsigBadLines.card = 4 := pxsig_badLines_card
  have hdis_bad := pxsig_dis_vals.1
  have hdis_good := pxsig_dis_vals.2
  have hq3 : qNum (Fintype.card (ZMod 2)) 3 = 7 := by rw [hq2, qNum_three]; norm_num
  have hS0 : (cubesWithVal pxsigCounterTable 0 0).card ≠ 0 := by rw [hS_card]; omega
  have hsum_bad : ∑ L : linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2),
      pxsigDis L / (#((cubesWithVal pxsigCounterTable 0 0).filter fun C₂ ↦
        L.1.carrier ≤ C₂.1.carrier) : ℝ) = 4 * (238 / 120) := by
    rw [← Finset.sum_subset (Finset.subset_univ pxsigBadLines)]
    · have hterm : ∀ L ∈ pxsigBadLines,
          pxsigDis L / (#((cubesWithVal pxsigCounterTable 0 0).filter fun C₂ ↦
            L.1.carrier ≤ C₂.1.carrier) : ℝ) = 238 / 120 := fun L hL ↦ by
        have hk : #((cubesWithVal pxsigCounterTable 0 0).filter fun C₂ ↦
            L.1.carrier ≤ C₂.1.carrier) = 120 :=
          (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)).trans (pxsig_k_bad L hL)
        rw [hdis_bad L hL, hk]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hBad_card, nsmul_eq_mul]; norm_num
    · intro L _ hL; rw [hdis_good L hL, zero_div]
  rw [seqLineDisagreeProb_eq]
  simp only [hS0, ↓reduceIte]
  rw [← Finset.sum_div]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  trans ((∑ L : linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2),
      pxsigDis L / (#((cubesWithVal pxsigCounterTable 0 0).filter fun C₂ ↦
        L.1.carrier ≤ C₂.1.carrier) : ℝ)) /
      (qNum (Fintype.card (ZMod 2)) 3 : ℝ) /
      ((cubesWithVal pxsigCounterTable 0 0).card : ℝ))
  · refine congrArg (fun z ↦ z / (qNum (Fintype.card (ZMod 2)) 3 : ℝ) /
      ((cubesWithVal pxsigCounterTable 0 0).card : ℝ)) ?_
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.sum_div]
    refine congrArg₂ (· / ·) ?_
      (congrArg Nat.cast (congrArg Finset.card (by ext C₂; simp only [Finset.mem_filter])))
    unfold pxsigDis
    refine Finset.sum_congr (by ext C₁; simp only [Finset.mem_filter]) fun C₁ _ ↦ ?_
    exact congrArg Nat.cast (congrArg Finset.card (by ext C₂; simp only [Finset.mem_filter]))
  · rw [hsum_bad, hq3, hS_card]; norm_num

private lemma pxsig_line_prob :
    lineDisagreeProb pxsigCounterTable 0 0 = 34 / 42625 := by
  classical
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hS_card : (cubesWithVal pxsigCounterTable 0 0).card = 1100 := pxsig_cards.1
  have hBad_card : pxsigBadLines.card = 4 := pxsig_badLines_card
  have hdis_bad := pxsig_dis_vals.1
  have hdis_good := pxsig_dis_vals.2
  have hq3 : qNum (Fintype.card (ZMod 2)) 3 = 7 := by rw [hq2, qNum_three]; norm_num
  have hS0 : (cubesWithVal pxsigCounterTable 0 0).card ≠ 0 := by rw [hS_card]; omega
  have hsum_bad : ∑ L : linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2), pxsigDis L / (155 : ℝ) =
      4 * (238 / 155) := by
    rw [← Finset.sum_subset (Finset.subset_univ pxsigBadLines)]
    · have hterm : ∀ L ∈ pxsigBadLines, pxsigDis L / (155 : ℝ) = 238 / 155 := fun L hL ↦ by
        rw [hdis_bad L hL]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hBad_card, nsmul_eq_mul]; norm_num
    · intro L _ hL; rw [hdis_good L hL, zero_div]
  rw [lineDisagreeProb_eq]
  simp only [hS0, ↓reduceIte]
  rw [← Finset.sum_div]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  trans ((∑ L : linesThrough (ZMod 2) (0 : Fin 6 → ZMod 2), pxsigDis L / (155 : ℝ)) /
      (qNum (Fintype.card (ZMod 2)) 3 : ℝ) /
      ((cubesWithVal pxsigCounterTable 0 0).card : ℝ))
  · refine congrArg (fun z ↦ z / (qNum (Fintype.card (ZMod 2)) 3 : ℝ) /
      ((cubesWithVal pxsigCounterTable 0 0).card : ℝ)) ?_
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.sum_div]
    refine congrArg₂ (· / ·) ?_ ?_
    · unfold pxsigDis
      refine Finset.sum_congr (by ext C₁; simp only [Finset.mem_filter]) fun C₁ _ ↦ ?_
      exact congrArg Nat.cast (congrArg Finset.card (by ext C₂; simp only [Finset.mem_filter]))
    · refine (congrArg Nat.cast ((Fintype.card_congr (Equiv.refl _)).trans
        (pxsig_card_above_line L))).trans (by norm_num)
  · rw [hsum_bad, hq3, hS_card]; norm_num

private lemma pxsig_probs :
    seqLineDisagreeProb pxsigCounterTable 0 0 = 17 / 16500 ∧
      lineDisagreeProb pxsigCounterTable 0 0 = 34 / 42625 :=
  ⟨pxsig_seq_prob, pxsig_line_prob⟩

private lemma pxsig_expansion_ge [DecidableEq (LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3)] :
    let A := (cubesWithVal pxsigCounterTable 0 0).image
      (affThroughEquivLin (0 : Fin 6 → ZMod 2) 3)
    let D := Fintype.card (ZMod 2) * qNum (Fintype.card (ZMod 2)) 3 *
      qNum (Fintype.card (ZMod 2)) (6 - 3)
    1 - edgeExpansion (grassmannGraph (ZMod 2) (Fin 6 → ZMod 2) 3 2) D A ≥
      (98 * 1100 - 295 * 56 : ℝ) / (98 * 1100) := by
  classical
  set A := (cubesWithVal pxsigCounterTable 0 0).image
    (affThroughEquivLin (0 : Fin 6 → ZMod 2) 3)
  set D := Fintype.card (ZMod 2) * qNum (Fintype.card (ZMod 2)) 3 *
    qNum (Fintype.card (ZMod 2)) (6 - 3)
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hD_val : D = 98 := by
    dsimp only [D]; rw [hq2, show 6 - 3 = 3 by rfl, qNum_three]; norm_num
  have hA_card : A.card = 1100 := pxsig_cards.2.1
  have hAc_card : Aᶜ.card = 295 := pxsig_cards.2.2.1
  set B1 := Finset.univ.filter fun W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3 ↦ W.carrier ≤ pxsigH1
  set B2 := Finset.univ.filter fun W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3 ↦ W.carrier ≤ pxsigH2
  have hAc_eq : Aᶜ = B1 ∪ B2 := by
    ext W; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, pxsig_mem_A, A, B1, B2]; tauto
  set G := grassmannGraph (ZMod 2) (Fin 6 → ZMod 2) 3 2
  have hdeg_G : ∀ W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3,
      #(Finset.univ.filter fun W' ↦ G.Adj W W') = 98 := fun W ↦ by
    have h := grassmannGraph_pred_degree (F := ZMod 2) (V := Fin 6 → ZMod 2) (k := 3)
      (by omega) (by rw [Module.finrank_fin_fun]; omega) W
    rw [hq2, Module.finrank_fin_fun, show 6 - 3 = 3 by rfl, qNum_three] at h
    exact h
  have hdeg_in_H : ∀ (H : Submodule (ZMod 2) (Fin 6 → ZMod 2)),
      Module.finrank (ZMod 2) H = 5 →
      ∀ W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3, W.carrier ≤ H →
      #(Finset.univ.filter fun W' : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3 ↦
        G.Adj W W' ∧ W'.carrier ≤ H) = 42 := by
    intro H hH5 W hWH
    let WH : LinSubspace (ZMod 2) H 3 :=
      ⟨W.carrier.comap H.subtype, by
        rw [(Submodule.comapSubtypeEquivOfLe hWH).finrank_eq, W.finrank_eq]⟩
    have hdegH := grassmannGraph_pred_degree (F := ZMod 2) (V := H) (k := 3)
      (by omega) (by rw [hH5]; omega) WH
    rw [hq2, hH5, show 5 - 3 = 2 by rfl, qNum_three, qNum_two] at hdegH
    norm_num at hdegH
    rw [← hdegH]
    refine Finset.card_bij
      (fun W' hW' ↦ ⟨W'.carrier.comap H.subtype, by
        rw [(Submodule.comapSubtypeEquivOfLe (Finset.mem_filter.mp hW').2.2).finrank_eq,
          W'.finrank_eq]⟩)
      (fun W' hW' ↦ ?_)
      (fun W₁ hW₁ W₂ hW₂ heq ↦ by
        have hcom := congrArg LinSubspace.carrier heq
        have h1 := (Finset.mem_filter.mp hW₁).2.2
        have h2 := (Finset.mem_filter.mp hW₂).2.2
        apply LinSubspace.ext
        calc
          W₁.carrier = (W₁.carrier.comap H.subtype).map H.subtype := by
            rw [Submodule.map_comap_subtype, inf_eq_right.mpr h1]
          _ = (W₂.carrier.comap H.subtype).map H.subtype :=
            congrArg (Submodule.map H.subtype) hcom
          _ = W₂.carrier := by rw [Submodule.map_comap_subtype, inf_eq_right.mpr h2])
      (fun U hU ↦ ⟨⟨U.carrier.map H.subtype, by
        rw [← (Submodule.equivMapOfInjective H.subtype H.injective_subtype U.carrier).finrank_eq,
          U.finrank_eq]⟩, ?_,
            LinSubspace.ext (Submodule.comap_map_eq_of_injective H.injective_subtype _)⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, grassmannGraph_adj, G] at hW' ⊢
      refine ⟨fun heq ↦ hW'.1.1 (by
        have hcom := congrArg LinSubspace.carrier heq
        apply LinSubspace.ext
        calc
          W.carrier = (W.carrier.comap H.subtype).map H.subtype := by
            rw [Submodule.map_comap_subtype, inf_eq_right.mpr hWH]
          _ = (W'.carrier.comap H.subtype).map H.subtype :=
            congrArg (Submodule.map H.subtype) hcom
          _ = W'.carrier := by rw [Submodule.map_comap_subtype, inf_eq_right.mpr hW'.2]), ?_⟩
      have hle : W.carrier ⊓ W'.carrier ≤ H := inf_le_left.trans hWH
      have hcomap : (WH.carrier ⊓ W'.carrier.comap H.subtype) =
          (W.carrier ⊓ W'.carrier).comap H.subtype := rfl
      rw [hcomap, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, hW'.1.2]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, grassmannGraph_adj, G] at hU ⊢
      refine ⟨⟨fun heq ↦ hU.1 (LinSubspace.ext <| by
        change W.carrier.comap H.subtype = U.carrier
        rw [heq, Submodule.comap_map_eq_of_injective H.injective_subtype]), ?_⟩,
        Submodule.map_subtype_le H U.carrier⟩
      have hle : W.carrier ⊓ U.carrier.map H.subtype ≤ H := inf_le_left.trans hWH
      have hcomap : (WH.carrier ⊓ U.carrier) =
          (W.carrier ⊓ U.carrier.map H.subtype).comap H.subtype := by
        rw [Submodule.comap_inf, Submodule.comap_map_eq_of_injective H.injective_subtype]
      rw [← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, ← hcomap, hU.2]
  have hcross_le : #((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) ≤ 295 * 56 := by
    have hsymm : #((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) =
        #((Aᶜ ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), by
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩)
    rw [hsymm, Finset.card_filter, Finset.sum_product]
    calc
      ∑ W ∈ Aᶜ, ∑ W' ∈ A, (if G.Adj W W' then 1 else 0)
          ≤ ∑ _W ∈ Aᶜ, 56 := by
            refine Finset.sum_le_sum fun W hW ↦ ?_
            rw [← Finset.card_filter]
            have hW12 : W.carrier ≤ pxsigH1 ∨ W.carrier ≤ pxsigH2 := by
              rw [hAc_eq, Finset.mem_union] at hW
              rcases hW with h1 | h2
              · exact Or.inl (Finset.mem_filter.mp h1).2
              · exact Or.inr (Finset.mem_filter.mp h2).2
            have hbound : ∀ (H : Submodule (ZMod 2) (Fin 6 → ZMod 2)),
                Module.finrank (ZMod 2) H = 5 → W.carrier ≤ H →
                (∀ W' ∈ A, ¬ W'.carrier ≤ H) →
                #(A.filter fun W' ↦ G.Adj W W') ≤ 56 := by
              intro H hH5 hWH hdisjH
              have hdisj : Disjoint (A.filter fun W' ↦ G.Adj W W')
                  (Finset.univ.filter fun W' ↦ G.Adj W W' ∧ W'.carrier ≤ H) := by
                rw [Finset.disjoint_left]
                intro W' h1 h2
                exact hdisjH W' (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).2.2
              have hsub : (A.filter fun W' ↦ G.Adj W W') ∪
                  (Finset.univ.filter fun W' ↦ G.Adj W W' ∧ W'.carrier ≤ H) ⊆
                  Finset.univ.filter fun W' ↦ G.Adj W W' := by
                intro W' hW'
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hW' ⊢
                rcases hW' with ⟨_, hadj⟩ | ⟨hadj, _⟩ <;> exact hadj
              have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le
                (Finset.card_le_card hsub)
              rw [hdeg_G W, hdeg_in_H H hH5 W hWH] at hle
              omega
            rcases hW12 with h1 | h2
            · exact hbound pxsigH1 finrank_pxsigH1 h1 fun W' hW' hle ↦
                (pxsig_mem_A W').mp hW' (Or.inl hle)
            · exact hbound pxsigH2 finrank_pxsigH2 h2 fun W' hW' hle ↦
                (pxsig_mem_A W').mp hW' (Or.inr hle)
      _ = 295 * 56 := by rw [Finset.sum_const, smul_eq_mul, hAc_card]
  have hpart_AA : #((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) +
      #((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) = 98 * 1100 := by
    have hdisj : Disjoint ((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2)
        ((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_compl.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2)
        (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : ((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) ∪
        ((A ×ˢ Aᶜ).filter fun p ↦ G.Adj p.1 p.2) =
        (A ×ˢ Finset.univ).filter fun p ↦ G.Adj p.1 p.2 := by
      ext ⟨u, v⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Finset.mem_univ, and_true]; tauto
    rw [hunion, Finset.card_filter, Finset.sum_product]
    simp_rw [← Finset.card_filter, hdeg_G, Finset.sum_const, smul_eq_mul, hA_card]
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hreg : ∀ W : LinSubspace (ZMod 2) (Fin 6 → ZMod 2) 3,
      (Finset.univ.filter fun W' ↦ G.Adj W W').card = D := fun W ↦ by
    rw [hD_val]; exact hdeg_G W
  dsimp only
  rw [one_sub_edgeExpansion_eq hreg (by omega : 0 < D) hAne, hD_val, hA_card]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have hAA_ge : 98 * 1100 - 295 * 56 ≤ #((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) := by omega
  have hAA_geR : ((98 * 1100 - 295 * 56 : ℕ) : ℝ) ≤
      (#((A ×ˢ A).filter fun p ↦ G.Adj p.1 p.2) : ℝ) := by exact_mod_cast hAA_ge
  norm_num at hAA_geR ⊢
  linarith

/-- **Literal counterexample to Lemma `lm: pxsig` (`main4.tex:422-424`)**:
over `F = ZMod 2`, `n = 6`, `d = 1`, `x = 0`, `σ = 0`, and any `ε ≤ 1`, there exists a valid
degree-`1` cubes table `T : CubesTable (ZMod 2) 6 1` such that `(0, 0)` is NOT excellent
(`¬ IsExcellent T ε 0 0`), yet `ε / 5 ≤ μ_0(C_{0,0})` AND
`lineDisagreeProb T 0 0 < gamma 1 * (1 - Φ_0(C_{0,0}))` (refuting the literal disjunction in
Lemma `lm: pxsig`). -/
theorem pxsig_literal_counterexample {ε : ℝ} (hε : ε ≤ 1) :
    ∃ T : CubesTable (ZMod 2) 6 1,
      let S := cubesWithVal T 0 0
      let A := S.map (affThroughEquivLin (0 : Fin 6 → ZMod 2) 3).toEmbedding
      let D := Fintype.card (ZMod 2) * qNum (Fintype.card (ZMod 2)) 3 *
        qNum (Fintype.card (ZMod 2)) (6 - 3)
      ¬ IsExcellent T ε 0 0 ∧
      ε / 5 ≤ muThrough (0 : Fin 6 → ZMod 2) S ∧
      lineDisagreeProb T 0 0 <
        gamma 1 * (1 - edgeExpansion (grassmannGraph (ZMod 2) (Fin 6 → ZMod 2) 3 2) D A) := by
  classical
  refine ⟨pxsigCounterTable, ?_⟩
  have hμ_val : muThrough (0 : Fin 6 → ZMod 2) (cubesWithVal pxsigCounterTable 0 0) = 1100 / 1395 :=
    pxsig_cards.2.2.2
  have ⟨hseq_val, hline_val⟩ := pxsig_probs
  have h1sub_ge := pxsig_expansion_ge
  dsimp only at h1sub_ge
  have hmap : (cubesWithVal pxsigCounterTable 0 0).image
      (affThroughEquivLin (0 : Fin 6 → ZMod 2) 3) =
      (cubesWithVal pxsigCounterTable 0 0).map
      (affThroughEquivLin (0 : Fin 6 → ZMod 2) 3).toEmbedding := by
    ext W
    simp only [Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply]
  rw [hmap] at h1sub_ge
  have hnot_ex : ¬ IsExcellent pxsigCounterTable ε 0 0 := by
    intro hex
    have hle := ((isExcellent_iff pxsigCounterTable ε 0 0).mp hex).2
    rw [hseq_val, gamma_eq] at hle
    norm_num at hle
  have hμ_ge : ε / 5 ≤ muThrough (0 : Fin 6 → ZMod 2) (cubesWithVal pxsigCounterTable 0 0) := by
    rw [hμ_val]; linarith
  refine ⟨hnot_ex, hμ_ge, ?_⟩
  rw [hline_val, gamma_eq]
  have h2 : (1 : ℝ) / (1000 * ((1 : ℕ) : ℝ) ^ 3) * ((98 * 1100 - 295 * 56 : ℝ) / (98 * 1100)) >
      34 / 42625 := by norm_num
  have hgpos : (0 : ℝ) < 1 / (1000 * ((1 : ℕ) : ℝ) ^ 3) := by norm_num
  nlinarith

end PxsigCounterexample

end Papers.arxiv_2211_09341
