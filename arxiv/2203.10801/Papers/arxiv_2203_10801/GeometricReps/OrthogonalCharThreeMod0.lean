module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.GeometricReps.OrthogonalCharThreeMod12

import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 5.3 (Part II): Orthogonal $\mathbb{F}_3$ Representations for $3 \mid n$

This module formalizes the two `3 ∣ n` (`n = 3 * t + 3 ≥ 6`) geometrical quotient representations
of Subsection 5.3 (`main.tex`, lines 274, 287–301):

1. **`3 ∣ n` into $PO_{n-2}^{-,+}(3)$ (`main.tex:301`)**:
   ambient space `W = Fin (3 * t + 3) → ZMod 3` with `orthFormPlusF3 (3 * t + 3)`, hyperplane
   `W' = zeroSumSubspaceF3 (3 * t + 3)`, quotient `GeomOrthF3Mod0MinusQuot t = W' ⧸ ⟨1⟩`,
   explicit Hadamard isometry to `orthFormMinusF3 (3 * t + 1)` (`dim = n - 2`), and faithful
   reflection-preserving embeddings `geomOrthF3Mod0MinusEmbed` and `geomProjOrthF3Mod0MinusEmbed`.
2. **`n ≡ 0 [MOD 3]` into $PO_{n-1}^{+,+}(3)$ (`main.tex:274, 287–300`)**:
   ambient space `W = Fin (3 * t + 4) → ZMod 3` with `orthFormMinusF3 (3 * t + 4)`, isotropic
   vector `v = w_1 + ... + w_n`, quotient `GeomOrthF3Mod0PlusQuot t = W' ⧸ ⟨v⟩`, explicit isometry
   via `lastPairRotF3` to `orthFormPlusF3 (3 * t + 2)` (`dim = n - 1`), and faithful embeddings
   `geomOrthF3Mod0PlusEmbed` and `geomProjOrthF3Mod0PlusEmbed`.

## Main declarations

- `Papers.arxiv_2203_10801.GeomOrthF3Mod0MinusQuot`,
  `Papers.arxiv_2203_10801.geomOrthF3Mod0MinusQuotForm`,
  `Papers.arxiv_2203_10801.geomOrthF3Mod0MinusEmbed`,
  `Papers.arxiv_2203_10801.geomProjOrthF3Mod0MinusEmbed`
- `Papers.arxiv_2203_10801.GeomOrthF3Mod0PlusQuot`,
  `Papers.arxiv_2203_10801.geomOrthF3Mod0PlusQuotForm`,
  `Papers.arxiv_2203_10801.geomOrthF3Mod0PlusEmbed`,
  `Papers.arxiv_2203_10801.geomProjOrthF3Mod0PlusEmbed`

## Source correspondence

- `main.tex`, Subsection 5.3:
  - Line 301 (`3 ∣ n` into $PO_{n-2}^{-,+}(3)$): `GeomOrthF3Mod0MinusQuot`,
    `geomOrthF3Mod0MinusEmbed`, `geomProjOrthF3Mod0MinusEmbed`.
  - Lines 274, 287–300 (`n ≡ 0 [MOD 3]` into $PO_{n-1}^{+,+}(3)$): `GeomOrthF3Mod0PlusQuot`,
    `geomOrthF3Mod0PlusEmbed`, `geomProjOrthF3Mod0PlusEmbed`.
-/

public section

open QuadraticMap TauCeti.QuadraticMap

namespace Papers.arxiv_2203_10801

section OrthogonalF3Mod0

private lemma zmod3_zero_mod0 : (3 : ZMod 3) = 0 := rfl

/-- Append a trailing `ZMod 3` coordinate to a vector in `Fin m → ZMod 3`. -/
abbrev snocF3 {m : ℕ} (u : Fin m → ZMod 3) (a : ZMod 3) : Fin (m + 1) → ZMod 3 :=
  @Fin.snoc m (fun _ ↦ ZMod 3) u a

/-- Explicit 3-vector `(a, b, c)` in `Fin 3 → ZMod 3`. -/
def vec3Mod0 (a b c : ZMod 3) : Fin 3 → ZMod 3 :=
  fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else c

/-- Radical generator `1_{3t+3}` inside `zeroSumSubspaceF3 (3 * t + 3)` (`main.tex:301`). -/
def onesMod0SubF3 (t : ℕ) : zeroSumSubspaceF3 (3 * t + 3) :=
  ⟨fun _ ↦ 1, by
    rw [mem_zeroSumSubspaceF3_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, show 3 * t + 3 = 3 * (t + 1) by omega, Nat.cast_mul,
      Nat.cast_ofNat, zmod3_zero_mod0, zero_mul]⟩

/-- Quotient orthogonal space `V = zeroSumSubspaceF3 (3 * t + 3) ⧸ ⟨1⟩` (`main.tex:301`,
`n = 3 * t + 3`, `dim = n - 2 = 3 * t + 1`). -/
abbrev GeomOrthF3Mod0MinusQuot (t : ℕ) : Type :=
  zeroSumSubspaceF3 (3 * t + 3) ⧸ Submodule.span (ZMod 3) {onesMod0SubF3 t}

/-- Underlying recursive function of `orthMod0MinusProj`. -/
def orthMod0MinusProjFun :
    (t : ℕ) → zeroSumSubspaceF3 (3 * t + 3) → (Fin (3 * t + 1) → ZMod 3)
  | 0, x => fun _ ↦ x.1 0 - x.1 1
  | t + 1, x =>
    let step := hadamardStepZeroSumEquiv (3 * t + 2) x
    fun j ↦
      if hj : j.1 < 3 then step.2 ⟨j.1, hj⟩
      else orthMod0MinusProjFun t step.1 ⟨j.1 - 3, by omega⟩

lemma orthMod0MinusProjFun_add :
    ∀ (t : ℕ) (x y : zeroSumSubspaceF3 (3 * t + 3)),
      orthMod0MinusProjFun t (x + y) = orthMod0MinusProjFun t x + orthMod0MinusProjFun t y
  | 0, x, y => funext fun _ ↦ by
      simp only [orthMod0MinusProjFun, Submodule.coe_add, Pi.add_apply]; ring
  | t + 1, x, y => funext fun j ↦ by
      simp only [orthMod0MinusProjFun, Pi.add_apply]
      by_cases hj : j.1 < 3
      · simp only [hj, ↓reduceDIte, map_add, Prod.snd_add, Pi.add_apply]
      · simp only [hj, ↓reduceDIte, map_add, Prod.fst_add, orthMod0MinusProjFun_add t,
          Pi.add_apply]

lemma orthMod0MinusProjFun_smul :
    ∀ (t : ℕ) (c : ZMod 3) (x : zeroSumSubspaceF3 (3 * t + 3)),
      orthMod0MinusProjFun t (c • x) = c • orthMod0MinusProjFun t x
  | 0, c, x => funext fun _ ↦ by
      simp only [orthMod0MinusProjFun, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  | t + 1, c, x => funext fun j ↦ by
      simp only [orthMod0MinusProjFun, Pi.smul_apply]
      by_cases hj : j.1 < 3
      · simp only [hj, ↓reduceDIte, LinearEquiv.map_smul, Prod.smul_snd, Pi.smul_apply]
      · simp only [hj, ↓reduceDIte, LinearEquiv.map_smul, Prod.smul_fst,
          orthMod0MinusProjFun_smul t, Pi.smul_apply]

/-- Recursive Hadamard projection `zeroSumSubspaceF3 (3 * t + 3) →ₗ (Fin (3 * t + 1) → ZMod 3)`. -/
@[expose] def orthMod0MinusProj (t : ℕ) :
    zeroSumSubspaceF3 (3 * t + 3) →ₗ[ZMod 3] (Fin (3 * t + 1) → ZMod 3) where
  toFun := orthMod0MinusProjFun t
  map_add' := orthMod0MinusProjFun_add t
  map_smul' c x := by dsimp only [RingHom.id_apply]; exact orthMod0MinusProjFun_smul t c x

@[simp] theorem coe_orthMod0MinusProj (t : ℕ) (x : zeroSumSubspaceF3 (3 * t + 3)) :
    orthMod0MinusProj t x = orthMod0MinusProjFun t x := rfl

/-- Underlying recursive function of `orthMod0MinusSect`. -/
def orthMod0MinusSectFun :
    (t : ℕ) → (Fin (3 * t + 1) → ZMod 3) → zeroSumSubspaceF3 (3 * t + 3)
  | 0, u => ⟨vec3Mod0 (u 0) 0 (-u 0), by
      rw [mem_zeroSumSubspaceF3_iff, Fin.sum_univ_three]
      simp [vec3Mod0]⟩
  | t + 1, u =>
    (hadamardStepZeroSumEquiv (3 * t + 2)).symm
      (orthMod0MinusSectFun t (fun i ↦ u ⟨i.1 + 3, by omega⟩), fun l ↦ u ⟨l.1, by omega⟩)

lemma orthMod0MinusSectFun_add :
    ∀ (t : ℕ) (u v : Fin (3 * t + 1) → ZMod 3),
      orthMod0MinusSectFun t (u + v) = orthMod0MinusSectFun t u + orthMod0MinusSectFun t v
  | 0, u, v => Subtype.ext (funext fun i ↦ by
      simp only [orthMod0MinusSectFun, Submodule.coe_add, Pi.add_apply, vec3Mod0]
      split_ifs <;> ring)
  | t + 1, u, v => by
      simp only [orthMod0MinusSectFun]
      rw [← LinearEquiv.map_add]; congr 1
      have hsub : (fun i : Fin (3 * t + 1) ↦ (u + v) ⟨i.1 + 3, by omega⟩) =
          (fun i ↦ u ⟨i.1 + 3, by omega⟩) + (fun i ↦ v ⟨i.1 + 3, by omega⟩) := rfl
      rw [hsub, orthMod0MinusSectFun_add t]; rfl

lemma orthMod0MinusSectFun_smul :
    ∀ (t : ℕ) (c : ZMod 3) (u : Fin (3 * t + 1) → ZMod 3),
      orthMod0MinusSectFun t (c • u) = c • orthMod0MinusSectFun t u
  | 0, c, u => Subtype.ext (funext fun i ↦ by
      simp only [orthMod0MinusSectFun, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, vec3Mod0]
      split_ifs <;> ring)
  | t + 1, c, u => by
      simp only [orthMod0MinusSectFun]
      rw [← LinearEquiv.map_smul]; congr 1
      have hsub : (fun i : Fin (3 * t + 1) ↦ (c • u) ⟨i.1 + 3, by omega⟩) =
          c • (fun i ↦ u ⟨i.1 + 3, by omega⟩) := rfl
      rw [hsub, orthMod0MinusSectFun_smul t]; rfl

/-- Recursive Hadamard section `(Fin (3 * t + 1) → ZMod 3) →ₗ zeroSumSubspaceF3 (3 * t + 3)`. -/
@[expose] def orthMod0MinusSect (t : ℕ) :
    (Fin (3 * t + 1) → ZMod 3) →ₗ[ZMod 3] zeroSumSubspaceF3 (3 * t + 3) where
  toFun := orthMod0MinusSectFun t
  map_add' := orthMod0MinusSectFun_add t
  map_smul' c u := by dsimp only [RingHom.id_apply]; exact orthMod0MinusSectFun_smul t c u

@[simp] theorem coe_orthMod0MinusSect (t : ℕ) (u : Fin (3 * t + 1) → ZMod 3) :
    orthMod0MinusSect t u = orthMod0MinusSectFun t u := rfl

lemma orthMod0MinusProj_ones (t : ℕ) : orthMod0MinusProj t (onesMod0SubF3 t) = 0 := by
  induction t with
  | zero =>
    ext _; exact sub_self 1
  | succ t ih =>
    have hstep : hadamardStepZeroSumEquiv (3 * t + 2) (onesMod0SubF3 (t + 1)) =
        (onesMod0SubF3 t, 0) :=
      hadamardStepZeroSumEquiv_ones (3 * t + 2) _ _
    ext j; simp only [coe_orthMod0MinusProj, orthMod0MinusProjFun, Pi.zero_apply]
    rw [hstep]
    by_cases hj : j.1 < 3
    · simp [hj]
    · simp only [hj, ↓reduceDIte]
      have hij : orthMod0MinusProjFun t (onesMod0SubF3 t) = 0 := ih
      rw [hij]; rfl

lemma orthMod0MinusProj_sect (t : ℕ) (u : Fin (3 * t + 1) → ZMod 3) :
    orthMod0MinusProj t (orthMod0MinusSect t u) = u := by
  induction t with
  | zero =>
    ext i
    have hi : i = 0 := Fin.ext (by dsimp only [Fin.val_zero]; omega)
    rw [hi]
    simp [orthMod0MinusProjFun, orthMod0MinusSectFun, vec3Mod0]
  | succ t ih =>
    ext j
    simp only [coe_orthMod0MinusProj, coe_orthMod0MinusSect, orthMod0MinusProjFun,
      orthMod0MinusSectFun, LinearEquiv.apply_symm_apply]
    by_cases hj : j.1 < 3
    · simp [hj]
    · simp only [hj, ↓reduceDIte]
      have hih : orthMod0MinusProjFun t
          (orthMod0MinusSectFun t (fun i ↦ u ⟨i.1 + 3, by omega⟩)) =
          fun i ↦ u ⟨i.1 + 3, by omega⟩ := ih _
      rw [hih]
      exact congrArg u (Fin.ext (by dsimp only; omega))

lemma orthMod0MinusSect_proj_sub_mem (t : ℕ) (x : zeroSumSubspaceF3 (3 * t + 3)) :
    orthMod0MinusSect t (orthMod0MinusProj t x) - x ∈
      Submodule.span (ZMod 3) {onesMod0SubF3 t} := by
  rw [Submodule.mem_span_singleton]
  induction t with
  | zero =>
    have hx := (mem_zeroSumSubspaceF3_iff x.1).mp x.2
    rw [Fin.sum_univ_three] at hx
    refine ⟨-x.1 1, Subtype.ext (funext fun i ↦ ?_)⟩
    simp only [Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      onesMod0SubF3, mul_one, coe_orthMod0MinusSect, coe_orthMod0MinusProj, orthMod0MinusSectFun,
      orthMod0MinusProjFun]
    fin_cases i
    · simp [vec3Mod0]
    · simp [vec3Mod0]
    · simp [vec3Mod0]
      linear_combination hx - x.1 1 * zmod3_zero_mod0
  | succ t ih =>
    let step := hadamardStepZeroSumEquiv (3 * t + 2)
    obtain ⟨c, hc⟩ := ih (step x).1
    refine ⟨c, ?_⟩
    have hstep_ones : step.symm (onesMod0SubF3 t, 0) = onesMod0SubF3 (t + 1) := by
      apply step.injective; rw [step.apply_symm_apply]
      exact (hadamardStepZeroSumEquiv_ones (3 * t + 2) _ _).symm
    have htail : (fun i : Fin (3 * t + 1) ↦ orthMod0MinusProjFun (t + 1) x ⟨i.1 + 3, by omega⟩) =
        orthMod0MinusProjFun t (step x).1 := by
      ext i; simp only [orthMod0MinusProjFun, show ¬ (i.1 + 3 < 3) by omega, ↓reduceDIte]
      exact congrArg (orthMod0MinusProjFun t (step x).1) (Fin.ext (by dsimp only; omega))
    have hhead : (fun l : Fin 3 ↦ orthMod0MinusProjFun (t + 1) x ⟨l.1, by omega⟩) = (step x).2 := by
      ext l; simp only [orthMod0MinusProjFun, Fin.is_lt, ↓reduceDIte]; rfl
    simp only [coe_orthMod0MinusSect, coe_orthMod0MinusProj, orthMod0MinusSectFun]
    change c • onesMod0SubF3 (t + 1) =
      step.symm (orthMod0MinusSectFun t (fun i ↦ orthMod0MinusProjFun (t + 1) x ⟨i.1 + 3, _⟩),
        fun l ↦ orthMod0MinusProjFun (t + 1) x ⟨l.1, _⟩) - x
    rw [htail, hhead, ← hstep_ones, ← LinearEquiv.map_smul]
    apply step.injective
    simp only [map_sub, step.apply_symm_apply]
    apply Prod.ext
    · simpa using hc
    · ext l; simp

lemma orthMod0MinusProj_quad (t : ℕ) (x : zeroSumSubspaceF3 (3 * t + 3)) :
    orthFormMinusF3 (3 * t + 1) (orthMod0MinusProj t x) = orthFormPlusF3 (3 * t + 3) x.1 := by
  induction t with
  | zero =>
    have hx := (mem_zeroSumSubspaceF3_iff x.1).mp x.2
    rw [Fin.sum_univ_three] at hx
    have hx2 : x.1 2 = -x.1 0 - x.1 1 := by linear_combination hx
    rw [orthFormMinusF3_apply, orthFormPlusF3_apply, Fin.sum_univ_one, Fin.sum_univ_three, hx2]
    simp only [coe_orthMod0MinusProj, orthMod0MinusProjFun, Fin.val_zero, zero_add, ↓reduceIte]
    linear_combination (x.1 0 ^ 2 + x.1 1 ^ 2) * zmod3_zero_mod0
  | succ t ih =>
    let step := hadamardStepZeroSumEquiv (3 * t + 2)
    let fc := finCongr (by omega : 3 + (3 * t + 1) = 3 * (t + 1) + 1)
    rw [orthFormMinusF3_apply, ← fc.sum_comp, Fin.sum_univ_add]
    have h1 : (∑ l : Fin 3,
        (if (fc (Fin.castAdd (3 * t + 1) l)).1 + 1 = 3 * (t + 1) + 1 then (-1 : ZMod 3) else 1) *
          (orthMod0MinusProj (t + 1) x (fc (Fin.castAdd (3 * t + 1) l))) ^ 2) =
        ∑ l : Fin 3, ((step x).2 l) ^ 2 :=
      Finset.sum_congr rfl fun l _ ↦ by
        simp only [coe_orthMod0MinusProj, orthMod0MinusProjFun, fc, finCongr_apply,
          Fin.val_cast, Fin.val_castAdd]
        rw [ite_eq_right (by omega), dite_eq_left l.2, one_mul]
    have h2 : (∑ i : Fin (3 * t + 1),
        (if (fc (Fin.natAdd 3 i)).1 + 1 = 3 * (t + 1) + 1 then (-1 : ZMod 3) else 1) *
          (orthMod0MinusProj (t + 1) x (fc (Fin.natAdd 3 i))) ^ 2) =
        ∑ i : Fin (3 * t + 1),
          (if i.1 + 1 = 3 * t + 1 then (-1 : ZMod 3) else 1) *
            (orthMod0MinusProj t (step x).1 i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [coe_orthMod0MinusProj, orthMod0MinusProjFun, fc, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd]
        rw [dite_eq_right (fun h ↦ absurd h (by omega))]
        have hidx : (⟨3 + i.1 - 3, by omega⟩ : Fin (3 * t + 1)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]; split_ifs <;> first | rfl | omega
    rw [h1, h2, neg_add, ← orthFormPlusF3_apply 3, ← orthFormMinusF3_apply (3 * t + 1),
      ih (step x).1, add_comm]
    exact hadamardStepZeroSumEquiv_quad (3 * t + 2) x

/-- Explicit Hadamard linear equivalence
`GeomOrthF3Mod0MinusQuot t ≃ₗ (Fin (3 * t + 1) → ZMod 3)`. -/
def geomOrthF3Mod0MinusQuotEquiv (t : ℕ) :
    GeomOrthF3Mod0MinusQuot t ≃ₗ[ZMod 3] (Fin (3 * t + 1) → ZMod 3) :=
  quotLinearEquivOfProj _ (orthMod0MinusProj t) (orthMod0MinusSect t)
    (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact orthMod0MinusProj_ones t)
    (orthMod0MinusProj_sect t) (orthMod0MinusSect_proj_sub_mem t)

/-- Induced quadratic form on `GeomOrthF3Mod0MinusQuot t` (`main.tex:301`). -/
noncomputable def geomOrthF3Mod0MinusQuotForm (t : ℕ) :
    QuadraticForm (ZMod 3) (GeomOrthF3Mod0MinusQuot t) :=
  (orthFormMinusF3 (3 * t + 1)).comp (geomOrthF3Mod0MinusQuotEquiv t).toLinearMap

@[simp] theorem geomOrthF3Mod0MinusQuotForm_mk (t : ℕ) (x : zeroSumSubspaceF3 (3 * t + 3)) :
    geomOrthF3Mod0MinusQuotForm t (Submodule.Quotient.mk x) =
      orthFormPlusF3 (3 * t + 3) x.1 :=
  orthMod0MinusProj_quad t x

/-- Explicit isometry
`(geomOrthF3Mod0MinusQuotForm t).IsometryEquiv (orthFormMinusF3 (3 * t + 1))`. -/
noncomputable def isometryEquiv_geomOrthF3Mod0MinusQuot (t : ℕ) :
    (geomOrthF3Mod0MinusQuotForm t).IsometryEquiv (orthFormMinusF3 (3 * t + 1)) where
  toLinearEquiv := geomOrthF3Mod0MinusQuotEquiv t
  map_app' _ := rfl

/-- Permutation homomorphism on `GeomOrthF3Mod0MinusQuot t` (`main.tex:301`). -/
noncomputable def geomOrthF3Mod0MinusQuotHom (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 3)) →*
      TauCeti.QuadraticMap.orthogonalGroup (geomOrthF3Mod0MinusQuotForm t) where
  toFun τ :=
    let L := Submodule.span (ZMod 3) {onesMod0SubF3 t}
    let f := (zeroSumPlusF3PermHom (3 * t + 3) τ).1.toLinearMap
    let fInv := (zeroSumPlusF3PermHom (3 * t + 3) τ⁻¹).1.toLinearMap
    have hfL : Submodule.map f L ≤ L := by
      rw [Submodule.map_span_le]; rintro _ rfl
      have hfix : f (onesMod0SubF3 t) = onesMod0SubF3 t := Subtype.ext rfl
      rw [hfix]; exact Submodule.subset_span (Set.mem_singleton _)
    have hfInvL : Submodule.map fInv L ≤ L := by
      rw [Submodule.map_span_le]; rintro _ rfl
      have hfix : fInv (onesMod0SubF3 t) = onesMod0SubF3 t := Subtype.ext rfl
      rw [hfix]; exact Submodule.subset_span (Set.mem_singleton _)
    ⟨{ toLinearMap := Submodule.mapQ L L f (Submodule.map_le_iff_le_comap.mp hfL)
       invFun := Submodule.mapQ L L fInv (Submodule.map_le_iff_le_comap.mp hfInvL)
       left_inv := fun q ↦ Submodule.Quotient.induction_on L q fun x ↦
         congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
           simp [f, fInv]))
       right_inv := fun q ↦ Submodule.Quotient.induction_on L q fun x ↦
         congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
           simp [f, fInv])) },
     TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun q ↦
       Submodule.Quotient.induction_on L q fun x ↦ by
         simp only [LinearEquiv.coe_mk, Submodule.mapQ_apply, geomOrthF3Mod0MinusQuotForm_mk]
         exact TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup
           (zeroSumPlusF3PermHom (3 * t + 3) τ).2 x⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        simp)))
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i ↦ by
        simp [mul_apply_eq_comp])))

lemma geomOrthF3Mod0MinusQuotHom_swap (t : ℕ) {i j : Fin (3 * t + 3)} (hij : i ≠ j) :
    ∃ (v : GeomOrthF3Mod0MinusQuot t) (hv : geomOrthF3Mod0MinusQuotForm t v = 1),
      geomOrthF3Mod0MinusQuotHom t (Equiv.swap i j) =
        orthReflectionF3 (geomOrthF3Mod0MinusQuotForm t) (π := 1) v hv := by
  let v : GeomOrthF3Mod0MinusQuot t := Submodule.Quotient.mk (diffZeroSumF3 i j)
  have hv : geomOrthF3Mod0MinusQuotForm t v = 1 := by
    rw [geomOrthF3Mod0MinusQuotForm_mk]
    exact orthFormPlusF3_diffZeroSumF3 hij
  refine ⟨v, hv, Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦ ?_)⟩
  rw [orthReflectionF3_apply]
  have hpol : (geomOrthF3Mod0MinusQuotForm t).polarBilin v (Submodule.Quotient.mk x) =
      ((orthFormPlusF3 (3 * t + 3)).restrict (zeroSumSubspaceF3 (3 * t + 3))).polarBilin
        (diffZeroSumF3 i j) x := by
    rw [polarBilin_apply_apply, QuadraticMap.polar, ← Submodule.Quotient.mk_add,
      geomOrthF3Mod0MinusQuotForm_mk, geomOrthF3Mod0MinusQuotForm_mk,
      geomOrthF3Mod0MinusQuotForm_mk, polarBilin_apply_apply, QuadraticMap.polar]; rfl
  rw [hpol, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
  simp only [geomOrthF3Mod0MinusQuotHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_mk,
    Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap]
  rw [zeroSumPlusF3PermHom_swap (3 * t + 3) hij, orthReflectionF3_apply]

/-- **Subsection 5.3 (`3 ∣ n`, `n = 3 * t + 3 ≥ 6`, `main.tex:301`)**:
homomorphism into `orthReflectionGroupF3 (orthFormMinusF3 (3 * t + 1)) 1`. -/
noncomputable def geomOrthF3Mod0MinusEmbed (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 3)) →* orthReflectionGroupF3 (orthFormMinusF3 (3 * t + 1)) 1 :=
  liftAndTransportOrthF3 (isometryEquiv_geomOrthF3Mod0MinusQuot t)
    (geomOrthF3Mod0MinusQuotHom t) (fun hij ↦ geomOrthF3Mod0MinusQuotHom_swap t hij)

/-- Projectivized Section 5.3 embedding `Equiv.Perm (Fin (3 * t + 3)) →* PO_{3t+1}^{-,+}(3)`
(`main.tex:301`). -/
noncomputable def geomProjOrthF3Mod0MinusEmbed (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 3)) →* projOrthGroupF3 (orthFormMinusF3 (3 * t + 1)) 1 :=
  (QuotientGroup.mk' _).comp (geomOrthF3Mod0MinusEmbed t)

theorem geomProjOrthF3Mod0MinusEmbed_isSwap_mem (t : ℕ) {τ : Equiv.Perm (Fin (3 * t + 3))}
    (hτ : τ.IsSwap) :
    geomProjOrthF3Mod0MinusEmbed t τ ∈ projOrthReflectionSetF3 (orthFormMinusF3 (3 * t + 1)) 1 := by
  rw [projOrthReflectionSetF3_def]
  refine ⟨geomOrthF3Mod0MinusEmbed t τ, ?_, rfl⟩
  dsimp only [geomOrthF3Mod0MinusEmbed]
  exact liftAndTransportOrthF3_isSwap_mem (fun hij ↦ geomOrthF3Mod0MinusQuotHom_swap t hij) hτ

theorem geomProjOrthF3Mod0MinusEmbed_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (geomProjOrthF3Mod0MinusEmbed t) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ ?_
  refine quotient_center_swap_ne_of_swap_ne (by omega) _ ?_
  dsimp only [geomOrthF3Mod0MinusEmbed]
  refine liftAndTransportOrthF3_swap_ne (by omega)
    (fun hij ↦ geomOrthF3Mod0MinusQuotHom_swap t hij) fun heq ↦ ?_
  let i₀ : Fin (3 * t + 3) := ⟨0, by omega⟩
  let i₁ : Fin (3 * t + 3) := ⟨1, by omega⟩
  let i₂ : Fin (3 * t + 3) := ⟨2, by omega⟩
  let i₃ : Fin (3 * t + 3) := ⟨3, by omega⟩
  change geomOrthF3Mod0MinusQuotHom t (Equiv.swap i₀ i₁) =
    geomOrthF3Mod0MinusQuotHom t (Equiv.swap i₀ i₂) at heq
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp only [i₀, i₁]; omega)
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₀, i₂]; omega)
  have h03 : i₀ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₀, i₃]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have h13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₁, i₃]; omega)
  have h23 : i₂ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₂, i₃]; omega)
  let q_test : GeomOrthF3Mod0MinusQuot t := Submodule.Quotient.mk (diffZeroSumF3 i₀ i₃)
  have hq := congrArg (fun g : TauCeti.QuadraticMap.orthogonalGroup _ ↦ g.1 q_test) heq
  simp only [q_test, geomOrthF3Mod0MinusQuotHom, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearEquiv.coe_mk, Submodule.mapQ_apply] at hq
  rw [Submodule.Quotient.eq, Submodule.mem_span_singleton] at hq
  obtain ⟨c, hc⟩ := hq
  have hc0 := congrFun (congrArg Subtype.val hc) i₀
  have hc1 := congrFun (congrArg Subtype.val hc) i₁
  simp only [LinearEquiv.coe_toLinearMap, zeroSumPlusF3PermHom_apply, Equiv.swap_inv,
    Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    onesMod0SubF3, mul_one, diffZeroSumF3_apply] at hc0 hc1
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at hc0
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm h12] at hc1
  simp only [Pi.single_apply, h01.symm, h13, h02.symm, h23, h03, ↓reduceIte,
    sub_zero] at hc0 hc1
  rw [hc0] at hc1
  simp at hc1

theorem geomOrthF3Mod0MinusEmbed_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (geomOrthF3Mod0MinusEmbed t) :=
  Function.Injective.of_comp (f := QuotientGroup.mk' _) (geomProjOrthF3Mod0MinusEmbed_injective ht)

/-- Hyperplane `W' = ker ((orthFormMinusF3 (3 * t + 4)).polarBilin · (w_1 + ... + w_{3t+3}))`
(`main.tex:274, 287–300`, `n = 3 * t + 3 ≡ 0 [MOD 3]`). -/
def geomOrthF3Mod0PlusSubspace (t : ℕ) : Submodule (ZMod 3) (Fin (3 * t + 4) → ZMod 3) :=
  LinearMap.ker ((orthFormMinusF3 (3 * t + 4)).polarBilin.flip
    (snocF3 (fun _ : Fin (3 * t + 3) ↦ 1) 0))

@[simp] theorem mem_geomOrthF3Mod0PlusSubspace_iff {t : ℕ} (x : Fin (3 * t + 4) → ZMod 3) :
    x ∈ geomOrthF3Mod0PlusSubspace t ↔ ∑ i : Fin (3 * t + 3), x i.castSucc = 0 := by
  rw [geomOrthF3Mod0PlusSubspace, LinearMap.mem_ker, LinearMap.flip_apply,
    orthFormMinusF3_polarBilin_apply, Fin.sum_univ_castSucc]
  have hlast : snocF3 (fun _ : Fin (3 * t + 3) ↦ 1) 0 (Fin.last (3 * t + 3)) = 0 := by
    dsimp only [snocF3]; rw [Fin.snoc_last (α := fun _ ↦ ZMod 3)]
  have hpref : (∑ i : Fin (3 * t + 3),
      (if i.castSucc.1 + 1 = 3 * t + 4 then (-1 : ZMod 3) else 1) * x i.castSucc *
        snocF3 (fun _ : Fin (3 * t + 3) ↦ 1) 0 i.castSucc) =
      ∑ i : Fin (3 * t + 3), x i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul]
      dsimp only [snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3), mul_one]
  rw [hpref, hlast, mul_zero, add_zero]

/-- Radical generator `v = w_1 + ... + w_{3t+3}` inside `geomOrthF3Mod0PlusSubspace t`. -/
def onesMod0PlusSubF3 (t : ℕ) : geomOrthF3Mod0PlusSubspace t :=
  ⟨snocF3 (fun _ : Fin (3 * t + 3) ↦ 1) 0, by
    rw [mem_geomOrthF3Mod0PlusSubspace_iff]
    have hpref : (∑ i : Fin (3 * t + 3),
        snocF3 (fun _ : Fin (3 * t + 3) ↦ 1) 0 i.castSucc) =
        ∑ _ : Fin (3 * t + 3), (1 : ZMod 3) :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
    rw [hpref, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      show 3 * t + 3 = 3 * (t + 1) by omega, Nat.cast_mul, Nat.cast_ofNat, zmod3_zero_mod0,
      zero_mul]⟩

/-- Quotient orthogonal space `V = W' ⧸ ⟨w_1 + ... + w_{3t+3}⟩` (`main.tex:274, 287–300`,
`n = 3 * t + 3`, `dim = n - 1 = 3 * t + 2`). -/
abbrev GeomOrthF3Mod0PlusQuot (t : ℕ) : Type :=
  geomOrthF3Mod0PlusSubspace t ⧸ Submodule.span (ZMod 3) {onesMod0PlusSubF3 t}

/-- Involutory coordinate rotation on indices `(3 * t, 3 * t + 1)` of `Fin (3 * t + 2) → ZMod 3`. -/
def lastPairRotF3 (t : ℕ) : (Fin (3 * t + 2) → ZMod 3) ≃ₗ[ZMod 3] (Fin (3 * t + 2) → ZMod 3) where
  toFun x i :=
    let a : Fin (3 * t + 2) := ⟨3 * t, by omega⟩
    let b : Fin (3 * t + 2) := ⟨3 * t + 1, by omega⟩
    if i = a then x a + x b else if i = b then x a - x b else x i
  invFun x i :=
    let a : Fin (3 * t + 2) := ⟨3 * t, by omega⟩
    let b : Fin (3 * t + 2) := ⟨3 * t + 1, by omega⟩
    if i = a then -(x a + x b) else if i = b then -(x a - x b) else x i
  left_inv x := funext fun i ↦ by
    let a : Fin (3 * t + 2) := ⟨3 * t, by omega⟩
    let b : Fin (3 * t + 2) := ⟨3 * t + 1, by omega⟩
    have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp only [a, b]; omega)
    dsimp only
    by_cases hi : i = a
    · subst hi
      dsimp only [a, b] at hab ⊢
      simp only [↓reduceIte, ite_eq_right hab.symm]
      linear_combination -x ⟨3 * t, by omega⟩ * zmod3_zero_mod0
    · by_cases hj : i = b
      · subst hj
        dsimp only [a, b] at hab ⊢
        simp only [ite_eq_right hab.symm, ↓reduceIte]
        linear_combination -x ⟨3 * t + 1, by omega⟩ * zmod3_zero_mod0
      · dsimp only [a, b] at hi hj
        simp only [hi, hj, ↓reduceIte]
  right_inv x := funext fun i ↦ by
    let a : Fin (3 * t + 2) := ⟨3 * t, by omega⟩
    let b : Fin (3 * t + 2) := ⟨3 * t + 1, by omega⟩
    have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp only [a, b]; omega)
    dsimp only
    by_cases hi : i = a
    · subst hi
      dsimp only [a, b] at hab ⊢
      simp only [↓reduceIte, ite_eq_right hab.symm]
      linear_combination -x ⟨3 * t, by omega⟩ * zmod3_zero_mod0
    · by_cases hj : i = b
      · subst hj
        dsimp only [a, b] at hab ⊢
        simp only [ite_eq_right hab.symm, ↓reduceIte]
        linear_combination -x ⟨3 * t + 1, by omega⟩ * zmod3_zero_mod0
      · dsimp only [a, b] at hi hj
        simp only [hi, hj, ↓reduceIte]
  map_add' x y := funext fun i ↦ by dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := funext fun i ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Projection `geomOrthF3Mod0PlusSubspace t →ₗ (Fin (3 * t + 2) → ZMod 3)` via `lastPairRotF3`. -/
@[expose] def orthMod0PlusProj (t : ℕ) :
    geomOrthF3Mod0PlusSubspace t →ₗ[ZMod 3] (Fin (3 * t + 2) → ZMod 3) where
  toFun x :=
    let xInit : zeroSumSubspaceF3 (3 * t + 3) := ⟨fun i ↦ x.1 i.castSucc,
      (mem_geomOrthF3Mod0PlusSubspace_iff x.1).mp x.2⟩
    lastPairRotF3 t (snocF3 (orthMod0MinusProj t xInit) (x.1 (Fin.last (3 * t + 3))))
  map_add' x y := by
    dsimp only; rw [← map_add]; congr 1; ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [snocF3, Fin.snoc_last (α := fun _ ↦ ZMod 3)]
    · simp only [snocF3, Fin.snoc_castSucc (α := fun _ ↦ ZMod 3), Pi.add_apply]
      rw [← Pi.add_apply, ← map_add]; rfl
  map_smul' c x := by
    dsimp only [RingHom.id_apply]; rw [← LinearEquiv.map_smul]; congr 1; ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [snocF3, Fin.snoc_last (α := fun _ ↦ ZMod 3)]
    · simp only [snocF3, Fin.snoc_castSucc (α := fun _ ↦ ZMod 3), Pi.smul_apply]
      rw [← Pi.smul_apply, ← LinearMap.map_smul]; rfl

/-- Section `(Fin (3 * t + 2) → ZMod 3) →ₗ geomOrthF3Mod0PlusSubspace t` via
`lastPairRotF3.symm`. -/
def orthMod0PlusSect (t : ℕ) :
    (Fin (3 * t + 2) → ZMod 3) →ₗ[ZMod 3] geomOrthF3Mod0PlusSubspace t where
  toFun u :=
    let w := (lastPairRotF3 t).symm u
    let z := orthMod0MinusSect t (fun i ↦ w i.castSucc)
    ⟨snocF3 z.1 (w (Fin.last (3 * t + 1))), by
      rw [mem_geomOrthF3Mod0PlusSubspace_iff]
      have hpref : (∑ i : Fin (3 * t + 3),
          snocF3 z.1 (w (Fin.last (3 * t + 1))) i.castSucc) = ∑ i : Fin (3 * t + 3), z.1 i :=
        Finset.sum_congr rfl fun i _ ↦ by
          dsimp only [snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
      rw [hpref]; exact (mem_zeroSumSubspaceF3_iff z.1).mp z.2⟩
  map_add' u v := Subtype.ext (funext fun k ↦ by
    simp only [Submodule.coe_add, Pi.add_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [snocF3, Fin.snoc_last (α := fun _ ↦ ZMod 3), map_add]
    · simp only [snocF3, Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
      have h1 : (fun j : Fin (3 * t + 1) ↦ ((lastPairRotF3 t).symm (u + v)) j.castSucc) =
          (fun j ↦ ((lastPairRotF3 t).symm u) j.castSucc) +
            (fun j ↦ ((lastPairRotF3 t).symm v) j.castSucc) := by
        ext j; simp [map_add]
      rw [h1, map_add]; rfl)
  map_smul' c u := Subtype.ext (funext fun k ↦ by
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [snocF3, Fin.snoc_last (α := fun _ ↦ ZMod 3)]
    · simp only [snocF3, Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
      have h1 : (fun j : Fin (3 * t + 1) ↦ ((lastPairRotF3 t).symm (c • u)) j.castSucc) =
          c • (fun j ↦ ((lastPairRotF3 t).symm u) j.castSucc) := by
        ext j; simp
      rw [h1, LinearMap.map_smul]; rfl)

lemma orthMod0PlusProj_apply (t : ℕ) (x : geomOrthF3Mod0PlusSubspace t) :
    orthMod0PlusProj t x = lastPairRotF3 t (snocF3 (orthMod0MinusProj t
      ⟨fun i ↦ x.1 i.castSucc, (mem_geomOrthF3Mod0PlusSubspace_iff x.1).mp x.2⟩)
      (x.1 (Fin.last (3 * t + 3)))) := rfl

lemma orthMod0PlusSect_coe_castSucc (t : ℕ) (u : Fin (3 * t + 2) → ZMod 3)
    (i : Fin (3 * t + 3)) :
    (orthMod0PlusSect t u).1 i.castSucc =
      (orthMod0MinusSect t (fun j ↦ ((lastPairRotF3 t).symm u) j.castSucc)).1 i := by
  dsimp only [orthMod0PlusSect, LinearMap.coe_mk, AddHom.coe_mk, snocF3]
  rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]

lemma orthMod0PlusSect_coe_last (t : ℕ) (u : Fin (3 * t + 2) → ZMod 3) :
    (orthMod0PlusSect t u).1 (Fin.last (3 * t + 3)) =
      ((lastPairRotF3 t).symm u) (Fin.last (3 * t + 1)) := by
  dsimp only [orthMod0PlusSect, LinearMap.coe_mk, AddHom.coe_mk, snocF3]
  rw [Fin.snoc_last (α := fun _ ↦ ZMod 3)]

/-- Canonical linear equivalence `GeomOrthF3Mod0PlusQuot t ≃ₗ (Fin (3 * t + 2) → ZMod 3)`. -/
def geomOrthF3Mod0PlusQuotEquiv (t : ℕ) :
    GeomOrthF3Mod0PlusQuot t ≃ₗ[ZMod 3] (Fin (3 * t + 2) → ZMod 3) :=
  quotLinearEquivOfProj _ (orthMod0PlusProj t) (orthMod0PlusSect t)
    (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, orthMod0PlusProj_apply]
      have hinit : (⟨fun i ↦ (onesMod0PlusSubF3 t).1 i.castSucc,
          (mem_geomOrthF3Mod0PlusSubspace_iff (onesMod0PlusSubF3 t).1).mp
            (onesMod0PlusSubF3 t).2⟩ :
          zeroSumSubspaceF3 (3 * t + 3)) = onesMod0SubF3 t := by
        ext i; dsimp only [onesMod0PlusSubF3, snocF3]
        rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]; rfl
      have hlast : (onesMod0PlusSubF3 t).1 (Fin.last (3 * t + 3)) = 0 := by
        dsimp only [onesMod0PlusSubF3, snocF3]
        rw [Fin.snoc_last (α := fun _ ↦ ZMod 3)]
      rw [hinit, orthMod0MinusProj_ones t, hlast]
      have hsnoc0 : snocF3 (0 : Fin (3 * t + 1) → ZMod 3) 0 = 0 := by
        ext j
        refine Fin.lastCases (by simp [snocF3, Fin.snoc_last (α := fun _ ↦ ZMod 3)])
          (fun _ ↦ by simp [snocF3, Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]) j
      rw [hsnoc0, map_zero])
    (fun u ↦ by
      rw [orthMod0PlusProj_apply, orthMod0PlusSect_coe_last]
      let rot := lastPairRotF3 t
      have hinit : (⟨fun i ↦ (orthMod0PlusSect t u).1 i.castSucc,
          (mem_geomOrthF3Mod0PlusSubspace_iff (orthMod0PlusSect t u).1).mp
            (orthMod0PlusSect t u).2⟩ : zeroSumSubspaceF3 (3 * t + 3)) =
          orthMod0MinusSect t (fun j ↦ (rot.symm u) j.castSucc) :=
        Subtype.ext (funext (orthMod0PlusSect_coe_castSucc t u))
      rw [hinit, orthMod0MinusProj_sect]
      have hsnoc : snocF3 (fun j : Fin (3 * t + 1) ↦ (rot.symm u) j.castSucc)
          ((rot.symm u) (Fin.last (3 * t + 1))) = rot.symm u := Fin.snoc_init_self _
      rw [hsnoc]; exact rot.apply_symm_apply u)
    (fun x ↦ by
      rw [Submodule.mem_span_singleton]
      let xInit : zeroSumSubspaceF3 (3 * t + 3) := ⟨fun i ↦ x.1 i.castSucc,
        (mem_geomOrthF3Mod0PlusSubspace_iff x.1).mp x.2⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (orthMod0MinusSect_proj_sub_mem t xInit)
      refine ⟨c, Subtype.ext (funext fun k ↦ ?_)⟩
      simp only [Submodule.coe_smul, Submodule.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [orthMod0PlusSect_coe_last, orthMod0PlusProj_apply, LinearEquiv.symm_apply_apply]
        dsimp only [onesMod0PlusSubF3, snocF3]
        rw [Fin.snoc_last (α := fun _ ↦ ZMod 3), Fin.snoc_last (α := fun _ ↦ ZMod 3),
          mul_zero, sub_self]
      · rw [orthMod0PlusSect_coe_castSucc, orthMod0PlusProj_apply, LinearEquiv.symm_apply_apply]
        have hinit_snoc : (fun j : Fin (3 * t + 1) ↦
            snocF3 (orthMod0MinusProj t xInit) (x.1 (Fin.last (3 * t + 3))) j.castSucc) =
            orthMod0MinusProj t xInit := by
          ext j; dsimp only [snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
        rw [hinit_snoc]
        dsimp only [onesMod0PlusSubF3, snocF3]
        rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3), mul_one]
        have hi := congrFun (congrArg Subtype.val hc) i
        simpa [onesMod0SubF3, xInit] using hi)

/-- Induced quadratic form on `GeomOrthF3Mod0PlusQuot t` (`main.tex:274, 287–300`). -/
noncomputable def geomOrthF3Mod0PlusQuotForm (t : ℕ) :
    QuadraticForm (ZMod 3) (GeomOrthF3Mod0PlusQuot t) :=
  (orthFormPlusF3 (3 * t + 2)).comp (geomOrthF3Mod0PlusQuotEquiv t).toLinearMap

@[simp] theorem geomOrthF3Mod0PlusQuotForm_mk (t : ℕ) (x : geomOrthF3Mod0PlusSubspace t) :
    geomOrthF3Mod0PlusQuotForm t (Submodule.Quotient.mk x) =
      orthFormMinusF3 (3 * t + 4) x.1 := by
  change orthFormPlusF3 (3 * t + 2) (orthMod0PlusProj t x) = _
  rw [orthMod0PlusProj_apply]
  let xInit : zeroSumSubspaceF3 (3 * t + 3) := ⟨fun i ↦ x.1 i.castSucc,
    (mem_geomOrthF3Mod0PlusSubspace_iff x.1).mp x.2⟩
  set w := snocF3 (orthMod0MinusProj t xInit) (x.1 (Fin.last (3 * t + 3)))
  let a : Fin (3 * t + 2) := ⟨3 * t, by omega⟩
  let b : Fin (3 * t + 2) := ⟨3 * t + 1, by omega⟩
  have hab : a ≠ b := Fin.ne_of_val_ne (by dsimp only [a, b]; omega)
  have hrot : orthFormPlusF3 (3 * t + 2) (lastPairRotF3 t w) =
      orthFormMinusF3 (3 * t + 1) (orthMod0MinusProj t xInit) +
        (x.1 (Fin.last (3 * t + 3))) ^ 2 := by
    rw [orthFormPlusF3_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    conv_rhs => rw [orthFormMinusF3_apply, Fin.sum_univ_castSucc]
    have hpref1 : (∑ i : Fin (3 * t),
        (lastPairRotF3 t w i.castSucc.castSucc) ^ 2) =
        ∑ i : Fin (3 * t), (w i.castSucc.castSucc) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hia : i.castSucc.castSucc ≠ a :=
          Fin.ne_of_val_ne (by dsimp only [a, Fin.val_castSucc]; omega)
        have hib : i.castSucc.castSucc ≠ b :=
          Fin.ne_of_val_ne (by dsimp only [b, Fin.val_castSucc]; omega)
        dsimp only [lastPairRotF3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        rw [ite_eq_right hia, ite_eq_right hib]
    have hpref2 : (∑ i : Fin (3 * t),
        (if i.castSucc.1 + 1 = 3 * t + 1 then (-1 : ZMod 3) else 1) *
          (orthMod0MinusProj t xInit i.castSucc) ^ 2) =
        ∑ i : Fin (3 * t), (w i.castSucc.castSucc) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul]
        dsimp only [w, snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
    have hra : lastPairRotF3 t w (Fin.last (3 * t)).castSucc = w a + w b := by
      have heq : (Fin.last (3 * t)).castSucc = a := Fin.ext rfl
      rw [heq]; dsimp only [lastPairRotF3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ite_eq_left rfl]
    have hrb : lastPairRotF3 t w (Fin.last (3 * t + 1)) = w a - w b := by
      have heq : Fin.last (3 * t + 1) = b := Fin.ext rfl
      rw [heq]; dsimp only [lastPairRotF3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ite_eq_right hab.symm, ite_eq_left rfl]
    have hwa : w a = orthMod0MinusProj t xInit (Fin.last (3 * t)) := by
      change snocF3 _ _ (Fin.last (3 * t)).castSucc = _
      dsimp only [snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
    have hwb : w b = x.1 (Fin.last (3 * t + 3)) := by
      change snocF3 _ _ (Fin.last (3 * t + 1)) = _
      dsimp only [snocF3]; rw [Fin.snoc_last (α := fun _ ↦ ZMod 3)]
    rw [hpref1, hpref2, hra, hrb, hwa, hwb]
    simp only [Fin.val_last, ↓reduceIte, neg_mul, one_mul]
    linear_combination
      -((orthMod0MinusProj t xInit (Fin.last (3 * t))) ^ 2 +
        (x.1 (Fin.last (3 * t + 3))) ^ 2) * zmod3_zero_mod0
  rw [hrot, orthMod0MinusProj_quad, orthFormPlusF3_apply]
  conv_rhs => rw [orthFormMinusF3_apply, Fin.sum_univ_castSucc]
  have hpref3 : (∑ i : Fin (3 * t + 3),
      (if i.castSucc.1 + 1 = 3 * t + 4 then (-1 : ZMod 3) else 1) * x.1 i.castSucc ^ 2) =
      ∑ i : Fin (3 * t + 3), x.1 i.castSucc ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul]
  rw [hpref3]; simp only [Fin.val_last, ↓reduceIte, neg_mul, one_mul]; ring

/-- Explicit isometry between `geomOrthF3Mod0PlusQuotForm t` and `orthFormPlusF3 (3 * t + 2)`. -/
noncomputable def isometryEquiv_geomOrthF3Mod0PlusQuot (t : ℕ) :
    (geomOrthF3Mod0PlusQuotForm t).IsometryEquiv (orthFormPlusF3 (3 * t + 2)) where
  toLinearEquiv := geomOrthF3Mod0PlusQuotEquiv t
  map_app' _ := rfl

/-- Extend `σ : Equiv.Perm (Fin m)` to `Equiv.Perm (Fin (m + 1))` fixing `Fin.last m`. -/
def extPermLastFixed {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun i ↦ (σ⁻¹ i).castSucc)
  left_inv k := Fin.lastCases (by simp) (fun i ↦ by simp) k
  right_inv k := Fin.lastCases (by simp) (fun i ↦ by simp) k

@[simp] lemma extPermLastFixed_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    extPermLastFixed σ i.castSucc = (σ i).castSucc := by
  simp [extPermLastFixed]

@[simp] lemma extPermLastFixed_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    extPermLastFixed σ (Fin.last m) = Fin.last m := by
  simp [extPermLastFixed]

@[simp] lemma extPermLastFixed_inv {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (extPermLastFixed σ)⁻¹ = extPermLastFixed σ⁻¹ := by
  ext k; exact Fin.lastCases (by simp [Equiv.Perm.inv_def, extPermLastFixed])
    (fun i ↦ by simp [Equiv.Perm.inv_def, extPermLastFixed]) k

@[simp] lemma extPermLastFixed_one (m : ℕ) :
    extPermLastFixed (1 : Equiv.Perm (Fin m)) = 1 := by
  ext k; exact Fin.lastCases (by simp) (fun i ↦ by simp) k

@[simp] lemma extPermLastFixed_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    extPermLastFixed (σ * τ) = extPermLastFixed σ * extPermLastFixed τ := by
  ext k; exact Fin.lastCases (by simp) (fun i ↦ by simp) k

/-- Action of `Equiv.Perm (Fin (3 * t + 3))` on `GeomOrthF3Mod0PlusQuot t` (`main.tex:274, 300`). -/
noncomputable def geomOrthF3Mod0PlusQuotHom (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 3)) →*
      TauCeti.QuadraticMap.orthogonalGroup (geomOrthF3Mod0PlusQuotForm t) where
  toFun τ :=
    let L := Submodule.span (ZMod 3) {onesMod0PlusSubF3 t}
    let f : geomOrthF3Mod0PlusSubspace t →ₗ[ZMod 3] geomOrthF3Mod0PlusSubspace t :=
      { toFun := fun x ↦ ⟨permCoordEquiv (ZMod 3) (3 * t + 4) (extPermLastFixed τ) x.1, by
          rw [mem_geomOrthF3Mod0PlusSubspace_iff]
          have h1 : (∑ i : Fin (3 * t + 3),
              permCoordEquiv (ZMod 3) (3 * t + 4) (extPermLastFixed τ) x.1 i.castSucc) =
              ∑ i : Fin (3 * t + 3), x.1 ((τ⁻¹ i).castSucc) :=
            Finset.sum_congr rfl fun i _ ↦ by simp
          rw [h1, Equiv.sum_comp τ⁻¹ (fun i ↦ x.1 i.castSucc)]
          exact (mem_geomOrthF3Mod0PlusSubspace_iff x.1).mp x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    let fInv : geomOrthF3Mod0PlusSubspace t →ₗ[ZMod 3] geomOrthF3Mod0PlusSubspace t :=
      { toFun := fun x ↦ ⟨permCoordEquiv (ZMod 3) (3 * t + 4) (extPermLastFixed τ⁻¹) x.1, by
          rw [mem_geomOrthF3Mod0PlusSubspace_iff]
          have h1 : (∑ i : Fin (3 * t + 3),
              permCoordEquiv (ZMod 3) (3 * t + 4) (extPermLastFixed τ⁻¹) x.1 i.castSucc) =
              ∑ i : Fin (3 * t + 3), x.1 ((τ i).castSucc) :=
            Finset.sum_congr rfl fun i _ ↦ by simp
          rw [h1, Equiv.sum_comp τ (fun i ↦ x.1 i.castSucc)]
          exact (mem_geomOrthF3Mod0PlusSubspace_iff x.1).mp x.2⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun _ _ ↦ Subtype.ext rfl }
    have hfL : Submodule.map f L ≤ L := by
      rw [Submodule.map_span_le]; rintro _ rfl
      have hfix : f (onesMod0PlusSubF3 t) = onesMod0PlusSubF3 t := Subtype.ext (funext fun k ↦
        Fin.lastCases
          (by simp [f, onesMod0PlusSubF3, snocF3, Fin.snoc_last (α := fun _ ↦ ZMod 3)])
          (fun i ↦ by simp [f, onesMod0PlusSubF3, snocF3,
            Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]) k)
      rw [hfix]; exact Submodule.subset_span (Set.mem_singleton _)
    have hfInvL : Submodule.map fInv L ≤ L := by
      rw [Submodule.map_span_le]; rintro _ rfl
      have hfix : fInv (onesMod0PlusSubF3 t) = onesMod0PlusSubF3 t := Subtype.ext (funext fun k ↦
        Fin.lastCases
          (by simp [fInv, onesMod0PlusSubF3, snocF3, Fin.snoc_last (α := fun _ ↦ ZMod 3)])
          (fun i ↦ by simp [fInv, onesMod0PlusSubF3, snocF3,
            Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]) k)
      rw [hfix]; exact Submodule.subset_span (Set.mem_singleton _)
    ⟨{ toLinearMap := Submodule.mapQ L L f (Submodule.map_le_iff_le_comap.mp hfL)
       invFun := Submodule.mapQ L L fInv (Submodule.map_le_iff_le_comap.mp hfInvL)
       left_inv := fun q ↦ Submodule.Quotient.induction_on L q fun x ↦
         congrArg Submodule.Quotient.mk (Subtype.ext (funext fun k ↦
           Fin.lastCases (by simp [f, fInv]) (fun i ↦ by simp [f, fInv]) k))
       right_inv := fun q ↦ Submodule.Quotient.induction_on L q fun x ↦
         congrArg Submodule.Quotient.mk (Subtype.ext (funext fun k ↦
           Fin.lastCases (by simp [f, fInv]) (fun i ↦ by simp [f, fInv]) k)) },
     TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun q ↦
       Submodule.Quotient.induction_on L q fun x ↦ by
         simp only [LinearEquiv.coe_mk, Submodule.mapQ_apply, geomOrthF3Mod0PlusQuotForm_mk]
         rw [orthFormMinusF3_apply, orthFormMinusF3_apply]
         conv_lhs => rw [Fin.sum_univ_castSucc]
         conv_rhs => rw [Fin.sum_univ_castSucc]
         have h1 : (∑ i : Fin (3 * t + 3),
             (if i.castSucc.1 + 1 = 3 * t + 4 then (-1 : ZMod 3) else 1) * (f x).1 i.castSucc ^ 2) =
             ∑ i : Fin (3 * t + 3), x.1 ((τ⁻¹ i).castSucc) ^ 2 :=
           Finset.sum_congr rfl fun i _ ↦ by
             rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul]
             simp [f]
         have h2 : (∑ i : Fin (3 * t + 3),
             (if i.castSucc.1 + 1 = 3 * t + 4 then (-1 : ZMod 3) else 1) * x.1 i.castSucc ^ 2) =
             ∑ i : Fin (3 * t + 3), x.1 i.castSucc ^ 2 :=
           Finset.sum_congr rfl fun i _ ↦ by
             rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul]
         have hlast : (f x).1 (Fin.last (3 * t + 3)) = x.1 (Fin.last (3 * t + 3)) := by
           simp [f]
         rw [h1, h2, hlast, Equiv.sum_comp τ⁻¹ (fun i ↦ x.1 i.castSucc ^ 2)]⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun k ↦ by simp)))
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun k ↦ by simp)))

lemma geomOrthF3Mod0PlusQuotHom_swap (t : ℕ) {i j : Fin (3 * t + 3)} (hij : i ≠ j) :
    ∃ (v : GeomOrthF3Mod0PlusQuot t) (hv : geomOrthF3Mod0PlusQuotForm t v = 1),
      geomOrthF3Mod0PlusQuotHom t (Equiv.swap i j) =
        orthReflectionF3 (geomOrthF3Mod0PlusQuotForm t) (π := 1) v hv := by
  let vSub : geomOrthF3Mod0PlusSubspace t :=
    ⟨snocF3 (diffZeroSumF3 i j).1 0, by
      rw [mem_geomOrthF3Mod0PlusSubspace_iff]
      have hpref : (∑ k : Fin (3 * t + 3),
          snocF3 (diffZeroSumF3 i j).1 0 k.castSucc) =
          ∑ k : Fin (3 * t + 3), (diffZeroSumF3 i j).1 k :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
      rw [hpref]; exact (mem_zeroSumSubspaceF3_iff _).mp (diffZeroSumF3 i j).2⟩
  let v : GeomOrthF3Mod0PlusQuot t := Submodule.Quotient.mk vSub
  have hv : geomOrthF3Mod0PlusQuotForm t v = 1 := by
    rw [geomOrthF3Mod0PlusQuotForm_mk, orthFormMinusF3_apply, Fin.sum_univ_castSucc]
    have hpref : (∑ k : Fin (3 * t + 3),
        (if k.castSucc.1 + 1 = 3 * t + 4 then (-1 : ZMod 3) else 1) * vSub.1 k.castSucc ^ 2) =
        ∑ k : Fin (3 * t + 3), (diffZeroSumF3 i j).1 k ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul]
        dsimp only [vSub, snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
    have hlast : vSub.1 (Fin.last (3 * t + 3)) = 0 := by
      dsimp only [vSub, snocF3]; rw [Fin.snoc_last (α := fun _ ↦ ZMod 3)]
    rw [hpref, hlast, _root_.sq, mul_zero, mul_zero, add_zero,
      ← orthFormPlusF3_apply (3 * t + 3)]
    exact orthFormPlusF3_diffZeroSumF3 hij
  refine ⟨v, hv, Subtype.ext (LinearEquiv.ext fun q ↦
    Submodule.Quotient.induction_on _ q fun x ↦ ?_)⟩
  rw [orthReflectionF3_apply]
  have hpol : (geomOrthF3Mod0PlusQuotForm t).polarBilin v (Submodule.Quotient.mk x) =
      x.1 i.castSucc - x.1 j.castSucc := by
    rw [polarBilin_apply_apply, QuadraticMap.polar, ← Submodule.Quotient.mk_add,
      geomOrthF3Mod0PlusQuotForm_mk, geomOrthF3Mod0PlusQuotForm_mk,
      geomOrthF3Mod0PlusQuotForm_mk,
      show orthFormMinusF3 (3 * t + 4) (vSub + x).1 - orthFormMinusF3 (3 * t + 4) vSub.1 -
        orthFormMinusF3 (3 * t + 4) x.1 = (orthFormMinusF3 (3 * t + 4)).polarBilin vSub.1 x.1
        from rfl,
      orthFormMinusF3_polarBilin_apply, Fin.sum_univ_castSucc]
    have hlast : vSub.1 (Fin.last (3 * t + 3)) = 0 := by
      dsimp only [vSub, snocF3]; rw [Fin.snoc_last (α := fun _ ↦ ZMod 3)]
    have hpref : (∑ k : Fin (3 * t + 3),
        (if k.castSucc.1 + 1 = 3 * t + 4 then (-1 : ZMod 3) else 1) * vSub.1 k.castSucc *
          x.1 k.castSucc) = ∑ k : Fin (3 * t + 3), (diffZeroSumF3 i j).1 k * x.1 k.castSucc :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ite_eq_right (by dsimp only [Fin.val_castSucc]; omega), one_mul]
        dsimp only [vSub, snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
    rw [hpref, hlast, mul_zero, zero_mul, add_zero]
    simp only [diffZeroSumF3_apply]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1 <;> [rw [Finset.sum_eq_single i]; rw [Finset.sum_eq_single j]] <;>
      simp (config := { contextual := true })
  rw [hpol, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
  simp only [geomOrthF3Mod0PlusQuotHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_mk,
    Submodule.mapQ_apply]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun k ↦ ?_))
  refine Fin.lastCases ?_ (fun m ↦ ?_) k
  · simp [vSub, snocF3, Fin.snoc_last (α := fun _ ↦ ZMod 3)]
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply, extPermLastFixed_inv,
      extPermLastFixed_castSucc, Equiv.swap_inv, Units.val_one, one_mul, Submodule.coe_sub,
      Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vSub, snocF3,
      Fin.snoc_castSucc (α := fun _ ↦ ZMod 3), diffZeroSumF3_apply]
    by_cases hmi : m = i
    · subst m; simp [hij]
    · by_cases hmj : m = j
      · subst m
        simp only [Equiv.swap_apply_right, Pi.single_apply, ite_eq_right hij.symm, ↓reduceIte]
        ring
      · simp [Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj]

/-- **Subsection 5.3 (`n ≡ 0 [MOD 3]`, `n = 3 * t + 3 ≥ 6`, `main.tex:274, 287–300`)**:
homomorphism into `orthReflectionGroupF3 (orthFormPlusF3 (3 * t + 2)) 1`. -/
noncomputable def geomOrthF3Mod0PlusEmbed (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 3)) →* orthReflectionGroupF3 (orthFormPlusF3 (3 * t + 2)) 1 :=
  liftAndTransportOrthF3 (isometryEquiv_geomOrthF3Mod0PlusQuot t)
    (geomOrthF3Mod0PlusQuotHom t) (fun hij ↦ geomOrthF3Mod0PlusQuotHom_swap t hij)

/-- Projectivized Section 5.3 embedding `Equiv.Perm (Fin (3 * t + 3)) →* PO_{3t+2}^{+,+}(3)`
(`main.tex:300`). -/
noncomputable def geomProjOrthF3Mod0PlusEmbed (t : ℕ) :
    Equiv.Perm (Fin (3 * t + 3)) →* projOrthGroupF3 (orthFormPlusF3 (3 * t + 2)) 1 :=
  (QuotientGroup.mk' _).comp (geomOrthF3Mod0PlusEmbed t)

theorem geomProjOrthF3Mod0PlusEmbed_isSwap_mem (t : ℕ) {τ : Equiv.Perm (Fin (3 * t + 3))}
    (hτ : τ.IsSwap) :
    geomProjOrthF3Mod0PlusEmbed t τ ∈ projOrthReflectionSetF3 (orthFormPlusF3 (3 * t + 2)) 1 := by
  rw [projOrthReflectionSetF3_def]
  refine ⟨geomOrthF3Mod0PlusEmbed t τ, ?_, rfl⟩
  dsimp only [geomOrthF3Mod0PlusEmbed]
  exact liftAndTransportOrthF3_isSwap_mem (fun hij ↦ geomOrthF3Mod0PlusQuotHom_swap t hij) hτ

theorem geomProjOrthF3Mod0PlusEmbed_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (geomProjOrthF3Mod0PlusEmbed t) := by
  refine injective_of_perm_five_le_swap_ne (by omega) _ ?_
  refine quotient_center_swap_ne_of_swap_ne (by omega) _ ?_
  dsimp only [geomOrthF3Mod0PlusEmbed]
  refine liftAndTransportOrthF3_swap_ne (by omega)
    (fun hij ↦ geomOrthF3Mod0PlusQuotHom_swap t hij) fun heq ↦ ?_
  let i₀ : Fin (3 * t + 3) := ⟨0, by omega⟩
  let i₁ : Fin (3 * t + 3) := ⟨1, by omega⟩
  let i₂ : Fin (3 * t + 3) := ⟨2, by omega⟩
  let i₃ : Fin (3 * t + 3) := ⟨3, by omega⟩
  change geomOrthF3Mod0PlusQuotHom t (Equiv.swap i₀ i₁) =
    geomOrthF3Mod0PlusQuotHom t (Equiv.swap i₀ i₂) at heq
  have h01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by dsimp only [i₀, i₁]; omega)
  have h02 : i₀ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₀, i₂]; omega)
  have h03 : i₀ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₀, i₃]; omega)
  have h12 : i₁ ≠ i₂ := Fin.ne_of_val_ne (by dsimp only [i₁, i₂]; omega)
  have h13 : i₁ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₁, i₃]; omega)
  have h23 : i₂ ≠ i₃ := Fin.ne_of_val_ne (by dsimp only [i₂, i₃]; omega)
  let x_test : geomOrthF3Mod0PlusSubspace t :=
    ⟨snocF3 (diffZeroSumF3 i₀ i₃).1 0, by
      rw [mem_geomOrthF3Mod0PlusSubspace_iff]
      have hpref : (∑ k : Fin (3 * t + 3),
          snocF3 (diffZeroSumF3 i₀ i₃).1 0 k.castSucc) =
          ∑ k : Fin (3 * t + 3), (diffZeroSumF3 i₀ i₃).1 k :=
        Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [snocF3]; rw [Fin.snoc_castSucc (α := fun _ ↦ ZMod 3)]
      rw [hpref]; exact (mem_zeroSumSubspaceF3_iff _).mp (diffZeroSumF3 i₀ i₃).2⟩
  have hq := congrArg (fun g : TauCeti.QuadraticMap.orthogonalGroup _ ↦
    g.1 (Submodule.Quotient.mk x_test)) heq
  simp only [geomOrthF3Mod0PlusQuotHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.coe_mk,
    Submodule.mapQ_apply] at hq
  rw [Submodule.Quotient.eq, Submodule.mem_span_singleton] at hq
  obtain ⟨c, hc⟩ := hq
  have hc0 := congrFun (congrArg Subtype.val hc) i₀.castSucc
  have hc1 := congrFun (congrArg Subtype.val hc) i₁.castSucc
  simp only [LinearMap.coe_mk, AddHom.coe_mk, permCoordEquiv_apply, extPermLastFixed_inv,
    extPermLastFixed_castSucc, Equiv.swap_inv, Submodule.coe_smul, Submodule.coe_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, onesMod0PlusSubF3, x_test, snocF3,
    Fin.snoc_castSucc (α := fun _ ↦ ZMod 3), diffZeroSumF3_apply, mul_one] at hc0 hc1
  rw [Equiv.swap_apply_left, Equiv.swap_apply_left] at hc0
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01.symm h12] at hc1
  simp only [Pi.single_apply, h01.symm, h13, h02.symm, h23, h03, ↓reduceIte,
    sub_zero] at hc0 hc1
  rw [hc0] at hc1
  simp at hc1

theorem geomOrthF3Mod0PlusEmbed_injective {t : ℕ} (ht : 1 ≤ t) :
    Function.Injective (geomOrthF3Mod0PlusEmbed t) :=
  Function.Injective.of_comp (f := QuotientGroup.mk' _) (geomProjOrthF3Mod0PlusEmbed_injective ht)

end OrthogonalF3Mod0

end Papers.arxiv_2203_10801
