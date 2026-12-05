module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Shamsaki, P. Niroomand, "Characterizing
   nilpotent Lie algebras that satisfy on converse of the Schur's theorem", arXiv:2208.10157,
   https://arxiv.org/abs/2208.10157, DOI: https://doi.org/10.1007/s13398-023-01448-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10157.Models

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Maximal-Class Filiform Tower and Existence of Arbitrary Deficiency `t(L)` (Theorem 2.10)

This module constructs the $(t + 3)$-dimensional maximal-class filiform Lie algebra
`FiliformModel R t` ($\langle s, s_1, \dots, s_{t+2} \mid [s, s_i] = s_{i+1}\ (1 \le i \le t + 1)
\rangle$) and proves Theorem 2.10 of A. Shamsaki and P. Niroomand (`arXiv:2208.10157v1`, lines
450--480): for every integer $t \ge 0$ and every field $K$, there exists a finite-dimensional
nilpotent Lie algebra $L$ over $K$ with $t(L) = t$.

## Main declarations

* `Papers.arxiv_2208_10157.FiliformModel`,
  `Papers.arxiv_2208_10157.FiliformModel.equivHeisenbergZero`,
  `Papers.arxiv_2208_10157.FiliformModel.equivL43`,
  `Papers.arxiv_2208_10157.FiliformModel.quotientCenterEquiv`,
  `Papers.arxiv_2208_10157.FiliformModel.schurDeficiency_eq`.
* `Papers.arxiv_2208_10157.thm_2_10`.

## Source correspondence

* `main.tex` (`arXiv:2208.10157v1`), Theorem 2.10, lines 450--480.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_10157

open LieAlgebra PaperLib.LieAlgebra

private lemma mkQ_eq_zero_iff_mem_fil {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {I : LieIdeal R L} {x : L} :
    I.mkQ x = 0 ↔ x ∈ I := by
  rw [← LieHom.mem_ker, LieIdeal.mkQ_ker]

private lemma derivedSeries_one_eq_lcs_one_fil {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    derivedSeries R L 1 = LieModule.lowerCentralSeries R L L 1 := by
  rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]

private noncomputable def quotEquivOfSurjectiveEqKerFil {R M N : Type*} [CommRing R]
    [LieRing M] [LieAlgebra R M] [LieRing N] [LieAlgebra R N]
    (I : LieIdeal R M) (π : M →ₗ⁅R⁆ N) (hsurj : Function.Surjective π) (hker : π.ker = I) :
    (M ⧸ I) ≃ₗ⁅R⁆ N := by
  have hle : I.toSubmodule ≤ LinearMap.ker π.toLinearMap := by
    intro x hx
    rw [LinearMap.mem_ker]
    exact LieHom.mem_ker.mp (hker ▸ hx)
  let g : (M ⧸ I) →ₗ[R] N := I.toSubmodule.liftQ π.toLinearMap hle
  have hg_mk : ∀ x : M, g (I.mkQ x) = π x := fun _ ↦ rfl
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q
    have hπx : x ∈ π.ker := LieHom.mem_ker.mpr hq
    rw [hker] at hπx
    exact mkQ_eq_zero_iff_mem_fil.mpr hπx
  have hsurj_g : Function.Surjective g := fun y ↦ by
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨I.mkQ x, rfl⟩
  let eLin : (M ⧸ I) ≃ₗ[R] N := LinearEquiv.ofBijective g ⟨hinj, hsurj_g⟩
  exact
    { eLin with
      map_lie' := fun {q₁ q₂} ↦ by
        obtain ⟨x₁, rfl⟩ := I.surjective_mkQ q₁
        obtain ⟨x₂, rfl⟩ := I.surjective_mkQ q₂
        change g ⁅I.mkQ x₁, I.mkQ x₂⁆ = ⁅g (I.mkQ x₁), g (I.mkQ x₂)⁆
        rw [← I.mkQ.map_lie x₁ x₂, hg_mk, hg_mk, hg_mk, π.map_lie] }

/-- **The $(t + 3)$-dimensional maximal-class filiform Lie algebra** (`main.tex`, lines 454--480):
$\langle s, s_1, \dots, s_{t+2} \mid [s, s_i] = s_{i+1}\ (1 \le i \le t + 1) \rangle$, realized on
coordinates `(s : R)` and `(chain : Fin (t + 2) → R)` (representing $s_1, \dots, s_{t+2}$). -/
@[ext]
structure FiliformModel (R : Type*) (t : ℕ) where
  /-- Coordinate along the acting generator $s$. -/
  s : R
  /-- Coordinates along the chain generators $s_1, \dots, s_{t+2}$. -/
  chain : Fin (t + 2) → R

namespace FiliformModel

/-- Coordinate bijection `FiliformModel R t ≃ R × (Fin (t + 2) → R)`. -/
@[expose] def toProdBijection (R : Type*) (t : ℕ) :
    FiliformModel R t ≃ R × (Fin (t + 2) → R) where
  toFun x := (x.s, x.chain)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Ring

variable {R : Type*} [CommRing R]

/-- Componentwise additive commutative group structure on `FiliformModel R t`. -/
instance instAddCommGroup {t : ℕ} : AddCommGroup (FiliformModel R t) :=
  (toProdBijection R t).addCommGroup

/-- Componentwise `R`-module structure on `FiliformModel R t`. -/
instance instModule {t : ℕ} : Module R (FiliformModel R t) :=
  ({ toProdBijection R t with map_add' := fun _ _ ↦ rfl } :
    FiliformModel R t ≃+ R × (Fin (t + 2) → R)).module R

variable (R) in
/-- Canonical `R`-linear equivalence `FiliformModel R t ≃ₗ[R] R × (Fin (t + 2) → R)`. -/
def toProdEquiv (t : ℕ) : FiliformModel R t ≃ₗ[R] R × (Fin (t + 2) → R) where
  toEquiv := toProdBijection R t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `FiliformModel R t` is finitely generated as an `R`-module. -/
instance instModuleFinite {t : ℕ} : Module.Finite R (FiliformModel R t) :=
  Module.Finite.equiv (toProdEquiv R t).symm

/-- `FiliformModel R t` is free as an `R`-module. -/
instance instModuleFree {t : ℕ} : Module.Free R (FiliformModel R t) :=
  Module.Free.of_equiv (toProdEquiv R t).symm

@[simp] theorem zero_s {t : ℕ} : (0 : FiliformModel R t).s = 0 := rfl
@[simp] theorem zero_chain {t : ℕ} : (0 : FiliformModel R t).chain = 0 := rfl
@[simp] theorem add_s {t : ℕ} (x y : FiliformModel R t) : (x + y).s = x.s + y.s := rfl
@[simp] theorem add_chain {t : ℕ} (x y : FiliformModel R t) :
    (x + y).chain = x.chain + y.chain := rfl
@[simp] theorem smul_s {t : ℕ} (r : R) (x : FiliformModel R t) : (r • x).s = r * x.s := rfl
@[simp] theorem smul_chain {t : ℕ} (r : R) (x : FiliformModel R t) :
    (r • x).chain = r • x.chain := rfl

/-- Raw skew-symmetric bracket on `FiliformModel R t` with `[s, s_i] = s_{i+1}`
(`1 ≤ i ≤ t + 1`). -/
instance instBracket {t : ℕ} : Bracket (FiliformModel R t) (FiliformModel R t) where
  bracket x y :=
    { s := 0
      chain := Fin.cons (α := fun _ ↦ R) 0 (fun i : Fin (t + 1) ↦
        x.s * y.chain i.castSucc - y.s * x.chain i.castSucc) }

@[simp] theorem lie_s {t : ℕ} (x y : FiliformModel R t) : ⁅x, y⁆.s = 0 := rfl
@[simp] theorem lie_chain_zero {t : ℕ} (x y : FiliformModel R t) : ⁅x, y⁆.chain 0 = 0 := rfl
@[simp] theorem lie_chain_succ {t : ℕ} (x y : FiliformModel R t) (i : Fin (t + 1)) :
    ⁅x, y⁆.chain i.succ = x.s * y.chain i.castSucc - y.s * x.chain i.castSucc := rfl

/-- Lie ring structure on `FiliformModel R t` with `[s, s_i] = s_{i+1}` (`1 ≤ i ≤ t + 1`). -/
instance instLieRing {t : ℕ} : LieRing (FiliformModel R t) where
  add_lie a b c := by
    ext j
    · simp
    · refine Fin.cases (by simp) (fun i ↦ ?_) j
      simp
      ring
  lie_add a b c := by
    ext j
    · simp
    · refine Fin.cases (by simp) (fun i ↦ ?_) j
      simp
      ring
  lie_self a := by
    ext j
    · simp
    · refine Fin.cases (by simp) (fun i ↦ ?_) j
      simp
  leibniz_lie a b c := by
    ext j
    · simp
    · refine Fin.cases (by simp) (fun i ↦ ?_) j
      simp only [add_chain, Pi.add_apply, lie_chain_succ, lie_s]
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp only [Fin.castSucc_zero, lie_chain_zero]
        ring
      · let k' : Fin (t + 1) := Fin.castLE (by omega) k
        have hcs : (k.succ : Fin (t + 1)).castSucc = k'.succ := Fin.ext rfl
        simp only [hcs, lie_chain_succ]
        ring

/-- `R`-Lie algebra structure on `FiliformModel R t`. -/
instance instLieAlgebra {t : ℕ} : LieAlgebra R (FiliformModel R t) where
  lie_smul r a b := by
    ext j
    · simp
    · refine Fin.cases (by simp) (fun i ↦ ?_) j
      simp
      ring

/-- `FiliformModel R t` is nilpotent (of class at most `t + 2`) for all `t : ℕ`. -/
instance instIsNilpotent {t : ℕ} : LieRing.IsNilpotent (FiliformModel R t) := by
  refine (LieModule.isNilpotent_iff R (FiliformModel R t) (FiliformModel R t)).mpr ⟨t + 2, ?_⟩
  have hlcs : ∀ (k : ℕ) (x : FiliformModel R t),
      x ∈ LieModule.lowerCentralSeries R (FiliformModel R t) (FiliformModel R t) (k + 1) →
        x.s = 0 ∧ ∀ j : Fin (t + 2), j.1 ≤ k → x.chain j = 0 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have hx' : x ∈ (LieModule.lowerCentralSeries R (FiliformModel R t)
          (FiliformModel R t) 1).toSubmodule := hx
      clear hx
      rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
      induction hx' using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, -, b, -, rfl⟩
        refine ⟨rfl, fun j hj ↦ ?_⟩
        have hj0 : j = 0 := Fin.ext (by simpa using hj)
        rw [hj0]
        rfl
      | zero => exact ⟨rfl, fun _ _ ↦ rfl⟩
      | add _ _ _ _ ha hb =>
        exact ⟨by simp [ha.1, hb.1], fun j hj ↦ by simp [ha.2 j hj, hb.2 j hj]⟩
      | smul r _ _ ha =>
        exact ⟨by simp [ha.1], fun j hj ↦ by simp [ha.2 j hj]⟩
    | succ k ih =>
      intro x hx
      have hx' : x ∈ (LieModule.lowerCentralSeries R (FiliformModel R t) (FiliformModel R t)
          (k + 2)).toSubmodule := hx
      clear hx
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx'
      induction hx' using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, -, b, hb, rfl⟩
        obtain ⟨hbs, hbc⟩ := ih b hb
        refine ⟨rfl, fun j hj ↦ ?_⟩
        refine Fin.cases (fun _ ↦ rfl) (fun i hi ↦ ?_) j hj
        have hik : i.castSucc.1 ≤ k := by
          simp only [Fin.val_succ, Fin.val_castSucc] at hi ⊢
          omega
        simp [hbs, hbc i.castSucc hik]
      | zero => exact ⟨rfl, fun _ _ ↦ rfl⟩
      | add _ _ _ _ ha hb =>
        exact ⟨by simp [ha.1, hb.1], fun j hj ↦ by simp [ha.2 j hj, hb.2 j hj]⟩
      | smul r _ _ ha =>
        exact ⟨by simp [ha.1], fun j hj ↦ by simp [ha.2 j hj]⟩
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hs, hc⟩ := hlcs (t + 1) x hx
  ext j
  · exact hs
  · exact hc j (by omega)

variable (R) in
/-- At `t = 0`, `FiliformModel R 0` is isomorphic to `HeisenbergLieAlg R 1`. -/
def equivHeisenbergZero : FiliformModel R 0 ≃ₗ⁅R⁆ HeisenbergLieAlg R 1 where
  toFun x := ⟨![x.s, x.chain 0], x.chain 1⟩
  invFun h := ⟨h.vec 0, ![h.vec 1, h.centerCoord]⟩
  map_add' a b := by
    ext i
    · fin_cases i <;> rfl
    · rfl
  map_smul' r a := by
    ext i
    · fin_cases i <;> rfl
    · rfl
  map_lie' {a b} := by
    ext i
    · fin_cases i <;> rfl
    · change a.s * b.chain 0 - b.s * a.chain 0 =
        SymplecticHeisenbergLie.sympForm (n := 1) ![a.s, a.chain 0] ![b.s, b.chain 0]
      simp [SymplecticHeisenbergLie.sympForm_def, mul_comm b.s (a.chain 0)]
  left_inv x := by
    ext j
    · rfl
    · fin_cases j <;> rfl
  right_inv h := by
    ext i
    · fin_cases i <;> rfl
    · rfl

variable (R) in
/-- At `t = 1`, `FiliformModel R 1` is isomorphic to `L43 R` (`main.tex`, lines 455--457). -/
def equivL43 : FiliformModel R 1 ≃ₗ⁅R⁆ L43 R where
  toFun x := ⟨x.s, x.chain 0, x.chain 1, x.chain 2⟩
  invFun u := ⟨u.x1, ![u.x2, u.x3, u.x4]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := by ext <;> rfl
  left_inv x := by
    ext j
    · rfl
    · fin_cases j <;> rfl
  right_inv _ := rfl

end Ring

section Field

variable (K : Type*) [Field K]

/-- Over a field `K`, `FiliformModel K t` has dimension `t + 3`. -/
@[simp]
theorem finrank_eq (t : ℕ) : Module.finrank K (FiliformModel K t) = t + 3 := by
  rw [(toProdEquiv K t).finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_pi,
    Fintype.card_fin]
  omega

/-- Characterization of `derivedSeries K (FiliformModel K t) 1`. -/
theorem mem_derivedSeries_one_iff (t : ℕ) (x : FiliformModel K t) :
    x ∈ derivedSeries K (FiliformModel K t) 1 ↔ x.s = 0 ∧ x.chain 0 = 0 := by
  classical
  rw [derivedSeries_one_eq_lcs_one_fil, ← LieSubmodule.mem_toSubmodule,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lieIdeal_oper_eq_linear_span']
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; exact ⟨rfl, rfl⟩
    | zero => exact ⟨rfl, rfl⟩
    | add _ _ _ _ ha hb => exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
    | smul r _ _ ha => exact ⟨by simp [ha.1], by simp [ha.2]⟩
  · rintro ⟨hs, hc0⟩
    let genS : FiliformModel K t := ⟨1, 0⟩
    let genC : Fin (t + 2) → FiliformModel K t := fun j ↦ ⟨0, Pi.single j 1⟩
    have hbr : ∀ i : Fin (t + 1), ⁅genS, genC i.castSucc⁆ = genC i.succ := by
      intro i
      ext j
      · rfl
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simp [genC]
        · simp only [lie_chain_succ, genS, genC, one_mul, zero_mul, sub_zero]
          by_cases hki : k = i
          · subst hki; simp
          · have h1 : k.castSucc ≠ i.castSucc := fun h ↦ hki (Fin.castSucc_injective _ h)
            have h2 : k.succ ≠ i.succ := fun h ↦ hki (Fin.succ_injective _ h)
            simp [h1, h2]
    let sHom : FiliformModel K t →+ K :=
      AddMonoidHom.mk' FiliformModel.s (fun _ _ ↦ rfl)
    let chainHom (m : Fin (t + 2)) : FiliformModel K t →+ K :=
      AddMonoidHom.mk' (fun u ↦ u.chain m) (fun _ _ ↦ rfl)
    have hx_eq : x = ∑ i : Fin (t + 1), x.chain i.succ • ⁅genS, genC i.castSucc⁆ := by
      ext j
      · simp_rw [hbr]
        have hs_sum : (∑ i : Fin (t + 1), x.chain i.succ • genC i.succ).s = 0 := by
          change sHom (∑ i : Fin (t + 1), x.chain i.succ • genC i.succ) = 0
          rw [map_sum]
          exact Finset.sum_eq_zero fun i _ ↦ by
            change (x.chain i.succ • genC i.succ).s = 0
            simp [genC]
        rw [hs, hs_sum]
      · simp_rw [hbr]
        have hc_sum : (∑ i : Fin (t + 1), x.chain i.succ • genC i.succ).chain j =
            ∑ i : Fin (t + 1),
              x.chain i.succ * (Pi.single i.succ (1 : K) : Fin (t + 2) → K) j := by
          change chainHom j (∑ i : Fin (t + 1), x.chain i.succ • genC i.succ) = _
          rw [map_sum]
          rfl
        rw [hc_sum]
        refine Fin.cases ?_ (fun k ↦ ?_) j
        · rw [hc0, eq_comm]
          exact Finset.sum_eq_zero fun i _ ↦ by simp
        · rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            have hne : i.succ ≠ k.succ := fun h ↦ hik (Fin.succ_injective _ h)
            simp [Pi.single_eq_of_ne hne.symm]
          · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hx_eq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨genS, trivial, genC i.castSucc, trivial, rfl⟩

/-- `derivedSeries K (FiliformModel K t) 1` has dimension `t + 1`. -/
@[simp]
theorem finrank_derived_eq (t : ℕ) :
    Module.finrank K (derivedSeries K (FiliformModel K t) 1) = t + 1 := by
  let e : derivedSeries K (FiliformModel K t) 1 ≃ₗ[K] (Fin (t + 1) → K) :=
    { toFun := fun u i ↦ u.1.chain i.succ
      invFun := fun f ↦ ⟨⟨0, Fin.cons 0 f⟩, (mem_derivedSeries_one_iff K t _).mpr ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ by
        obtain ⟨hs, hc0⟩ := (mem_derivedSeries_one_iff K t u.1).mp u.2
        apply Subtype.ext
        ext j
        · exact hs.symm
        · refine Fin.cases hc0.symm (fun _ ↦ rfl) j
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- Characterization of `center K (FiliformModel K t)`. -/
theorem mem_center_iff (t : ℕ) (x : FiliformModel K t) :
    x ∈ center K (FiliformModel K t) ↔
      x.s = 0 ∧ ∀ i : Fin (t + 1), x.chain i.castSucc = 0 := by
  classical
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro hx
    have hS := hx ⟨1, 0⟩
    have hC0 := hx ⟨0, Pi.single 0 1⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · have h := congrFun (congrArg chain hC0) (0 : Fin (t + 1)).succ
      change (0 : K) * x.chain 0 - x.s * (Pi.single 0 (1 : K) : Fin (t + 2) → K) 0 = 0 at h
      simpa using h
    · have h := congrFun (congrArg chain hS) i.succ
      change 1 * x.chain i.castSucc - x.s * 0 = 0 at h
      simpa using h
  · rintro ⟨hs, hc⟩ y
    ext j
    · rfl
    · refine Fin.cases rfl (fun i ↦ ?_) j
      simp [hs, hc i]

/-- `FiliformModel K t` is a stem Lie algebra for all `t : ℕ`. -/
instance instIsStem (t : ℕ) : IsStem K (FiliformModel K t) where
  center_le_derived x hx := by
    obtain ⟨hs, hc⟩ := (mem_center_iff K t x).mp hx
    exact (mem_derivedSeries_one_iff K t x).mpr ⟨hs, hc 0⟩

/-- **Filiform tower central quotient isomorphism** (`main.tex`, lines 465--475): for all `t : ℕ`,
`(FiliformModel K (t + 1) ⧸ center K (FiliformModel K (t + 1))) ≃ₗ⁅K⁆ FiliformModel K t`. -/
noncomputable def quotientCenterEquiv (t : ℕ) :
    (FiliformModel K (t + 1) ⧸ center K (FiliformModel K (t + 1))) ≃ₗ⁅K⁆ FiliformModel K t := by
  let π : FiliformModel K (t + 1) →ₗ⁅K⁆ FiliformModel K t :=
    { toFun := fun x ↦ ⟨x.s, fun j : Fin (t + 2) ↦ x.chain j.castSucc⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {a b} ↦ by
        ext j
        · rfl
        · refine Fin.cases rfl (fun i ↦ ?_) j
          have hcs : (i.succ : Fin (t + 2)).castSucc = (i.castSucc : Fin (t + 2)).succ :=
            Fin.ext rfl
          change ⁅a, b⁆.chain i.succ.castSucc =
            a.s * b.chain i.castSucc.castSucc - b.s * a.chain i.castSucc.castSucc
          rw [hcs, lie_chain_succ] }
  have hsurj : Function.Surjective π := fun y ↦
    ⟨⟨y.s, fun k : Fin (t + 3) ↦ if hk : k.1 < t + 2 then y.chain ⟨k.1, hk⟩ else 0⟩, by
      ext j
      · rfl
      · change (if hk : j.castSucc.1 < t + 2 then y.chain ⟨j.castSucc.1, hk⟩ else 0) = y.chain j
        simp [j.2]⟩
  have hker : π.ker = center K (FiliformModel K (t + 1)) := by
    ext x
    rw [LieHom.mem_ker, mem_center_iff K (t + 1)]
    constructor
    · intro hp
      exact ⟨congrArg s hp, fun j ↦ congrFun (congrArg chain hp) j⟩
    · rintro ⟨hs, hc⟩
      ext j
      · exact hs
      · exact hc j
  exact quotEquivOfSurjectiveEqKerFil (center K (FiliformModel K (t + 1))) π hsurj hker

/-- **Exact deficiency of `FiliformModel K t`** (`main.tex`, lines 454--480): for every `t : ℕ`,
`schurDeficiency K (FiliformModel K t) = t`. -/
@[simp]
theorem schurDeficiency_eq (t : ℕ) :
    schurDeficiency K (FiliformModel K t) = t := by
  cases t with
  | zero =>
    rw [schurDeficiency_congr (equivHeisenbergZero K), schurDeficiency_heisenbergLieAlg K le_rfl]
  | succ t' =>
    have heq := quotientCenterEquiv K t'
    have hfrQ : Module.finrank K
        (FiliformModel K (t' + 1) ⧸ center K (FiliformModel K (t' + 1))) = t' + 3 :=
      heq.toLinearEquiv.finrank_eq.trans (finrank_eq K t')
    have hminQ : minGen K
        (FiliformModel K (t' + 1) ⧸ center K (FiliformModel K (t' + 1))) = 2 := by
      rw [minGen_congr heq, minGen_eq_finrank_sub_finrank_derived, finrank_eq K t',
        finrank_derived_eq K t']
      omega
    rw [schurDeficiency_def, hminQ, finrank_derived_eq K (t' + 1), hfrQ]
    omega

end Field

end FiliformModel

/-- **Theorem 2.10** (`main.tex`, lines 450--480): over any field `K` and for every integer
`t : ℕ`, there exists a finite-dimensional nilpotent `K`-Lie algebra `L` (in the same universe as
`K`, generated modulo its center by `d = minGen K (L ⧸ center K L) = 2` elements) whose Schur
converse deficiency satisfies `schurDeficiency K L = t`. -/
theorem thm_2_10.{u} (K : Type u) [Field K] (t : ℕ) :
    ∃ (L : Type u) (_ : LieRing L) (_ : LieAlgebra K L) (_ : FiniteDimensional K L)
      (_ : LieRing.IsNilpotent L),
      schurDeficiency K L = t ∧
      Module.finrank K (L ⧸ center K L) + t =
        minGen K (L ⧸ center K L) * Module.finrank K (derivedSeries K L 1) := by
  refine ⟨FiliformModel K t, inferInstance, inferInstance, inferInstance, inferInstance,
    FiliformModel.schurDeficiency_eq K t, ?_⟩
  have h := finrank_quotient_center_add_schurDeficiency (K := K) (L := FiliformModel K t)
  rwa [FiliformModel.schurDeficiency_eq K t] at h

end Papers.arxiv_2208_10157
