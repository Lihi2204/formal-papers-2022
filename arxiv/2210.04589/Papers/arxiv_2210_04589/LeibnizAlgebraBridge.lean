module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2210_04589.Cohomology
public import PaperLib.Algebra.NonAssociative.Leibniz.RightBimodule
import Mathlib.Tactic.Abel

/-!
# From Cohomology of Relative Rota–Baxter Operators on Right Leibniz Algebras

Formalization of Section 6 of *Deformations of relative Rota-Baxter operators on Leibniz Triple
Systems* (`arXiv:2210.04589v1`), built directly on `RightLeibnizRing`, `RightLeibnizAlgebra`, and
`RightLeibnizAlgebra.Bimodule` from `PaperLib.Algebra.NonAssociative.Leibniz.RightBimodule`:

- Relative Rota–Baxter operators on right Leibniz algebras (`IsRelRotaBaxterRLA`), the induced
  right Leibniz algebra `(V, [·, ·]_T)` (`InducedLeibniz`), and the induced bimodule
  `(L; ρˡ_T, ρʳ_T)` (`inducedRLBimodule`).
- Passage to Leibniz triple systems (`toLTSRep`, Proposition 6.4), transfer of relative
  Rota–Baxter operators (`isRelRotaBaxter_toLTSRep`, Proposition 6.5), coincidence of the two
  induced triple brackets (`inducedLTS_eq_ofRightLeibniz_induced`), and agreement of the
  induced representations (`inducedRepToLTS`, `inducedRepToLTS_eq_ltsInducedRep`, Lemma 6.6).
- Cohomology comparison: `1`-cocycles (`cocycle1_to_ltsCocycle1`, Theorem 6.7), the cochain map
  `ω(u, v, w) = φ([u, v]_T, w) + ρʳ_T(w) φ(u, v)` (`cochain2To3`, `cocycle2To3_mem_ltsCocycle3`,
  Theorem 6.8), the coboundary identity (`ltsCoboundary1_eq_coboundary1_induced`, Lemma 6.9),
  and the induced cohomology map `H²_T(V, L) →ₗ[R] H³_T(V, L)` (`cohomology2To3_eq_of_same_class`,
  `cohomology2To3`, Proposition 6.10).

## Main declarations

- `Papers.arxiv_2210_04589.IsRelRotaBaxterRLA`,
  `Papers.arxiv_2210_04589.InducedLeibniz`,
  `Papers.arxiv_2210_04589.InducedLeibniz.equivV`,
  `Papers.arxiv_2210_04589.inducedRLBimodule`.
- `Papers.arxiv_2210_04589.toLTSRep`,
  `Papers.arxiv_2210_04589.isRelRotaBaxter_toLTSRep`,
  `Papers.arxiv_2210_04589.inducedLTS_eq_ofRightLeibniz_induced`,
  `Papers.arxiv_2210_04589.inducedRepToLTS`,
  `Papers.arxiv_2210_04589.inducedRepToLTS_eq_ltsInducedRep`.
- `Papers.arxiv_2210_04589.ltsCoboundary1_eq_coboundary1`,
  `Papers.arxiv_2210_04589.ltsCoboundary1_eq_coboundary1_induced`,
  `Papers.arxiv_2210_04589.cocycle1_to_ltsCocycle1`,
  `Papers.arxiv_2210_04589.cochain2To3`,
  `Papers.arxiv_2210_04589.cochain2To3_mem_ltsCocycle3`,
  `Papers.arxiv_2210_04589.cocycle2To3_mem_ltsCocycle3`,
  `Papers.arxiv_2210_04589.cohomology2To3_eq_of_same_class`,
  `Papers.arxiv_2210_04589.cocycle2To3Hom`,
  `Papers.arxiv_2210_04589.cohomology2To3`.

## Source correspondence

- `main.tex`, Section 6, Definitions 6.1–6.2 & lines 942–972:
  reused directly from `RightLeibnizRing`, `RightLeibnizAlgebra`, and
  `RightLeibnizAlgebra.Bimodule` (`Semidirect`, `d1`, `d2`, `cocycle1`, `cocycle2`, `Cohomology2`).
- Section 6, Definition 6.3 & lines 982–999: `IsRelRotaBaxterRLA`, `InducedLeibniz`,
  `inducedRLBimodule`.
- Section 6, Propositions 6.4–6.5 & lines 1039–1043: `toLTSRep`, `isRelRotaBaxter_toLTSRep`,
  `inducedLTS_eq_ofRightLeibniz_induced`.
- Section 6, Lemma 6.6: `inducedRepToLTS`, `inducedRepToLTS_eq_ltsInducedRep`.
- Section 6, Theorems 6.7–6.8, Lemma 6.9, & Proposition 6.10:
  `cocycle1_to_ltsCocycle1`, `cochain2To3`, `cochain2To3_mem_ltsCocycle3`,
  `cocycle2To3_mem_ltsCocycle3`, `ltsCoboundary1_eq_coboundary1_induced`,
  `cohomology2To3_eq_of_same_class`, `cocycle2To3Hom`, `cohomology2To3`.

## Formalization Notes

None. (Note: line 993 of the source writes `Hom(\wedge^n V, L)` where line 950 defines right
Leibniz `n`-cochains as `Hom(V^{\otimes n}, L)`; we use unrestricted multilinear cochains as
required by the right Leibniz differential formula on lines 955–956 and 995–996.)
-/

public section

universe u v w

namespace Papers.arxiv_2210_04589

open LeibnizTriple hiding Algebra
open LeibnizTriple.Algebra RightLeibnizAlgebra RightLeibnizAlgebra.Bimodule

section Bridge

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [RightLeibnizRing L] [RightLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-! ### Relative Rota–Baxter operators on right Leibniz algebras -/

/-- A linear map `T : V →ₗ[R] L` is a relative Rota–Baxter operator on a right Leibniz algebra
`L` with respect to a bimodule `ρ = (V; ρˡ, ρʳ)` if
`[T u, T v] = T (ρˡ(T u) v + ρʳ(T v) u)` for all `u, v ∈ V`. -/
def IsRelRotaBaxterRLA (ρ : Bimodule R L V) (T : V →ₗ[R] L) : Prop :=
  ∀ u v : V, ⁅T u, T v⁆ = T (ρ.rhoL (T u) v + ρ.rhoR (T v) u)

/-- Definitional unfolding of `IsRelRotaBaxterRLA`. -/
theorem isRelRotaBaxterRLA_def (ρ : Bimodule R L V) (T : V →ₗ[R] L) :
    IsRelRotaBaxterRLA ρ T =
      ∀ u v : V, ⁅T u, T v⁆ = T (ρ.rhoL (T u) v + ρ.rhoR (T v) u) := by rfl

@[simp, grind =]
theorem isRelRotaBaxterRLA_iff (ρ : Bimodule R L V) (T : V →ₗ[R] L) :
    IsRelRotaBaxterRLA ρ T ↔
      ∀ u v : V, ⁅T u, T v⁆ = T (ρ.rhoL (T u) v + ρ.rhoR (T v) u) := by rfl

/-- Type wrapper for `V` endowed with the induced right Leibniz algebra bracket
`[u, v]_T = ρˡ(T u) v + ρʳ(T v) u`. -/
@[ext]
structure InducedLeibniz (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (_hT : IsRelRotaBaxterRLA ρ T) : Type w where
  /-- Underlying vector in `V`. -/
  val : V

/-- Addition on `InducedLeibniz ρ hT`. -/
instance InducedLeibniz.instAdd (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : Add (InducedLeibniz ρ hT) :=
  ⟨fun u v ↦ ⟨u.val + v.val⟩⟩

/-- Zero on `InducedLeibniz ρ hT`. -/
instance InducedLeibniz.instZero (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : Zero (InducedLeibniz ρ hT) :=
  ⟨⟨0⟩⟩

/-- Negation on `InducedLeibniz ρ hT`. -/
instance InducedLeibniz.instNeg (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : Neg (InducedLeibniz ρ hT) :=
  ⟨fun u ↦ ⟨-u.val⟩⟩

/-- Subtraction on `InducedLeibniz ρ hT`. -/
instance InducedLeibniz.instSub (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : Sub (InducedLeibniz ρ hT) :=
  ⟨fun u v ↦ ⟨u.val - v.val⟩⟩

/-- `R`-scalar multiplication on `InducedLeibniz ρ hT`. -/
instance InducedLeibniz.instSMul (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : SMul R (InducedLeibniz ρ hT) :=
  ⟨fun c u ↦ ⟨c • u.val⟩⟩

/-- `InducedLeibniz ρ hT` is inhabited by `0`. -/
instance InducedLeibniz.instInhabited (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : Inhabited (InducedLeibniz ρ hT) :=
  ⟨0⟩

@[simp] theorem InducedLeibniz.zero_val (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : (0 : InducedLeibniz ρ hT).val = 0 := rfl

@[simp] theorem InducedLeibniz.add_val (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u v : InducedLeibniz ρ hT) :
    (u + v).val = u.val + v.val := rfl

@[simp] theorem InducedLeibniz.sub_val (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u v : InducedLeibniz ρ hT) :
    (u - v).val = u.val - v.val := rfl

@[simp] theorem InducedLeibniz.neg_val (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u : InducedLeibniz ρ hT) : (-u).val = -u.val := rfl

@[simp] theorem InducedLeibniz.smul_val (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (c : R) (u : InducedLeibniz ρ hT) :
    (c • u).val = c • u.val := rfl

/-- Additive commutative group structure on `InducedLeibniz ρ hT`. -/
instance InducedLeibniz.instAddCommGroup (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : AddCommGroup (InducedLeibniz ρ hT) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  add_comm _ _ := by ext; exact add_comm _ _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `R`-module structure on `InducedLeibniz ρ hT`. -/
instance InducedLeibniz.instModule (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : Module R (InducedLeibniz ρ hT) where
  one_smul _ := by ext; exact one_smul R _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul R _

/-- `R`-linear equivalence between `InducedLeibniz ρ hT` and `V`. -/
def InducedLeibniz.equivV (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : InducedLeibniz ρ hT ≃ₗ[R] V where
  toFun := InducedLeibniz.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem InducedLeibniz.equivV_apply (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u : InducedLeibniz ρ hT) :
    InducedLeibniz.equivV ρ hT u = u.val := by rfl

@[simp] theorem InducedLeibniz.equivV_symm_apply (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (v : V) :
    (InducedLeibniz.equivV ρ hT).symm v = ⟨v⟩ := by rfl

/-- Induced right Leibniz bracket `[u, v]_T = ρˡ(T u) v + ρʳ(T v) u` on
`InducedLeibniz ρ hT`. -/
instance InducedLeibniz.instBracket (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : Bracket (InducedLeibniz ρ hT) (InducedLeibniz ρ hT) :=
  ⟨fun u v ↦ ⟨ρ.rhoL (T u.val) v.val + ρ.rhoR (T v.val) u.val⟩⟩

@[simp] theorem InducedLeibniz.bracket_val (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u v : InducedLeibniz ρ hT) :
    (⁅u, v⁆ : InducedLeibniz ρ hT).val =
      ρ.rhoL (T u.val) v.val + ρ.rhoR (T v.val) u.val := rfl

/-- Right Leibniz ring structure on `(V, [·, ·]_T)`. -/
instance InducedLeibniz.instRightLeibnizRing (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : RightLeibnizRing (InducedLeibniz ρ hT) where
  add_lie u v w := by
    ext; simp only [InducedLeibniz.bracket_val, InducedLeibniz.add_val, map_add,
      LinearMap.add_apply]; abel
  lie_add u v w := by
    ext; simp only [InducedLeibniz.bracket_val, InducedLeibniz.add_val, map_add,
      LinearMap.add_apply]; abel
  lie_leibniz u v w := by
    ext
    simp only [InducedLeibniz.bracket_val, InducedLeibniz.sub_val]
    have hT' := (isRelRotaBaxterRLA_iff ρ T).mp hT
    rw [← hT' v.val w.val, ← hT' u.val v.val, ← hT' u.val w.val]
    simp only [map_add]
    rw [ρ.rhoL_lie_comm (T u.val) (T w.val) v.val, ρ.rhoL_lie_add (T u.val) (T v.val) w.val,
      ρ.rhoR_lie (T v.val) (T w.val) u.val]
    abel

/-- Right Leibniz `R`-algebra structure on `(V, [·, ·]_T)`. -/
instance InducedLeibniz.instRightLeibnizAlgebra (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) : RightLeibnizAlgebra R (InducedLeibniz ρ hT) where
  smul_lie c u v := by
    ext; simp only [InducedLeibniz.bracket_val, InducedLeibniz.smul_val, map_smul,
      LinearMap.smul_apply, smul_add]
  lie_smul c u v := by
    ext; simp only [InducedLeibniz.bracket_val, InducedLeibniz.smul_val, map_smul,
      LinearMap.smul_apply, smul_add]

/-- The induced bimodule `(L; ρˡ_T, ρʳ_T)` of `(V, [·, ·]_T)` on `L`, given by
`ρˡ_T(u) x = [T u, x] - T (ρʳ(x) u)` and `ρʳ_T(u) x = [x, T u] - T (ρˡ(x) u)`. -/
def inducedRLBimodule (ρ : Bimodule R L V) {T : V →ₗ[R] L} (hT : IsRelRotaBaxterRLA ρ T) :
    Bimodule R (InducedLeibniz ρ hT) L where
  rhoL :=
    { toFun := fun u ↦
        { toFun := fun x ↦ ⁅T u.val, x⁆ - T (ρ.rhoR x u.val)
          map_add' := fun _ _ ↦ by simp [RightLeibnizRing.lie_add]; abel
          map_smul' := fun _ _ ↦ by simp [smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [RightLeibnizRing.add_lie]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub] }
  rhoR :=
    { toFun := fun u ↦
        { toFun := fun x ↦ ⁅x, T u.val⁆ - T (ρ.rhoL x u.val)
          map_add' := fun _ _ ↦ by simp [RightLeibnizRing.add_lie]; abel
          map_smul' := fun _ _ ↦ by simp [smul_sub] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [RightLeibnizRing.lie_add]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_sub] }
  rhoL_lie_comm u v x := by
    have hT' := (isRelRotaBaxterRLA_iff ρ T).mp hT
    simp only [LinearMap.coe_mk, AddHom.coe_mk, InducedLeibniz.bracket_val, ← hT' u.val v.val,
      map_sub, map_add]
    have hL3 := RightLeibnizRing.lie_leibniz (T u.val) x (T v.val)
    have hT2 := hT' u.val (ρ.rhoL x v.val)
    have hT3 := hT' (ρ.rhoR x u.val) v.val
    have hk1 : ρ.rhoR x (ρ.rhoL (T u.val) v.val) =
        ρ.rhoL ⁅T u.val, x⁆ v.val - ρ.rhoL (T u.val) (ρ.rhoL x v.val) :=
      eq_of_sub_eq_zero (by rw [ρ.rhoL_lie_add (T u.val) x v.val]; abel)
    have hk2 : ρ.rhoR x (ρ.rhoR (T v.val) u.val) =
        ρ.rhoR (T v.val) (ρ.rhoR x u.val) + ρ.rhoR ⁅T v.val, x⁆ u.val :=
      eq_of_sub_eq_zero (by rw [ρ.rhoR_lie (T v.val) x u.val]; abel)
    have hk3 : ρ.rhoR ⁅x, T v.val⁆ u.val = -ρ.rhoR ⁅T v.val, x⁆ u.val :=
      eq_of_sub_eq_zero (by rw [ρ.rhoR_lie x (T v.val) u.val, ρ.rhoR_lie (T v.val) x u.val]; abel)
    rw [hT2, hT3, hL3, hk1, hk2, hk3]
    simp only [map_add, map_sub, map_neg]
    abel
  rhoL_lie_add u v x := by
    have hT' := (isRelRotaBaxterRLA_iff ρ T).mp hT
    simp only [LinearMap.coe_mk, AddHom.coe_mk, InducedLeibniz.bracket_val, ← hT' u.val v.val,
      map_sub, map_add]
    have hL := RightLeibnizRing.lie_leibniz (T u.val) (T v.val) x
    have hT1 := hT' u.val (ρ.rhoR x v.val)
    have hT2 := hT' (ρ.rhoR x u.val) v.val
    have hk1 : ρ.rhoR x (ρ.rhoL (T u.val) v.val) =
        ρ.rhoL ⁅T u.val, x⁆ v.val + ρ.rhoL (T u.val) (ρ.rhoR x v.val) :=
      eq_of_sub_eq_zero (by rw [ρ.rhoL_lie_comm (T u.val) x v.val]; abel)
    have hk2 : ρ.rhoR x (ρ.rhoR (T v.val) u.val) =
        ρ.rhoR (T v.val) (ρ.rhoR x u.val) + ρ.rhoR ⁅T v.val, x⁆ u.val :=
      eq_of_sub_eq_zero (by rw [ρ.rhoR_lie (T v.val) x u.val]; abel)
    rw [hT1, hT2, hL, hk1, hk2]
    simp only [map_add]
    abel
  rhoR_lie u v x := by
    have hT' := (isRelRotaBaxterRLA_iff ρ T).mp hT
    simp only [LinearMap.coe_mk, AddHom.coe_mk, InducedLeibniz.bracket_val, ← hT' u.val v.val,
      map_sub, map_add]
    have hL := RightLeibnizRing.lie_leibniz x (T u.val) (T v.val)
    have hT1 := hT' (ρ.rhoL x u.val) v.val
    have hT2 := hT' (ρ.rhoL x v.val) u.val
    have hk1 : ρ.rhoL x (ρ.rhoL (T u.val) v.val) =
        ρ.rhoL ⁅x, T u.val⁆ v.val - ρ.rhoR (T u.val) (ρ.rhoL x v.val) :=
      eq_of_sub_eq_zero (by rw [ρ.rhoL_lie_add x (T u.val) v.val]; abel)
    have hk2 : ρ.rhoL x (ρ.rhoR (T v.val) u.val) =
        ρ.rhoR (T v.val) (ρ.rhoL x u.val) - ρ.rhoL ⁅x, T v.val⁆ u.val :=
      eq_of_sub_eq_zero (by rw [ρ.rhoL_lie_comm x (T v.val) u.val]; abel)
    rw [hT1, hT2, hL, hk1, hk2]
    simp only [map_add, map_sub]
    abel

/-- Definitional unfolding of `(inducedRLBimodule ρ hT).rhoL`. -/
theorem inducedRLBimodule_rhoL_def (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) :
    (fun u x ↦ (inducedRLBimodule ρ hT).rhoL u x) =
      fun u x ↦ ⁅T u.val, x⁆ - T (ρ.rhoR x u.val) := by rfl

/-- Definitional unfolding of `(inducedRLBimodule ρ hT).rhoR`. -/
theorem inducedRLBimodule_rhoR_def (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) :
    (fun u x ↦ (inducedRLBimodule ρ hT).rhoR u x) =
      fun u x ↦ ⁅x, T u.val⁆ - T (ρ.rhoL x u.val) := by rfl

@[simp] theorem inducedRLBimodule_rhoL (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u : InducedLeibniz ρ hT) (x : L) :
    (inducedRLBimodule ρ hT).rhoL u x = ⁅T u.val, x⁆ - T (ρ.rhoR x u.val) := by rfl

@[simp] theorem inducedRLBimodule_rhoR (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u : InducedLeibniz ρ hT) (x : L) :
    (inducedRLBimodule ρ hT).rhoR u x = ⁅x, T u.val⁆ - T (ρ.rhoL x u.val) := by rfl

/-! ### Passage from right Leibniz algebras to Leibniz triple systems -/

private def toLTSL (ρ : Bimodule R L V) : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V) where
  toFun x :=
    { toFun := fun y ↦ ρ.rhoL ⁅x, y⁆
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

private def toLTSM (ρ : Bimodule R L V) : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V) where
  toFun x :=
    { toFun := fun y ↦ (ρ.rhoR y).comp (ρ.rhoL x)
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext _; simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext _; simp

private def toLTSR (ρ : Bimodule R L V) : L →ₗ[R] L →ₗ[R] (V →ₗ[R] V) where
  toFun x :=
    { toFun := fun y ↦ (ρ.rhoR y).comp (ρ.rhoR x)
      map_add' := fun _ _ ↦ by ext _; simp
      map_smul' := fun _ _ ↦ by ext _; simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by ext _; simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by ext _; simp

private theorem toLTSL_apply (ρ : Bimodule R L V) (x y : L) (u : V) :
    toLTSL ρ x y u = ρ.rhoL ⁅x, y⁆ u := rfl

private theorem toLTSM_apply (ρ : Bimodule R L V) (x y : L) (u : V) :
    toLTSM ρ x y u = ρ.rhoR y (ρ.rhoL x u) := rfl

private theorem toLTSR_apply (ρ : Bimodule R L V) (x y : L) (u : V) :
    toLTSR ρ x y u = ρ.rhoR y (ρ.rhoR x u) := rfl

private def toLTSPairTo (ρ : Bimodule R L V) (p : L × V) : ρ.Semidirect :=
  ⟨p.1, p.2⟩

private theorem toLTSPairTo_injective (ρ : Bimodule R L V) :
    Function.Injective (toLTSPairTo ρ) := fun _ _ h ↦
  Prod.ext (congrArg Semidirect.fst h) (congrArg Semidirect.snd h)

private theorem toLTSPairTo_add (ρ : Bimodule R L V) (p q : L × V) :
    toLTSPairTo ρ (p + q) = toLTSPairTo ρ p + toLTSPairTo ρ q := by
  apply Semidirect.ext <;> simp [toLTSPairTo]

private theorem toLTSPairTo_sub (ρ : Bimodule R L V) (p q : L × V) :
    toLTSPairTo ρ (p - q) = toLTSPairTo ρ p - toLTSPairTo ρ q := by
  apply Semidirect.ext <;> simp [toLTSPairTo]

private theorem toLTS_semidirect_eq (ρ : Bimodule R L V) (p q s : L × V) :
    toLTSPairTo ρ (semidirectTriple (LeibnizTriple.Algebra.ofRightLeibniz R L)
      (toLTSL ρ) (toLTSM ρ) (toLTSR ρ) p q s) =
      (LeibnizTriple.Algebra.ofRightLeibniz R ρ.Semidirect).triple
        (toLTSPairTo ρ p) (toLTSPairTo ρ q) (toLTSPairTo ρ s) := by
  apply Semidirect.ext
  · simp only [toLTSPairTo, semidirectTriple_fst, ofRightLeibniz_triple, Semidirect.bracket_fst]
  · simp only [toLTSPairTo, semidirectTriple_snd, ofRightLeibniz_triple, Semidirect.bracket_snd,
      Semidirect.bracket_fst, toLTSL_apply, toLTSM_apply, toLTSR_apply, map_add, add_assoc]

private theorem toLTS_right (ρ : Bimodule R L V) (a b c d e : L × V) :
    let S := semidirectTriple (LeibnizTriple.Algebra.ofRightLeibniz R L)
      (toLTSL ρ) (toLTSM ρ) (toLTSR ρ)
    S a b (S c d e) =
      S (S a b c) d e - S (S a b d) c e - S (S a b e) c d + S (S a b e) d c :=
  toLTSPairTo_injective ρ <| by
    simp only [toLTS_semidirect_eq, toLTSPairTo_add, toLTSPairTo_sub]
    exact (LeibnizTriple.Algebra.ofRightLeibniz R ρ.Semidirect).triple_right
      (toLTSPairTo ρ a) (toLTSPairTo ρ b) (toLTSPairTo ρ c)
      (toLTSPairTo ρ d) (toLTSPairTo ρ e)

private theorem toLTS_mid (ρ : Bimodule R L V) (a b c d e : L × V) :
    let S := semidirectTriple (LeibnizTriple.Algebra.ofRightLeibniz R L)
      (toLTSL ρ) (toLTSM ρ) (toLTSR ρ)
    S a (S b c d) e =
      S (S a b c) d e - S (S a c b) d e - S (S a d b) c e + S (S a d c) b e :=
  toLTSPairTo_injective ρ <| by
    simp only [toLTS_semidirect_eq, toLTSPairTo_add, toLTSPairTo_sub]
    exact (LeibnizTriple.Algebra.ofRightLeibniz R ρ.Semidirect).triple_mid
      (toLTSPairTo ρ a) (toLTSPairTo ρ b) (toLTSPairTo ρ c)
      (toLTSPairTo ρ d) (toLTSPairTo ρ e)

/-- A bimodule `(V; ρˡ, ρʳ)` of a right Leibniz algebra `L` induces a representation
`(R, M, L)` of the associated Leibniz triple system `(L, [[·, ·], ·])` on `V` via
`R(x, y) u = ρʳ(y)(ρʳ(x) u)`, `M(x, y) u = ρʳ(y)(ρˡ(x) u)`, `L(x, y) u = ρˡ([x, y]) u`. -/
def toLTSRep (ρ : Bimodule R L V) :
    (LeibnizTriple.Algebra.ofRightLeibniz R L).Rep V :=
  Rep.ofSemidirect (𝒯 := LeibnizTriple.Algebra.ofRightLeibniz R L)
    (toLTSL ρ) (toLTSM ρ) (toLTSR ρ) (toLTS_right ρ) (toLTS_mid ρ)

@[simp] theorem toLTSRep_l (ρ : Bimodule R L V) (x y : L) (u : V) :
    (toLTSRep ρ).l x y u = ρ.rhoL ⁅x, y⁆ u := by
  rw [toLTSRep, Rep.ofSemidirect_l]; rfl

@[simp] theorem toLTSRep_m (ρ : Bimodule R L V) (x y : L) (u : V) :
    (toLTSRep ρ).m x y u = ρ.rhoR y (ρ.rhoL x u) := by
  rw [toLTSRep, Rep.ofSemidirect_m]; rfl

@[simp] theorem toLTSRep_r (ρ : Bimodule R L V) (x y : L) (u : V) :
    (toLTSRep ρ).r x y u = ρ.rhoR y (ρ.rhoR x u) := by
  rw [toLTSRep, Rep.ofSemidirect_r]; rfl

/-- Definitional unfolding of `(toLTSRep ρ).l`. -/
theorem toLTSRep_l_def (ρ : Bimodule R L V) :
    (fun x y u ↦ (toLTSRep ρ).l x y u) = fun x y u ↦ ρ.rhoL ⁅x, y⁆ u := by
  funext x y u; exact toLTSRep_l ρ x y u

/-- Definitional unfolding of `(toLTSRep ρ).m`. -/
theorem toLTSRep_m_def (ρ : Bimodule R L V) :
    (fun x y u ↦ (toLTSRep ρ).m x y u) = fun x y u ↦ ρ.rhoR y (ρ.rhoL x u) := by
  funext x y u; exact toLTSRep_m ρ x y u

/-- Definitional unfolding of `(toLTSRep ρ).r`. -/
theorem toLTSRep_r_def (ρ : Bimodule R L V) :
    (fun x y u ↦ (toLTSRep ρ).r x y u) = fun x y u ↦ ρ.rhoR y (ρ.rhoR x u) := by
  funext x y u; exact toLTSRep_r ρ x y u

/-- If `T : V →ₗ[R] L` is a relative Rota–Baxter operator on a right Leibniz algebra `L` with
respect to `ρ`, then `T` is also a relative Rota–Baxter operator on the associated Leibniz triple
system `(L, [[·, ·], ·])` with respect to `toLTSRep ρ`. -/
theorem isRelRotaBaxter_toLTSRep (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) :
    IsRelRotaBaxter (toLTSRep ρ) T := by
  rw [isRelRotaBaxter_iff]
  intro u v w
  have hT' := (isRelRotaBaxterRLA_iff ρ T).mp hT
  simp only [ofRightLeibniz_triple, toLTSRep_l, toLTSRep_m, toLTSRep_r]
  calc
    ⁅⁅T u, T v⁆, T w⁆
      = ⁅T (ρ.rhoL (T u) v + ρ.rhoR (T v) u), T w⁆ := by rw [hT' u v]
    _ = T (ρ.rhoL (T (ρ.rhoL (T u) v + ρ.rhoR (T v) u)) w +
          ρ.rhoR (T w) (ρ.rhoL (T u) v + ρ.rhoR (T v) u)) := hT' _ w
    _ = T (ρ.rhoL ⁅T u, T v⁆ w + ρ.rhoR (T w) (ρ.rhoL (T u) v) +
          ρ.rhoR (T w) (ρ.rhoR (T v) u)) := by
        rw [← hT' u v]; simp only [map_add, add_assoc]

/-- Compatibility of the two induced Leibniz triple system structures on `V`: the triple bracket
`{·, ·, ·}_T` induced by `T` on `(L, [[·, ·], ·])` matches `[[·, ·]_T, ·]_T` under
`InducedLeibniz.equivV`. -/
theorem inducedLTS_eq_ofRightLeibniz_induced (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u v w : InducedLeibniz ρ hT) :
    (inducedLTS (toLTSRep ρ) (isRelRotaBaxter_toLTSRep ρ hT)).triple u.val v.val w.val =
      ((LeibnizTriple.Algebra.ofRightLeibniz R (InducedLeibniz ρ hT)).triple u v w).val := by
  rw [inducedLTS_triple, toLTSRep_l, toLTSRep_m, toLTSRep_r, ofRightLeibniz_triple,
    InducedLeibniz.bracket_val, InducedLeibniz.bracket_val]
  have hT' := (isRelRotaBaxterRLA_iff ρ T).mp hT
  rw [← hT' u.val v.val, map_add, add_assoc]

/-- The induced Leibniz triple system representation `(R_T, M_T, L_T)` obtained by applying
`toLTSRep` to `(V, [·, ·]_T)` and its bimodule `(L; ρˡ_T, ρʳ_T)`. -/
def inducedRepToLTS (ρ : Bimodule R L V) {T : V →ₗ[R] L} (hT : IsRelRotaBaxterRLA ρ T) :
    (LeibnizTriple.Algebra.ofRightLeibniz R (InducedLeibniz ρ hT)).Rep L :=
  toLTSRep (inducedRLBimodule ρ hT)

/-- Definitional unfolding of `inducedRepToLTS`. -/
theorem inducedRepToLTS_def (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) :
    inducedRepToLTS ρ hT = toLTSRep (inducedRLBimodule ρ hT) := by rfl

@[simp] theorem inducedRepToLTS_l (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u v : InducedLeibniz ρ hT) (x : L) :
    (inducedRepToLTS ρ hT).l u v x = (inducedRLBimodule ρ hT).rhoL ⁅u, v⁆ x := by
  rw [inducedRepToLTS_def, toLTSRep_l]

@[simp] theorem inducedRepToLTS_m (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u v : InducedLeibniz ρ hT) (x : L) :
    (inducedRepToLTS ρ hT).m u v x =
      (inducedRLBimodule ρ hT).rhoR v ((inducedRLBimodule ρ hT).rhoL u x) := by
  rw [inducedRepToLTS_def, toLTSRep_m]

@[simp] theorem inducedRepToLTS_r (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u v : InducedLeibniz ρ hT) (x : L) :
    (inducedRepToLTS ρ hT).r u v x =
      (inducedRLBimodule ρ hT).rhoR v ((inducedRLBimodule ρ hT).rhoR u x) := by
  rw [inducedRepToLTS_def, toLTSRep_r]

/-- Exact pointwise agreement between `inducedRepToLTS` (`(R_T, M_T, L_T)`) and `inducedRep`
(`(r_T, m_T, l_T)`). -/
theorem inducedRepToLTS_eq_ltsInducedRep (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (u v : InducedLeibniz ρ hT) (x : L) :
    (inducedRepToLTS ρ hT).l u v x =
      (inducedRep (toLTSRep ρ) (isRelRotaBaxter_toLTSRep ρ hT)).l u.val v.val x ∧
    (inducedRepToLTS ρ hT).m u v x =
      (inducedRep (toLTSRep ρ) (isRelRotaBaxter_toLTSRep ρ hT)).m u.val v.val x ∧
    (inducedRepToLTS ρ hT).r u v x =
      (inducedRep (toLTSRep ρ) (isRelRotaBaxter_toLTSRep ρ hT)).r u.val v.val x := by
  have hT' := (isRelRotaBaxterRLA_iff ρ T).mp hT
  refine ⟨?_, ?_, ?_⟩
  · rw [inducedRepToLTS_l, inducedRLBimodule_rhoL, InducedLeibniz.bracket_val,
      inducedRep_l, ofRightLeibniz_triple, toLTSRep_r, toLTSRep_m]
    rw [← hT' u.val v.val, map_add, add_comm (ρ.rhoR x (ρ.rhoL (T u.val) v.val))]
  · rw [inducedRepToLTS_m, inducedRLBimodule_rhoR, inducedRLBimodule_rhoL,
      inducedRep_m, ofRightLeibniz_triple, toLTSRep_l, toLTSRep_r]
    rw [RightLeibnizRing.sub_lie, map_sub, LinearMap.sub_apply, map_sub,
      hT' (ρ.rhoR x u.val) v.val, map_add, map_add]
    abel
  · simp only [inducedRepToLTS_r, inducedRLBimodule_rhoR,
      inducedRep_r, ofRightLeibniz_triple, toLTSRep_l, toLTSRep_m]
    rw [RightLeibnizRing.sub_lie, map_sub, LinearMap.sub_apply, map_sub,
      hT' (ρ.rhoL x u.val) v.val, map_add, map_add]
    abel

/-! ### Cohomology comparison theorems -/

/-- General coboundary comparison for any right Leibniz algebra `L` and bimodule `ρ`: for any
`1`-cochain `α : L →ₗ[R] V`, `∂¹(α)(u, v, w) = d¹(α)([u, v], w) + ρʳ(w) (d¹(α)(u, v))`. -/
theorem ltsCoboundary1_eq_coboundary1 (ρ : Bimodule R L V) (α : L →ₗ[R] V) (u v w : L) :
    (toLTSRep ρ).coboundary1 α u v w =
      ρ.d1 α ⁅u, v⁆ w + ρ.rhoR w (ρ.d1 α u v) := by
  rw [Rep.coboundary1_apply, ofRightLeibniz_triple, toLTSRep_r, toLTSRep_m, toLTSRep_l,
    d1_apply, d1_apply]
  simp only [map_add, map_sub]
  abel

/-- Coboundary comparison specialized to `(V, [·, ·]_T)` with coefficients in
`(L; ρˡ_T, ρʳ_T)`. -/
theorem ltsCoboundary1_eq_coboundary1_induced (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (α : InducedLeibniz ρ hT →ₗ[R] L)
    (u v w : InducedLeibniz ρ hT) :
    (inducedRepToLTS ρ hT).coboundary1 α u v w =
      (inducedRLBimodule ρ hT).d1 α ⁅u, v⁆ w +
        (inducedRLBimodule ρ hT).rhoR w ((inducedRLBimodule ρ hT).d1 α u v) := by
  rw [inducedRepToLTS_def]
  exact ltsCoboundary1_eq_coboundary1 (inducedRLBimodule ρ hT) α u v w

/-- Every `1`-cocycle for the right Leibniz algebra `(V, [·, ·]_T)` with respect to
`(L; ρˡ_T, ρʳ_T)` is a `1`-cocycle for the associated Leibniz triple system `(V, [[·, ·]_T, ·]_T)`
with respect to `(R_T, M_T, L_T)`. -/
theorem cocycle1_to_ltsCocycle1 (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) {φ : InducedLeibniz ρ hT →ₗ[R] L}
    (hφ : φ ∈ (inducedRLBimodule ρ hT).cocycle1) :
    φ ∈ (inducedRepToLTS ρ hT).cocycle1 := by
  rw [Rep.mem_cocycle1_iff]
  ext u v w
  rw [ltsCoboundary1_eq_coboundary1_induced ρ hT φ u v w]
  rw [Bimodule.mem_cocycle1_iff] at hφ
  simp [hφ]

/-- The `R`-linear cochain map sending a `2`-cochain `φ : L →ₗ L →ₗ V` of a right Leibniz algebra
to the `3`-cochain `ω(u, v, w) = φ([u, v], w) + ρʳ(w) (φ(u, v))` of the associated Leibniz triple
system. -/
def cochain2To3 (ρ : Bimodule R L V) :
    (L →ₗ[R] L →ₗ[R] V) →ₗ[R] Rep.Cochain3 R L V where
  toFun φ :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            { toFun := fun w ↦ φ ⁅u, v⁆ w + ρ.rhoR w (φ u v)
              map_add' := fun _ _ ↦ by simp; abel
              map_smul' := fun _ _ ↦ by simp [smul_add] }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp; abel
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [smul_add]

/-- Definitional unfolding of `cochain2To3`. -/
theorem cochain2To3_def (ρ : Bimodule R L V) :
    (fun (φ : L →ₗ[R] L →ₗ[R] V) u v w ↦ cochain2To3 ρ φ u v w) =
      fun φ u v w ↦ φ ⁅u, v⁆ w + ρ.rhoR w (φ u v) := by rfl

@[simp] theorem cochain2To3_apply (ρ : Bimodule R L V) (φ : L →ₗ[R] L →ₗ[R] V) (u v w : L) :
    cochain2To3 ρ φ u v w = φ ⁅u, v⁆ w + ρ.rhoR w (φ u v) := by rfl

/-- General `2`-cocycle to `3`-cocycle map for any right Leibniz algebra `L` and bimodule `ρ`:
if `φ ∈ Z²(L, V)`, then `ω(u, v, w) = φ([u, v], w) + ρʳ(w) φ(u, v)` belongs to
`Z³((L, [[·, ·], ·]), toLTSRep ρ)`. -/
theorem cochain2To3_mem_ltsCocycle3 (ρ : Bimodule R L V) {φ : L →ₗ[R] L →ₗ[R] V}
    (hφ : φ ∈ ρ.cocycle2) :
    cochain2To3 ρ φ ∈ (toLTSRep ρ).cocycle3 := by
  rw [Bimodule.mem_cocycle2_iff] at hφ
  have hd2 : ∀ x y z : L,
      ρ.rhoL x (φ y z) - ρ.rhoR z (φ x y) + ρ.rhoR y (φ x z) +
        φ x ⁅y, z⁆ - φ ⁅x, y⁆ z + φ ⁅x, z⁆ y = 0 := fun x y z ↦ by
    simpa [d2_apply] using DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hφ x) y) z
  rw [Rep.mem_cocycle3_iff]
  constructor
  · ext u₁ u₂ u₃ u₄ u₅
    simp only [Rep.coboundary3₁_apply, cochain2To3_apply,
      ofRightLeibniz_triple, toLTSRep_l, toLTSRep_r, LinearMap.zero_apply, map_add]
    set a := ⁅u₁, u₂⁆
    have h1 : φ ⁅⁅a, u₃⁆, u₄⁆ u₅ = φ ⁅a, ⁅u₃, u₄⁆⁆ u₅ + φ ⁅⁅a, u₄⁆, u₃⁆ u₅ := by
      have h := congrArg (fun x ↦ φ x u₅) (RightLeibnizRing.lie_leibniz a u₃ u₄)
      simp only [map_sub, LinearMap.sub_apply] at h
      exact eq_add_of_sub_eq h.symm
    have h2 : φ ⁅⁅a, u₅⁆, u₃⁆ u₄ =
        ρ.rhoL ⁅a, u₅⁆ (φ u₃ u₄) - ρ.rhoR u₄ (φ ⁅a, u₅⁆ u₃) +
          ρ.rhoR u₃ (φ ⁅a, u₅⁆ u₄) + φ ⁅a, u₅⁆ ⁅u₃, u₄⁆ + φ ⁅⁅a, u₅⁆, u₄⁆ u₃ :=
      eq_of_sub_eq_zero (by rw [← neg_zero, ← hd2 ⁅a, u₅⁆ u₃ u₄]; abel)
    have h3 : ρ.rhoR u₅ (φ ⁅a, u₃⁆ u₄) =
        ρ.rhoR u₅ (ρ.rhoL a (φ u₃ u₄)) - ρ.rhoR u₅ (ρ.rhoR u₄ (φ a u₃)) +
          ρ.rhoR u₅ (ρ.rhoR u₃ (φ a u₄)) + ρ.rhoR u₅ (φ a ⁅u₃, u₄⁆) +
          ρ.rhoR u₅ (φ ⁅a, u₄⁆ u₃) := by
      have h := congrArg (ρ.rhoR u₅) (hd2 a u₃ u₄)
      simp only [map_zero, map_add, map_sub] at h
      exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h]; abel)
    have h4 : φ a ⁅⁅u₃, u₄⁆, u₅⁆ =
        -(ρ.rhoL a (φ ⁅u₃, u₄⁆ u₅) - ρ.rhoR u₅ (φ a ⁅u₃, u₄⁆) +
          ρ.rhoR ⁅u₃, u₄⁆ (φ a u₅) - φ ⁅a, ⁅u₃, u₄⁆⁆ u₅ + φ ⁅a, u₅⁆ ⁅u₃, u₄⁆) :=
      eq_of_sub_eq_zero (by rw [← hd2 a ⁅u₃, u₄⁆ u₅]; abel)
    have h5 : ρ.rhoR ⁅⁅u₃, u₄⁆, u₅⁆ (φ u₁ u₂) =
        ρ.rhoR u₅ (ρ.rhoR ⁅u₃, u₄⁆ (φ u₁ u₂)) - ρ.rhoR ⁅u₃, u₄⁆ (ρ.rhoR u₅ (φ u₁ u₂)) :=
      ρ.rhoR_lie ⁅u₃, u₄⁆ u₅ (φ u₁ u₂)
    have h6 : ρ.rhoL a (ρ.rhoR u₅ (φ u₃ u₄)) =
        ρ.rhoR u₅ (ρ.rhoL a (φ u₃ u₄)) - ρ.rhoL ⁅a, u₅⁆ (φ u₃ u₄) :=
      eq_of_sub_eq_zero (by rw [ρ.rhoL_lie_comm a u₅ (φ u₃ u₄)]; abel)
    have h7 : ∀ v : V, ρ.rhoR u₄ (ρ.rhoR u₃ v) = ρ.rhoR ⁅u₃, u₄⁆ v + ρ.rhoR u₃ (ρ.rhoR u₄ v) :=
      fun v ↦ eq_add_of_sub_eq (ρ.rhoR_lie u₃ u₄ v).symm
    have h8 : ρ.rhoR u₅ (ρ.rhoR u₄ (ρ.rhoR u₃ (φ u₁ u₂))) =
        ρ.rhoR u₅ (ρ.rhoR ⁅u₃, u₄⁆ (φ u₁ u₂)) +
          ρ.rhoR u₅ (ρ.rhoR u₃ (ρ.rhoR u₄ (φ u₁ u₂))) := by
      rw [h7 (φ u₁ u₂), map_add]
    rw [h1, h2, h3, h4, h5, h6, h8, h7 (φ a u₅), h7 (ρ.rhoR u₅ (φ u₁ u₂))]
    abel
  · ext u₁ u₂ u₃ u₄ u₅
    simp only [Rep.coboundary3₂_apply, cochain2To3_apply,
      ofRightLeibniz_triple, toLTSRep_m, toLTSRep_r, LinearMap.zero_apply, map_add]
    have hbr_mid : ⁅u₁, ⁅⁅u₂, u₃⁆, u₄⁆⁆ =
        ⁅⁅⁅u₁, u₂⁆, u₃⁆, u₄⁆ - ⁅⁅⁅u₁, u₃⁆, u₂⁆, u₄⁆ -
          ⁅⁅⁅u₁, u₄⁆, u₂⁆, u₃⁆ + ⁅⁅⁅u₁, u₄⁆, u₃⁆, u₂⁆ := by
      rw [RightLeibnizRing.lie_leibniz u₁ ⁅u₂, u₃⁆ u₄, RightLeibnizRing.lie_leibniz u₁ u₂ u₃,
        RightLeibnizRing.lie_leibniz ⁅u₁, u₄⁆ u₂ u₃, RightLeibnizRing.sub_lie]
      abel
    have hphi_u5 : φ ⁅u₁, ⁅⁅u₂, u₃⁆, u₄⁆⁆ u₅ =
        φ ⁅⁅⁅u₁, u₂⁆, u₃⁆, u₄⁆ u₅ - φ ⁅⁅⁅u₁, u₃⁆, u₂⁆, u₄⁆ u₅ -
          φ ⁅⁅⁅u₁, u₄⁆, u₂⁆, u₃⁆ u₅ + φ ⁅⁅⁅u₁, u₄⁆, u₃⁆, u₂⁆ u₅ := by
      simpa only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] using
        congrArg (fun x ↦ φ x u₅) hbr_mid
    have hinner :
        φ u₁ ⁅⁅u₂, u₃⁆, u₄⁆ =
          φ ⁅⁅u₁, u₂⁆, u₃⁆ u₄ - φ ⁅⁅u₁, u₃⁆, u₂⁆ u₄ -
            φ ⁅⁅u₁, u₄⁆, u₂⁆ u₃ + φ ⁅⁅u₁, u₄⁆, u₃⁆ u₂ -
            ρ.rhoL u₁ (φ ⁅u₂, u₃⁆ u₄) - ρ.rhoL u₁ (ρ.rhoR u₄ (φ u₂ u₃)) +
            ρ.rhoR u₄ (φ ⁅u₁, u₂⁆ u₃) + ρ.rhoR u₄ (ρ.rhoR u₃ (φ u₁ u₂)) -
            ρ.rhoR u₄ (φ ⁅u₁, u₃⁆ u₂) - ρ.rhoR u₄ (ρ.rhoR u₂ (φ u₁ u₃)) -
            ρ.rhoR u₃ (φ ⁅u₁, u₄⁆ u₂) - ρ.rhoR u₃ (ρ.rhoR u₂ (φ u₁ u₄)) +
            ρ.rhoR u₂ (φ ⁅u₁, u₄⁆ u₃) + ρ.rhoR u₂ (ρ.rhoR u₃ (φ u₁ u₄)) := by
      have h_123_br : φ ⁅⁅u₁, u₂⁆, u₃⁆ u₄ = φ ⁅u₁, ⁅u₂, u₃⁆⁆ u₄ + φ ⁅⁅u₁, u₃⁆, u₂⁆ u₄ := by
        have h := congrArg (fun x ↦ φ x u₄) (RightLeibnizRing.lie_leibniz u₁ u₂ u₃)
        simp only [map_sub, LinearMap.sub_apply] at h
        exact eq_add_of_sub_eq h.symm
      have h_rr23 : ρ.rhoR u₃ (ρ.rhoR u₂ (φ u₁ u₄)) =
          ρ.rhoR ⁅u₂, u₃⁆ (φ u₁ u₄) + ρ.rhoR u₂ (ρ.rhoR u₃ (φ u₁ u₄)) :=
        eq_add_of_sub_eq (ρ.rhoR_lie u₂ u₃ (φ u₁ u₄)).symm
      have hrl : ρ.rhoL u₁ (ρ.rhoR u₄ (φ u₂ u₃)) =
          ρ.rhoR u₄ (ρ.rhoL u₁ (φ u₂ u₃)) - ρ.rhoL ⁅u₁, u₄⁆ (φ u₂ u₃) :=
        eq_of_sub_eq_zero (by rw [ρ.rhoL_lie_comm u₁ u₄ (φ u₂ u₃)]; abel)
      have h_d1234 : φ u₁ ⁅⁅u₂, u₃⁆, u₄⁆ =
          -(ρ.rhoL u₁ (φ ⁅u₂, u₃⁆ u₄) - ρ.rhoR u₄ (φ u₁ ⁅u₂, u₃⁆) +
            ρ.rhoR ⁅u₂, u₃⁆ (φ u₁ u₄) - φ ⁅u₁, ⁅u₂, u₃⁆⁆ u₄ + φ ⁅u₁, u₄⁆ ⁅u₂, u₃⁆) :=
        eq_of_sub_eq_zero (by rw [← hd2 u₁ ⁅u₂, u₃⁆ u₄]; abel)
      have h_d1423 : φ ⁅u₁, u₄⁆ ⁅u₂, u₃⁆ =
          -(ρ.rhoL ⁅u₁, u₄⁆ (φ u₂ u₃) - ρ.rhoR u₃ (φ ⁅u₁, u₄⁆ u₂) +
            ρ.rhoR u₂ (φ ⁅u₁, u₄⁆ u₃) - φ ⁅⁅u₁, u₄⁆, u₂⁆ u₃ + φ ⁅⁅u₁, u₄⁆, u₃⁆ u₂) :=
        eq_of_sub_eq_zero (by rw [← hd2 ⁅u₁, u₄⁆ u₂ u₃]; abel)
      have h_r4123 : ρ.rhoR u₄ (φ u₁ ⁅u₂, u₃⁆) =
          -(ρ.rhoR u₄ (ρ.rhoL u₁ (φ u₂ u₃)) - ρ.rhoR u₄ (ρ.rhoR u₃ (φ u₁ u₂)) +
            ρ.rhoR u₄ (ρ.rhoR u₂ (φ u₁ u₃)) - ρ.rhoR u₄ (φ ⁅u₁, u₂⁆ u₃) +
            ρ.rhoR u₄ (φ ⁅u₁, u₃⁆ u₂)) := by
        have hd_123 := congrArg (ρ.rhoR u₄) (hd2 u₁ u₂ u₃)
        simp only [map_zero, map_add, map_sub] at hd_123
        exact eq_of_sub_eq_zero (by rw [← hd_123]; abel)
      rw [h_123_br, h_rr23, hrl, h_d1234, h_d1423, h_r4123]
      abel
    have hr5 := congrArg (ρ.rhoR u₅) hinner
    simp only [map_add, map_sub] at hr5
    rw [hphi_u5, hr5]
    abel

/-- For any `2`-cocycle `φ ∈ Z²_T(V, L)` of the right Leibniz algebra `(V, [·, ·]_T)` with
respect to `(L; ρˡ_T, ρʳ_T)`, the `3`-cochain `ω(u, v, w) = φ([u, v]_T, w) + ρʳ_T(w) φ(u, v)` is
a `3`-cocycle of `(V, [[·, ·]_T, ·]_T)` with respect to `(R_T, M_T, L_T)`. -/
theorem cocycle2To3_mem_ltsCocycle3 (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T)
    {φ : InducedLeibniz ρ hT →ₗ[R] InducedLeibniz ρ hT →ₗ[R] L}
    (hφ : φ ∈ (inducedRLBimodule ρ hT).cocycle2) :
    cochain2To3 (inducedRLBimodule ρ hT) φ ∈ (inducedRepToLTS ρ hT).cocycle3 := by
  rw [inducedRepToLTS_def]
  exact cochain2To3_mem_ltsCocycle3 (inducedRLBimodule ρ hT) hφ

/-- If `φ₁, φ₂ ∈ Z²_T(V, L)` lie in the same cohomology class in `H²_T(V, L)`, then the induced
`3`-cocycles `ω₁, ω₂` lie in the same cohomology class in `H³_T(V, L)`. -/
theorem cohomology2To3_eq_of_same_class (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (φ₁ φ₂ : (inducedRLBimodule ρ hT).cocycle2)
    (heq : (inducedRLBimodule ρ hT).mkCohomology2 φ₁ =
      (inducedRLBimodule ρ hT).mkCohomology2 φ₂) :
    (inducedRepToLTS ρ hT).mkCohomology3
        ⟨cochain2To3 (inducedRLBimodule ρ hT) φ₁.1,
          cocycle2To3_mem_ltsCocycle3 ρ hT φ₁.2⟩ =
      (inducedRepToLTS ρ hT).mkCohomology3
        ⟨cochain2To3 (inducedRLBimodule ρ hT) φ₂.1,
          cocycle2To3_mem_ltsCocycle3 ρ hT φ₂.2⟩ := by
  rw [mkCohomology2_eq_iff] at heq
  rcases heq with ⟨α, hα⟩
  symm
  rw [Rep.mkCohomology3_eq_iff]
  refine ⟨α, ?_⟩
  ext u v w
  rw [ltsCoboundary1_eq_coboundary1_induced ρ hT α u v w]
  have hα' : ∀ x y, (inducedRLBimodule ρ hT).d1 α x y = φ₂.1 x y - φ₁.1 x y := fun x y ↦ by
    simpa using DFunLike.congr_fun (DFunLike.congr_fun hα.symm x) y
  simp only [LinearMap.sub_apply, cochain2To3_apply]
  rw [hα', hα', map_sub]
  abel

/-- Induced `R`-linear map `(inducedRLBimodule ρ hT).cocycle2 →ₗ[R] (inducedRepToLTS ρ hT).cocycle3`
before passing to the cohomology quotient. -/
def cocycle2To3Hom (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) :
    (inducedRLBimodule ρ hT).cocycle2 →ₗ[R] (inducedRepToLTS ρ hT).cocycle3 where
  toFun φ := ⟨cochain2To3 (inducedRLBimodule ρ hT) φ.1,
    cocycle2To3_mem_ltsCocycle3 ρ hT φ.2⟩
  map_add' φ₁ φ₂ := Subtype.ext <| map_add (cochain2To3 (inducedRLBimodule ρ hT)) φ₁.1 φ₂.1
  map_smul' c φ := Subtype.ext <| map_smul (cochain2To3 (inducedRLBimodule ρ hT)) c φ.1

@[simp] theorem cocycle2To3Hom_apply (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (φ : (inducedRLBimodule ρ hT).cocycle2) :
    cocycle2To3Hom ρ hT φ =
      ⟨cochain2To3 (inducedRLBimodule ρ hT) φ.1,
        cocycle2To3_mem_ltsCocycle3 ρ hT φ.2⟩ := by rfl

/-- Induced `R`-linear cohomology homomorphism `H²_T(V, L) →ₗ[R] H³_T(V, L)`. -/
def cohomology2To3 (ρ : Bimodule R L V) {T : V →ₗ[R] L} (hT : IsRelRotaBaxterRLA ρ T) :
    (inducedRLBimodule ρ hT).Cohomology2 →ₗ[R] (inducedRepToLTS ρ hT).Cohomology3 :=
  (inducedRLBimodule ρ hT).liftCohomology2
    ((inducedRepToLTS ρ hT).mkCohomology3.comp (cocycle2To3Hom ρ hT))
    (fun α ↦ by
      simp only [LinearMap.comp_apply, cocycle2To3Hom_apply]
      rw [Rep.mkCohomology3_eq_zero_iff]
      refine ⟨α, ?_⟩
      ext u v w
      rw [ltsCoboundary1_eq_coboundary1_induced ρ hT α u v w]
      simp [cochain2To3_apply])

@[simp] theorem cohomology2To3_mk (ρ : Bimodule R L V) {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxterRLA ρ T) (φ : (inducedRLBimodule ρ hT).cocycle2) :
    cohomology2To3 ρ hT ((inducedRLBimodule ρ hT).mkCohomology2 φ) =
      (inducedRepToLTS ρ hT).mkCohomology3
        ⟨cochain2To3 (inducedRLBimodule ρ hT) φ.1,
          cocycle2To3_mem_ltsCocycle3 ρ hT φ.2⟩ := by
  rw [cohomology2To3, liftCohomology2_mk]; rfl

end Bridge

attribute [nolint defsWithUnderscore]
  InducedLeibniz.equivV InducedLeibniz.instAdd InducedLeibniz.instAddCommGroup
  InducedLeibniz.instBracket InducedLeibniz.instInhabited InducedLeibniz.instModule
  InducedLeibniz.instNeg InducedLeibniz.instRightLeibnizAlgebra
  InducedLeibniz.instRightLeibnizRing InducedLeibniz.instSMul InducedLeibniz.instSub
  InducedLeibniz.instZero InducedLeibniz.val IsRelRotaBaxterRLA cochain2To3
  cocycle2To3Hom cohomology2To3 inducedRLBimodule inducedRepToLTS toLTSRep

end Papers.arxiv_2210_04589
