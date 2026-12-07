module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.LieSuperalgebra.LocalMaps
public import PaperLib.Algebra.LieSuperalgebra.Morphism
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Graded Ideals, Nilpotency, Quotients, Superdimension, and Superbreadth of Lie Superalgebras

Foundational definitions and structural API for finite-dimensional nilpotent Lie superalgebras and
their parity-typed superbreadth, supporting the classification of nilpotent Lie superalgebras of
superbreadth at most two.

## Main declarations

- `Papers.arxiv_2209_02507.bracket_eq_zero_right_of_mem_centralizer`,
  `Papers.arxiv_2209_02507.isGradedIdeal_centralizerSubmodule`: additional graded-ideal lemmas
  extending `LieSuperalgebra.IsGradedIdeal` (`PaperLib.Algebra.LieSuperalgebra.LocalMaps`).
- `Papers.arxiv_2209_02507.bracketSubmodule`, `Papers.arxiv_2209_02507.lowerCentralSeries`,
  `Papers.arxiv_2209_02507.IsNilpotent`,
  `Papers.arxiv_2209_02507.exists_homogeneous_mem_sdiff_bracket_le`,
  `Papers.arxiv_2209_02507.IsMaximalAbelianIdeal`,
  `Papers.arxiv_2209_02507.exists_isMaximalAbelianIdeal`: submodule brackets, lower central
  series, nilpotency, and maximal abelian graded ideals.
- `Papers.arxiv_2209_02507.superdim`, `Papers.arxiv_2209_02507.quotSuperdim`,
  `Papers.arxiv_2209_02507.lowerCentralSeries_quotient_eq_map`,
  `Papers.arxiv_2209_02507.derivedSubmodule_quotient_eq_map`,
  `Papers.arxiv_2209_02507.isNilpotent_quotient`: superdimension and quotient Lie superalgebra
  properties on `LieSuperalgebra.quotientGrading` and `LieSuperalgebra.quotientLieSuperalgebra`.
- `Papers.arxiv_2209_02507.ad`, `Papers.arxiv_2209_02507.elemBreadth`,
  `Papers.arxiv_2209_02507.subBreadthElem`, `Papers.arxiv_2209_02507.totalBreadth`,
  `Papers.arxiv_2209_02507.subTotalBreadth`, `Papers.arxiv_2209_02507.HasSuperbreadth`,
  `Papers.arxiv_2209_02507.HasSubSuperbreadth`, `Papers.arxiv_2209_02507.HasElemSuperbreadth`,
  `Papers.arxiv_2209_02507.centralizerKerSum`, `Papers.arxiv_2209_02507.unitSubBreadthSet`:
  adjoint map, breadth, superbreadth, `M_x`, and `T_A`.
- `Papers.arxiv_2209_02507.equiv_superdim_map`,
  `Papers.arxiv_2209_02507.equiv_hasSuperbreadth_iff`: invariance under
  `LieSuperalgebra.Equiv` (`ℒ₁ ≃ₗₛ[K] ℒ₂`).

## Source correspondence

- `main.tex` (`arXiv:2209.02507`):
  Section 1 (graded ideals, center, bracket of ideals), Section 2 (superbreadth `b(L)`, `b_A(x)`,
  `b_A(L)`, superdimension `(r, s)`), and Section 3 (maximal abelian ideals, `M_x`, `T_A`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

private lemma units_smul_mem {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Submodule R M) (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simpa using S.neg_mem hx
private lemma finrank_map_mkQ_add_finrank_inf {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [Module.Finite K L] (I S : Submodule K L) :
    Module.finrank K ↥(S.map I.mkQ) + Module.finrank K ↥(I ⊓ S) = Module.finrank K ↥S := by
  let f : ↥S →ₗ[K] (L ⧸ I) := I.mkQ.domRestrict S
  have hrange : LinearMap.range f = S.map I.mkQ := by
    ext q; simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists,
      LinearMap.domRestrict_apply, exists_prop, f]
  have hker : LinearMap.range (S.subtype.domRestrict (LinearMap.ker f)) = I ⊓ S := by
    ext x; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.coe_subtype,
      LinearMap.mem_ker, Submodule.mem_inf, Subtype.exists, f]
    exact ⟨fun ⟨_, ha, haI, hax⟩ ↦ hax ▸ ⟨(Submodule.Quotient.mk_eq_zero I).mp haI, ha⟩,
      fun ⟨hxI, hxS⟩ ↦ ⟨x, hxS, (Submodule.Quotient.mk_eq_zero I).mpr hxI, rfl⟩⟩
  have hker_dim : Module.finrank K (LinearMap.ker f) = Module.finrank K ↥(I ⊓ S) := by
    rw [← hker]; exact (LinearEquiv.ofInjective (S.subtype.domRestrict (LinearMap.ker f))
      fun _ _ h ↦ Subtype.ext (Subtype.ext h)).finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker f; rwa [hrange, hker_dim] at h

private lemma bilinear_mem_of_graded {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {I J T : Submodule R L} (φ : L → L → L)
    (haddL : ∀ a₁ a₂ b, φ (a₁ + a₂) b = φ a₁ b + φ a₂ b)
    (haddR : ∀ a b₁ b₂, φ a (b₁ + b₂) = φ a b₁ + φ a b₂)
    (hI : IsGradedSubmodule ℒ I) (hJ : IsGradedSubmodule ℒ J)
    (hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ I → a ∈ ℒ i → b ∈ J → b ∈ ℒ j → φ a b ∈ T)
    {x y : L} (hx : x ∈ I) (hy : y ∈ J) : φ x y ∈ T := by
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y, haddL, haddR, haddR]
  refine T.add_mem (T.add_mem ?_ ?_) (T.add_mem ?_ ?_) <;>
    exact hhom (hI _ x hx) (proj_mem ℒ _ x) (hJ _ y hy) (proj_mem ℒ _ y)

private lemma bilinear_eq_zero_of_graded {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ]
    {I J : Submodule R L} (φ : L → L → L)
    (haddL : ∀ a₁ a₂ b, φ (a₁ + a₂) b = φ a₁ b + φ a₂ b)
    (haddR : ∀ a b₁ b₂, φ a (b₁ + b₂) = φ a b₁ + φ a b₂)
    (hI : IsGradedSubmodule ℒ I) (hJ : IsGradedSubmodule ℒ J)
    (hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ I → a ∈ ℒ i → b ∈ J → b ∈ ℒ j → φ a b = 0)
    {x y : L} (hx : x ∈ I) (hy : y ∈ J) : φ x y = 0 := by
  have hmem := bilinear_mem_of_graded ℒ (T := ⊥) φ haddL haddR hI hJ
    (fun haI hai hbJ hbj ↦ by rw [Submodule.mem_bot]; exact hhom haI hai hbJ hbj) hx hy
  rwa [Submodule.mem_bot] at hmem

/-! ### Graded ideals, submodule brackets, lower central series, and nilpotency -/

section GradedIdeal
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- If `x` centralizes a graded submodule `S`, then `[y, x] = 0` for all `y ∈ S`. -/
theorem bracket_eq_zero_right_of_mem_centralizer {S : Submodule R L} (hS : IsGradedSubmodule ℒ S)
    {x : L} (hx : x ∈ centralizerSubmodule ℒ (S : Set L)) {y : L} (hy : y ∈ S) :
    bracket ℒ y x = 0 :=
  bilinear_eq_zero_of_graded ℒ (fun a b ↦ bracket ℒ a b)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) hS (isGradedSubmodule_centralizerSubmodule ℒ hS)
    (fun haS hai hbC hbj ↦
      (bracket_eq_zero_comm_of_mem ℒ hbj hai).mp ((mem_centralizerSubmodule_iff ℒ).mp hbC _ haS))
    hy hx

/-- An element of `centerSubmodule ℒ` brackets to `0` on the right with every element of `L`. -/
theorem bracket_eq_zero_of_mem_center_right (y : L) {z : L} (hz : z ∈ centerSubmodule ℒ) :
    bracket ℒ y z = 0 := by
  have hz' : z ∈ centralizerSubmodule ℒ ((⊤ : Submodule R L) : Set L) := by
    simpa only [Submodule.top_coe, ← centerSubmodule_def] using hz
  exact bracket_eq_zero_right_of_mem_centralizer ℒ (fun _ _ _ ↦ trivial) hz' trivial

/-- The centralizer of any graded ideal `I` is a graded ideal. -/
theorem isGradedIdeal_centralizerSubmodule {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    IsGradedIdeal ℒ (centralizerSubmodule ℒ (I : Set L)) := by
  have hCS := isGradedSubmodule_centralizerSubmodule ℒ hI.isGradedSubmodule
  refine (isGradedIdeal_iff ℒ).mpr ⟨hCS, fun x hx y z hz ↦ ?_⟩
  exact bilinear_eq_zero_of_graded ℒ (I := ⊤) (fun a b ↦ bracket ℒ (bracket ℒ b a) z)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ trivial) hCS
    (fun {p q a b} _ hap hbC hbq ↦ by
      have haz : bracket ℒ a z ∈ I := hI.bracket_mem_right a hz
      rw [bracket_skew hbq hap, map_neg, Units.smul_def, map_zsmul, LinearMap.neg_apply,
        LinearMap.smul_apply, bracket_bracket_left ℒ z hap hbq,
        (mem_centralizerSubmodule_iff ℒ).mp hbC z hz,
        (mem_centralizerSubmodule_iff ℒ).mp hbC _ haz]
      simp only [map_zero, smul_zero, sub_self, neg_zero]) (x := y) trivial hx

/-- The supremum of two graded ideals is a graded ideal. -/
theorem isGradedIdeal_sup {I J : Submodule R L} (hI : IsGradedIdeal ℒ I)
    (hJ : IsGradedIdeal ℒ J) : IsGradedIdeal ℒ (I ⊔ J) := by
  refine (isGradedIdeal_iff ℒ).mpr ⟨fun i x hx ↦ ?_, fun x hx y ↦ ?_⟩
  · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hI.isGradedSubmodule i a ha) (hJ.isGradedSubmodule i b hb)
  · rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (hI.bracket_mem_left ha y) (hJ.bracket_mem_left hb y)

/-- The infimum of two graded ideals is a graded ideal. -/
theorem isGradedIdeal_inf {I J : Submodule R L} (hI : IsGradedIdeal ℒ I)
    (hJ : IsGradedIdeal ℒ J) : IsGradedIdeal ℒ (I ⊓ J) :=
  (isGradedIdeal_iff ℒ).mpr
    ⟨fun i x hx ↦ ⟨hI.isGradedSubmodule i x hx.1, hJ.isGradedSubmodule i x hx.2⟩,
     fun _ hx y ↦ ⟨hI.bracket_mem_left hx.1 y, hJ.bracket_mem_left hx.2 y⟩⟩

/-- The `R`-submodule `[I, J]` spanned by superbrackets `bracket ℒ x y` (`x ∈ I`, `y ∈ J`). -/
@[expose] def bracketSubmodule (I J : Submodule R L) : Submodule R L :=
  Submodule.span R {z | ∃ x ∈ I, ∃ y ∈ J, bracket ℒ x y = z}
theorem bracketSubmodule_def (I J : Submodule R L) :
    bracketSubmodule ℒ I J = Submodule.span R {z | ∃ x ∈ I, ∃ y ∈ J, bracket ℒ x y = z} := rfl
@[simp, grind =] theorem bracketSubmodule_le_iff {I J T : Submodule R L} :
    bracketSubmodule ℒ I J ≤ T ↔ ∀ x ∈ I, ∀ y ∈ J, bracket ℒ x y ∈ T := by
  rw [bracketSubmodule_def, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩

/-- Every superbracket `bracket ℒ x y` with `x ∈ I`, `y ∈ J` lies in `bracketSubmodule ℒ I J`. -/
theorem bracket_mem_bracketSubmodule {I J : Submodule R L} {x y : L} (hx : x ∈ I) (hy : y ∈ J) :
    bracket ℒ x y ∈ bracketSubmodule ℒ I J := Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- `[⊤, ⊤]` coincides with `derivedSubmodule ℒ`. -/
@[simp, grind =] theorem bracketSubmodule_top_top_eq_derivedSubmodule :
    bracketSubmodule ℒ ⊤ ⊤ = derivedSubmodule ℒ :=
  le_antisymm ((bracketSubmodule_le_iff ℒ).mpr fun x _ y _ ↦ bracket_mem_derivedSubmodule ℒ x y)
    ((derivedSubmodule_le_iff ℒ).mpr fun _ _ ↦ bracket_mem_bracketSubmodule ℒ trivial trivial)

/-- `bracketSubmodule ℒ` is monotone in both submodule arguments. -/
theorem bracketSubmodule_mono {I₁ I₂ J₁ J₂ : Submodule R L} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    bracketSubmodule ℒ I₁ J₁ ≤ bracketSubmodule ℒ I₂ J₂ :=
  (bracketSubmodule_le_iff ℒ).mpr fun _ hx _ hy ↦ bracket_mem_bracketSubmodule ℒ (hI hx) (hJ hy)

/-- For graded submodules `I` and `J`, `[I, J] = [J, I]`. -/
theorem bracketSubmodule_comm {I J : Submodule R L} (hI : IsGradedSubmodule ℒ I)
    (hJ : IsGradedSubmodule ℒ J) : bracketSubmodule ℒ I J = bracketSubmodule ℒ J I := by
  have hle : ∀ {A B : Submodule R L}, IsGradedSubmodule ℒ A → IsGradedSubmodule ℒ B →
      bracketSubmodule ℒ A B ≤ bracketSubmodule ℒ B A := fun hA hB ↦
    (bracketSubmodule_le_iff ℒ).mpr fun _ hx _ hy ↦
      bilinear_mem_of_graded ℒ (fun a b ↦ bracket ℒ a b)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) hA hB (fun haA hai hbB hbj ↦ by
          rw [bracket_skew hai hbj]
          exact neg_mem (units_smul_mem _ _ (bracket_mem_bracketSubmodule ℒ hbB haA))) hx hy
  exact le_antisymm (hle hI hJ) (hle hJ hI)

/-- The bracket of two graded submodules is a graded submodule. -/
theorem isGradedSubmodule_bracketSubmodule {I J : Submodule R L} (hI : IsGradedSubmodule ℒ I)
    (hJ : IsGradedSubmodule ℒ J) : IsGradedSubmodule ℒ (bracketSubmodule ℒ I J) := fun i ↦
  (bracketSubmodule_le_iff ℒ (T := (bracketSubmodule ℒ I J).comap (proj ℒ i))).mpr fun _ hx _ hy ↦
    bilinear_mem_of_graded ℒ (T := bracketSubmodule ℒ I J) (fun a b ↦ proj ℒ i (bracket ℒ a b))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) hI hJ
      (fun {p q _ _} haI hap hbJ hbq ↦ by
        by_cases h : p + q = i
        · rw [proj_of_mem_same ℒ (h ▸ bracket_mem_grading hap hbq)]
          exact bracket_mem_bracketSubmodule ℒ haI hbJ
        · rw [proj_of_mem_ne ℒ (bracket_mem_grading hap hbq) h]; exact zero_mem _) hx hy

/-- The bracket of two graded ideals is a graded ideal. -/
theorem isGradedIdeal_bracketSubmodule {I J : Submodule R L} (hI : IsGradedIdeal ℒ I)
    (hJ : IsGradedIdeal ℒ J) : IsGradedIdeal ℒ (bracketSubmodule ℒ I J) :=
  (isGradedIdeal_iff ℒ).mpr
    ⟨isGradedSubmodule_bracketSubmodule ℒ hI.isGradedSubmodule hJ.isGradedSubmodule,
     fun z hz y ↦ by
       induction hz using Submodule.span_induction with
       | mem _ hmem =>
         rcases hmem with ⟨a, haI, b, hbJ, rfl⟩
         exact bilinear_mem_of_graded ℒ (J := ⊤) (T := bracketSubmodule ℒ I J)
           (fun u v ↦ bracket ℒ (bracket ℒ u b) v)
           (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) hI.isGradedSubmodule
           (fun _ _ _ ↦ trivial) (fun {p q u v} huI hup _ hvq ↦ by
             rw [← proj_zero_add_proj_one ℒ b]
             simp only [map_add, LinearMap.add_apply]
             refine add_mem ?_ ?_
             · rw [bracket_skew (bracket_mem_grading hup (proj_mem ℒ 0 b)) hvq]
               refine neg_mem (units_smul_mem _ _ ?_)
               rw [bracket_jacobi _ hvq hup]
               exact add_mem
                 (bracket_mem_bracketSubmodule ℒ (hI.bracket_mem_right _ huI)
                   (hJ.isGradedSubmodule 0 b hbJ))
                 (units_smul_mem _ _
                   (bracket_mem_bracketSubmodule ℒ huI
                     (hJ.bracket_mem_right _ (hJ.isGradedSubmodule 0 b hbJ))))
             · rw [bracket_skew (bracket_mem_grading hup (proj_mem ℒ 1 b)) hvq]
               refine neg_mem (units_smul_mem _ _ ?_)
               rw [bracket_jacobi _ hvq hup]
               exact add_mem
                 (bracket_mem_bracketSubmodule ℒ (hI.bracket_mem_right _ huI)
                   (hJ.isGradedSubmodule 1 b hbJ))
                 (units_smul_mem _ _
                   (bracket_mem_bracketSubmodule ℒ huI
                     (hJ.bracket_mem_right _ (hJ.isGradedSubmodule 1 b hbJ))))) haI trivial
       | zero => simp
       | add _ _ _ _ iha ihb =>
         rw [map_add, LinearMap.add_apply]; exact add_mem iha ihb
       | smul r _ _ iha =>
         rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r iha⟩

/-- `bracketSubmodule ℒ I J = ⊥` if and only if `[x, y] = 0` for all `x ∈ I` and `y ∈ J`. -/
@[simp, grind =] theorem bracketSubmodule_eq_bot_iff {I J : Submodule R L} :
    bracketSubmodule ℒ I J = ⊥ ↔ ∀ x ∈ I, ∀ y ∈ J, bracket ℒ x y = 0 := by
  rw [← le_bot_iff, bracketSubmodule_le_iff]; simp only [Submodule.mem_bot]

/-- The lower central series of a Lie superalgebra (`0 ↦ ⊤`, `n + 1 ↦ [⊤, γ_n]`). -/
@[expose] def lowerCentralSeries : ℕ → Submodule R L
  | 0 => ⊤
  | n + 1 => bracketSubmodule ℒ ⊤ (lowerCentralSeries n)
@[simp, grind =] theorem lowerCentralSeries_zero : lowerCentralSeries ℒ 0 = ⊤ := rfl
@[simp, grind =] theorem lowerCentralSeries_succ (n : ℕ) :
    lowerCentralSeries ℒ (n + 1) = bracketSubmodule ℒ ⊤ (lowerCentralSeries ℒ n) := rfl

/-- Every term of the lower central series is a graded ideal. -/
theorem isGradedIdeal_lowerCentralSeries : ∀ n : ℕ, IsGradedIdeal ℒ (lowerCentralSeries ℒ n)
  | 0 => isGradedIdeal_top ℒ
  | n + 1 => isGradedIdeal_bracketSubmodule ℒ (isGradedIdeal_top ℒ)
      (isGradedIdeal_lowerCentralSeries n)

/-- The first term of the lower central series is the derived submodule. -/
theorem lowerCentralSeries_one_eq_derivedSubmodule :
    lowerCentralSeries ℒ 1 = derivedSubmodule ℒ := bracketSubmodule_top_top_eq_derivedSubmodule ℒ

/-- The lower central series is antitone. -/
theorem lowerCentralSeries_antitone : Antitone (lowerCentralSeries ℒ) :=
  antitone_nat_of_succ_le fun n ↦
    (bracketSubmodule_le_iff ℒ).mpr fun x _ _ hy ↦
      (isGradedIdeal_lowerCentralSeries ℒ n).bracket_mem_right x hy

/-- A Lie superalgebra `(L, ℒ)` is nilpotent if its lower central series reaches `⊥`. -/
@[expose] def IsNilpotent : Prop := ∃ n : ℕ, lowerCentralSeries ℒ n = ⊥
theorem isNilpotent_def : IsNilpotent ℒ = (∃ n : ℕ, lowerCentralSeries ℒ n = ⊥) := rfl
@[simp, grind =] theorem isNilpotent_iff :
    IsNilpotent ℒ ↔ ∃ n : ℕ, lowerCentralSeries ℒ n = ⊥ := Iff.rfl

/-- In a nilpotent Lie superalgebra, for any strict inclusion `A < B` inside a graded ideal `B`,
there exists a homogeneous `x ∈ B ∩ ℒ i` outside `A` whose brackets with `L` land in `A`. -/
theorem exists_homogeneous_mem_sdiff_bracket_le (hN : IsNilpotent ℒ)
    {A B : Submodule R L} (hB : IsGradedIdeal ℒ B) (hAB : A < B) :
    ∃ (i : ZMod 2) (x : L), x ∈ B ∧ x ∈ ℒ i ∧ x ∉ A ∧ ∀ y : L, bracket ℒ y x ∈ A := by
  classical
  have hex : ∃ k : ℕ, B ⊓ lowerCentralSeries ℒ k ≤ A := let ⟨n, hn⟩ := hN; ⟨n, by simp [hn]⟩
  let k := Nat.find hex
  have hk_spec : B ⊓ lowerCentralSeries ℒ k ≤ A := Nat.find_spec hex
  have hk_ne : k ≠ 0 := fun hk0 ↦
    hAB.not_ge (by simpa only [hk0, lowerCentralSeries_zero, inf_top_eq] using hk_spec)
  rcases Nat.exists_eq_succ_of_ne_zero hk_ne with ⟨m, hm⟩
  have hnot_all : ¬ ∀ v ∈ B ⊓ lowerCentralSeries ℒ m, v ∈ A := Nat.find_min hex (by omega)
  push Not at hnot_all; rcases hnot_all with ⟨v, hv, hvA⟩
  have hBm := isGradedIdeal_inf ℒ hB (isGradedIdeal_lowerCentralSeries ℒ m)
  have hstep (i : ZMod 2) (hi : proj ℒ i v ∉ A) :
      ∃ (j : ZMod 2) (x : L), x ∈ B ∧ x ∈ ℒ j ∧ x ∉ A ∧ ∀ y : L, bracket ℒ y x ∈ A := by
    have hmem := hBm.isGradedSubmodule i v hv
    refine ⟨i, proj ℒ i v, hmem.1, proj_mem ℒ i v, hi, fun y ↦ hk_spec ?_⟩
    rw [hm, lowerCentralSeries_succ]
    exact ⟨hB.bracket_mem_right y hmem.1, bracket_mem_bracketSubmodule ℒ trivial hmem.2⟩
  by_cases h0 : proj ℒ 0 v ∈ A
  · exact hstep 1 fun h1 ↦ hvA (by rw [← proj_zero_add_proj_one ℒ v]; exact A.add_mem h0 h1)
  · exact hstep 0 h0

/-- A submodule `A ≤ L` is a maximal abelian graded ideal of `(L, ℒ)` if it is an abelian graded
ideal that is maximal among all abelian graded ideals. -/
@[expose] def IsMaximalAbelianIdeal (A : Submodule R L) : Prop :=
  IsGradedIdeal ℒ A ∧ IsAbelianSubalgebra ℒ A ∧
    ∀ B : Submodule R L, IsGradedIdeal ℒ B → IsAbelianSubalgebra ℒ B → A ≤ B → B = A
theorem isMaximalAbelianIdeal_def (A : Submodule R L) :
    IsMaximalAbelianIdeal ℒ A = (IsGradedIdeal ℒ A ∧ IsAbelianSubalgebra ℒ A ∧
      ∀ B : Submodule R L, IsGradedIdeal ℒ B → IsAbelianSubalgebra ℒ B → A ≤ B → B = A) := rfl
@[simp, grind =] theorem isMaximalAbelianIdeal_iff {A : Submodule R L} :
    IsMaximalAbelianIdeal ℒ A ↔ IsGradedIdeal ℒ A ∧ IsAbelianSubalgebra ℒ A ∧
      ∀ B : Submodule R L, IsGradedIdeal ℒ B → IsAbelianSubalgebra ℒ B → A ≤ B → B = A := Iff.rfl

/-- Every maximal abelian graded ideal contains the center `centerSubmodule ℒ`. -/
theorem IsMaximalAbelianIdeal.centerSubmodule_le {A : Submodule R L}
    (hA : IsMaximalAbelianIdeal ℒ A) : centerSubmodule ℒ ≤ A := by
  have hsup_ab : IsAbelianSubalgebra ℒ (A ⊔ centerSubmodule ℒ) := fun x hx y hy ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨a₁, ha₁, z₁, hz₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨a₂, ha₂, z₂, hz₂, rfl⟩
    simp only [map_add, LinearMap.add_apply]
    rw [hA.2.1 a₁ ha₁ a₂ ha₂, bracket_eq_zero_of_mem_center_right ℒ a₁ hz₂,
      (mem_centerSubmodule_iff ℒ).mp hz₁ a₂, (mem_centerSubmodule_iff ℒ).mp hz₁ z₂]
    simp only [add_zero]
  exact (hA.2.2 _ (isGradedIdeal_sup ℒ hA.1 (isGradedIdeal_centerSubmodule ℒ))
    hsup_ab le_sup_left) ▸ le_sup_right

/-- If the centralizer of a maximal abelian graded ideal `A` is abelian, it equals `A`. -/
theorem IsMaximalAbelianIdeal.centralizerSubmodule_eq_of_isAbelian {A : Submodule R L}
    (hA : IsMaximalAbelianIdeal ℒ A)
    (hab : IsAbelianSubalgebra ℒ (centralizerSubmodule ℒ (A : Set L))) :
    centralizerSubmodule ℒ (A : Set L) = A :=
  hA.2.2 _ (isGradedIdeal_centralizerSubmodule ℒ hA.1) hab
    ((isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1)

/-- If a maximal abelian graded ideal `A` has centralizer `⊤`, then `A = centerSubmodule ℒ`. -/
theorem IsMaximalAbelianIdeal.eq_centerSubmodule_of_centralizer_eq_top {A : Submodule R L}
    (hA : IsMaximalAbelianIdeal ℒ A) (htop : centralizerSubmodule ℒ (A : Set L) = ⊤) :
    A = centerSubmodule ℒ :=
  le_antisymm (fun _ ha ↦ (mem_centerSubmodule_iff ℒ).mpr fun _ ↦
    bracket_eq_zero_right_of_mem_centralizer ℒ hA.1.isGradedSubmodule (htop ▸ trivial) ha)
    (hA.centerSubmodule_le ℒ)

/-- The adjoint linear endomorphism `ad x = bracket ℒ x : L →ₗ[R] L`. -/
@[expose] def ad (x : L) : L →ₗ[R] L := bracket ℒ x
theorem ad_def (x : L) : ad ℒ x = bracket ℒ x := rfl
@[simp, grind =] theorem ad_apply (x y : L) : ad ℒ x y = bracket ℒ x y := rfl

/-- The sum `M_x = C_L(A) + ker (ad x)` of the centralizer of `A` and the kernel of `ad x`. -/
@[expose] def centralizerKerSum (A : Submodule R L) (x : L) : Submodule R L :=
  centralizerSubmodule ℒ (A : Set L) ⊔ LinearMap.ker (ad ℒ x)
theorem centralizerKerSum_def (A : Submodule R L) (x : L) :
    centralizerKerSum ℒ A x = centralizerSubmodule ℒ (A : Set L) ⊔ LinearMap.ker (ad ℒ x) := rfl

/-- `[L, L] ∩ L₁ = ⊥` if and only if `[L₀, L₁] = 0`. -/
theorem bracket_zero_one_eq_zero_of_derived_inf_one_eq_bot :
    derivedSubmodule ℒ ⊓ ℒ 1 = ⊥ ↔ ∀ x ∈ ℒ 0, ∀ y ∈ ℒ 1, bracket ℒ x y = 0 := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h ↦ eq_bot_iff.mpr ((inf_le_inf_right (ℒ 1) ?_).trans
    (Superalgebra.inf_eq_bot ℒ).le)⟩
  · have hmem : bracket ℒ x y ∈ derivedSubmodule ℒ ⊓ ℒ 1 :=
      ⟨bracket_mem_derivedSubmodule ℒ x y, by simpa using bracket_mem_grading hx hy⟩
    rwa [h, Submodule.mem_bot] at hmem
  · exact (derivedSubmodule_le_iff ℒ).mpr fun x y ↦ bilinear_mem_of_graded ℒ (I := ⊤) (J := ⊤)
      (fun a b ↦ bracket ℒ a b) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun {p q a b} _ hap _ hbq ↦ by
        rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl
        · simpa using bracket_mem_grading hap hbq
        · rw [h a hap b hbq]; exact zero_mem _
        · rw [(bracket_eq_zero_comm_of_mem ℒ hbq hap).mp (h b hbq a hap)]; exact zero_mem _
        · simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using bracket_mem_grading hap hbq)
      trivial trivial

/-- `[L, L] ∩ L₀ = ⊥` if and only if `[L₀, L₀] = 0` and `[L₁, L₁] = 0`. -/
theorem bracket_even_odd_self_eq_zero_of_derived_inf_zero_eq_bot :
    derivedSubmodule ℒ ⊓ ℒ 0 = ⊥ ↔
      (∀ x ∈ ℒ 0, ∀ y ∈ ℒ 0, bracket ℒ x y = 0) ∧ (∀ x ∈ ℒ 1, ∀ y ∈ ℒ 1, bracket ℒ x y = 0) := by
  refine ⟨fun h ↦ ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩, fun ⟨h00, h11⟩ ↦ ?_⟩
  · have h0 : bracket ℒ x y ∈ ℒ 0 := by simpa only [add_zero] using bracket_mem_grading hx hy
    have hmem : bracket ℒ x y ∈ (⊥ : Submodule R L) := h ▸ ⟨bracket_mem_derivedSubmodule ℒ x y, h0⟩
    rwa [Submodule.mem_bot] at hmem
  · have h0 : bracket ℒ x y ∈ ℒ 0 := by
      simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using bracket_mem_grading hx hy
    have hmem : bracket ℒ x y ∈ (⊥ : Submodule R L) := h ▸ ⟨bracket_mem_derivedSubmodule ℒ x y, h0⟩
    rwa [Submodule.mem_bot] at hmem
  · have hbot : ℒ 1 ⊓ ℒ 0 = ⊥ := by rw [inf_comm]; exact Superalgebra.inf_eq_bot ℒ
    refine eq_bot_iff.mpr ((inf_le_inf_right (ℒ 0) ?_).trans hbot.le)
    exact (derivedSubmodule_le_iff ℒ).mpr fun x y ↦ bilinear_mem_of_graded ℒ (I := ⊤) (J := ⊤)
      (fun a b ↦ bracket ℒ a b) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun {p q a b} _ hap _ hbq ↦ by
        rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl
        · rw [h00 a hap b hbq]; exact zero_mem _
        · simpa only [zero_add] using bracket_mem_grading hap hbq
        · simpa only [add_zero] using bracket_mem_grading hap hbq
        · rw [h11 a hap b hbq]; exact zero_mem _) trivial trivial

end GradedIdeal

/-! ### Superdimension and quotient Lie superalgebras -/

section SuperdimDef
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L)

/-- The superdimension `(dim (S ∩ L₀), dim (S ∩ L₁))` of a subspace `S` of a superspace `(L, ℒ)`. -/
@[expose] noncomputable def superdim (S : Submodule K L) : ℕ × ℕ :=
  (Module.finrank K ↥(S ⊓ ℒ 0), Module.finrank K ↥(S ⊓ ℒ 1))
theorem superdim_def (S : Submodule K L) :
    superdim ℒ S = (Module.finrank K ↥(S ⊓ ℒ 0), Module.finrank K ↥(S ⊓ ℒ 1)) := rfl
@[simp, grind =] theorem superdim_fst (S : Submodule K L) :
    (superdim ℒ S).1 = Module.finrank K ↥(S ⊓ ℒ 0) := rfl
@[simp, grind =] theorem superdim_snd (S : Submodule K L) :
    (superdim ℒ S).2 = Module.finrank K ↥(S ⊓ ℒ 1) := rfl

/-- The superdimension `(dim (L₀ + I)/I, dim (L₁ + I)/I)` of the quotient `L ⧸ I`. -/
@[expose] noncomputable def quotSuperdim (I : Submodule K L) : ℕ × ℕ :=
  (Module.finrank K ↥((ℒ 0).map I.mkQ), Module.finrank K ↥((ℒ 1).map I.mkQ))
theorem quotSuperdim_def (I : Submodule K L) :
    quotSuperdim ℒ I =
      (Module.finrank K ↥((ℒ 0).map I.mkQ), Module.finrank K ↥((ℒ 1).map I.mkQ)) := rfl
@[simp, grind =] theorem quotSuperdim_fst (I : Submodule K L) :
    (quotSuperdim ℒ I).1 = Module.finrank K ↥((ℒ 0).map I.mkQ) := rfl
@[simp, grind =] theorem quotSuperdim_snd (I : Submodule K L) :
    (quotSuperdim ℒ I).2 = Module.finrank K ↥((ℒ 1).map I.mkQ) := rfl

/-- Rank-nullity on the even component: `dim (L ⧸ I)₀ + dim (I ∩ L₀) = dim L₀`. -/
theorem quotSuperdim_fst_add_superdim_fst [Module.Finite K L] (I : Submodule K L) :
    (quotSuperdim ℒ I).1 + (superdim ℒ I).1 = Module.finrank K ↥(ℒ 0) :=
  finrank_map_mkQ_add_finrank_inf I (ℒ 0)

/-- Rank-nullity on the odd component: `dim (L ⧸ I)₁ + dim (I ∩ L₁) = dim L₁`. -/
theorem quotSuperdim_snd_add_superdim_snd [Module.Finite K L] (I : Submodule K L) :
    (quotSuperdim ℒ I).2 + (superdim ℒ I).2 = Module.finrank K ↥(ℒ 1) :=
  finrank_map_mkQ_add_finrank_inf I (ℒ 1)

end SuperdimDef

section SuperdimProps
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]

/-- For a graded subspace `S` of a finite-dimensional superspace, the components of `superdim ℒ S`
sum to `Module.finrank K S`. -/
theorem superdim_add_eq_finrank {S : Submodule K L} (hS : IsGradedSubmodule ℒ S) :
    (superdim ℒ S).1 + (superdim ℒ S).2 = Module.finrank K S := by
  have hsup : (S ⊓ ℒ 0) ⊔ (S ⊓ ℒ 1) = S :=
    le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ by
      rw [← proj_zero_add_proj_one ℒ x]
      exact Submodule.add_mem_sup ⟨hS 0 x hx, proj_mem ℒ 0 x⟩ ⟨hS 1 x hx, proj_mem ℒ 1 x⟩
  have hinf : (S ⊓ ℒ 0) ⊓ (S ⊓ ℒ 1) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    have h01 : x ∈ ℒ 0 ⊓ ℒ 1 := ⟨hx.1.2, hx.2.2⟩; rwa [Superalgebra.inf_eq_bot ℒ] at h01
  have h := Submodule.finrank_sup_add_finrank_inf_eq (S ⊓ ℒ 0) (S ⊓ ℒ 1)
  rw [hsup, hinf, finrank_bot, add_zero] at h; exact h.symm

/-- A graded subspace of a finite-dimensional superspace has superdimension `(0, 0)` iff `S = ⊥`. -/
theorem superdim_eq_zero_iff {S : Submodule K L} (hS : IsGradedSubmodule ℒ S) :
    superdim ℒ S = (0, 0) ↔ S = ⊥ := by
  rw [Prod.ext_iff, ← Nat.add_eq_zero_iff, superdim_add_eq_finrank ℒ hS, Submodule.finrank_eq_zero]

/-- For a graded subspace `I` of a finite-dimensional superspace `(L, ℒ)`, the components of
`quotSuperdim ℒ I` sum to `Module.finrank K (L ⧸ I)`. -/
theorem quotSuperdim_add_eq_finrank_quotient {I : Submodule K L} (hI : IsGradedSubmodule ℒ I) :
    (quotSuperdim ℒ I).1 + (quotSuperdim ℒ I).2 = Module.finrank K (L ⧸ I) := by
  let _ := decompositionQuotientGrading ℒ hI
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (quotientGrading ℒ I 0) (quotientGrading ℒ I 1)
  rw [Superalgebra.sup_eq_top (quotientGrading ℒ I), Superalgebra.inf_eq_bot (quotientGrading ℒ I),
    finrank_top, finrank_bot, add_zero, quotientGrading_def, quotientGrading_def] at h
  exact h.symm

end SuperdimProps

section QuotientLieSuperalgebra
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The lower central series of `L ⧸ I` equals the image of the lower central series of `L`. -/
theorem lowerCentralSeries_quotient_eq_map {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (n : ℕ) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    lowerCentralSeries (quotientGrading ℒ I) n = (lowerCentralSeries ℒ n).map I.mkQ := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  induction n with
  | zero =>
    change lowerCentralSeries (quotientGrading ℒ I) 0 = (lowerCentralSeries ℒ 0).map I.mkQ
    rw [lowerCentralSeries_zero, lowerCentralSeries_zero, Submodule.map_top,
      LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective I)]
  | succ n ih =>
    change lowerCentralSeries (quotientGrading ℒ I) (n + 1) =
      (lowerCentralSeries ℒ (n + 1)).map I.mkQ
    rw [lowerCentralSeries_succ, lowerCentralSeries_succ, ih]
    refine le_antisymm ((bracketSubmodule_le_iff _).mpr fun q₁ _ _ ⟨y, hy, hqy⟩ ↦ ?_) ?_
    · rcases Submodule.mkQ_surjective I q₁ with ⟨x, rfl⟩
      subst hqy
      exact ⟨bracket ℒ x y, bracket_mem_bracketSubmodule ℒ trivial hy,
        (quotientLieSuperalgebra_bracket_mk ℒ hI x y).symm⟩
    · rw [Submodule.map_le_iff_le_comap, bracketSubmodule_le_iff]
      intro x _ y hy
      rw [Submodule.mem_comap, Submodule.mkQ_apply, ← quotientLieSuperalgebra_bracket_mk ℒ hI x y]
      exact bracket_mem_bracketSubmodule (quotientGrading ℒ I)
        (x := I.mkQ x) (I := ⊤) (J := (lowerCentralSeries ℒ n).map I.mkQ) trivial ⟨y, hy, rfl⟩

/-- The derived submodule of `L ⧸ I` is the image of `derivedSubmodule ℒ` under `I.mkQ`. -/
theorem derivedSubmodule_quotient_eq_map {I : Submodule R L} (hI : IsGradedIdeal ℒ I) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    derivedSubmodule (quotientGrading ℒ I) = (derivedSubmodule ℒ).map I.mkQ := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  simpa only [lowerCentralSeries_one_eq_derivedSubmodule] using
    lowerCentralSeries_quotient_eq_map ℒ hI 1

/-- Every quotient of a nilpotent Lie superalgebra by a graded ideal is nilpotent. -/
theorem isNilpotent_quotient {I : Submodule R L} (hI : IsGradedIdeal ℒ I) (hN : IsNilpotent ℒ) :
    let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hI
    IsNilpotent (quotientGrading ℒ I) := by
  let _ := decompositionQuotientGrading ℒ hI.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hI
  rcases hN with ⟨n, hn⟩
  exact ⟨n, by rw [lowerCentralSeries_quotient_eq_map ℒ hI n, hn, Submodule.map_bot]⟩

end QuotientLieSuperalgebra

/-! ### Breadth, parity-typed superbreadth, and maximal abelian ideal existence -/

section Breadth
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- The breadth `b(x) = dim (im (ad x))` of an element `x : L`. -/
@[expose] noncomputable def elemBreadth (x : L) : ℕ :=
  Module.finrank K (LinearMap.range (ad ℒ x))
theorem elemBreadth_def (x : L) : elemBreadth ℒ x = Module.finrank K (LinearMap.range (ad ℒ x)) :=
  rfl

/-- The relative breadth `b_A(x) = dim (im (ad x|_A))` of `x : L` on a subspace `A ≤ L`. -/
@[expose] noncomputable def subBreadthElem (A : Submodule K L) (x : L) : ℕ :=
  Module.finrank K (LinearMap.range ((ad ℒ x).domRestrict A))
theorem subBreadthElem_def (A : Submodule K L) (x : L) :
    subBreadthElem ℒ A x = Module.finrank K (LinearMap.range ((ad ℒ x).domRestrict A)) := rfl

/-- The total breadth `b(L) = max_{x ∈ L} b(x)` of a Lie superalgebra `(L, ℒ)`. -/
@[expose] noncomputable def totalBreadth : ℕ := sSup (Set.range (elemBreadth ℒ))
theorem totalBreadth_def : totalBreadth ℒ = sSup (Set.range (elemBreadth ℒ)) := rfl

/-- The relative breadth `b_A(L) = max_{x ∈ L} b_A(x)` of a subspace `A ≤ L`. -/
@[expose] noncomputable def subTotalBreadth (A : Submodule K L) : ℕ :=
  sSup (Set.range (subBreadthElem ℒ A))
theorem subTotalBreadth_def (A : Submodule K L) :
    subTotalBreadth ℒ A = sSup (Set.range (subBreadthElem ℒ A)) := rfl

/-- The set `T_A = {x ∈ L | b_A(x) = 1}` of elements of relative breadth `1` on `A`. -/
@[expose] def unitSubBreadthSet (A : Submodule K L) : Set L :=
  {x : L | subBreadthElem ℒ A x = 1}
theorem unitSubBreadthSet_def (A : Submodule K L) :
    unitSubBreadthSet ℒ A = {x : L | subBreadthElem ℒ A x = 1} := rfl
@[simp, grind =] theorem mem_unitSubBreadthSet_iff {A : Submodule K L} {x : L} :
    x ∈ unitSubBreadthSet ℒ A ↔ subBreadthElem ℒ A x = 1 := Iff.rfl

/-- Parity-typed superbreadth `b(L) = (r, s)` (`main.tex:92-106`): total breadth `r + s`, with
`r = 0` (resp. `s = 0`) iff the even (resp. odd) derived subspace vanishes. This uniquely
determines `(r, s)` for all pure-parity pairs `(n, 0)` and `(0, m)` and all `r + s ≤ 2`
(covering every theorem in `main.tex`), while for `r, s ≥ 1` with `r + s ≥ 3` it records only
`totalBreadth ℒ = r + s` and nonzero parity components of `[L, L]`. -/
@[expose] def HasSuperbreadth (r s : ℕ) : Prop :=
  totalBreadth ℒ = r + s ∧
    (r = 0 ↔ derivedSubmodule ℒ ⊓ ℒ 0 = ⊥) ∧ (s = 0 ↔ derivedSubmodule ℒ ⊓ ℒ 1 = ⊥)
theorem hasSuperbreadth_def (r s : ℕ) : HasSuperbreadth ℒ r s = (totalBreadth ℒ = r + s ∧
    (r = 0 ↔ derivedSubmodule ℒ ⊓ ℒ 0 = ⊥) ∧ (s = 0 ↔ derivedSubmodule ℒ ⊓ ℒ 1 = ⊥)) := rfl
@[simp, grind =] theorem hasSuperbreadth_iff {r s : ℕ} :
    HasSuperbreadth ℒ r s ↔ totalBreadth ℒ = r + s ∧
      (r = 0 ↔ derivedSubmodule ℒ ⊓ ℒ 0 = ⊥) ∧ (s = 0 ↔ derivedSubmodule ℒ ⊓ ℒ 1 = ⊥) := Iff.rfl

/-- Parity-typed relative superbreadth `b_A(L) = (r, s)` on a subspace `A ≤ L`: relative total
breadth `r + s`, with `r = 0` (resp. `s = 0`) iff `[L, A] ⊓ L₀ = ⊥` (resp. `L₁ = ⊥`). -/
@[expose] def HasSubSuperbreadth (A : Submodule K L) (r s : ℕ) : Prop :=
  subTotalBreadth ℒ A = r + s ∧
    (r = 0 ↔ bracketSubmodule ℒ ⊤ A ⊓ ℒ 0 = ⊥) ∧ (s = 0 ↔ bracketSubmodule ℒ ⊤ A ⊓ ℒ 1 = ⊥)
theorem hasSubSuperbreadth_def (A : Submodule K L) (r s : ℕ) :
    HasSubSuperbreadth ℒ A r s = (subTotalBreadth ℒ A = r + s ∧
      (r = 0 ↔ bracketSubmodule ℒ ⊤ A ⊓ ℒ 0 = ⊥) ∧
      (s = 0 ↔ bracketSubmodule ℒ ⊤ A ⊓ ℒ 1 = ⊥)) := rfl
@[simp, grind =] theorem hasSubSuperbreadth_iff {A : Submodule K L} {r s : ℕ} :
    HasSubSuperbreadth ℒ A r s ↔ subTotalBreadth ℒ A = r + s ∧
      (r = 0 ↔ bracketSubmodule ℒ ⊤ A ⊓ ℒ 0 = ⊥) ∧ (s = 0 ↔ bracketSubmodule ℒ ⊤ A ⊓ ℒ 1 = ⊥) :=
  Iff.rfl

/-- Parity-typed element superbreadth `b(x) = (r, s)` for an element `x : L`: element breadth
`r + s`, with `r = 0` (resp. `s = 0`) iff the even (resp. odd) projection of `im (ad x)`
vanishes. -/
@[expose] def HasElemSuperbreadth (x : L) (r s : ℕ) : Prop :=
  elemBreadth ℒ x = r + s ∧ (r = 0 ↔ (LinearMap.range (ad ℒ x)).map (proj ℒ 0) = ⊥) ∧
    (s = 0 ↔ (LinearMap.range (ad ℒ x)).map (proj ℒ 1) = ⊥)
theorem hasElemSuperbreadth_def (x : L) (r s : ℕ) :
    HasElemSuperbreadth ℒ x r s = (elemBreadth ℒ x = r + s ∧
      (r = 0 ↔ (LinearMap.range (ad ℒ x)).map (proj ℒ 0) = ⊥) ∧
      (s = 0 ↔ (LinearMap.range (ad ℒ x)).map (proj ℒ 1) = ⊥)) := rfl
@[simp, grind =] theorem hasElemSuperbreadth_iff {x : L} {r s : ℕ} :
    HasElemSuperbreadth ℒ x r s ↔ elemBreadth ℒ x = r + s ∧
      (r = 0 ↔ (LinearMap.range (ad ℒ x)).map (proj ℒ 0) = ⊥) ∧
      (s = 0 ↔ (LinearMap.range (ad ℒ x)).map (proj ℒ 1) = ⊥) := Iff.rfl

end Breadth

section BreadthFinite
variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- Every finite-dimensional Lie superalgebra over a field has a maximal abelian graded ideal. -/
theorem exists_isMaximalAbelianIdeal : ∃ A : Submodule K L, IsMaximalAbelianIdeal ℒ A := by
  let S : Set ℕ :=
    {n | ∃ A : Submodule K L, IsGradedIdeal ℒ A ∧ IsAbelianSubalgebra ℒ A ∧ Module.finrank K A = n}
  have hne : S.Nonempty := ⟨0, ⊥, isGradedIdeal_bot ℒ, isAbelianSubalgebra_bot ℒ, finrank_bot K L⟩
  have hbdd : BddAbove S :=
    ⟨Module.finrank K L, by rintro _ ⟨A, _, _, rfl⟩; exact Submodule.finrank_le A⟩
  rcases Nat.sSup_mem hne hbdd with ⟨A, hA_ideal, hA_ab, hA_dim⟩
  refine ⟨A, hA_ideal, hA_ab, fun B hB_ideal hB_ab hAB ↦ ?_⟩
  by_contra hne_eq
  have hdim_lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hAB (Ne.symm hne_eq))
  have hdim_le : Module.finrank K B ≤ sSup S := le_csSup hbdd ⟨B, hB_ideal, hB_ab, rfl⟩
  omega

/-- The breadth of every element is bounded above by `dim [L, L]`. -/
theorem elemBreadth_le_finrank_derivedSubmodule (x : L) :
    elemBreadth ℒ x ≤ Module.finrank K (derivedSubmodule ℒ) :=
  Submodule.finrank_mono fun _ ⟨y, hy⟩ ↦ by
    rw [← hy, ad_apply]; exact bracket_mem_derivedSubmodule ℒ x y

/-- The set of element breadths is bounded above in `ℕ`. -/
theorem bddAbove_range_elemBreadth : BddAbove (Set.range (elemBreadth ℒ)) :=
  ⟨Module.finrank K (derivedSubmodule ℒ),
    fun _ ⟨x, hx⟩ ↦ hx ▸ elemBreadth_le_finrank_derivedSubmodule ℒ x⟩

/-- In a finite-dimensional Lie superalgebra, `totalBreadth ℒ` is attained at some `x : L`. -/
theorem exists_elemBreadth_eq_totalBreadth : ∃ x : L, elemBreadth ℒ x = totalBreadth ℒ :=
  Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_elemBreadth ℒ)

/-- Every element's breadth is at most `totalBreadth ℒ`. -/
theorem elemBreadth_le_totalBreadth (x : L) : elemBreadth ℒ x ≤ totalBreadth ℒ :=
  le_csSup (bddAbove_range_elemBreadth ℒ) ⟨x, rfl⟩

/-- `totalBreadth ℒ ≤ n` if and only if `elemBreadth ℒ x ≤ n` for all `x : L`. -/
theorem totalBreadth_le_iff {n : ℕ} : totalBreadth ℒ ≤ n ↔ ∀ x : L, elemBreadth ℒ x ≤ n := by
  rw [totalBreadth_def, csSup_le_iff (bddAbove_range_elemBreadth ℒ) (Set.range_nonempty _)]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- The total breadth is at most `dim [L, L]`. -/
theorem totalBreadth_le_finrank_derivedSubmodule :
    totalBreadth ℒ ≤ Module.finrank K (derivedSubmodule ℒ) :=
  (totalBreadth_le_iff ℒ).mpr (elemBreadth_le_finrank_derivedSubmodule ℒ)

/-- Relative breadth of `x` on `A` is at most the full breadth `elemBreadth ℒ x`. -/
theorem subBreadthElem_le_elemBreadth (A : Submodule K L) (x : L) :
    subBreadthElem ℒ A x ≤ elemBreadth ℒ x := Submodule.finrank_mono fun _ ⟨y, hy⟩ ↦ ⟨y.1, hy⟩
/-- The set of relative breadths `b_A(x)` is bounded above in `ℕ`. -/
theorem bddAbove_range_subBreadthElem (A : Submodule K L) :
    BddAbove (Set.range (subBreadthElem ℒ A)) :=
  ⟨totalBreadth ℒ, fun _ ⟨x, hx⟩ ↦
    hx ▸ (subBreadthElem_le_elemBreadth ℒ A x).trans (elemBreadth_le_totalBreadth ℒ x)⟩
/-- In a finite-dimensional Lie superalgebra, `subTotalBreadth ℒ A` is attained at some `x : L`. -/
theorem exists_subBreadthElem_eq_subTotalBreadth (A : Submodule K L) :
    ∃ x : L, subBreadthElem ℒ A x = subTotalBreadth ℒ A :=
  Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_subBreadthElem ℒ A)
/-- Every element's relative breadth on `A` is at most `subTotalBreadth ℒ A`. -/
theorem subBreadthElem_le_subTotalBreadth (A : Submodule K L) (x : L) :
    subBreadthElem ℒ A x ≤ subTotalBreadth ℒ A :=
  le_csSup (bddAbove_range_subBreadthElem ℒ A) ⟨x, rfl⟩
/-- `subTotalBreadth ℒ A ≤ n` if and only if `subBreadthElem ℒ A x ≤ n` for all `x : L`. -/
theorem subTotalBreadth_le_iff {A : Submodule K L} {n : ℕ} :
    subTotalBreadth ℒ A ≤ n ↔ ∀ x : L, subBreadthElem ℒ A x ≤ n := by
  rw [subTotalBreadth_def, csSup_le_iff (bddAbove_range_subBreadthElem ℒ A) (Set.range_nonempty _)]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
/-- Relative total breadth on `A` is at most `totalBreadth ℒ`. -/
theorem subTotalBreadth_le_totalBreadth (A : Submodule K L) :
    subTotalBreadth ℒ A ≤ totalBreadth ℒ :=
  (subTotalBreadth_le_iff ℒ).mpr fun x ↦
    (subBreadthElem_le_elemBreadth ℒ A x).trans (elemBreadth_le_totalBreadth ℒ x)
/-- Rank-nullity for `ad ℒ x`: `b(x) + dim ker (ad x) = dim L`. -/
theorem elemBreadth_add_finrank_ker_ad (x : L) :
    elemBreadth ℒ x + Module.finrank K (LinearMap.ker (ad ℒ x)) = Module.finrank K L :=
  LinearMap.finrank_range_add_finrank_ker (ad ℒ x)
/-- Rank-nullity for `(ad ℒ x).domRestrict A`: `b_A(x) + dim ker (ad x|_A) = dim A`. -/
theorem subBreadthElem_add_finrank_ker_ad_domRestrict (A : Submodule K L) (x : L) :
    subBreadthElem ℒ A x + Module.finrank K (LinearMap.ker ((ad ℒ x).domRestrict A)) =
      Module.finrank K A := LinearMap.finrank_range_add_finrank_ker ((ad ℒ x).domRestrict A)

/-- An element has breadth `0` if and only if it belongs to `centerSubmodule ℒ`. -/
theorem elemBreadth_eq_zero_iff_mem_center {x : L} :
    elemBreadth ℒ x = 0 ↔ x ∈ centerSubmodule ℒ := by
  rw [elemBreadth_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, mem_centerSubmodule_iff]
  exact ⟨fun h y ↦ by simpa only [ad_apply, LinearMap.zero_apply] using LinearMap.congr_fun h y,
    fun h ↦ LinearMap.ext fun y ↦ by simpa only [ad_apply, LinearMap.zero_apply] using h y⟩

/-- An element has relative breadth `0` on `A` if and only if it centralizes `A`. -/
theorem subBreadthElem_eq_zero_iff_mem_centralizer {A : Submodule K L} {x : L} :
    subBreadthElem ℒ A x = 0 ↔ x ∈ centralizerSubmodule ℒ (A : Set L) := by
  rw [subBreadthElem_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    mem_centralizerSubmodule_iff]
  exact ⟨fun h y hy ↦ by simpa using LinearMap.congr_fun h ⟨y, hy⟩,
    fun h ↦ LinearMap.ext fun y ↦ by simpa using h y.1 y.2⟩

/-- `[L, L] ∩ L₀ = ⊥` if and only if `(superdim ℒ [L, L]).1 = 0`. -/
theorem derived_inf_zero_eq_bot_iff_superdim_fst_eq_zero :
    derivedSubmodule ℒ ⊓ ℒ 0 = ⊥ ↔ (superdim ℒ (derivedSubmodule ℒ)).1 = 0 :=
  (Submodule.finrank_eq_zero (S := derivedSubmodule ℒ ⊓ ℒ 0)).symm

/-- `[L, L] ∩ L₁ = ⊥` if and only if `(superdim ℒ [L, L]).2 = 0`. -/
theorem derived_inf_one_eq_bot_iff_superdim_snd_eq_zero :
    derivedSubmodule ℒ ⊓ ℒ 1 = ⊥ ↔ (superdim ℒ (derivedSubmodule ℒ)).2 = 0 :=
  (Submodule.finrank_eq_zero (S := derivedSubmodule ℒ ⊓ ℒ 1)).symm

end BreadthFinite

/-! ### Invariants under Lie superalgebra isomorphism (`LieSuperalgebra.Equiv`) -/

section EquivInvariants

section Basic
variable {R L₁ L₂ : Type*} [CommRing R] [AddCommGroup L₁] [Module R L₁]
  [AddCommGroup L₂] [Module R L₂]
  {ℒ₁ : ZMod 2 → Submodule R L₁} [DirectSum.Decomposition ℒ₁] [LieSuperalgebra R ℒ₁]
  {ℒ₂ : ZMod 2 → Submodule R L₂} [DirectSum.Decomposition ℒ₂] [LieSuperalgebra R ℒ₂]

/-- A Lie superalgebra isomorphism maps each homogeneous piece `ℒ₁ i` onto `ℒ₂ i`. -/
theorem equiv_map_grading (e : ℒ₁ ≃ₗₛ[R] ℒ₂) (i : ZMod 2) :
    (ℒ₁ i).map e.toLinearEquiv.toLinearMap = ℒ₂ i :=
  le_antisymm (fun _ ⟨_, hx, hx'⟩ ↦ hx' ▸ e.map_mem hx)
    fun y hy ↦ ⟨e.symm y, e.symm.map_mem hy, e.apply_symm_apply y⟩

/-- A Lie superalgebra isomorphism commutes with `bracketSubmodule`. -/
theorem equiv_map_bracketSubmodule (e : ℒ₁ ≃ₗₛ[R] ℒ₂) (I J : Submodule R L₁) :
    (bracketSubmodule ℒ₁ I J).map e.toLinearEquiv.toLinearMap =
      bracketSubmodule ℒ₂
        (I.map e.toLinearEquiv.toLinearMap) (J.map e.toLinearEquiv.toLinearMap) := by
  refine le_antisymm ?_ ((bracketSubmodule_le_iff ℒ₂).mpr fun _ ⟨x, hx, hqx⟩ _ ⟨y, hy, hqy⟩ ↦
    hqx ▸ hqy ▸ ⟨bracket ℒ₁ x y, bracket_mem_bracketSubmodule ℒ₁ hx hy, e.map_bracket x y⟩)
  rw [Submodule.map_le_iff_le_comap, bracketSubmodule_le_iff]
  intro x hx y hy
  change e (bracket ℒ₁ x y) ∈ bracketSubmodule ℒ₂
    (I.map e.toLinearEquiv.toLinearMap) (J.map e.toLinearEquiv.toLinearMap)
  rw [e.map_bracket]; exact bracket_mem_bracketSubmodule ℒ₂ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- A Lie superalgebra isomorphism maps `derivedSubmodule ℒ₁` onto `derivedSubmodule ℒ₂`. -/
theorem equiv_map_derivedSubmodule (e : ℒ₁ ≃ₗₛ[R] ℒ₂) :
    (derivedSubmodule ℒ₁).map e.toLinearEquiv.toLinearMap = derivedSubmodule ℒ₂ := by
  rw [← bracketSubmodule_top_top_eq_derivedSubmodule ℒ₁,
    ← bracketSubmodule_top_top_eq_derivedSubmodule ℒ₂, equiv_map_bracketSubmodule,
    Submodule.map_top, LinearEquiv.range]

/-- A Lie superalgebra isomorphism maps `centerSubmodule ℒ₁` onto `centerSubmodule ℒ₂`. -/
theorem equiv_map_centerSubmodule (e : ℒ₁ ≃ₗₛ[R] ℒ₂) :
    (centerSubmodule ℒ₁).map e.toLinearEquiv.toLinearMap = centerSubmodule ℒ₂ := by
  ext y; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_centerSubmodule_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ z ↦ ?_, fun hy ↦ ⟨e.symm y, fun z ↦ e.toLinearEquiv.injective ?_,
    e.apply_symm_apply y⟩⟩
  · rw [← hxy, ← e.apply_symm_apply z]
    change bracket ℒ₂ (e x) (e (e.symm z)) = 0
    rw [← e.map_bracket, hx (e.symm z), map_zero]
  · change e (bracket ℒ₁ (e.symm y) z) = e 0
    rw [e.map_bracket, e.apply_symm_apply, map_zero]; exact hy (e z)

/-- A Lie superalgebra isomorphism preserves every term of the lower central series. -/
theorem equiv_map_lowerCentralSeries (e : ℒ₁ ≃ₗₛ[R] ℒ₂) :
    ∀ n : ℕ, (lowerCentralSeries ℒ₁ n).map e.toLinearEquiv.toLinearMap = lowerCentralSeries ℒ₂ n
  | 0 => by
    rw [lowerCentralSeries_zero, lowerCentralSeries_zero, Submodule.map_top, LinearEquiv.range]
  | n + 1 => by
    rw [lowerCentralSeries_succ, lowerCentralSeries_succ, equiv_map_bracketSubmodule,
      Submodule.map_top, LinearEquiv.range, equiv_map_lowerCentralSeries e n]

/-- Nilpotency is invariant under Lie superalgebra isomorphism. -/
theorem equiv_isNilpotent_iff (e : ℒ₁ ≃ₗₛ[R] ℒ₂) :
    IsNilpotent ℒ₁ ↔ IsNilpotent ℒ₂ :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨n, by rw [← equiv_map_lowerCentralSeries e n, hn, Submodule.map_bot]⟩,
   fun ⟨n, hn⟩ ↦ ⟨n, by rw [← equiv_map_lowerCentralSeries e.symm n, hn, Submodule.map_bot]⟩⟩

end Basic

section Invariants
variable {K L₁ L₂ : Type*} [Field K] [AddCommGroup L₁] [Module K L₁] [AddCommGroup L₂] [Module K L₂]
  {ℒ₁ : ZMod 2 → Submodule K L₁} [DirectSum.Decomposition ℒ₁] [LieSuperalgebra K ℒ₁]
  {ℒ₂ : ZMod 2 → Submodule K L₂} [DirectSum.Decomposition ℒ₂] [LieSuperalgebra K ℒ₂]

/-- A Lie superalgebra isomorphism preserves the superdimension of every subspace `S ≤ L₁`. -/
theorem equiv_superdim_map (e : ℒ₁ ≃ₗₛ[K] ℒ₂) (S : Submodule K L₁) :
    superdim ℒ₂ (S.map e.toLinearEquiv.toLinearMap) = superdim ℒ₁ S := by
  have hdim (i : ZMod 2) : Module.finrank K ↥(S.map e.toLinearEquiv.toLinearMap ⊓ ℒ₂ i) =
      Module.finrank K ↥(S ⊓ ℒ₁ i) := by
    rw [← equiv_map_grading e i, ← Submodule.map_inf _ e.toLinearEquiv.injective]
    exact (e.toLinearEquiv.submoduleMap (S ⊓ ℒ₁ i)).finrank_eq.symm
  exact Prod.ext (hdim 0) (hdim 1)

/-- A Lie superalgebra isomorphism preserves quotient superdimensions. -/
theorem equiv_quotSuperdim_map (e : ℒ₁ ≃ₗₛ[K] ℒ₂) (I : Submodule K L₁) :
    quotSuperdim ℒ₂ (I.map e.toLinearEquiv.toLinearMap) = quotSuperdim ℒ₁ I := by
  let qEquiv : (L₁ ⧸ I) ≃ₗ[K] (L₂ ⧸ I.map e.toLinearEquiv.toLinearMap) :=
    Submodule.Quotient.equiv I (I.map e.toLinearEquiv.toLinearMap) e.toLinearEquiv rfl
  have hdim (i : ZMod 2) : Module.finrank K ↥((ℒ₂ i).map (I.map e.toLinearEquiv.toLinearMap).mkQ) =
      Module.finrank K ↥((ℒ₁ i).map I.mkQ) := by
    have hmap : ((ℒ₁ i).map I.mkQ).map qEquiv.toLinearMap =
        (ℒ₂ i).map (I.map e.toLinearEquiv.toLinearMap).mkQ := by
      rw [← equiv_map_grading e i, ← Submodule.map_comp, ← Submodule.map_comp]; congr 1
    rw [← hmap]; exact (qEquiv.submoduleMap ((ℒ₁ i).map I.mkQ)).finrank_eq.symm
  exact Prod.ext (hdim 0) (hdim 1)

/-- A Lie superalgebra isomorphism preserves the breadth of every element. -/
theorem equiv_elemBreadth_map (e : ℒ₁ ≃ₗₛ[K] ℒ₂) (x : L₁) :
    elemBreadth ℒ₂ (e x) = elemBreadth ℒ₁ x := by
  have hrange : (LinearMap.range (ad ℒ₁ x)).map e.toLinearEquiv.toLinearMap =
      LinearMap.range (ad ℒ₂ (e x)) := by
    ext z; simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_range, ad_apply]
    exact ⟨fun ⟨_, ⟨y, hy⟩, hz⟩ ↦ ⟨e y, by rw [← e.map_bracket, hy]; exact hz⟩,
      fun ⟨y, hy⟩ ↦ ⟨bracket ℒ₁ x (e.symm y), ⟨e.symm y, rfl⟩,
        by change e (bracket ℒ₁ x (e.symm y)) = z; rw [e.map_bracket, e.apply_symm_apply, hy]⟩⟩
  rw [elemBreadth_def, elemBreadth_def, ← hrange]
  exact (e.toLinearEquiv.submoduleMap (LinearMap.range (ad ℒ₁ x))).finrank_eq.symm

/-- A Lie superalgebra isomorphism preserves `totalBreadth`. -/
theorem equiv_totalBreadth_eq (e : ℒ₁ ≃ₗₛ[K] ℒ₂) :
    totalBreadth ℒ₁ = totalBreadth ℒ₂ := by
  rw [totalBreadth_def, totalBreadth_def]; congr 1; ext n; simp only [Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, by rw [equiv_elemBreadth_map, hx]⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm y, by rw [← equiv_elemBreadth_map e, e.apply_symm_apply, hy]⟩⟩

/-- Parity-typed superbreadth `HasSuperbreadth` is invariant under Lie superalgebra isomorphism. -/
theorem equiv_hasSuperbreadth_iff (e : ℒ₁ ≃ₗₛ[K] ℒ₂) (r s : ℕ) :
    HasSuperbreadth ℒ₁ r s ↔ HasSuperbreadth ℒ₂ r s := by
  have hinf (i : ZMod 2) : derivedSubmodule ℒ₁ ⊓ ℒ₁ i = ⊥ ↔ derivedSubmodule ℒ₂ ⊓ ℒ₂ i = ⊥ := by
    rw [← equiv_map_derivedSubmodule e, ← equiv_map_grading e i,
      ← Submodule.map_inf _ e.toLinearEquiv.injective]
    refine ⟨fun h ↦ by rw [h, Submodule.map_bot], fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
    have hmem : e.toLinearEquiv x ∈ (⊥ : Submodule K L₂) := h ▸ ⟨x, hx, rfl⟩
    rw [Submodule.mem_bot] at hmem ⊢
    exact e.toLinearEquiv.injective (by simpa only [map_zero] using hmem)
  rw [Papers.arxiv_2209_02507.hasSuperbreadth_iff, Papers.arxiv_2209_02507.hasSuperbreadth_iff,
    equiv_totalBreadth_eq e, hinf 0, hinf 1]

end Invariants

end EquivInvariants

end Papers.arxiv_2209_02507
