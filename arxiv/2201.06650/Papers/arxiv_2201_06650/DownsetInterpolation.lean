module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Burak Gulen, Alexander McCleary,
   "Galois Connections in Persistent Homology", arXiv:2201.06650v4,
   https://arxiv.org/abs/2201.06650. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2201_06650.Interpolation

import Mathlib.Basic.ENNReal.Operations
import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic

/-!
# Downset Colimit Extension, Interpolation Lemma, and Critical Points (Subsection 6.3)

Formalizes Subsection 6.3 of Gülen and McCleary, *Galois Connections in Persistent Homology*
(`arXiv:2201.06650v4`), under standard Lean axioms:

- **Downset colimit extension (`main.tex:1175–1182`)**: `downsetColimFunctor` extending a functor
  $\Gamma : R \to \mathsf{Vec}_K$ on a finite poset to $\tilde\Gamma : \mathsf{Down}(R) \to
  \mathsf{Vec}_K$ via colimits, together with $\tilde\Gamma \circ (\downarrow -) \cong \Gamma$
  (`downsetColimPrincipalIso`).
- **Lemma 6.11 (`main.tex:1149–1207`)**: the affine interpolation path
  `interpFun`, `interpLeft`, `interpRight` ($f_t \dashv g_t$), finite linear-order slices
  `InterpSlice` / `interpSliceModule` ($K_t$), extended modules `interpModule` ($M_t$), the
  Lipschitz interleaving bound `interpModule_interleavingDist_le`, and `interpolation_lemma`.
- **Definition 6.12 (`main.tex:1212–1219`)**: literal critical points
  `IsLiteralCriticalPoint` can be infinite when $f_0, f_1$ fail injectivity
  (`erratum_def6_11_critical_infinite_counterexample`); the sharp critical set
  `IsSharpCriticalPoint` (requiring distinct $(f_0(r), f_1(r))$ pairs and including $\{0, 1\}$) is
  always finite (`finite_sharpCriticalPoints`).
- **Example 6.13 (`main.tex:1220–1229`, `interpolation.pdf`)**: exact computation of the
  sharp critical set $\{0, 1/2, 1\}$ (`ex62_sharpCriticalPoints`) on `ex62Interleaving`.

## Formalization Notes

- `main.tex:1171` calls $g_t$ a "left adjoint" of $f_t$; as shown by `main.tex:1173, 1186` and
  Definition 4.3, $f_t \dashv g_t$ (`interp_galoisConnection`), so $g_t$ is the right adjoint.
- `main.tex:1218` invokes Remark 2.11 to claim $f_0, f_1$ are injective and hence critical points
  are finite. Remark 2.11 applies only to Galois insertions, not general Galois connections;
  distinct $r \ne r'$ with $(f_0 r, f_1 r) = (f_0 r', f_1 r')$ make every $t \in [0, 1]$ literally
  critical (`erratum_def6_11_critical_infinite_counterexample`), repaired via
  `IsSharpCriticalPoint`.
-/

public section

namespace Papers.arxiv_2201_06650

open CategoryTheory CategoryTheory.Limits
open scoped ENNReal NNReal

universe u

/-! ### 1. Downset Colimit Extension $\tilde\Gamma : \mathsf{Down}(R) \to \mathsf{Vec}_K$ -/

section DownsetColimit

/-- Inclusion functor `{r : R // r ∈ A} ⥤ R` of a downset `A : LowerSet R` into `R`. -/
@[expose] def downsetSubIncl (R : Type) [PartialOrder R] (A : LowerSet R) :
    {r : R // r ∈ A} ⥤ R :=
  (Subtype.mono_coe (· ∈ A)).functor

private noncomputable instance instFinCategoryDownsetSub {R : Type} [PartialOrder R]
    [Finite R] (A : LowerSet R) : FinCategory {r : R // r ∈ A} := by
  classical
  let _ : Fintype {r : R // r ∈ A} := Fintype.ofFinite _
  exact inferInstance

private instance instHasColimitDownset {K : Type u} [Field K] {R : Type} [PartialOrder R]
    [Finite R] (Γ : R ⥤ FGModuleCat.{u} K) (A : LowerSet R) :
    HasColimit (downsetSubIncl R A ⋙ Γ) :=
  inferInstance

/-- Extension $\tilde\Gamma : \mathsf{Down}(R) \to \mathsf{Vec}_K$ of a functor
$\Gamma : R \to \mathsf{Vec}_K$ on a finite poset $R$ via $\tilde\Gamma(A) := \mathrm{colim}\,
\Gamma|_A$ (`main.tex:1175`). -/
noncomputable def downsetColimFunctor {K : Type u} [Field K] {R : Type} [PartialOrder R]
    [Finite R] (Γ : R ⥤ FGModuleCat.{u} K) : LowerSet R ⥤ FGModuleCat.{u} K where
  obj A := colimit (downsetSubIncl R A ⋙ Γ)
  map {A B} f :=
    colimit.desc (downsetSubIncl R A ⋙ Γ)
      { pt := colimit (downsetSubIncl R B ⋙ Γ)
        ι :=
          { app := fun x ↦ colimit.ι (downsetSubIncl R B ⋙ Γ) ⟨x.1, f.le x.2⟩
            naturality := fun x y g ↦ by
              dsimp only [Functor.const_obj_obj, Functor.comp_obj, Functor.comp_map,
                Functor.const_obj_map, downsetSubIncl]
              rw [Category.comp_id]
              exact colimit.w (downsetSubIncl R B ⋙ Γ)
                (homOfLE g.le : (⟨x.1, f.le x.2⟩ : {r : R // r ∈ B}) ⟶ ⟨y.1, f.le y.2⟩) } }
  map_id A := by
    apply colimit.hom_ext; intro x; simp
  map_comp {A B C} f g := by
    apply colimit.hom_ext; intro x
    simp only [colimit.ι_desc_assoc, colimit.ι_desc]
    erw [colimit.ι_desc]

/-- Canonical cocone inclusion $\Gamma(a) \to \tilde\Gamma(A)$ for $a \in A$. -/
noncomputable def downsetColimIota {K : Type u} [Field K] {R : Type} [PartialOrder R] [Finite R]
    (Γ : R ⥤ FGModuleCat.{u} K) (A : LowerSet R) (a : R) (ha : a ∈ A) :
    Γ.obj a ⟶ (downsetColimFunctor Γ).obj A :=
  colimit.ι (downsetSubIncl R A ⋙ Γ) ⟨a, ha⟩

@[simp]
theorem downsetColimIota_w {K : Type u} [Field K] {R : Type} [PartialOrder R] [Finite R]
    (Γ : R ⥤ FGModuleCat.{u} K) (A : LowerSet R) {a b : R} (hab : a ≤ b)
    (ha : a ∈ A) (hb : b ∈ A) :
    Γ.map (homOfLE hab) ≫ downsetColimIota Γ A b hb = downsetColimIota Γ A a ha :=
  colimit.w (downsetSubIncl R A ⋙ Γ)
    (homOfLE hab : (⟨a, ha⟩ : {r : R // r ∈ A}) ⟶ ⟨b, hb⟩)

@[simp]
theorem downsetColimIota_map {K : Type u} [Field K] {R : Type} [PartialOrder R] [Finite R]
    (Γ : R ⥤ FGModuleCat.{u} K) {A B : LowerSet R} (hAB : A ≤ B) (a : R) (ha : a ∈ A) :
    downsetColimIota Γ A a ha ≫ (downsetColimFunctor Γ).map (homOfLE hAB) =
      downsetColimIota Γ B a (hAB ha) := by
  dsimp only [downsetColimIota, downsetColimFunctor]
  exact colimit.ι_desc _ (⟨a, ha⟩ : {r : R // r ∈ A})

theorem downsetColim_hom_ext {K : Type u} [Field K] {R : Type} [PartialOrder R] [Finite R]
    (Γ : R ⥤ FGModuleCat.{u} K) (A : LowerSet R) {Z : FGModuleCat.{u} K}
    {f g : (downsetColimFunctor Γ).obj A ⟶ Z}
    (h : ∀ a (ha : a ∈ A), downsetColimIota Γ A a ha ≫ f = downsetColimIota Γ A a ha ≫ g) :
    f = g :=
  colimit.hom_ext fun x ↦ h x.1 x.2

/-- Restricting $\tilde\Gamma$ along the principal downset embedding $\downarrow : R \hookrightarrow
\mathsf{Down}(R)$ recovers $\Gamma$ up to natural isomorphism (`main.tex:1176–1182`). -/
noncomputable def downsetColimPrincipalIso {K : Type u} [Field K] {R : Type} [PartialOrder R]
    [Finite R] (Γ : R ⥤ FGModuleCat.{u} K) :
    (lowerSetIicOrderEmbedding R).monotone.functor ⋙ downsetColimFunctor Γ ≅ Γ := by
  have hr : ∀ r : R, r ∈ LowerSet.Iic r := fun _ ↦ le_rfl
  have hiso : ∀ r : R, IsIso (downsetColimIota Γ (LowerSet.Iic r) r (hr r)) := fun r ↦ by
    have ht : IsTerminal (⟨r, hr r⟩ : {a : R // a ∈ LowerSet.Iic r}) :=
      IsTerminal.ofUniqueHom (fun x ↦ homOfLE x.2) fun x m ↦ Subsingleton.elim _ _
    exact isIso_ι_of_isTerminal ht (downsetSubIncl R (LowerSet.Iic r) ⋙ Γ)
  refine (NatIso.ofComponents
    (fun r ↦ @asIso _ _ _ _ (downsetColimIota Γ (LowerSet.Iic r) r (hr r)) (hiso r))
    fun {r₁ r₂} f ↦ by
      have h12 : r₁ ∈ LowerSet.Iic r₂ := f.le
      change Γ.map f ≫ downsetColimIota Γ (LowerSet.Iic r₂) r₂ (hr r₂) =
        downsetColimIota Γ (LowerSet.Iic r₁) r₁ (hr r₁) ≫
          (downsetColimFunctor Γ).map ((lowerSetIicOrderEmbedding R).monotone.functor.map f)
      have h2 : downsetColimIota Γ (LowerSet.Iic r₁) r₁ (hr r₁) ≫
          (downsetColimFunctor Γ).map ((lowerSetIicOrderEmbedding R).monotone.functor.map f) =
        downsetColimIota Γ (LowerSet.Iic r₂) r₁ h12 :=
        downsetColimIota_map Γ ((lowerSetIicOrderEmbedding R).monotone f.le) r₁ (hr r₁)
      rw [h2, show f = homOfLE f.le from Subsingleton.elim _ _,
        downsetColimIota_w Γ (LowerSet.Iic r₂) f.le h12 (hr r₂)]).symm

/-- Bundled persistence module $\tilde\Gamma$ on `LowerSet R` (constructible since `LowerSet R` is
finite whenever `R` is finite). -/
@[expose] noncomputable def downsetColimModule {K : Type u} [Field K] {R : Type} [PartialOrder R]
    [Finite R] (Γ : R ⥤ FGModuleCat.{u} K) : PersistenceModule.{u, 0} K where
  Poset := LowerSet R
  functor := downsetColimFunctor Γ
  constructible :=
    let _ : Finite (LowerSet R) :=
      Finite.of_injective (· : LowerSet R → Set R) SetLike.coe_injective
    isConstructibleFunctor_of_finite (downsetColimFunctor Γ)

end DownsetColimit

/-! ### 2. Affine Interpolation Paths, Adjoints, and Lemma 6.11 -/

section InterpolationPaths

/-- Affine interpolation function $\ell_r(t) = (1 - t) f_0(r) + t f_1(r)$ on $[0, \infty]$. -/
@[expose] noncomputable def interpFun {R : Type*} (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) (r : R) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - t) * f₀ r + ENNReal.ofReal t * f₁ r

theorem interpFun_def {R : Type*} (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) (r : R) :
    interpFun f₀ f₁ t r = ENNReal.ofReal (1 - t) * f₀ r + ENNReal.ofReal t * f₁ r := rfl

@[simp]
theorem interpFun_zero {R : Type*} (f₀ f₁ : R → ℝ≥0∞) (r : R) :
    interpFun f₀ f₁ 0 r = f₀ r := by
  simp [interpFun]

@[simp]
theorem interpFun_one {R : Type*} (f₀ f₁ : R → ℝ≥0∞) (r : R) :
    interpFun f₀ f₁ 1 r = f₁ r := by
  simp [interpFun]

theorem interpFun_mono {R : Type*} [Preorder R] {f₀ f₁ : R → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) : Monotone (interpFun f₀ f₁ t) :=
  fun _ _ h ↦ add_le_add (mul_le_mul_right (hf₀ h) _) (mul_le_mul_right (hf₁ h) _)

theorem interpFun_eq_top_iff {R : Type*} {f₀ f₁ : R → ℝ≥0∞} {r : R}
    (htop : f₀ r = ⊤ ↔ f₁ r = ⊤) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    interpFun f₀ f₁ t r = ⊤ ↔ f₀ r = ⊤ := by
  dsimp only [interpFun]
  have h1t : (ENNReal.ofReal (1 - t) : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have ht : (ENNReal.ofReal t : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  rw [ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.mul_eq_top]
  simp only [ENNReal.ofReal_ne_top, false_and, or_false, h1t, ht, ne_eq, not_false_eq_true,
    true_and, htop, or_self]

theorem interpFun_eq_top_iff_Icc {R : Type*} {f₀ f₁ : R → ℝ≥0∞} {r : R}
    (htop : f₀ r = ⊤ ↔ f₁ r = ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    interpFun f₀ f₁ t r = ⊤ ↔ f₀ r = ⊤ := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  · rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · simpa using htop.symm
    · exact interpFun_eq_top_iff htop ht0' ht1'

theorem interpFun_eq_zero_iff {R : Type*} {f₀ f₁ : R → ℝ≥0∞} {r : R}
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    interpFun f₀ f₁ t r = 0 ↔ f₀ r = 0 ∧ f₁ r = 0 := by
  dsimp only [interpFun]
  have h1t : (ENNReal.ofReal (1 - t) : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  have ht : (ENNReal.ofReal t : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  simp [h1t, ht]

private theorem edist_ofReal_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    edist (ENNReal.ofReal x) (ENNReal.ofReal y) = ENNReal.ofReal |x - y| := by
  rw [ENNReal.edist_eq_max]
  rcases le_total x y with hxy | hyx
  · have h0 : ENNReal.ofReal x - ENNReal.ofReal y = 0 :=
      tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hxy)
    rw [h0, max_eq_right zero_le, ← ENNReal.ofReal_sub _ hx, abs_sub_comm,
      abs_of_nonneg (by linarith)]
  · have h0 : ENNReal.ofReal y - ENNReal.ofReal x = 0 :=
      tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal hyx)
    rw [h0, max_eq_left zero_le, ← ENNReal.ofReal_sub _ hy, abs_of_nonneg (by linarith)]

theorem interpFun_eq_ofReal {R : Type*} {f₀ f₁ : R → ℝ≥0∞} {r : R}
    (h0 : f₀ r ≠ ⊤) (h1 : f₁ r ≠ ⊤) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    interpFun f₀ f₁ t r =
      ENNReal.ofReal ((1 - t) * (f₀ r).toReal + t * (f₁ r).toReal) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hr0 : 0 ≤ (f₀ r).toReal := ENNReal.toReal_nonneg
  have hr1 : 0 ≤ (f₁ r).toReal := ENNReal.toReal_nonneg
  dsimp only [interpFun]
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal h0, ← ENNReal.ofReal_toReal h1,
      ← ENNReal.ofReal_mul h1t, ← ENNReal.ofReal_mul ht0,
      ← ENNReal.ofReal_add (mul_nonneg h1t hr0) (mul_nonneg ht0 hr1)]

theorem edist_interpFun_le {R : Type*} {f₀ f₁ : R → ℝ≥0∞} {r : R}
    (htop : f₀ r = ⊤ ↔ f₁ r = ⊤) {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    edist (interpFun f₀ f₁ t r) (interpFun f₀ f₁ s r) ≤
      edist (f₀ r) (f₁ r) * ENNReal.ofReal |t - s| := by
  by_cases h0 : f₀ r = ⊤
  · have h1 : f₁ r = ⊤ := htop.mp h0
    have hpt : interpFun f₀ f₁ t r = ⊤ := (interpFun_eq_top_iff_Icc htop ht0 ht1).mpr h0
    have hps : interpFun f₀ f₁ s r = ⊤ := (interpFun_eq_top_iff_Icc htop hs0 hs1).mpr h0
    rw [hpt, hps, edist_self]; exact bot_le
  · have h1 : f₁ r ≠ ⊤ := fun h ↦ h0 (htop.mpr h)
    rw [interpFun_eq_ofReal h0 h1 ht0 ht1, interpFun_eq_ofReal h0 h1 hs0 hs1, edist_ofReal_eq
      (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) ENNReal.toReal_nonneg)
        (mul_nonneg ht0 ENNReal.toReal_nonneg))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) ENNReal.toReal_nonneg)
        (mul_nonneg hs0 ENNReal.toReal_nonneg))]
    have hed : edist (f₀ r) (f₁ r) = ENNReal.ofReal |(f₀ r).toReal - (f₁ r).toReal| := by
      conv_lhs => rw [← ENNReal.ofReal_toReal h0, ← ENNReal.ofReal_toReal h1]
      exact edist_ofReal_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [hed, ← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hid : ((1 - t) * (f₀ r).toReal + t * (f₁ r).toReal) -
        ((1 - s) * (f₀ r).toReal + s * (f₁ r).toReal) =
      -((t - s) * ((f₀ r).toReal - (f₁ r).toReal)) := by ring
    rw [hid, abs_neg, abs_mul, mul_comm]

/-- Left adjoint $f_t : \mathsf{Down}(R) \to [0, \infty]$ defined by
$f_t(A) = \sup_{a \in A} ((1 - t) f_0(a) + t f_1(a))$ (`main.tex:1167`). -/
@[expose] noncomputable def interpLeft {R : Type*} [Preorder R]
    (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) (A : LowerSet R) : ℝ≥0∞ :=
  ⨆ a ∈ (A : Set R), interpFun f₀ f₁ t a

theorem interpLeft_def {R : Type*} [Preorder R]
    (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) (A : LowerSet R) :
    interpLeft f₀ f₁ t A = ⨆ a ∈ (A : Set R), interpFun f₀ f₁ t a := rfl

@[simp]
theorem interpLeft_bot {R : Type*} [Preorder R] (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) :
    interpLeft f₀ f₁ t ⊥ = 0 := by
  simp [interpLeft]

@[simp]
theorem interpLeft_Iic {R : Type*} [Preorder R] {f₀ f₁ : R → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) (r : R) :
    interpLeft f₀ f₁ t (LowerSet.Iic r) = interpFun f₀ f₁ t r := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun a ha ↦ ?_
    exact interpFun_mono hf₀ hf₁ t ha
  · exact le_iSup₂_of_le r le_rfl le_rfl

/-- Right adjoint $g_t : [0, \infty] \to \mathsf{Down}(R)$ defined by
$g_t(x) = \{r \in R \mid (1 - t) f_0(r) + t f_1(r) \le x\}$ (`main.tex:1173`). -/
@[expose] noncomputable def interpRight {R : Type*} [Preorder R] (f₀ f₁ : R → ℝ≥0∞)
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) (x : ℝ≥0∞) : LowerSet R :=
  ⟨{r : R | interpFun f₀ f₁ t r ≤ x}, fun _ _ hab hb ↦ le_trans (interpFun_mono hf₀ hf₁ t hab) hb⟩

@[simp]
theorem mem_interpRight_iff {R : Type*} [Preorder R] {f₀ f₁ : R → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) (x : ℝ≥0∞) (r : R) :
    r ∈ interpRight f₀ f₁ hf₀ hf₁ t x ↔ interpFun f₀ f₁ t r ≤ x := Iff.rfl

/-- Galois connection $f_t \dashv g_t$ (`main.tex:1171–1186`, correcting the prose label "left
adjoint" for $g_t$). -/
theorem interp_galoisConnection {R : Type*} [Preorder R] {f₀ f₁ : R → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    GaloisConnection (interpLeft f₀ f₁ t) (interpRight f₀ f₁ hf₀ hf₁ t) := by
  intro A x
  rw [interpLeft, iSup₂_le_iff]
  rfl

theorem interpRight_zero_eq {R : Type*} [Preorder R] {f₀ f₁ : R → ℝ≥0∞} {g₀ : ℝ≥0∞ → R}
    (gc₀ : GaloisConnection f₀ g₀) (hf₁ : Monotone f₁) (x : ℝ≥0∞) :
    interpRight f₀ f₁ gc₀.monotone_l hf₁ 0 x = LowerSet.Iic (g₀ x) := by
  ext r; simp [gc₀ r x]

theorem interpRight_one_eq {R : Type*} [Preorder R] {f₀ f₁ : R → ℝ≥0∞} {g₁ : ℝ≥0∞ → R}
    (hf₀ : Monotone f₀) (gc₁ : GaloisConnection f₁ g₁) (x : ℝ≥0∞) :
    interpRight f₀ f₁ hf₀ gc₁.monotone_l 1 x = LowerSet.Iic (g₁ x) := by
  ext r; simp [gc₁ r x]

theorem edist_interpLeft_le {R : Type*} [Preorder R] {f₀ f₁ : R → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ r : R, edist (f₀ r) (f₁ r) ≤ C) (htop : ∀ r : R, f₀ r = ⊤ ↔ f₁ r = ⊤)
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (A : LowerSet R) :
    edist (interpLeft f₀ f₁ t A) (interpLeft f₀ f₁ s A) ≤ C * ENNReal.ofReal |t - s| := by
  rw [ENNReal.edist_le_iff_le_add_right]
  refine ⟨iSup₂_le fun r hr ↦ ?_, iSup₂_le fun r hr ↦ ?_⟩
  · have hpt := (ENNReal.edist_le_iff_le_add_right _ _ _).mp
      ((edist_interpFun_le (htop r) ht0 ht1 hs0 hs1).trans (mul_le_mul_left (h r) _))
    have hle : interpFun f₀ f₁ s r ≤ interpLeft f₀ f₁ s A :=
      le_iSup₂ (f := fun a (_ : a ∈ (A : Set R)) ↦ interpFun f₀ f₁ s a) r hr
    exact hpt.1.trans (add_le_add_left hle _)
  · have hpt := (ENNReal.edist_le_iff_le_add_right _ _ _).mp
      ((edist_interpFun_le (htop r) ht0 ht1 hs0 hs1).trans (mul_le_mul_left (h r) _))
    have hle : interpFun f₀ f₁ t r ≤ interpLeft f₀ f₁ t A :=
      le_iSup₂ (f := fun a (_ : a ∈ (A : Set R)) ↦ interpFun f₀ f₁ t a) r hr
    exact hpt.2.trans (add_le_add_left hle _)

/-! #### Finite Linear-Order Slices $S_t$, Functors $K_t$, and Extended Modules $M_t$ -/

/-- Image slice $S_t = f_t(\mathsf{Down}(R)) \subseteq [0, \infty]$ (`main.tex:1169`). -/
abbrev InterpSlice (R : Type*) [Preorder R] (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) : Type :=
  Set.range (interpLeft f₀ f₁ t)

theorem mem_interpSlice_zero {R : Type*} [Preorder R] (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) :
    (0 : ℝ≥0∞) ∈ Set.range (interpLeft f₀ f₁ t) :=
  ⟨⊥, interpLeft_bot f₀ f₁ t⟩

/-- Scoped finiteness instance for `InterpSlice R f₀ f₁ t` when `R` is finite. -/
theorem instFiniteInterpSlice
    {R : Type*} [PartialOrder R] [Finite R]
    (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) : Finite (InterpSlice R f₀ f₁ t) := by
  have hfin : Finite (LowerSet R) :=
    Finite.of_injective (· : LowerSet R → Set R) SetLike.coe_injective
  exact (Set.finite_range (interpLeft f₀ f₁ t)).to_subtype

scoped[Papers.arxiv_2201_06650] attribute [instance] instFiniteInterpSlice

/-- Scoped `Fintype` instance for `InterpSlice R f₀ f₁ t` when `R` is finite. -/
@[expose, instance_reducible] noncomputable def instFintypeInterpSlice
    {R : Type*} [PartialOrder R] [Finite R]
    (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) : Fintype (InterpSlice R f₀ f₁ t) := by
  classical
  exact Fintype.ofFinite _

scoped[Papers.arxiv_2201_06650] attribute [instance] instFintypeInterpSlice

/-- Inclusion $\iota_t : S_t \hookrightarrow [0, \infty]$. -/
@[expose] def interpSliceVal {R : Type*} [Preorder R] (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) :
    InterpSlice R f₀ f₁ t → ℝ≥0∞ :=
  Subtype.val

theorem interpSliceVal_mono {R : Type*} [Preorder R] (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) :
    Monotone (interpSliceVal f₀ f₁ t) :=
  Subtype.mono_coe _

/-- Right adjoint projection $\pi_t : [0, \infty] \to S_t$, $\pi_t(x) = \max \{s \in S_t \mid
s \le x\}$ (`main.tex:1169–1183`). -/
noncomputable def interpSliceProj {R : Type*} [PartialOrder R] [Finite R]
    (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) (x : ℝ≥0∞) : InterpSlice R f₀ f₁ t := by
  classical
  let F : Finset (InterpSlice R f₀ f₁ t) := Finset.univ.filter fun s ↦ s.1 ≤ x
  have hF : F.Nonempty := ⟨⟨0, mem_interpSlice_zero f₀ f₁ t⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, bot_le⟩⟩
  exact F.max' hF

theorem interpSliceProj_galoisConnection {R : Type*} [PartialOrder R] [Finite R]
    (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) :
    GaloisConnection (interpSliceVal f₀ f₁ t) (interpSliceProj f₀ f₁ t) := by
  classical
  intro s x
  dsimp only [interpSliceProj, interpSliceVal]
  constructor
  · intro hsx
    exact Finset.le_max' _ s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsx⟩)
  · intro hle
    have hmem := Finset.max'_mem
      (Finset.univ.filter fun u : InterpSlice R f₀ f₁ t ↦ u.1 ≤ x)
      ⟨⟨0, mem_interpSlice_zero f₀ f₁ t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le⟩⟩
    exact le_trans hle (Finset.mem_filter.mp hmem).2

/-- Galois coinsertion $(\iota_t, \pi_t) : S_t \leftrightarrows [0, \infty]$ since
$\iota_t$ is an order embedding (`main.tex:1169–1183`). -/
noncomputable def interpSliceProjGaloisCoinsertion {R : Type*} [PartialOrder R] [Finite R]
    (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) :
    GaloisCoinsertion (interpSliceVal f₀ f₁ t) (interpSliceProj f₀ f₁ t) :=
  (interpSliceProj_galoisConnection f₀ f₁ t).toGaloisCoinsertion fun s ↦
    (interpSliceProj_galoisConnection f₀ f₁ t).l_u_le (interpSliceVal f₀ f₁ t s)

/-- Corestricted left adjoint $f_t' : \mathsf{Down}(R) \to S_t$ (`main.tex:1170`). -/
@[expose] noncomputable def interpSliceLeft {R : Type*} [Preorder R] (f₀ f₁ : R → ℝ≥0∞) (t : ℝ)
    (A : LowerSet R) : InterpSlice R f₀ f₁ t :=
  ⟨interpLeft f₀ f₁ t A, A, rfl⟩

@[simp]
theorem interpSliceLeft_val {R : Type*} [Preorder R] (f₀ f₁ : R → ℝ≥0∞) (t : ℝ)
    (A : LowerSet R) :
    (interpSliceLeft f₀ f₁ t A).1 = interpLeft f₀ f₁ t A := rfl

/-- Restricted right adjoint $g_t' : S_t \to \mathsf{Down}(R)$ (`main.tex:1173`). -/
@[expose] noncomputable def interpSliceRight {R : Type*} [Preorder R] (f₀ f₁ : R → ℝ≥0∞)
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ)
    (s : InterpSlice R f₀ f₁ t) : LowerSet R :=
  interpRight f₀ f₁ hf₀ hf₁ t s.1

theorem interpSlice_galoisConnection {R : Type*} [Preorder R] {f₀ f₁ : R → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    GaloisConnection (interpSliceLeft f₀ f₁ t) (interpSliceRight f₀ f₁ hf₀ hf₁ t) :=
  fun A s ↦ interp_galoisConnection hf₀ hf₁ t A s.1

theorem interpSliceRight_comp_proj {R : Type*} [PartialOrder R] [Finite R] {f₀ f₁ : R → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) (x : ℝ≥0∞) :
    interpSliceRight f₀ f₁ hf₀ hf₁ t (interpSliceProj f₀ f₁ t x) =
      interpRight f₀ f₁ hf₀ hf₁ t x := by
  ext r
  change interpFun f₀ f₁ t r ≤ (interpSliceProj f₀ f₁ t x).1 ↔ interpFun f₀ f₁ t r ≤ x
  rw [← interpLeft_Iic hf₀ hf₁ t r]
  exact ((interpSliceProj_galoisConnection f₀ f₁ t)
    ⟨interpLeft f₀ f₁ t (LowerSet.Iic r), ⟨LowerSet.Iic r, rfl⟩⟩ x).symm

/-- Slice persistence functor $K_t = \tilde\Gamma \circ g_t' : S_t \to \mathsf{Vec}_K$
(`main.tex:1187`). -/
@[expose] noncomputable def interpSliceFunctor {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    InterpSlice Γ.apex.Poset f₀ f₁ t ⥤ FGModuleCat.{u} K :=
  (interpSlice_galoisConnection hf₀ hf₁ t).monotone_u.functor ⋙
    downsetColimFunctor Γ.apex.functor

/-- Bundled slice persistence module $K_t$ on the finite linear order `InterpSlice`. -/
@[expose] noncomputable def interpSliceModule {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    PersistenceModule.{u, 0} K where
  Poset := InterpSlice Γ.apex.Poset f₀ f₁ t
  functor := interpSliceFunctor Γ hf₀ hf₁ t
  constructible := isConstructibleFunctor_of_finite _

/-- Extended persistence functor $M_t = \tilde\Gamma \circ g_t : [0, \infty] \to \mathsf{Vec}_K$
(`main.tex:1183`). -/
@[expose] noncomputable def interpFunctor {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    ℝ≥0∞ ⥤ FGModuleCat.{u} K :=
  (interp_galoisConnection hf₀ hf₁ t).monotone_u.functor ⋙ downsetColimFunctor Γ.apex.functor

theorem interpSliceFunctor_comp_proj_eq {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    (interpSliceProj_galoisConnection f₀ f₁ t).monotone_u.functor ⋙
        interpSliceFunctor Γ hf₀ hf₁ t =
      interpFunctor Γ hf₀ hf₁ t := by
  have hfun : (interpSliceProj_galoisConnection f₀ f₁ t).monotone_u.functor ⋙
      (interpSlice_galoisConnection hf₀ hf₁ t).monotone_u.functor =
      (interp_galoisConnection hf₀ hf₁ t).monotone_u.functor :=
    CategoryTheory.Functor.ext (interpSliceRight_comp_proj hf₀ hf₁ t)
      fun _ _ _ ↦ Subsingleton.elim _ _
  change ((interpSliceProj_galoisConnection f₀ f₁ t).monotone_u.functor ⋙
      (interpSlice_galoisConnection hf₀ hf₁ t).monotone_u.functor) ⋙
      downsetColimFunctor Γ.apex.functor = _
  rw [hfun]; rfl

theorem interpFunctor_constructible {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    IsConstructibleFunctor (interpFunctor Γ hf₀ hf₁ t) :=
  (IsSConstructibleFunctor.mk' (inferInstance : Finite (InterpSlice Γ.apex.Poset f₀ f₁ t))
    (interpSliceVal f₀ f₁ t) (interpSliceProj f₀ f₁ t)
    (interpSliceProj_galoisConnection f₀ f₁ t) (interpSliceFunctor Γ hf₀ hf₁ t)
    (eqToIso (interpSliceFunctor_comp_proj_eq Γ hf₀ hf₁ t))).isConstructibleFunctor

/-- Bundled persistence module $M_t$ on $[0, \infty]$ (`main.tex:1183`). -/
@[expose] noncomputable def interpModule {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    PersistenceModule.{u, 0} K where
  Poset := ℝ≥0∞
  functor := interpFunctor Γ hf₀ hf₁ t
  constructible := interpFunctor_constructible Γ hf₀ hf₁ t

/-- Morphism $K_t \to M_t$ in $\mathsf{PMod}$ induced by $\iota_t \dashv \pi_t$. -/
@[expose] noncomputable def interpSliceToModuleHom {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    interpSliceModule Γ hf₀ hf₁ t ⟶ interpModule Γ hf₀ hf₁ t where
  leftAdj := interpSliceVal f₀ f₁ t
  rightAdj := interpSliceProj f₀ f₁ t
  gc := interpSliceProj_galoisConnection f₀ f₁ t
  iso_exists := ⟨eqToIso (interpSliceFunctor_comp_proj_eq Γ hf₀ hf₁ t)⟩

/-- Morphism $\tilde\Gamma \to M_t$ in $\mathsf{PMod}$ induced by $f_t \dashv g_t$
(`main.tex:1186`). -/
@[expose] noncomputable def downsetToInterpModuleHom {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    downsetColimModule Γ.apex.functor ⟶ interpModule Γ hf₀ hf₁ t where
  leftAdj := interpLeft f₀ f₁ t
  rightAdj := interpRight f₀ f₁ hf₀ hf₁ t
  gc := interp_galoisConnection hf₀ hf₁ t
  iso_exists := ⟨Iso.refl _⟩

@[simp]
theorem downsetToInterpModuleHom_leftAdj {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    (downsetToInterpModuleHom Γ hf₀ hf₁ t).leftAdj = interpLeft f₀ f₁ t := rfl

/-- Morphism $\tilde\Gamma \to K_t$ in $\mathsf{PMod}$ induced by $f_t' \dashv g_t'$. -/
noncomputable def downsetToSliceHom {K : Type u} [Field K]
    {M₀ M₁ : PersistenceModule.{u, 0} K} (Γ : Interleaving M₀ M₁) [Finite Γ.apex.Poset]
    {f₀ : Γ.apex.Poset → ℝ≥0∞} {f₁ : Γ.apex.Poset → ℝ≥0∞}
    (hf₀ : Monotone f₀) (hf₁ : Monotone f₁) (t : ℝ) :
    downsetColimModule Γ.apex.functor ⟶ interpSliceModule Γ hf₀ hf₁ t where
  leftAdj := interpSliceLeft f₀ f₁ t
  rightAdj := interpSliceRight f₀ f₁ hf₀ hf₁ t
  gc := interpSlice_galoisConnection hf₀ hf₁ t
  iso_exists := ⟨Iso.refl _⟩

theorem finite_interleaving_top_iff {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    (hfin : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ < ⊤) (r : Γ.apex.Poset) :
    Γ.leftHom.leftAdj r = ⊤ ↔ Γ.rightHom.leftAdj r = ⊤ := by
  rw [interleavingCost_def] at hfin
  have hlt : edist (Γ.leftHom.leftAdj r) (Γ.rightHom.leftAdj r) < ⊤ :=
    lt_of_le_of_lt (le_iSup
      (fun x ↦ edist (Γ.leftHom.leftAdj x) (Γ.rightHom.leftAdj x)) r) hfin
  by_contra hiff
  have hne : Γ.leftHom.leftAdj r ≠ Γ.rightHom.leftAdj r := fun heq ↦ hiff (by simp [heq])
  have hor : Γ.leftHom.leftAdj r = ⊤ ∨ Γ.rightHom.leftAdj r = ⊤ := by
    by_cases h1 : Γ.leftHom.leftAdj r = ⊤
    · exact Or.inl h1
    · exact Or.inr (by_contra fun h2 ↦ hiff ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩)
  exact hlt.ne ((ENNReal.edist_eq_top_iff _ _).mpr ⟨hne, hor⟩)

/-- At $t = 0$, the interpolated functor $M_0'$ is naturally isomorphic to $F_0$. -/
noncomputable def interpFunctorZeroIso {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset] :
    interpFunctor Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l 0 ≅ F₀ := by
  have hfun : (interp_galoisConnection Γ.leftHom.gc.monotone_l
        Γ.rightHom.gc.monotone_l 0).monotone_u.functor =
      Γ.leftHom.gc.monotone_u.functor ⋙
        (lowerSetIicOrderEmbedding Γ.apex.Poset).monotone.functor :=
    CategoryTheory.Functor.ext
      (fun x ↦ by simp [interpRight_zero_eq Γ.leftHom.gc Γ.rightHom.gc.monotone_l])
      fun _ _ _ ↦ Subsingleton.elim _ _
  have h0 : interpFunctor Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l 0 ≅
      Γ.leftHom.gc.monotone_u.functor ⋙ Γ.apex.functor :=
    eqToIso (congrArg (· ⋙ downsetColimFunctor Γ.apex.functor) hfun) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (downsetColimPrincipalIso Γ.apex.functor)
  exact h0 ≪≫ Γ.leftHom.iso_exists.some

/-- At $t = 1$, the interpolated functor $M_1'$ is naturally isomorphic to $F_1$. -/
noncomputable def interpFunctorOneIso {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset] :
    interpFunctor Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l 1 ≅ F₁ := by
  have hfun : (interp_galoisConnection Γ.leftHom.gc.monotone_l
        Γ.rightHom.gc.monotone_l 1).monotone_u.functor =
      Γ.rightHom.gc.monotone_u.functor ⋙
        (lowerSetIicOrderEmbedding Γ.apex.Poset).monotone.functor :=
    CategoryTheory.Functor.ext
      (fun x ↦ by simp [interpRight_one_eq Γ.leftHom.gc.monotone_l Γ.rightHom.gc])
      fun _ _ _ ↦ Subsingleton.elim _ _
  have h1 : interpFunctor Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l 1 ≅
      Γ.rightHom.gc.monotone_u.functor ⋙ Γ.apex.functor :=
    eqToIso (congrArg (· ⋙ downsetColimFunctor Γ.apex.functor) hfun) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (downsetColimPrincipalIso Γ.apex.functor)
  exact h1 ≪≫ Γ.rightHom.iso_exists.some

/-- Lipschitz interleaving distance bound $d_I(M_t, M_s) \le \|\Gamma\| \cdot |t - s|$
(`main.tex:1183–1192`). -/
theorem interpModule_interleavingDist_le {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    {hF₀ : IsConstructibleFunctor F₀} {hF₁ : IsConstructibleFunctor F₁}
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    [Finite Γ.apex.Poset] (hfin : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ < ⊤)
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    interleavingDist (X := ℝ≥0∞)
        (interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l t)
        (interpModule Γ Γ.leftHom.gc.monotone_l Γ.rightHom.gc.monotone_l s)
        _root_.id _root_.id ≤
      interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ * ENNReal.ofReal |t - s| := by
  let hf₀ := Γ.leftHom.gc.monotone_l
  let hf₁ := Γ.rightHom.gc.monotone_l
  let I : Interleaving (interpModule Γ hf₀ hf₁ t) (interpModule Γ hf₀ hf₁ s) :=
    ⟨downsetColimModule Γ.apex.functor,
     downsetToInterpModuleHom Γ hf₀ hf₁ t,
     downsetToInterpModuleHom Γ hf₀ hf₁ s⟩
  refine (interleavingDist_le_of_interleaving I).trans
    ((interleavingCost_le_iff _ _ I _).mpr fun A ↦ ?_)
  rw [interleavingCost_def]
  exact edist_interpLeft_le
    (fun r ↦ le_iSup (fun x ↦ edist (_root_.id (Γ.leftHom.leftAdj x))
      (_root_.id (Γ.rightHom.leftAdj x))) r)
    (finite_interleaving_top_iff Γ hfin) ht0 ht1 hs0 hs1 A

/-- **Interpolation Lemma (Lemma 6.11, `main.tex:1149–1153`)**:
given constructible persistence modules $M_0, M_1 : [0, \infty] \to \mathsf{Vec}_K$ with an
interleaving $\Gamma$ of finite cost $\varepsilon = \|\Gamma\| < \infty$, there exists a family
$\{M_t : [0, \infty] \to \mathsf{Vec}_K\}_{t \in [0, 1]}$ extending $M_0, M_1$ such that
$d_I(M_t, M_s) \le \varepsilon |t - s|$ for all $t, s \in [0, 1]$. -/
theorem interpolation_lemma {K : Type u} [Field K]
    {F₀ F₁ : ℝ≥0∞ ⥤ FGModuleCat.{u} K}
    (hF₀ : IsConstructibleFunctor F₀) (hF₁ : IsConstructibleFunctor F₁)
    (Γ : Interleaving (⟨ℝ≥0∞, F₀, hF₀⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F₁, hF₁⟩)
    (hfin : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ < ⊤) :
    ∃ (M : Set.Icc (0 : ℝ) 1 → ℝ≥0∞ ⥤ FGModuleCat.{u} K)
      (hM : ∀ t, IsConstructibleFunctor (M t)),
      M ⟨0, le_rfl, zero_le_one⟩ = F₀ ∧
      M ⟨1, zero_le_one, le_rfl⟩ = F₁ ∧
      ∀ t s : Set.Icc (0 : ℝ) 1,
        interleavingDist (X := ℝ≥0∞)
            (⟨ℝ≥0∞, M t, hM t⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, M s, hM s⟩
            _root_.id _root_.id ≤
          interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ *
            ENNReal.ofReal |(t : ℝ) - (s : ℝ)| := by
  classical
  obtain ⟨Γ', _, hcost⟩ := exists_finite_interleaving (X := ℝ≥0∞) _root_.id _root_.id Γ
  have hfin' : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ' < ⊤ :=
    lt_of_le_of_lt hcost hfin
  let hf₀ := Γ'.leftHom.gc.monotone_l
  let hf₁ := Γ'.rightHom.gc.monotone_l
  let M : Set.Icc (0 : ℝ) 1 → ℝ≥0∞ ⥤ FGModuleCat.{u} K := fun t ↦
    if (t : ℝ) = 0 then F₀ else if (t : ℝ) = 1 then F₁ else interpFunctor Γ' hf₀ hf₁ t.1
  have hM : ∀ t, IsConstructibleFunctor (M t) := fun ⟨t, _⟩ ↦ by
    dsimp only [M]
    split_ifs
    · exact hF₀
    · exact hF₁
    · exact interpFunctor_constructible Γ' hf₀ hf₁ t
  have hhom : ∀ t : Set.Icc (0 : ℝ) 1,
      ∃ φ : downsetColimModule Γ'.apex.functor ⟶
          (⟨ℝ≥0∞, M t, hM t⟩ : PersistenceModule.{u, 0} K),
        φ.leftAdj = interpLeft Γ'.leftHom.leftAdj Γ'.rightHom.leftAdj t.1 := by
    intro t
    refine ⟨{
      leftAdj := interpLeft Γ'.leftHom.leftAdj Γ'.rightHom.leftAdj t.1
      rightAdj := interpRight Γ'.leftHom.leftAdj Γ'.rightHom.leftAdj hf₀ hf₁ t.1
      gc := interp_galoisConnection hf₀ hf₁ t.1
      iso_exists := ⟨?_⟩ }, rfl⟩
    change interpFunctor Γ' hf₀ hf₁ t.1 ≅ M t
    by_cases h0 : t.1 = 0
    · have hM0 : M t = F₀ := by simp [M, h0]
      have hF0 : interpFunctor Γ' hf₀ hf₁ t.1 = interpFunctor Γ' hf₀ hf₁ 0 :=
        congrArg (interpFunctor Γ' hf₀ hf₁) h0
      exact eqToIso hF0 ≪≫ interpFunctorZeroIso Γ' ≪≫ eqToIso hM0.symm
    · by_cases h1 : t.1 = 1
      · have hM1 : M t = F₁ := by simp [M, h1]
        have hF1 : interpFunctor Γ' hf₀ hf₁ t.1 = interpFunctor Γ' hf₀ hf₁ 1 :=
          congrArg (interpFunctor Γ' hf₀ hf₁) h1
        exact eqToIso hF1 ≪≫ interpFunctorOneIso Γ' ≪≫ eqToIso hM1.symm
      · have hMt : M t = interpFunctor Γ' hf₀ hf₁ t.1 := by simp [M, h0, h1]
        exact eqToIso hMt.symm
  refine ⟨M, hM, by simp [M], by simp [M], fun t s ↦ ?_⟩
  obtain ⟨φt, hφt⟩ := hhom t
  obtain ⟨φs, hφs⟩ := hhom s
  let I : Interleaving (⟨ℝ≥0∞, M t, hM t⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, M s, hM s⟩ :=
    ⟨downsetColimModule Γ'.apex.functor, φt, φs⟩
  refine (interleavingDist_le_of_interleaving I).trans ?_
  refine (interleavingCost_le_iff _ _ I _).mpr fun A ↦ ?_
  dsimp only [I]
  rw [hφt, hφs]
  refine (edist_interpLeft_le
    (fun r ↦ le_iSup (fun x ↦ edist (_root_.id (Γ'.leftHom.leftAdj x))
      (_root_.id (Γ'.rightHom.leftAdj x))) r)
    (finite_interleaving_top_iff Γ' hfin') t.2.1 t.2.2 s.2.1 s.2.2 A).trans ?_
  have hcost' : (⨆ x : Γ'.apex.Poset, edist (_root_.id (Γ'.leftHom.leftAdj x))
      (_root_.id (Γ'.rightHom.leftAdj x))) ≤
      interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ := by
    rw [← interleavingCost_def]; exact hcost
  exact mul_le_mul_left hcost' _

end InterpolationPaths

/-! ### 3. Critical Points (Definition 6.12) and Example 6.13 -/

section CriticalPoints

/-- Literal critical-point condition of Definition 6.12 (`main.tex:1214–1215`): $t \in [0, 1]$ is
critical if there exist distinct $r \neq r' \in R$ with $(1-t) f_0(r) + t f_1(r) =
(1-t) f_0(r') + t f_1(r')$. -/
def IsLiteralCriticalPoint {R : Type*} (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ ∃ r r' : R, r ≠ r' ∧ interpFun f₀ f₁ t r = interpFun f₀ f₁ t r'

/-- **Discrepancy witness for `main.tex:1218` (Definition 6.12)**: Remark 2.11 applies only to
Galois insertions, not arbitrary Galois connections. Even for a cost-0 finite interleaving of
constant modules on $[0, \infty]$, $f_0$ and $f_1$ can coincide on distinct elements
$0 \neq 1 \in \mathrm{Fin}\, 3$, making every $t \in [0, 1]$ literally critical (`Set.Infinite`).
-/
theorem erratum_def6_11_critical_infinite_counterexample (K : Type u) [Field K] :
    ∃ (F : ℝ≥0∞ ⥤ FGModuleCat.{u} K) (hF : IsConstructibleFunctor F)
      (Γ : Interleaving (⟨ℝ≥0∞, F, hF⟩ : PersistenceModule.{u, 0} K) ⟨ℝ≥0∞, F, hF⟩),
      Finite Γ.apex.Poset ∧
      interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsLiteralCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t) ∧
      ({t : ℝ | IsLiteralCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t}).Infinite := by
  let F : ℝ≥0∞ ⥤ FGModuleCat.{u} K := (Functor.const ℝ≥0∞).obj (FGModuleCat.of K K)
  let gcF : GaloisConnection (fun _ : Unit ↦ (0 : ℝ≥0∞)) (fun _ ↦ ()) := fun _ _ ↦ by simp
  let hF : IsConstructibleFunctor F :=
    (IsSConstructibleFunctor.mk' (S := Unit) inferInstance
      (fun _ : Unit ↦ (0 : ℝ≥0∞)) (fun _ ↦ ()) gcF
      ((Functor.const Unit).obj (FGModuleCat.of K K)) (Iso.refl _)).isConstructibleFunctor
  let M : PersistenceModule.{u, 0} K := ⟨ℝ≥0∞, F, hF⟩
  let f : Fin 3 → ℝ≥0∞ := fun i ↦ if i.1 < 2 then 0 else ⊤
  let g : ℝ≥0∞ → Fin 3 := fun x ↦ if x = ⊤ then 2 else 1
  have gc : GaloisConnection f g := by
    intro r x
    fin_cases r <;> by_cases hx : x = ⊤ <;> simp [f, g, hx]
  let ΓMod : PersistenceModule.{u, 0} K :=
    ⟨Fin 3, (Functor.const (Fin 3)).obj (FGModuleCat.of K K), isConstructibleFunctor_of_finite _⟩
  let hom : ΓMod ⟶ M := ⟨f, g, gc, ⟨Iso.refl _⟩⟩
  let Γ : Interleaving M M := ⟨ΓMod, hom, hom⟩
  have hcost : interleavingCost (X := ℝ≥0∞) _root_.id _root_.id Γ = 0 :=
    le_antisymm ((interleavingCost_le_iff _ _ Γ 0).mpr fun r ↦ by simp [Γ, edist_self]) bot_le
  have hcrit : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsLiteralCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t := by
    intro t ⟨ht0, ht1⟩
    refine ⟨ht0, ht1, (0 : Fin 3), (1 : Fin 3), (by decide : (0 : Fin 3) ≠ 1), ?_⟩
    change interpFun f f t 0 = interpFun f f t 1
    simp [interpFun, f]
  have hinj : Function.Injective
      (fun n : ℕ ↦ (⟨1 / (n + 1 : ℝ), hcrit _ ⟨by positivity,
        div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩ :
          {t : ℝ | IsLiteralCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t})) := by
    intro m n h
    have h1 : (1 / (m + 1 : ℝ)) = 1 / (n + 1 : ℝ) := congrArg Subtype.val h
    have h2 : (m + 1 : ℝ) = n + 1 := by simpa using congrArg Inv.inv h1
    exact_mod_cast add_right_cancel h2
  have hcoe : Infinite {t : ℝ | IsLiteralCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t} :=
    Infinite.of_injective _ hinj
  have hinf : ({t : ℝ | IsLiteralCriticalPoint Γ.leftHom.leftAdj Γ.rightHom.leftAdj t}).Infinite :=
    Set.infinite_coe_iff.mp hcoe
  exact ⟨F, hF, Γ, inferInstance, hcost, hcrit, hinf⟩

/-- Collision-only sharp critical predicate on $[0, 1]$: $t \in [0, 1]$ is collision-critical
if there exist $r, r' \in R$ with $(f_0(r), f_1(r)) \neq (f_0(r'), f_1(r'))$ and $\ell_r(t) =
\ell_{r'}(t)$. -/
@[expose] def IsCollisionCriticalPoint {R : Type*} (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧
    ∃ r r' : R, (f₀ r, f₁ r) ≠ (f₀ r', f₁ r') ∧ interpFun f₀ f₁ t r = interpFun f₀ f₁ t r'

/-- Sharp critical-point predicate repairing Definition 6.12 (`main.tex:1214–1218`): $t \in [0, 1]$
is sharp-critical if $t \in \{0, 1\}$ or there exist $r, r' \in R$ with distinct endpoint pairs
$(f_0(r), f_1(r)) \neq (f_0(r'), f_1(r'))$ whose affine paths collide at $t$. -/
@[expose] def IsSharpCriticalPoint {R : Type*} (f₀ f₁ : R → ℝ≥0∞) (t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧
    (t = 0 ∨ t = 1 ∨
      ∃ r r' : R, (f₀ r, f₁ r) ≠ (f₀ r', f₁ r') ∧ interpFun f₀ f₁ t r = interpFun f₀ f₁ t r')

theorem isCollisionCriticalPoint_imp_sharp {R : Type*} {f₀ f₁ : R → ℝ≥0∞} {t : ℝ}
    (h : IsCollisionCriticalPoint f₀ f₁ t) : IsSharpCriticalPoint f₀ f₁ t :=
  ⟨h.1, h.2.1, Or.inr (Or.inr h.2.2)⟩

theorem isSharpCriticalPoint_zero {R : Type*} (f₀ f₁ : R → ℝ≥0∞) :
    IsSharpCriticalPoint f₀ f₁ 0 :=
  ⟨le_rfl, zero_le_one, Or.inl rfl⟩

theorem isSharpCriticalPoint_one {R : Type*} (f₀ f₁ : R → ℝ≥0∞) :
    IsSharpCriticalPoint f₀ f₁ 1 :=
  ⟨zero_le_one, le_rfl, Or.inr (Or.inl rfl)⟩

theorem eq_zero_of_interpFun_eq_zero {R : Type*} [PartialOrder R] {f₀ f₁ : R → ℝ≥0∞}
    {g₀ g₁ : ℝ≥0∞ → R} (gc₀ : GaloisConnection f₀ g₀) (gc₁ : GaloisConnection f₁ g₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hnc : ¬ IsCollisionCriticalPoint f₀ f₁ t)
    {r : R} (hr : interpFun f₀ f₁ t r = 0) : f₀ r = 0 ∧ f₁ r = 0 := by
  by_cases h0 : t = 0
  · subst h0
    have hf0 : f₀ r = 0 := by simpa using hr
    let r₀ := g₀ 0
    let r₁ := g₁ 0
    let m := g₀ (f₀ r₁)
    have h0r₀ : f₀ r₀ = 0 := le_antisymm (gc₀.l_u_le 0) bot_le
    have h1r₁ : f₁ r₁ = 0 := le_antisymm (gc₁.l_u_le 0) bot_le
    have hr₀_le : r₀ ≤ m := (gc₀ r₀ (f₀ r₁)).mp (h0r₀ ▸ bot_le)
    have hr₁_le : r₁ ≤ m := (gc₀ r₁ (f₀ r₁)).mp le_rfl
    have hfm : f₀ m = f₀ r₁ := le_antisymm (gc₀.l_u_le _) (gc₀.monotone_l hr₁_le)
    have hm_eq : (f₀ m, f₁ m) = (f₀ r₁, f₁ r₁) := by
      by_contra hne
      exact hnc ⟨le_rfl, zero_le_one, m, r₁, hne, by simpa using hfm⟩
    have hm2 : f₁ m = f₁ r₁ := congrArg Prod.snd hm_eq
    have h1r₀ : f₁ r₀ = 0 :=
      le_antisymm ((gc₁.monotone_l hr₀_le).trans (by rw [hm2, h1r₁])) bot_le
    have hpair : (f₀ r, f₁ r) = (f₀ r₀, f₁ r₀) := by
      by_contra hne
      exact hnc ⟨le_rfl, zero_le_one, r, r₀, hne, by simp [hf0, h0r₀]⟩
    exact ⟨hf0, (congrArg Prod.snd hpair).trans h1r₀⟩
  · by_cases h1 : t = 1
    · subst h1
      have hf1 : f₁ r = 0 := by simpa using hr
      let r₀ := g₀ 0
      let r₁ := g₁ 0
      let m := g₁ (f₁ r₀)
      have h0r₀ : f₀ r₀ = 0 := le_antisymm (gc₀.l_u_le 0) bot_le
      have h1r₁ : f₁ r₁ = 0 := le_antisymm (gc₁.l_u_le 0) bot_le
      have hr₁_le : r₁ ≤ m := (gc₁ r₁ (f₁ r₀)).mp (h1r₁ ▸ bot_le)
      have hr₀_le : r₀ ≤ m := (gc₁ r₀ (f₁ r₀)).mp le_rfl
      have hfm : f₁ m = f₁ r₀ := le_antisymm (gc₁.l_u_le _) (gc₁.monotone_l hr₀_le)
      have hm_eq : (f₀ m, f₁ m) = (f₀ r₀, f₁ r₀) := by
        by_contra hne
        exact hnc ⟨zero_le_one, le_rfl, m, r₀, hne, by simpa using hfm⟩
      have hm1 : f₀ m = f₀ r₀ := congrArg Prod.fst hm_eq
      have h0r₁ : f₀ r₁ = 0 :=
        le_antisymm ((gc₀.monotone_l hr₁_le).trans (by rw [hm1, h0r₀])) bot_le
      have hpair : (f₀ r, f₁ r) = (f₀ r₁, f₁ r₁) := by
        by_contra hne
        exact hnc ⟨zero_le_one, le_rfl, r, r₁, hne, by simp [hf1, h1r₁]⟩
      exact ⟨(congrArg Prod.fst hpair).trans h0r₁, hf1⟩
    · exact (interpFun_eq_zero_iff (lt_of_le_of_ne ht0 (Ne.symm h0))
        (lt_of_le_of_ne ht1 h1)).mp hr

private noncomputable def crossingTime {R : Type*} (f₀ f₁ : R → ℝ≥0∞) (r r' : R) : ℝ :=
  ((f₀ r').toReal - (f₀ r).toReal) /
    (((f₁ r).toReal - (f₁ r').toReal) - ((f₀ r).toReal - (f₀ r').toReal))

private theorem eq_crossingTime_of_interpFun_eq {R : Type*} {f₀ f₁ : R → ℝ≥0∞}
    (htop : ∀ x : R, f₀ x = ⊤ ↔ f₁ x = ⊤) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {r r' : R}
    (hne : (f₀ r, f₁ r) ≠ (f₀ r', f₁ r')) (heq : interpFun f₀ f₁ t r = interpFun f₀ f₁ t r') :
    t = crossingTime f₀ f₁ r r' := by
  have h0r : f₀ r ≠ ⊤ := fun h ↦ by
    have ht := (interpFun_eq_top_iff (htop r) ht0 ht1).mpr h
    have hr' : f₀ r' = ⊤ := (interpFun_eq_top_iff (htop r') ht0 ht1).mp (heq ▸ ht)
    exact hne (Prod.ext (h.trans hr'.symm) (((htop r).mp h).trans ((htop r').mp hr').symm))
  have h0r' : f₀ r' ≠ ⊤ := fun h ↦ by
    have ht := (interpFun_eq_top_iff (htop r') ht0 ht1).mpr h
    have hr : f₀ r = ⊤ := (interpFun_eq_top_iff (htop r) ht0 ht1).mp (heq.symm ▸ ht)
    exact hne (Prod.ext (hr.trans h.symm) (((htop r).mp hr).trans ((htop r').mp h).symm))
  have h1r : f₁ r ≠ ⊤ := fun h ↦ h0r ((htop r).mpr h)
  have h1r' : f₁ r' ≠ ⊤ := fun h ↦ h0r' ((htop r').mpr h)
  rw [interpFun_eq_ofReal h0r h1r ht0.le ht1.le,
    interpFun_eq_ofReal h0r' h1r' ht0.le ht1.le] at heq
  have hreal := congrArg ENNReal.toReal heq
  have hnn1 : 0 ≤ (1 - t) * (f₀ r).toReal + t * (f₁ r).toReal :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) ENNReal.toReal_nonneg)
      (mul_nonneg ht0.le ENNReal.toReal_nonneg)
  have hnn2 : 0 ≤ (1 - t) * (f₀ r').toReal + t * (f₁ r').toReal :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht1.le) ENNReal.toReal_nonneg)
      (mul_nonneg ht0.le ENNReal.toReal_nonneg)
  rw [ENNReal.toReal_ofReal hnn1, ENNReal.toReal_ofReal hnn2] at hreal
  have hmul : t * (((f₁ r).toReal - (f₁ r').toReal) - ((f₀ r).toReal - (f₀ r').toReal)) =
      (f₀ r').toReal - (f₀ r).toReal := by linarith
  have hden : ((f₁ r).toReal - (f₁ r').toReal) - ((f₀ r).toReal - (f₀ r').toReal) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    have ha0 : (f₀ r).toReal = (f₀ r').toReal := by linarith
    have ha1 : (f₁ r).toReal = (f₁ r').toReal := by linarith
    exact hne (Prod.ext ((ENNReal.toReal_eq_toReal_iff' h0r h0r').mp ha0)
      ((ENNReal.toReal_eq_toReal_iff' h1r h1r').mp ha1))
  exact eq_div_of_mul_eq hden hmul

/-- When $R$ is finite and $f_0(r) = \infty \iff f_1(r) = \infty$, the set of sharp critical points
in $[0, 1]$ is finite (`main.tex:1218` repaired). -/
theorem finite_sharpCriticalPoints {R : Type*} [Finite R] {f₀ f₁ : R → ℝ≥0∞}
    (htop : ∀ r : R, f₀ r = ⊤ ↔ f₁ r = ⊤) :
    ({t : ℝ | IsSharpCriticalPoint f₀ f₁ t}).Finite := by
  have hsub : {t : ℝ | IsSharpCriticalPoint f₀ f₁ t} ⊆
      ({0, 1} : Set ℝ) ∪ Set.range (fun p : R × R ↦ crossingTime f₀ f₁ p.1 p.2) := by
    rintro t ⟨ht0, ht1, hcase⟩
    rcases hcase with rfl | rfl | ⟨r, r', hne, heq⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · by_cases h0 : t = 0
      · exact Or.inl (by simp [h0])
      · by_cases h1 : t = 1
        · exact Or.inl (by simp [h1])
        · exact Or.inr ⟨(r, r'), (eq_crossingTime_of_interpFun_eq htop
            (lt_of_le_of_ne ht0 (Ne.symm h0)) (lt_of_le_of_ne ht1 h1) hne heq).symm⟩
  exact (((Set.finite_singleton 1).insert 0).union (Set.finite_range _)).subset hsub

theorem finite_collisionCriticalPoints {R : Type*} [Finite R] {f₀ f₁ : R → ℝ≥0∞}
    (htop : ∀ r : R, f₀ r = ⊤ ↔ f₁ r = ⊤) :
    ({t : ℝ | IsCollisionCriticalPoint f₀ f₁ t}).Finite :=
  (finite_sharpCriticalPoints htop).subset fun _ ht ↦ isCollisionCriticalPoint_imp_sharp ht

/-- Canonical characterization of the sharp critical set $\{0, 1/2, 1\}$ for any finite
interleaving whose $(f_0(r), f_1(r))$ endpoint pairs are the eight pairs of Example 6.2 /
Example 6.13 (`interpolation.pdf`). -/
theorem sharpCriticalPoints_of_ex62_pairs {R : Type*} (f₀ f₁ : R → ℝ≥0∞)
    (hsub : Set.range (fun r ↦ (f₀ r, f₁ r)) =
      {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (⊤, ⊤)}) :
    {t : ℝ | IsSharpCriticalPoint f₀ f₁ t} = {0, 1 / 2, 1} := by
  have hfin_pairs : ∀ {n₁ m₁ n₂ m₂ : ℕ},
      (n₁, m₁) ∈ ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)} :
        Finset (ℕ × ℕ)) →
      (n₂, m₂) ∈ ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)} :
        Finset (ℕ × ℕ)) →
      (n₁, m₁) ≠ (n₂, m₂) → ∀ {t : ℝ}, 0 < t → t < 1 →
      (1 - t) * (n₁ : ℝ) + t * (m₁ : ℝ) = (1 - t) * (n₂ : ℝ) + t * (m₂ : ℝ) →
      t = 1 / 2 := by
    have hdec : ∀ p ∈ ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)} :
        Finset (ℕ × ℕ)),
        ∀ q ∈ ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)} :
        Finset (ℕ × ℕ)),
        p ≠ q →
        ((p.1 ≤ q.1 ∧ p.2 ≤ q.2) ∨ (q.1 ≤ p.1 ∧ q.2 ≤ p.2) ∨
         (p.1 + p.2 = q.1 + q.2 ∧ p.1 ≠ q.1)) := by decide
    intro n₁ m₁ n₂ m₂ hp hq hne t ht0 ht1 heq
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    rcases hdec (n₁, m₁) hp (n₂, m₂) hq hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hsum, hn⟩
    · have h1r : (n₁ : ℝ) ≤ n₂ := Nat.cast_le.mpr h1
      have h2r : (m₁ : ℝ) ≤ m₂ := Nat.cast_le.mpr h2
      have hlt : (n₁ : ℝ) < n₂ ∨ (m₁ : ℝ) < m₂ := by
        rcases eq_or_lt_of_le h1 with h1e | h1l
        · exact Or.inr (Nat.cast_lt.mpr (lt_of_le_of_ne h2 fun h2e ↦ hne (Prod.ext h1e h2e)))
        · exact Or.inl (Nat.cast_lt.mpr h1l)
      rcases hlt with h1l | h2l <;> nlinarith
    · have h1r : (n₂ : ℝ) ≤ n₁ := Nat.cast_le.mpr h1
      have h2r : (m₂ : ℝ) ≤ m₁ := Nat.cast_le.mpr h2
      have hlt : (n₂ : ℝ) < n₁ ∨ (m₂ : ℝ) < m₁ := by
        rcases eq_or_lt_of_le h1 with h1e | h1l
        · exact Or.inr (Nat.cast_lt.mpr (lt_of_le_of_ne h2 fun h2e ↦
            hne (Prod.ext h1e.symm h2e.symm)))
        · exact Or.inl (Nat.cast_lt.mpr h1l)
      rcases hlt with h1l | h2l <;> nlinarith
    · have hsumr : (n₁ : ℝ) + m₁ = n₂ + m₂ := by exact_mod_cast hsum
      have hnr : (n₁ : ℝ) ≠ n₂ := Nat.cast_injective.ne hn
      have hmul : (1 - 2 * t) * ((n₁ : ℝ) - n₂) = 0 := by
        calc (1 - 2 * t) * ((n₁ : ℝ) - n₂)
            = ((1 - t) * n₁ + t * m₁) - ((1 - t) * n₂ + t * m₂) -
                t * ((n₁ + m₁) - (n₂ + m₂)) := by ring
          _ = 0 := by rw [heq, hsumr]; ring
      rcases mul_eq_zero.mp hmul with ht_eq | hzero
      · linarith
      · exact absurd (sub_eq_zero.mp hzero) hnr
  have hpair : ∀ {a₀ a₁ b₀ b₁ : ℝ≥0∞},
      (a₀, a₁) ∈ ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (⊤, ⊤)} :
        Set (ℝ≥0∞ × ℝ≥0∞)) →
      (b₀, b₁) ∈ ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (⊤, ⊤)} :
        Set (ℝ≥0∞ × ℝ≥0∞)) →
      (a₀, a₁) ≠ (b₀, b₁) → ∀ {t : ℝ}, 0 < t → t < 1 →
      ENNReal.ofReal (1 - t) * a₀ + ENNReal.ofReal t * a₁ =
        ENNReal.ofReal (1 - t) * b₀ + ENNReal.ofReal t * b₁ → t = 1 / 2 := by
    intro a₀ a₁ b₀ b₁ ha hb hne t ht0 ht1 heq
    have h1t : (ENNReal.ofReal (1 - t) : ℝ≥0∞) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have ht : (ENNReal.ofReal t : ℝ≥0∞) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    have htop_rhs : ENNReal.ofReal (1 - t) * ⊤ + ENNReal.ofReal t * ⊤ = ⊤ := by
      simp [h1t, ht]
    have hfin : ∀ a b : ℕ, ENNReal.ofReal (1 - t) * a + ENNReal.ofReal t * b ≠ ⊤ := fun a b ↦
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top a),
         ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top b)⟩
    have hmem : ∀ {x₀ x₁ : ℝ≥0∞},
        (x₀, x₁) ∈ ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (⊤, ⊤)} :
          Set (ℝ≥0∞ × ℝ≥0∞)) →
        (x₀ = ⊤ ∧ x₁ = ⊤) ∨ ∃ n m : ℕ, x₀ = n ∧ x₁ = m ∧
          (n, m) ∈ ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3)} :
            Finset (ℕ × ℕ)) := by
      intro x₀ x₁ hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨0, 1, by simp, by simp, by decide⟩
      · exact Or.inr ⟨1, 0, by simp, by simp, by decide⟩
      · exact Or.inr ⟨1, 2, by simp, by simp, by decide⟩
      · exact Or.inr ⟨2, 1, by simp, by simp, by decide⟩
      · exact Or.inr ⟨2, 3, by simp, by simp, by decide⟩
      · exact Or.inr ⟨3, 2, by simp, by simp, by decide⟩
      · exact Or.inr ⟨3, 3, by simp, by simp, by decide⟩
      · exact Or.inl ⟨rfl, rfl⟩
    rcases hmem ha with ⟨rfl, rfl⟩ | ⟨n₁, m₁, rfl, rfl, hp⟩ <;>
    rcases hmem hb with ⟨rfl, rfl⟩ | ⟨n₂, m₂, rfl, rfl, hq⟩
    · exact absurd rfl hne
    · exact False.elim (hfin n₂ m₂ (heq.symm.trans htop_rhs))
    · exact False.elim (hfin n₁ m₁ (heq.trans htop_rhs))
    · have hpq : (n₁, m₁) ≠ (n₂, m₂) := fun h ↦
        hne (by cases h; rfl)
      have hr := congrArg ENNReal.toReal heq
      have hlt1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top n₁))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top m₁)),
        ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top n₂))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top m₂)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal hlt1, ENNReal.toReal_ofReal ht0.le,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hr
      exact hfin_pairs hp hq hpq ht0 ht1 hr
  ext t
  constructor
  · rintro ⟨ht0, ht1, rfl | rfl | ⟨r, r', hne, heq⟩⟩
    · simp
    · simp
    · by_cases h0 : t = 0
      · simp [h0]
      · by_cases h1 : t = 1
        · simp [h1]
        · have hr : (f₀ r, f₁ r) ∈
              ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (⊤, ⊤)} :
                Set (ℝ≥0∞ × ℝ≥0∞)) := hsub ▸ ⟨r, rfl⟩
          have hr' : (f₀ r', f₁ r') ∈
              ({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (⊤, ⊤)} :
                Set (ℝ≥0∞ × ℝ≥0∞)) := hsub ▸ ⟨r', rfl⟩
          have hmid := hpair hr hr' hne (lt_of_le_of_ne ht0 (Ne.symm h0))
            (lt_of_le_of_ne ht1 h1) heq
          simp [hmid]
  · intro ht
    rcases (by simpa using ht : t = 0 ∨ t = 1 / 2 ∨ t = 1) with rfl | rfl | rfl
    · exact isSharpCriticalPoint_zero f₀ f₁
    · have h01 : (0, 1) ∈ Set.range (fun r ↦ (f₀ r, f₁ r)) := hsub.symm ▸ by simp
      have h10 : (1, 0) ∈ Set.range (fun r ↦ (f₀ r, f₁ r)) := hsub.symm ▸ by simp
      obtain ⟨r₀, hr₀⟩ := h01
      obtain ⟨r₁, hr₁⟩ := h10
      refine ⟨by norm_num, by norm_num, Or.inr (Or.inr ⟨r₀, r₁, ?_, ?_⟩)⟩
      · intro heq; dsimp only at hr₀ hr₁; rw [hr₀, hr₁] at heq; simp at heq
      · have h0a := congrArg Prod.fst hr₀; have h0b := congrArg Prod.snd hr₀
        have h1a := congrArg Prod.fst hr₁; have h1b := congrArg Prod.snd hr₁
        dsimp only at h0a h0b h1a h1b
        simp only [interpFun, h0a, h0b, h1a, h1b, mul_zero, mul_one, zero_add, add_zero]
        norm_num [one_div]
    · exact isSharpCriticalPoint_one f₀ f₁

/-- **Example 6.13 (`interpolation.pdf`)**: for the explicit
interleaving `ex62Interleaving K` of Example 6.2, the sharp critical set is `{0, 1 / 2, 1}`. -/
theorem ex62_sharpCriticalPoints (K : Type u) [Field K] :
    {t : ℝ | IsSharpCriticalPoint (ex62Interleaving K).leftHom.leftAdj
      (ex62Interleaving K).rightHom.leftAdj t} = {0, 1 / 2, 1} :=
  sharpCriticalPoints_of_ex62_pairs
    (fun r ↦ ((ex62Interleaving K).leftHom.leftAdj r : ℝ≥0∞))
    (fun r ↦ ((ex62Interleaving K).rightHom.leftAdj r : ℝ≥0∞))
    (ex62Interleaving_pair_range K)

end CriticalPoints

end Papers.arxiv_2201_06650
