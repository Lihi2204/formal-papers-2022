module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Complex Intuitionistic Fuzzy Sets and Vector Subspaces

Formalization of Section 2 of Ameer Jaber, *On Complex Intuitionistic Fuzzy Lie
Sub-superalgebras* (`arXiv:2208.05765v2`, `main.tex`).

## Main declarations

- `ComplexFuzzyGrade`: polar representation `r * exp (2 * π * ω * I)` of complex fuzzy
  truth values with `(r, ω) ∈ [0, 1] × [0, 1]`, complete lattice operations, polar complement,
  and embedding `toComplex : ℂ` (`main.tex:41–46`).
- `CIFSet`: complex intuitionistic fuzzy (CIF) sets `A = (λ_A, ρ_A)` on `X` satisfying
  `r_A(x) + r̂_A(x) ≤ 1` (`main.tex:41–42, 53–56`).
- `IsHomogeneousCIF`, `IsHomogeneousWith`: homogeneous CIF sets and pairwise homogeneity
  (`main.tex:47–52`).
- `CIFSet.instPartialOrder`, `CIFSet.instLattice`, `CIFSet.instBoundedOrder`: subset inclusion,
  intersection, and union (`main.tex:57–62`).
- `IsCIFVectorSubspace`: CIF vector subspaces of a `K`-vector space (`main.tex:63–69`).
- `CIFSet.add`, `IsCIFDirectSum`, `IsCIFVectorSubspace.add`: complex intuitionistic sum and
  direct sum (Definition 2.4 and Lemma 2.5, `main.tex:70–142`).
- `CIFSet.smul`, `IsCIFVectorSubspace.smul`: scalar multiplication `α A` (`main.tex:143–150, 158`).
- `CIFSet.comap`, `CIFSet.map`, `IsCIFVectorSubspace.comap`, `IsCIFVectorSubspace.map`: preimage
  and image under `K`-linear maps (`main.tex:151–156, 160–163`).
- `IsCIFVectorSubspace.inf`: intersection of CIF vector subspaces (Lemma 2.11,
  `main.tex:164–174`).
- `CIFSet.memCompl`, `CIFSet.nonMemCompl`: complex fuzzy sets `A^c` and `A^L` (`main.tex:277–281`).

## Source correspondence

- `main.tex`: Section 2 (`lines 40–174`) and `lines 277–281`.

## Formalization Notes

- In `main.tex:160` and `main.tex:162` (referenced as Lemmas 2.3 and 2.4 in `main.tex:529, 600`),
  the text states "let `f : V → V'` be any map"; preservation of CIF vector subspaces under
  `comap` and `map` requires `f` to be `K`-linear (`V →ₗ[K] V'`).
- In `main.tex:361` and `main.tex:450`, homogeneity of `A` with `B` is assumed in the narrative,
  whereas in the coordinatewise polar lattice `[0, 1] × [0, 1]` closure under sum and intersection
  holds unconditionally.
- Per `main.tex:69`, `IsCIFVectorSubspace` incorporates the paper's standing normalization
  `λ_A(0) = 1` and `ρ_A(0) = 0`.
-/

public section

namespace Papers.arxiv_2208_05765

open scoped unitInterval

/-! ### Polar complex fuzzy truth values -/

/-- Polar representation `(r, ω) ∈ [0, 1] × [0, 1]` of a complex fuzzy membership degree
`r * exp (2 * π * ω * I)` in the closed unit disk (`main.tex:41–46`). -/
@[ext]
structure ComplexFuzzyGrade where
  /-- Radial amplitude `r ∈ [0, 1]`. -/
  radius : I
  /-- Normalized phase `ω ∈ [0, 1]` representing `exp (2 * π * ω * I)`. -/
  phase : I

namespace ComplexFuzzyGrade

/-- The complex number `r * exp (2 * π * ω * I) ∈ ℂ` represented by `(r, ω)`. -/
@[expose] noncomputable def toComplex (z : ComplexFuzzyGrade) : ℂ :=
  (z.radius : ℝ) * Complex.exp (2 * Real.pi * (z.phase : ℝ) * Complex.I)

/-- Definitional unfolding of `ComplexFuzzyGrade.toComplex`. -/
theorem toComplex_def (z : ComplexFuzzyGrade) :
    z.toComplex = (z.radius : ℝ) * Complex.exp (2 * Real.pi * (z.phase : ℝ) * Complex.I) := rfl

/-- The modulus of `z.toComplex` equals `(z.radius : ℝ)`. -/
@[simp] theorem norm_toComplex (z : ComplexFuzzyGrade) : ‖z.toComplex‖ = (z.radius : ℝ) := by
  rw [toComplex_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg z.radius.2.1]
  have hre : (2 * (Real.pi : ℂ) * (z.phase : ℂ) * Complex.I).re = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]

/-- Coordinatewise complete lattice structure on `ComplexFuzzyGrade` (`main.tex:45–46, 88–89`). -/
noncomputable instance instCompleteLattice : CompleteLattice ComplexFuzzyGrade where
  le z w := z.radius ≤ w.radius ∧ z.phase ≤ w.phase
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := ComplexFuzzyGrade.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)
  sup z w := ⟨max z.radius w.radius, max z.phase w.phase⟩
  le_sup_left _ _ := ⟨le_max_left _ _, le_max_left _ _⟩
  le_sup_right _ _ := ⟨le_max_right _ _, le_max_right _ _⟩
  sup_le _ _ _ h1 h2 := ⟨max_le h1.1 h2.1, max_le h1.2 h2.2⟩
  inf z w := ⟨min z.radius w.radius, min z.phase w.phase⟩
  inf_le_left _ _ := ⟨min_le_left _ _, min_le_left _ _⟩
  inf_le_right _ _ := ⟨min_le_right _ _, min_le_right _ _⟩
  le_inf _ _ _ h1 h2 := ⟨le_min h1.1 h2.1, le_min h1.2 h2.2⟩
  sSup S := ⟨sSup (radius '' S), sSup (phase '' S)⟩
  isLUB_sSup _ :=
    ⟨fun _ hz ↦ ⟨le_sSup ⟨_, hz, rfl⟩, le_sSup ⟨_, hz, rfl⟩⟩,
      fun _ hb ↦ ⟨sSup_le fun _ ⟨z, hz, hr⟩ ↦ hr ▸ (hb hz).1,
        sSup_le fun _ ⟨z, hz, hp⟩ ↦ hp ▸ (hb hz).2⟩⟩
  sInf S := ⟨sInf (radius '' S), sInf (phase '' S)⟩
  isGLB_sInf _ :=
    ⟨fun _ hz ↦ ⟨sInf_le ⟨_, hz, rfl⟩, sInf_le ⟨_, hz, rfl⟩⟩,
      fun _ hb ↦ ⟨le_sInf fun _ ⟨z, hz, hr⟩ ↦ hr ▸ (hb hz).1,
        le_sInf fun _ ⟨z, hz, hp⟩ ↦ hp ▸ (hb hz).2⟩⟩
  top := ⟨1, 1⟩
  le_top _ := ⟨le_top, le_top⟩
  bot := ⟨0, 0⟩
  bot_le _ := ⟨bot_le, bot_le⟩

/-- Characterization of `≤` on `ComplexFuzzyGrade`. -/
@[grind =] theorem le_iff {z w : ComplexFuzzyGrade} :
    z ≤ w ↔ z.radius ≤ w.radius ∧ z.phase ≤ w.phase := Iff.rfl

/-- Radius of `z ⊔ w`. -/
@[simp, grind =] theorem radius_sup (z w : ComplexFuzzyGrade) :
    (z ⊔ w).radius = max z.radius w.radius := rfl

/-- Phase of `z ⊔ w`. -/
@[simp, grind =] theorem phase_sup (z w : ComplexFuzzyGrade) :
    (z ⊔ w).phase = max z.phase w.phase := rfl

/-- Radius of `z ⊓ w`. -/
@[simp, grind =] theorem radius_inf (z w : ComplexFuzzyGrade) :
    (z ⊓ w).radius = min z.radius w.radius := rfl

/-- Phase of `z ⊓ w`. -/
@[simp, grind =] theorem phase_inf (z w : ComplexFuzzyGrade) :
    (z ⊓ w).phase = min z.phase w.phase := rfl

/-- Radius of `⊥ : ComplexFuzzyGrade` is `0`. -/
@[simp, grind =] theorem radius_bot : (⊥ : ComplexFuzzyGrade).radius = 0 := rfl

/-- Phase of `⊥ : ComplexFuzzyGrade` is `0`. -/
@[simp, grind =] theorem phase_bot : (⊥ : ComplexFuzzyGrade).phase = 0 := rfl

/-- Radius of `⊤ : ComplexFuzzyGrade` is `1`. -/
@[simp, grind =] theorem radius_top : (⊤ : ComplexFuzzyGrade).radius = 1 := rfl

/-- Phase of `⊤ : ComplexFuzzyGrade` is `1`. -/
@[simp, grind =] theorem phase_top : (⊤ : ComplexFuzzyGrade).phase = 1 := rfl

/-- Radius of `sSup S` equals `sSup (radius '' S)`. -/
theorem radius_sSup (S : Set ComplexFuzzyGrade) : (sSup S).radius = sSup (radius '' S) := rfl

/-- Phase of `sSup S` equals `sSup (phase '' S)`. -/
theorem phase_sSup (S : Set ComplexFuzzyGrade) : (sSup S).phase = sSup (phase '' S) := rfl

/-- Radius of `sInf S` equals `sInf (radius '' S)`. -/
theorem radius_sInf (S : Set ComplexFuzzyGrade) : (sInf S).radius = sInf (radius '' S) := rfl

/-- Phase of `sInf S` equals `sInf (phase '' S)`. -/
theorem phase_sInf (S : Set ComplexFuzzyGrade) : (sInf S).phase = sInf (phase '' S) := rfl

/-- `⊥` embeds as `0 : ℂ` (`0 * exp (2 * π * 0 * I) = 0`, `main.tex:69`). -/
@[simp] theorem toComplex_bot : (⊥ : ComplexFuzzyGrade).toComplex = 0 := by
  simp [toComplex_def]

/-- `⊤` embeds as `1 : ℂ` (`1 * exp (2 * π * 1 * I) = 1`, `main.tex:69`). -/
@[simp] theorem toComplex_top : (⊤ : ComplexFuzzyGrade).toComplex = 1 := by
  simp only [toComplex_def, radius_top, phase_top]
  norm_num

/-- Polar complement `(1 - r, 1 - ω)` (`main.tex:277`). -/
@[expose] def polarCompl (z : ComplexFuzzyGrade) : ComplexFuzzyGrade where
  radius := ⟨1 - (z.radius : ℝ), sub_nonneg.mpr z.radius.2.2, sub_le_self 1 z.radius.2.1⟩
  phase := ⟨1 - (z.phase : ℝ), sub_nonneg.mpr z.phase.2.2, sub_le_self 1 z.phase.2.1⟩

/-- Radius of `polarCompl z` as a real number. -/
@[simp, grind =] theorem coe_radius_polarCompl (z : ComplexFuzzyGrade) :
    (z.polarCompl.radius : ℝ) = 1 - (z.radius : ℝ) := rfl

/-- Phase of `polarCompl z` as a real number. -/
@[simp, grind =] theorem coe_phase_polarCompl (z : ComplexFuzzyGrade) :
    (z.polarCompl.phase : ℝ) = 1 - (z.phase : ℝ) := rfl

/-- `polarCompl` is an involution. -/
@[simp, grind =] theorem polarCompl_polarCompl (z : ComplexFuzzyGrade) :
    z.polarCompl.polarCompl = z := by
  ext <;> simp

/-- `polarCompl` reverses the partial order. -/
theorem polarCompl_le_polarCompl_iff {z w : ComplexFuzzyGrade} :
    z.polarCompl ≤ w.polarCompl ↔ w ≤ z := by
  simp only [le_iff, ← Subtype.coe_le_coe, coe_radius_polarCompl, coe_phase_polarCompl]
  constructor
  · rintro ⟨hr, hp⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hr, hp⟩; exact ⟨by linarith, by linarith⟩

/-- `polarCompl` turns `⊓` into `⊔`. -/
@[simp] theorem polarCompl_inf (z w : ComplexFuzzyGrade) :
    (z ⊓ w).polarCompl = z.polarCompl ⊔ w.polarCompl := by
  ext
  · rcases le_total z.radius w.radius with h | h
    · have hc : (z.radius : ℝ) ≤ (w.radius : ℝ) := Subtype.coe_le_coe.mpr h
      simp [h]; linarith
    · have hc : (w.radius : ℝ) ≤ (z.radius : ℝ) := Subtype.coe_le_coe.mpr h
      simp [h]; linarith
  · rcases le_total z.phase w.phase with h | h
    · have hc : (z.phase : ℝ) ≤ (w.phase : ℝ) := Subtype.coe_le_coe.mpr h
      simp [h]; linarith
    · have hc : (w.phase : ℝ) ≤ (z.phase : ℝ) := Subtype.coe_le_coe.mpr h
      simp [h]; linarith

/-- `polarCompl` turns `⊔` into `⊓`. -/
@[simp] theorem polarCompl_sup (z w : ComplexFuzzyGrade) :
    (z ⊔ w).polarCompl = z.polarCompl ⊓ w.polarCompl := by
  ext
  · rcases le_total z.radius w.radius with h | h
    · have hc : (z.radius : ℝ) ≤ (w.radius : ℝ) := Subtype.coe_le_coe.mpr h
      simp [h]; linarith
    · have hc : (w.radius : ℝ) ≤ (z.radius : ℝ) := Subtype.coe_le_coe.mpr h
      simp [h]; linarith
  · rcases le_total z.phase w.phase with h | h
    · have hc : (z.phase : ℝ) ≤ (w.phase : ℝ) := Subtype.coe_le_coe.mpr h
      simp [h]; linarith
    · have hc : (w.phase : ℝ) ≤ (z.phase : ℝ) := Subtype.coe_le_coe.mpr h
      simp [h]; linarith

/-- `polarCompl ⊤ = ⊥`. -/
@[simp] theorem polarCompl_top : (⊤ : ComplexFuzzyGrade).polarCompl = ⊥ := by
  ext <;> simp

/-- `polarCompl ⊥ = ⊤`. -/
@[simp] theorem polarCompl_bot : (⊥ : ComplexFuzzyGrade).polarCompl = ⊤ := by
  ext <;> simp

/-- `polarCompl` turns `sSup` into `sInf`. -/
theorem polarCompl_sSup (S : Set ComplexFuzzyGrade) :
    (sSup S).polarCompl = sInf (polarCompl '' S) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨z, hz, rfl⟩
    exact polarCompl_le_polarCompl_iff.mpr (le_sSup hz)
  · rw [← polarCompl_le_polarCompl_iff, polarCompl_polarCompl]
    refine sSup_le fun z hz ↦ ?_
    have h1 : sInf (polarCompl '' S) ≤ z.polarCompl := sInf_le (Set.mem_image_of_mem polarCompl hz)
    rw [← polarCompl_polarCompl (sInf (polarCompl '' S))] at h1
    exact polarCompl_le_polarCompl_iff.mp h1

/-- `polarCompl` turns `sInf` into `sSup`. -/
theorem polarCompl_sInf (S : Set ComplexFuzzyGrade) :
    (sInf S).polarCompl = sSup (polarCompl '' S) := by
  have h := congrArg polarCompl (polarCompl_sSup (polarCompl '' S))
  rw [polarCompl_polarCompl, Set.image_image] at h
  simpa using h.symm

/-- Binary meet distributes over `sSup` in `ComplexFuzzyGrade`. -/
theorem sSup_inf_sSup_le {S T : Set ComplexFuzzyGrade} {w : ComplexFuzzyGrade}
    (h : ∀ s ∈ S, ∀ t ∈ T, s ⊓ t ≤ w) : sSup S ⊓ sSup T ≤ w := by
  refine ⟨?_, ?_⟩
  · rw [radius_inf, radius_sSup, radius_sSup, sSup_inf_eq]
    simp only [iSup_le_iff, inf_sSup_eq]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact (h s hs t ht).1
  · rw [phase_inf, phase_sSup, phase_sSup, sSup_inf_eq]
    simp only [iSup_le_iff, inf_sSup_eq]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact (h s hs t ht).2

/-- Binary join distributes over `sInf` in `ComplexFuzzyGrade`. -/
theorem le_sInf_sup_sInf {S T : Set ComplexFuzzyGrade} {w : ComplexFuzzyGrade}
    (h : ∀ s ∈ S, ∀ t ∈ T, w ≤ s ⊔ t) : w ≤ sInf S ⊔ sInf T := by
  refine ⟨?_, ?_⟩
  · rw [radius_sup, radius_sInf, radius_sInf, sInf_sup_eq]
    simp only [le_iInf_iff, sup_sInf_eq]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact (h s hs t ht).1
  · rw [phase_sup, phase_sInf, phase_sInf, sInf_sup_eq]
    simp only [le_iInf_iff, sup_sInf_eq]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact (h s hs t ht).2

end ComplexFuzzyGrade

/-! ### Complex intuitionistic fuzzy sets -/

/-- A complex intuitionistic fuzzy (CIF) set `A = (λ_A, ρ_A)` on `X` (`main.tex:41–42, 53–56`),
assigning membership `mem x` and non-membership `nonMem x` in `ComplexFuzzyGrade` subject to
`‖λ_A(x)‖ + ‖ρ_A(x)‖ ≤ 1`. -/
@[ext]
structure CIFSet (X : Type*) where
  /-- Degree of membership `λ_A : X → ComplexFuzzyGrade`. -/
  mem : X → ComplexFuzzyGrade
  /-- Degree of non-membership `ρ_A : X → ComplexFuzzyGrade`. -/
  nonMem : X → ComplexFuzzyGrade
  /-- Intuitionistic disk constraint `r_A(x) + r̂_A(x) ≤ 1`. -/
  radius_add_le_one : ∀ x : X, ((mem x).radius : ℝ) + ((nonMem x).radius : ℝ) ≤ 1

namespace CIFSet

section Basic
variable {X : Type*}

/-- Equivalent norm formulation `‖(A.mem x).toComplex‖ + ‖(A.nonMem x).toComplex‖ ≤ 1`
(`main.tex:41`). -/
theorem norm_toComplex_add_le_one (A : CIFSet X) (x : X) :
    ‖(A.mem x).toComplex‖ + ‖(A.nonMem x).toComplex‖ ≤ 1 := by
  simpa using A.radius_add_le_one x

/-- Subset inclusion `A ⊆ B` (`λ_A ≤ λ_B` and `ρ_A ≥ ρ_B`, `main.tex:59`). -/
instance instPartialOrder : PartialOrder (CIFSet X) where
  le A B := (∀ x : X, A.mem x ≤ B.mem x) ∧ (∀ x : X, B.nonMem x ≤ A.nonMem x)
  le_refl _ := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨fun x ↦ (h1.1 x).trans (h2.1 x), fun x ↦ (h2.2 x).trans (h1.2 x)⟩
  le_antisymm _ _ h1 h2 :=
    CIFSet.ext
      (funext fun x ↦ le_antisymm (h1.1 x) (h2.1 x))
      (funext fun x ↦ le_antisymm (h2.2 x) (h1.2 x))

/-- Characterization of `A ≤ B` on `CIFSet X`. -/
@[grind =] theorem le_iff {A B : CIFSet X} :
    A ≤ B ↔ (∀ x : X, A.mem x ≤ B.mem x) ∧ (∀ x : X, B.nonMem x ≤ A.nonMem x) := Iff.rfl

/-- Disk bound for `(A.mem a ⊓ B.mem b, A.nonMem a ⊔ B.nonMem b)`. -/
theorem radius_add_le_one_inf_elem (A B : CIFSet X) (a b : X) :
    ((A.mem a ⊓ B.mem b).radius : ℝ) + ((A.nonMem a ⊔ B.nonMem b).radius : ℝ) ≤ 1 := by
  simp only [ComplexFuzzyGrade.radius_inf, ComplexFuzzyGrade.radius_sup]
  rcases le_total (A.nonMem a).radius (B.nonMem b).radius with h | h
  · rw [max_eq_right h]
    have hm : ((min (A.mem a).radius (B.mem b).radius : I) : ℝ) ≤ ((B.mem b).radius : ℝ) :=
      Subtype.coe_le_coe.mpr (min_le_right _ _)
    linarith [B.radius_add_le_one b]
  · rw [max_eq_left h]
    have hm : ((min (A.mem a).radius (B.mem b).radius : I) : ℝ) ≤ ((A.mem a).radius : ℝ) :=
      Subtype.coe_le_coe.mpr (min_le_left _ _)
    linarith [A.radius_add_le_one a]

/-- Disk bound for `(A.mem a ⊔ B.mem b, A.nonMem a ⊓ B.nonMem b)`. -/
theorem radius_add_le_one_sup_elem (A B : CIFSet X) (a b : X) :
    ((A.mem a ⊔ B.mem b).radius : ℝ) + ((A.nonMem a ⊓ B.nonMem b).radius : ℝ) ≤ 1 := by
  simp only [ComplexFuzzyGrade.radius_sup, ComplexFuzzyGrade.radius_inf]
  rcases le_total (A.mem a).radius (B.mem b).radius with h | h
  · rw [max_eq_right h]
    have hm : ((min (A.nonMem a).radius (B.nonMem b).radius : I) : ℝ) ≤ ((B.nonMem b).radius : ℝ) :=
      Subtype.coe_le_coe.mpr (min_le_right _ _)
    linarith [B.radius_add_le_one b]
  · rw [max_eq_left h]
    have hm : ((min (A.nonMem a).radius (B.nonMem b).radius : I) : ℝ) ≤ ((A.nonMem a).radius : ℝ) :=
      Subtype.coe_le_coe.mpr (min_le_left _ _)
    linarith [A.radius_add_le_one a]

/-- Intersection `A ⊓ B` and union `A ⊔ B` of CIF sets (`main.tex:60–61`). -/
noncomputable instance instLattice : Lattice (CIFSet X) where
  inf A B :=
    { mem := fun x ↦ A.mem x ⊓ B.mem x
      nonMem := fun x ↦ A.nonMem x ⊔ B.nonMem x
      radius_add_le_one := fun x ↦ radius_add_le_one_inf_elem A B x x }
  inf_le_left _ _ := ⟨fun _ ↦ inf_le_left, fun _ ↦ le_sup_left⟩
  inf_le_right _ _ := ⟨fun _ ↦ inf_le_right, fun _ ↦ le_sup_right⟩
  le_inf _ _ _ h1 h2 := ⟨fun x ↦ le_inf (h1.1 x) (h2.1 x), fun x ↦ sup_le (h1.2 x) (h2.2 x)⟩
  sup A B :=
    { mem := fun x ↦ A.mem x ⊔ B.mem x
      nonMem := fun x ↦ A.nonMem x ⊓ B.nonMem x
      radius_add_le_one := fun x ↦ radius_add_le_one_sup_elem A B x x }
  le_sup_left _ _ := ⟨fun _ ↦ le_sup_left, fun _ ↦ inf_le_left⟩
  le_sup_right _ _ := ⟨fun _ ↦ le_sup_right, fun _ ↦ inf_le_right⟩
  sup_le _ _ _ h1 h2 := ⟨fun x ↦ sup_le (h1.1 x) (h2.1 x), fun x ↦ le_inf (h1.2 x) (h2.2 x)⟩

/-- Membership function of `A ⊓ B`. -/
@[simp, grind =] theorem inf_mem (A B : CIFSet X) (x : X) :
    (A ⊓ B).mem x = A.mem x ⊓ B.mem x := rfl

/-- Non-membership function of `A ⊓ B`. -/
@[simp, grind =] theorem inf_nonMem (A B : CIFSet X) (x : X) :
    (A ⊓ B).nonMem x = A.nonMem x ⊔ B.nonMem x := rfl

/-- Membership function of `A ⊔ B`. -/
@[simp, grind =] theorem sup_mem (A B : CIFSet X) (x : X) :
    (A ⊔ B).mem x = A.mem x ⊔ B.mem x := rfl

/-- Non-membership function of `A ⊔ B`. -/
@[simp, grind =] theorem sup_nonMem (A B : CIFSet X) (x : X) :
    (A ⊔ B).nonMem x = A.nonMem x ⊓ B.nonMem x := rfl

/-- Bottom and top CIF sets (`⊥ = (0, 1)` and `⊤ = (1, 0)`). -/
noncomputable instance instBoundedOrder : BoundedOrder (CIFSet X) where
  bot := { mem := fun _ ↦ ⊥, nonMem := fun _ ↦ ⊤, radius_add_le_one := fun _ ↦ by simp }
  bot_le A := ⟨fun _ ↦ bot_le, fun x ↦ (le_top : A.nonMem x ≤ ⊤)⟩
  top := { mem := fun _ ↦ ⊤, nonMem := fun _ ↦ ⊥, radius_add_le_one := fun _ ↦ by simp }
  le_top A := ⟨fun x ↦ (le_top : A.mem x ≤ ⊤), fun _ ↦ bot_le⟩

/-- Membership function of `⊥ : CIFSet X`. -/
@[simp, grind =] theorem bot_mem (x : X) : (⊥ : CIFSet X).mem x = ⊥ := rfl

/-- Non-membership function of `⊥ : CIFSet X`. -/
@[simp, grind =] theorem bot_nonMem (x : X) : (⊥ : CIFSet X).nonMem x = ⊤ := rfl

/-- Membership function of `⊤ : CIFSet X`. -/
@[simp, grind =] theorem top_mem (x : X) : (⊤ : CIFSet X).mem x = ⊤ := rfl

/-- Non-membership function of `⊤ : CIFSet X`. -/
@[simp, grind =] theorem top_nonMem (x : X) : (⊤ : CIFSet X).nonMem x = ⊥ := rfl

/-- The CIF set `A^c = (λ_A, λ_A^c)` formed from membership and its polar complement
(`main.tex:279`). -/
@[expose] def memCompl (A : CIFSet X) : CIFSet X where
  mem := A.mem
  nonMem x := (A.mem x).polarCompl
  radius_add_le_one x := by simp

/-- Membership function of `A.memCompl`. -/
@[simp, grind =] theorem memCompl_mem (A : CIFSet X) (x : X) : A.memCompl.mem x = A.mem x := rfl

/-- Non-membership function of `A.memCompl`. -/
@[simp, grind =] theorem memCompl_nonMem (A : CIFSet X) (x : X) :
    A.memCompl.nonMem x = (A.mem x).polarCompl := rfl

/-- The CIF set `A^L = (ρ_A^c, ρ_A)` formed from the polar complement of non-membership and
non-membership (`main.tex:280`). -/
@[expose] def nonMemCompl (A : CIFSet X) : CIFSet X where
  mem x := (A.nonMem x).polarCompl
  nonMem := A.nonMem
  radius_add_le_one x := by simp

/-- Membership function of `A.nonMemCompl`. -/
@[simp, grind =] theorem nonMemCompl_mem (A : CIFSet X) (x : X) :
    A.nonMemCompl.mem x = (A.nonMem x).polarCompl := rfl

/-- Non-membership function of `A.nonMemCompl`. -/
@[simp, grind =] theorem nonMemCompl_nonMem (A : CIFSet X) (x : X) :
    A.nonMemCompl.nonMem x = A.nonMem x := rfl

end Basic

/-! ### Homogeneity of CIF sets -/

/-- A CIF set `A` on `X` is homogeneous if amplitude and phase induce identical preorders on `X`
for both `mem` and `nonMem` (`main.tex:47–49`). -/
@[expose] def IsHomogeneousCIF {X : Type*} (A : CIFSet X) : Prop :=
  (∀ x y : X, (A.mem x).radius ≤ (A.mem y).radius ↔ (A.mem x).phase ≤ (A.mem y).phase) ∧
    (∀ x y : X, (A.nonMem x).radius ≤ (A.nonMem y).radius ↔ (A.nonMem x).phase ≤ (A.nonMem y).phase)

/-- Definitional unfolding of `IsHomogeneousCIF`. -/
theorem isHomogeneousCIF_def {X : Type*} (A : CIFSet X) :
    IsHomogeneousCIF A =
      ((∀ x y : X, (A.mem x).radius ≤ (A.mem y).radius ↔ (A.mem x).phase ≤ (A.mem y).phase) ∧
        (∀ x y : X,
          (A.nonMem x).radius ≤ (A.nonMem y).radius ↔ (A.nonMem x).phase ≤ (A.nonMem y).phase)) :=
  rfl

/-- `A` is homogeneous with `B` on `X` (`main.tex:50–52`). -/
@[expose] def IsHomogeneousWith {X : Type*} (A B : CIFSet X) : Prop :=
  (∀ x y : X, (A.mem x).radius ≤ (B.mem y).radius ↔ (A.mem x).phase ≤ (B.mem y).phase) ∧
    (∀ x y : X, (A.nonMem x).radius ≤ (B.nonMem y).radius ↔ (A.nonMem x).phase ≤ (B.nonMem y).phase)

/-- Self-homogeneity `IsHomogeneousWith A A` coincides with `IsHomogeneousCIF A`. -/
@[simp] theorem isHomogeneousWith_self_iff {X : Type*} (A : CIFSet X) :
    IsHomogeneousWith A A ↔ IsHomogeneousCIF A := by rfl

/-! ### CIF vector subspaces, sum, scalar multiplication, image, and preimage -/

section VectorSubspace
variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A CIF set `A` of a `K`-vector space `V` is a CIF vector subspace (`main.tex:63–69`) if
`A.mem 0 = ⊤`, `A.nonMem 0 = ⊥`, `A` is closed under addition (`⊓` on `mem`, `⊔` on `nonMem`),
and `A` is closed under scalar multiplication. -/
@[expose] def IsCIFVectorSubspace (A : CIFSet V) : Prop :=
  (A.mem 0 = ⊤ ∧ A.nonMem 0 = ⊥) ∧
    (∀ x y : V, A.mem x ⊓ A.mem y ≤ A.mem (x + y) ∧ A.nonMem (x + y) ≤ A.nonMem x ⊔ A.nonMem y) ∧
    (∀ (α : K) (x : V), A.mem x ≤ A.mem (α • x) ∧ A.nonMem (α • x) ≤ A.nonMem x)

/-- Unfolding lemma for `IsCIFVectorSubspace`. -/
theorem isCIFVectorSubspace_iff {A : CIFSet V} :
    IsCIFVectorSubspace K A ↔
      (A.mem 0 = ⊤ ∧ A.nonMem 0 = ⊥) ∧
      (∀ x y : V, A.mem x ⊓ A.mem y ≤ A.mem (x + y) ∧ A.nonMem (x + y) ≤ A.nonMem x ⊔ A.nonMem y) ∧
      (∀ (α : K) (x : V), A.mem x ≤ A.mem (α • x) ∧ A.nonMem (α • x) ≤ A.nonMem x) := Iff.rfl

variable {K}

/-- In a CIF vector subspace, `A.mem 0 = ⊤`. -/
theorem IsCIFVectorSubspace.mem_zero {A : CIFSet V} (hA : IsCIFVectorSubspace K A) :
    A.mem 0 = ⊤ := hA.1.1

/-- In a CIF vector subspace, `A.nonMem 0 = ⊥`. -/
theorem IsCIFVectorSubspace.nonMem_zero {A : CIFSet V} (hA : IsCIFVectorSubspace K A) :
    A.nonMem 0 = ⊥ := hA.1.2

/-- Negation invariance of `A.mem` for a CIF vector subspace. -/
theorem IsCIFVectorSubspace.mem_neg {A : CIFSet V} (hA : IsCIFVectorSubspace K A) (x : V) :
    A.mem (-x) = A.mem x := by
  apply le_antisymm
  · simpa using (hA.2.2 (-1 : K) (-x)).1
  · simpa using (hA.2.2 (-1 : K) x).1

/-- Negation invariance of `A.nonMem` for a CIF vector subspace. -/
theorem IsCIFVectorSubspace.nonMem_neg {A : CIFSet V} (hA : IsCIFVectorSubspace K A)
    (x : V) : A.nonMem (-x) = A.nonMem x := by
  apply le_antisymm
  · simpa using (hA.2.2 (-1 : K) x).2
  · simpa using (hA.2.2 (-1 : K) (-x)).2

end VectorSubspace

section SumAndDirectSum
variable {V : Type*} [AddCommMonoid V]

/-- Disk bound for `CIFSet.add A B` at `x : V`. -/
theorem radius_add_le_one_add (A B : CIFSet V) (x : V) :
    ((sSup {z : ComplexFuzzyGrade | ∃ a b : V, a + b = x ∧ z = A.mem a ⊓ B.mem b}).radius : ℝ) +
      ((sInf {z : ComplexFuzzyGrade | ∃ a b : V, a + b = x ∧ z = A.nonMem a ⊔ B.nonMem b}).radius :
        ℝ) ≤ 1 := by
  rw [ComplexFuzzyGrade.radius_sSup, ComplexFuzzyGrade.radius_sInf]
  let q : I := sInf (ComplexFuzzyGrade.radius ''
    {z : ComplexFuzzyGrade | ∃ a b : V, a + b = x ∧ z = A.nonMem a ⊔ B.nonMem b})
  have hle : sSup (ComplexFuzzyGrade.radius ''
      {z : ComplexFuzzyGrade | ∃ a b : V, a + b = x ∧ z = A.mem a ⊓ B.mem b}) ≤
      (⟨1 - (q : ℝ), sub_nonneg.mpr q.2.2, sub_le_self 1 q.2.1⟩ : I) := by
    refine sSup_le ?_
    rintro _ ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
    rw [← Subtype.coe_le_coe]
    dsimp only
    have hinf_le : (q : ℝ) ≤ ((A.nonMem a ⊔ B.nonMem b).radius : ℝ) :=
      Subtype.coe_le_coe.mpr (sInf_le ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩)
    have hsum := radius_add_le_one_inf_elem A B a b
    linarith
  have hcoe := Subtype.coe_le_coe.mpr hle
  dsimp only [q] at hcoe
  linarith

/-- Complex intuitionistic sum `A + B` of CIF sets on an additive monoid `V`
(Definition 2.4, `main.tex:70–76`). -/
@[expose] noncomputable def add (A B : CIFSet V) : CIFSet V where
  mem x := sSup {z : ComplexFuzzyGrade | ∃ a b : V, a + b = x ∧ z = A.mem a ⊓ B.mem b}
  nonMem x := sInf {z : ComplexFuzzyGrade | ∃ a b : V, a + b = x ∧ z = A.nonMem a ⊔ B.nonMem b}
  radius_add_le_one := radius_add_le_one_add A B

/-- `Add (CIFSet V)` instance via `CIFSet.add`. -/
noncomputable instance instAdd : Add (CIFSet V) where
  add := CIFSet.add

/-- Evaluation of `(A + B).mem x`. -/
theorem add_mem_apply (A B : CIFSet V) (x : V) :
    (A + B).mem x = sSup {z : ComplexFuzzyGrade | ∃ a b : V, a + b = x ∧ z = A.mem a ⊓ B.mem b} :=
  rfl

/-- Evaluation of `(A + B).nonMem x`. -/
theorem add_nonMem_apply (A B : CIFSet V) (x : V) :
    (A + B).nonMem x =
      sInf {z : ComplexFuzzyGrade | ∃ a b : V, a + b = x ∧ z = A.nonMem a ⊔ B.nonMem b} :=
  rfl

/-- Lower bound `A.mem a ⊓ B.mem b ≤ (A + B).mem (a + b)`. -/
theorem le_add_mem (A B : CIFSet V) (a b : V) :
    A.mem a ⊓ B.mem b ≤ (A + B).mem (a + b) :=
  le_sSup ⟨a, b, rfl, rfl⟩

/-- Upper bound `(A + B).nonMem (a + b) ≤ A.nonMem a ⊔ B.nonMem b`. -/
theorem add_nonMem_le (A B : CIFSet V) (a b : V) :
    (A + B).nonMem (a + b) ≤ A.nonMem a ⊔ B.nonMem b :=
  sInf_le ⟨a, b, rfl, rfl⟩

/-- `A + B` is a CIF direct sum `A ⊕ B` when `(A ⊓ B)(0) = (1, 0)` and `(A ⊓ B)(x) = (0, 1)`
for all `x ≠ 0` (`main.tex:77–81`). -/
@[expose] def IsCIFDirectSum (A B : CIFSet V) : Prop :=
  ((A ⊓ B).mem 0 = ⊤ ∧ (A ⊓ B).nonMem 0 = ⊥) ∧
    ∀ x : V, x ≠ 0 → (A ⊓ B).mem x = ⊥ ∧ (A ⊓ B).nonMem x = ⊤

end SumAndDirectSum

/-- Lemma 2.5 (`main.tex:82–142`): the sum `A + B` of two CIF vector
subspaces of `V` is a CIF vector subspace of `V` (even without assuming `IsHomogeneousWith A B`). -/
theorem IsCIFVectorSubspace.add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A B : CIFSet V} (hA : IsCIFVectorSubspace K A) (hB : IsCIFVectorSubspace K B) :
    IsCIFVectorSubspace K (A + B) := by
  refine ⟨⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩, fun α x ↦ ⟨?_, ?_⟩⟩
  · apply le_antisymm le_top
    simpa [hA.mem_zero, hB.mem_zero] using le_add_mem A B 0 0
  · apply le_antisymm _ bot_le
    simpa [hA.nonMem_zero, hB.nonMem_zero] using add_nonMem_le A B 0 0
  · rw [add_mem_apply, add_mem_apply]
    refine ComplexFuzzyGrade.sSup_inf_sSup_le ?_
    rintro u ⟨a, b, rfl, rfl⟩ v ⟨c, d, rfl, rfl⟩
    calc (A.mem a ⊓ B.mem b) ⊓ (A.mem c ⊓ B.mem d)
        = (A.mem a ⊓ A.mem c) ⊓ (B.mem b ⊓ B.mem d) := inf_inf_inf_comm _ _ _ _
      _ ≤ A.mem (a + c) ⊓ B.mem (b + d) := inf_le_inf (hA.2.1 a c).1 (hB.2.1 b d).1
      _ ≤ (A + B).mem ((a + c) + (b + d)) := le_add_mem A B (a + c) (b + d)
      _ = (A + B).mem ((a + b) + (c + d)) := by rw [add_add_add_comm]
  · rw [add_nonMem_apply, add_nonMem_apply]
    refine ComplexFuzzyGrade.le_sInf_sup_sInf ?_
    rintro u ⟨a, b, rfl, rfl⟩ v ⟨c, d, rfl, rfl⟩
    calc (A + B).nonMem ((a + b) + (c + d))
        = (A + B).nonMem ((a + c) + (b + d)) := by rw [add_add_add_comm]
      _ ≤ A.nonMem (a + c) ⊔ B.nonMem (b + d) := add_nonMem_le A B (a + c) (b + d)
      _ ≤ (A.nonMem a ⊔ A.nonMem c) ⊔ (B.nonMem b ⊔ B.nonMem d) :=
          sup_le_sup (hA.2.1 a c).2 (hB.2.1 b d).2
      _ = (A.nonMem a ⊔ B.nonMem b) ⊔ (A.nonMem c ⊔ B.nonMem d) := sup_sup_sup_comm _ _ _ _
  · rw [add_mem_apply, sSup_le_iff]
    rintro u ⟨a, b, rfl, rfl⟩
    calc A.mem a ⊓ B.mem b
        ≤ A.mem (α • a) ⊓ B.mem (α • b) := inf_le_inf (hA.2.2 α a).1 (hB.2.2 α b).1
      _ ≤ (A + B).mem (α • a + α • b) := le_add_mem A B (α • a) (α • b)
      _ = (A + B).mem (α • (a + b)) := by rw [smul_add]
  · rw [add_nonMem_apply]
    refine le_sInf ?_
    rintro u ⟨a, b, rfl, rfl⟩
    calc (A + B).nonMem (α • (a + b))
        = (A + B).nonMem (α • a + α • b) := by rw [smul_add]
      _ ≤ A.nonMem (α • a) ⊔ B.nonMem (α • b) := add_nonMem_le A B (α • a) (α • b)
      _ ≤ A.nonMem a ⊔ B.nonMem b := sup_le_sup (hA.2.2 α a).2 (hB.2.2 α b).2

/-! ### Scalar multiplication `α A`, preimage `f⁻¹(B)`, and image `f(A)` -/

section SmulMapComap

/-- Scalar multiple `α A` of a CIF set `A` on a `K`-vector space (`main.tex:143–150`). -/
@[expose] noncomputable def smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (α : K) (A : CIFSet V) : CIFSet V where
  mem x := by
    classical
    exact if α ≠ 0 then A.mem (α⁻¹ • x) else if x = 0 then ⊤ else ⊥
  nonMem x := by
    classical
    exact if α ≠ 0 then A.nonMem (α⁻¹ • x) else if x = 0 then ⊥ else ⊤
  radius_add_le_one x := by
    classical
    split_ifs with hα hx
    · exact A.radius_add_le_one (α⁻¹ • x)
    · simp
    · simp

/-- `SMul K (CIFSet V)` instance via `CIFSet.smul`. -/
noncomputable instance instSMul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    SMul K (CIFSet V) where
  smul := CIFSet.smul

/-- Evaluation of `(α • A).mem x` when `α ≠ 0`. -/
@[simp] theorem smul_mem_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {α : K} (hα : α ≠ 0) (A : CIFSet V) (x : V) :
    (α • A).mem x = A.mem (α⁻¹ • x) := by
  change (CIFSet.smul α A).mem x = _
  classical simp [CIFSet.smul, hα]

/-- Evaluation of `(α • A).nonMem x` when `α ≠ 0`. -/
@[simp] theorem smul_nonMem_of_ne_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {α : K} (hα : α ≠ 0) (A : CIFSet V) (x : V) :
    (α • A).nonMem x = A.nonMem (α⁻¹ • x) := by
  change (CIFSet.smul α A).nonMem x = _
  classical simp [CIFSet.smul, hα]

/-- Evaluation of `((0 : K) • A).mem x`. -/
@[simp] theorem zero_smul_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : CIFSet V) (x : V) [Decidable (x = 0)] :
    ((0 : K) • A).mem x = if x = 0 then ⊤ else ⊥ := by
  change (CIFSet.smul (0 : K) A).mem x = _
  classical simp [CIFSet.smul]

/-- Evaluation of `((0 : K) • A).nonMem x`. -/
@[simp] theorem zero_smul_nonMem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : CIFSet V) (x : V) [Decidable (x = 0)] :
    ((0 : K) • A).nonMem x = if x = 0 then ⊥ else ⊤ := by
  change (CIFSet.smul (0 : K) A).nonMem x = _
  classical simp [CIFSet.smul]

/-- Preimage `f⁻¹(B)` of a CIF set `B` along a map `f : X → Y` (`main.tex:151–152`). -/
@[expose] def comap {X Y : Type*} (f : X → Y) (B : CIFSet Y) : CIFSet X where
  mem x := B.mem (f x)
  nonMem x := B.nonMem (f x)
  radius_add_le_one x := B.radius_add_le_one (f x)

/-- Membership function of `B.comap f`. -/
@[simp, grind =] theorem comap_mem {X Y : Type*} (f : X → Y) (B : CIFSet Y) (x : X) :
    (B.comap f).mem x = B.mem (f x) := rfl

/-- Non-membership function of `B.comap f`. -/
@[simp, grind =] theorem comap_nonMem {X Y : Type*} (f : X → Y) (B : CIFSet Y) (x : X) :
    (B.comap f).nonMem x = B.nonMem (f x) := rfl

/-- Disk bound for `CIFSet.map f A` at `y : Y`. -/
theorem radius_add_le_one_map {X Y : Type*} (f : X → Y) (A : CIFSet X) (y : Y) :
    ((sSup {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.mem x}).radius : ℝ) +
      ((sInf {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.nonMem x}).radius : ℝ) ≤ 1 := by
  rw [ComplexFuzzyGrade.radius_sSup, ComplexFuzzyGrade.radius_sInf]
  by_cases hy : ∃ x : X, f x = y
  · rcases hy with ⟨_, _⟩
    let q : I := sInf (ComplexFuzzyGrade.radius ''
      {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.nonMem x})
    have hle : sSup (ComplexFuzzyGrade.radius ''
        {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.mem x}) ≤
        (⟨1 - (q : ℝ), sub_nonneg.mpr q.2.2, sub_le_self 1 q.2.1⟩ : I) := by
      refine sSup_le ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [← Subtype.coe_le_coe]
      dsimp only
      have hinf_le : (q : ℝ) ≤ ((A.nonMem x).radius : ℝ) :=
        Subtype.coe_le_coe.mpr (sInf_le ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
      linarith [A.radius_add_le_one x]
    have hcoe := Subtype.coe_le_coe.mpr hle
    dsimp only [q] at hcoe
    linarith
  · have hemp1 : (ComplexFuzzyGrade.radius ''
        {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.mem x}) = ∅ := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      rintro _ ⟨x, hx, _⟩ _
      exact hy ⟨x, hx⟩
    have hemp2 : (ComplexFuzzyGrade.radius ''
        {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.nonMem x}) = ∅ := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      rintro _ ⟨x, hx, _⟩ _
      exact hy ⟨x, hx⟩
    rw [hemp1, hemp2, sSup_empty, sInf_empty]
    simp

/-- Image `f(A)` of a CIF set `A` along a map `f : X → Y` (`main.tex:152–155`). -/
@[expose] noncomputable def map {X Y : Type*} (f : X → Y) (A : CIFSet X) : CIFSet Y where
  mem y := sSup {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.mem x}
  nonMem y := sInf {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.nonMem x}
  radius_add_le_one := radius_add_le_one_map f A

/-- Evaluation of `(A.map f).mem y`. -/
theorem map_mem_apply {X Y : Type*} (f : X → Y) (A : CIFSet X) (y : Y) :
    (A.map f).mem y = sSup {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.mem x} := rfl

/-- Evaluation of `(A.map f).nonMem y`. -/
theorem map_nonMem_apply {X Y : Type*} (f : X → Y) (A : CIFSet X) (y : Y) :
    (A.map f).nonMem y = sInf {z : ComplexFuzzyGrade | ∃ x : X, f x = y ∧ z = A.nonMem x} := rfl

/-- Lower bound `A.mem x ≤ (A.map f).mem (f x)`. -/
theorem le_map_mem {X Y : Type*} (f : X → Y) (A : CIFSet X) (x : X) :
    A.mem x ≤ (A.map f).mem (f x) :=
  le_sSup ⟨x, rfl, rfl⟩

/-- Upper bound `(A.map f).nonMem (f x) ≤ A.nonMem x`. -/
theorem map_nonMem_le {X Y : Type*} (f : X → Y) (A : CIFSet X) (x : X) :
    (A.map f).nonMem (f x) ≤ A.nonMem x :=
  sInf_le ⟨x, rfl, rfl⟩

/-- Lemma 2.8 (`main.tex:158`): scalar multiples `α A` of a CIF vector subspace are CIF vector
subspaces. -/
theorem IsCIFVectorSubspace.smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : CIFSet V} (hA : IsCIFVectorSubspace K A) (α : K) : IsCIFVectorSubspace K (α • A) := by
  classical
  by_cases hα : α = 0
  · subst hα
    refine ⟨⟨by simp, by simp⟩, fun x y ↦ ⟨?_, ?_⟩, fun β x ↦ ⟨?_, ?_⟩⟩
    · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
    · by_cases hx : x = 0 <;> by_cases hy : y = 0
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · rw [zero_smul_nonMem, zero_smul_nonMem, zero_smul_nonMem]
        split_ifs <;> simp
    · by_cases hx : x = 0 <;> simp [hx]
    · by_cases hx : x = 0
      · simp [hx]
      · rw [zero_smul_nonMem, zero_smul_nonMem]
        split_ifs <;> simp
  · refine ⟨⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩, fun β x ↦ ⟨?_, ?_⟩⟩
    · simp [hα, hA.mem_zero]
    · simp [hα, hA.nonMem_zero]
    · simp only [smul_mem_of_ne_zero hα, smul_add]
      exact (hA.2.1 (α⁻¹ • x) (α⁻¹ • y)).1
    · simp only [smul_nonMem_of_ne_zero hα, smul_add]
      exact (hA.2.1 (α⁻¹ • x) (α⁻¹ • y)).2
    · simp only [smul_mem_of_ne_zero hα]
      have hsc : α⁻¹ • (β • x) = β • (α⁻¹ • x) := smul_comm α⁻¹ β x
      rw [hsc]
      exact (hA.2.2 β (α⁻¹ • x)).1
    · simp only [smul_nonMem_of_ne_zero hα]
      have hsc : α⁻¹ • (β • x) = β • (α⁻¹ • x) := smul_comm α⁻¹ β x
      rw [hsc]
      exact (hA.2.2 β (α⁻¹ • x)).2

/-- Lemma 2.9 (`main.tex:160`, Lemma 2.3 in `main.tex:529`): the preimage `f⁻¹(B)` of a CIF
vector subspace under a `K`-linear map `f : V →ₗ[K] V'` is a CIF vector subspace. -/
theorem IsCIFVectorSubspace.comap {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] {B : CIFSet V'} (hB : IsCIFVectorSubspace K B)
    (f : V →ₗ[K] V') : IsCIFVectorSubspace K (B.comap f) := by
  refine ⟨⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩, fun α x ↦ ⟨?_, ?_⟩⟩
  · simp [hB.mem_zero]
  · simp [hB.nonMem_zero]
  · simpa using (hB.2.1 (f x) (f y)).1
  · simpa using (hB.2.1 (f x) (f y)).2
  · simpa using (hB.2.2 α (f x)).1
  · simpa using (hB.2.2 α (f x)).2

/-- Lemma 2.10 (`main.tex:162`, Lemma 2.4 in `main.tex:600`): the image `f(A)` of a CIF vector
subspace under a `K`-linear map `f : V →ₗ[K] V'` is a CIF vector subspace. -/
theorem IsCIFVectorSubspace.map {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] {A : CIFSet V} (hA : IsCIFVectorSubspace K A)
    (f : V →ₗ[K] V') : IsCIFVectorSubspace K (A.map f) := by
  refine ⟨⟨?_, ?_⟩, fun y₁ y₂ ↦ ⟨?_, ?_⟩, fun α y ↦ ⟨?_, ?_⟩⟩
  · apply le_antisymm le_top
    simpa [hA.mem_zero] using le_map_mem f A 0
  · apply le_antisymm _ bot_le
    simpa [hA.nonMem_zero] using map_nonMem_le f A 0
  · rw [map_mem_apply, map_mem_apply]
    refine ComplexFuzzyGrade.sSup_inf_sSup_le ?_
    rintro u ⟨x₁, rfl, rfl⟩ v ⟨x₂, rfl, rfl⟩
    calc A.mem x₁ ⊓ A.mem x₂
        ≤ A.mem (x₁ + x₂) := (hA.2.1 x₁ x₂).1
      _ ≤ (A.map f).mem (f (x₁ + x₂)) := le_map_mem f A (x₁ + x₂)
      _ = (A.map f).mem (f x₁ + f x₂) := by rw [map_add]
  · rw [map_nonMem_apply, map_nonMem_apply]
    refine ComplexFuzzyGrade.le_sInf_sup_sInf ?_
    rintro u ⟨x₁, rfl, rfl⟩ v ⟨x₂, rfl, rfl⟩
    calc (A.map f).nonMem (f x₁ + f x₂)
        = (A.map f).nonMem (f (x₁ + x₂)) := by rw [map_add]
      _ ≤ A.nonMem (x₁ + x₂) := map_nonMem_le f A (x₁ + x₂)
      _ ≤ A.nonMem x₁ ⊔ A.nonMem x₂ := (hA.2.1 x₁ x₂).2
  · rw [map_mem_apply, sSup_le_iff]
    rintro u ⟨x, rfl, rfl⟩
    calc A.mem x
        ≤ A.mem (α • x) := (hA.2.2 α x).1
      _ ≤ (A.map f).mem (f (α • x)) := le_map_mem f A (α • x)
      _ = (A.map f).mem (α • f x) := by rw [map_smul]
  · rw [map_nonMem_apply]
    refine le_sInf ?_
    rintro u ⟨x, rfl, rfl⟩
    calc (A.map f).nonMem (α • f x)
        = (A.map f).nonMem (f (α • x)) := by rw [map_smul]
      _ ≤ A.nonMem (α • x) := map_nonMem_le f A (α • x)
      _ ≤ A.nonMem x := (hA.2.2 α x).2

/-- Lemma 2.11 (`main.tex:164–174`): the intersection `A ⊓ B` of two CIF
vector subspaces of `V` is a CIF vector subspace of `V` (even without homogeneity). -/
theorem IsCIFVectorSubspace.inf {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A B : CIFSet V} (hA : IsCIFVectorSubspace K A) (hB : IsCIFVectorSubspace K B) :
    IsCIFVectorSubspace K (A ⊓ B) := by
  refine ⟨⟨?_, ?_⟩, fun x y ↦ ⟨?_, ?_⟩, fun α x ↦ ⟨?_, ?_⟩⟩
  · simp [hA.mem_zero, hB.mem_zero]
  · simp [hA.nonMem_zero, hB.nonMem_zero]
  · calc (A ⊓ B).mem x ⊓ (A ⊓ B).mem y
        = (A.mem x ⊓ A.mem y) ⊓ (B.mem x ⊓ B.mem y) := inf_inf_inf_comm _ _ _ _
      _ ≤ A.mem (x + y) ⊓ B.mem (x + y) := inf_le_inf (hA.2.1 x y).1 (hB.2.1 x y).1
  · calc (A ⊓ B).nonMem (x + y)
        = A.nonMem (x + y) ⊔ B.nonMem (x + y) := rfl
      _ ≤ (A.nonMem x ⊔ A.nonMem y) ⊔ (B.nonMem x ⊔ B.nonMem y) :=
          sup_le_sup (hA.2.1 x y).2 (hB.2.1 x y).2
      _ = (A ⊓ B).nonMem x ⊔ (A ⊓ B).nonMem y := sup_sup_sup_comm _ _ _ _
  · exact inf_le_inf (hA.2.2 α x).1 (hB.2.2 α x).1
  · exact sup_le_sup (hA.2.2 α x).2 (hB.2.2 α x).2

end SmulMapComap

/-- Counterexample showing that Lemmas 2.9 and 2.10 (`main.tex:160, 162`, cited as Lemmas 2.3 and
2.4 in `main.tex:529, 600`) require `K`-linearity of `f`: for the crisp zero CIF vector subspace
`A` of `ℝ` and the affine shift `f(x) = x + 1`, neither `f⁻¹(A)` nor `f(A)` is a CIF vector
subspace of `ℝ`. -/
theorem not_forall_isCIFVectorSubspace_comap_and_map :
    ∃ (A : CIFSet ℝ) (f : ℝ → ℝ),
      IsCIFVectorSubspace ℝ A ∧ ¬ IsCIFVectorSubspace ℝ (A.comap f) ∧
        ¬ IsCIFVectorSubspace ℝ (A.map f) := by
  classical
  let A : CIFSet ℝ :=
    { mem := fun x ↦ if x = 0 then ⊤ else ⊥
      nonMem := fun x ↦ if x = 0 then ⊥ else ⊤
      radius_add_le_one := fun x ↦ by split_ifs <;> simp }
  let f : ℝ → ℝ := fun x ↦ x + 1
  refine ⟨A, f, ?_, ?_, ?_⟩
  · refine ⟨⟨by simp [A], by simp [A]⟩, fun x y ↦ ⟨?_, ?_⟩, fun α x ↦ ⟨?_, ?_⟩⟩
    · dsimp only [A]
      by_cases hxy : x + y = 0 <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
        simp [hxy, hx, hy]
    · dsimp only [A]
      by_cases hxy : x + y = 0 <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
        simp [hxy, hx, hy]
    · dsimp only [A]
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
    · dsimp only [A]
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx]
  · intro hcomap
    have h0 : (A.comap f).mem 0 = ⊤ := hcomap.mem_zero
    have h1 : (A.comap f).mem 0 = ⊥ := by simp [A, f]
    rw [h0] at h1
    have hr : (1 : ℝ) = 0 := congrArg (fun g : ComplexFuzzyGrade ↦ (g.radius : ℝ)) h1
    linarith
  · intro hmap
    have h0 : (A.map f).mem 0 = ⊤ := hmap.mem_zero
    have h1 : (A.map f).mem 0 = ⊥ := by
      apply le_antisymm _ bot_le
      rw [map_mem_apply, sSup_le_iff]
      rintro z ⟨x, hx, rfl⟩
      have hx_neg : x ≠ 0 := by intro hx0; simp [f, hx0] at hx
      simp [A, hx_neg]
    rw [h0] at h1
    have hr : (1 : ℝ) = 0 := congrArg (fun g : ComplexFuzzyGrade ↦ (g.radius : ℝ)) h1
    linarith

end CIFSet

end Papers.arxiv_2208_05765
