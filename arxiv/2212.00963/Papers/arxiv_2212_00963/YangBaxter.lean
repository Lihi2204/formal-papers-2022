module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, Ryosuke Uozumi, "Yang-Baxter
   maps and independence preserving property", arXiv:2212.00963,
   https://arxiv.org/abs/2212.00963, DOI: https://doi.org/10.1214/24-ejp1107. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00963.Maps
public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization

/-!
# Set-Theoretical Yang-Baxter Equation, Equivalences, and Scaling Limits

Formalizes the set-theoretical Yang-Baxter framework, Möbius and YB-equivalences, the Yang-Baxter
property for `H_I^+`, `H_{II}^+`, `H_{III,A}`, and `F_{\mathrm{GIG}} = H_{III,B}` on `ℝ_+²`, the
conjugacy between `H_{III,A}` and `H_{III,B}`, and the pointwise scaling limits `lem:scale`. All
results are proved under standard Lean axioms.

## Source correspondence

* Sasada & Uozumi (`arXiv:2212.00963`, `Yang-Baxter_submit_ver2.tex`, `sec:YB-map`):
  * Set-theoretical and parameter-dependent Yang-Baxter maps (`IsYangBaxterMap`,
    `IsParamYangBaxterMap`, `liftParamMap`, `isYangBaxterMap_liftParamMap_iff`), reusing
    `YangBaxter.map12`, `YangBaxter.map13`, `YangBaxter.map23`, and `YangBaxter.IsQYBESolution`.
  * Möbius and YB-equivalences (`IsMobiusTransform`, `IsMobEquiv`, `IsYBEquiv`, `IsMobYBEquiv`,
    `isParamYangBaxterMap_iff_of_isYBEquiv`).
  * Positive-quadrant Yang-Baxter maps (`HIPlusPos`, `HIIPlusPos`, `HIIIAPos`, `FGIGPos` and
    `*_isParamYangBaxterMap`), conjugacy `HIIIB_eq_conj_HIIIA`, and `lem:scale`
    (`tendsto_HIPlus_scale`, `tendsto_HIIPlus_scale`).

## Formalization Notes

* None in `sec:YB-map`.
-/

public section

namespace Papers.arxiv_2212_00963

noncomputable section

open Set Filter Topology

/-! ### Set-theoretical Yang-Baxter equation -/

/-- A bijective map `F : α × α → α × α` satisfies the set-theoretical Yang-Baxter equation
if `F₁₂ ∘ F₁₃ ∘ F₂₃ = F₂₃ ∘ F₁₃ ∘ F₁₂`, i.e., `YangBaxter.IsQYBESolution F`. -/
def IsYangBaxterMap {α : Type*} (F : α × α → α × α) : Prop :=
  Function.Bijective F ∧ YangBaxter.IsQYBESolution F
theorem isYangBaxterMap_def {α : Type*} (F : α × α → α × α) :
    IsYangBaxterMap F = (Function.Bijective F ∧ YangBaxter.IsQYBESolution F) := by rfl
@[simp] theorem isYangBaxterMap_iff {α : Type*} (F : α × α → α × α) :
    IsYangBaxterMap F ↔ Function.Bijective F ∧ YangBaxter.IsQYBESolution F := Iff.rfl
theorem isYangBaxterMap_iff_comp {α : Type*} (F : α × α → α × α) :
    IsYangBaxterMap F ↔ Function.Bijective F ∧
      YangBaxter.map12 F ∘ YangBaxter.map13 F ∘ YangBaxter.map23 F =
        YangBaxter.map23 F ∘ YangBaxter.map13 F ∘ YangBaxter.map12 F := by
  rw [isYangBaxterMap_iff, YangBaxter.isQYBESolution_iff]

/-- Parameter-dependent Yang-Baxter property: every `F a b` is bijective and
`F₁₂(λ₁, λ₂) ∘ F₁₃(λ₁, λ₃) ∘ F₂₃(λ₂, λ₃) = F₂₃(λ₂, λ₃) ∘ F₁₃(λ₁, λ₃) ∘ F₁₂(λ₁, λ₂)`. -/
def IsParamYangBaxterMap {Θ α : Type*} (F : Θ → Θ → α × α → α × α) : Prop :=
  (∀ a b, Function.Bijective (F a b)) ∧ ∀ l1 l2 l3,
    YangBaxter.map12 (F l1 l2) ∘ YangBaxter.map13 (F l1 l3) ∘ YangBaxter.map23 (F l2 l3) =
      YangBaxter.map23 (F l2 l3) ∘ YangBaxter.map13 (F l1 l3) ∘ YangBaxter.map12 (F l1 l2)
theorem isParamYangBaxterMap_def {Θ α : Type*} (F : Θ → Θ → α × α → α × α) :
    IsParamYangBaxterMap F = ((∀ a b, Function.Bijective (F a b)) ∧ ∀ l1 l2 l3,
      YangBaxter.map12 (F l1 l2) ∘ YangBaxter.map13 (F l1 l3) ∘ YangBaxter.map23 (F l2 l3) =
        YangBaxter.map23 (F l2 l3) ∘ YangBaxter.map13 (F l1 l3) ∘
          YangBaxter.map12 (F l1 l2)) := by rfl
@[simp] theorem isParamYangBaxterMap_iff {Θ α : Type*} (F : Θ → Θ → α × α → α × α) :
    IsParamYangBaxterMap F ↔ (∀ a b, Function.Bijective (F a b)) ∧ ∀ l1 l2 l3,
      YangBaxter.map12 (F l1 l2) ∘ YangBaxter.map13 (F l1 l3) ∘ YangBaxter.map23 (F l2 l3) =
        YangBaxter.map23 (F l2 l3) ∘ YangBaxter.map13 (F l1 l3) ∘
          YangBaxter.map12 (F l1 l2) := Iff.rfl

/-- Lift of `F : Θ → Θ → α × α → α × α` to `(α × Θ) × (α × Θ)` preserving parameter tags. -/
def liftParamMap {Θ α : Type*} (F : Θ → Θ → α × α → α × α) :
    (α × Θ) × (α × Θ) → (α × Θ) × (α × Θ) :=
  fun z ↦ let p := F z.1.2 z.2.2 (z.1.1, z.2.1); ((p.1, z.1.2), (p.2, z.2.2))
theorem liftParamMap_def {Θ α : Type*} (F : Θ → Θ → α × α → α × α) :
    liftParamMap F = fun z ↦
      let p := F z.1.2 z.2.2 (z.1.1, z.2.1); ((p.1, z.1.2), (p.2, z.2.2)) := by rfl
@[simp] theorem liftParamMap_apply {Θ α : Type*} (F : Θ → Θ → α × α → α × α)
    (x y : α) (a b : Θ) :
    liftParamMap F ((x, a), (y, b)) = (((F a b (x, y)).1, a), ((F a b (x, y)).2, b)) := by rfl

theorem isYangBaxterMap_liftParamMap_iff {Θ α : Type*} (F : Θ → Θ → α × α → α × α) :
    IsYangBaxterMap (liftParamMap F) ↔ IsParamYangBaxterMap F := by
  constructor
  · rintro ⟨hbij, hyb⟩
    rw [YangBaxter.isQYBESolution_iff_forall] at hyb
    refine ⟨fun a b ↦ ⟨fun ⟨x1, y1⟩ ⟨x2, y2⟩ h ↦ ?_, fun ⟨u, v⟩ ↦ ?_⟩, fun l1 l2 l3 ↦ ?_⟩
    · have h' : liftParamMap F ((x1, a), (y1, b)) = liftParamMap F ((x2, a), (y2, b)) := by
        simp only [liftParamMap_apply, h]
      have hinj := hbij.1 h'
      exact Prod.ext (congrArg (fun z ↦ z.1.1) hinj) (congrArg (fun z ↦ z.2.1) hinj)
    · obtain ⟨⟨⟨x, a'⟩, ⟨y, b'⟩⟩, h⟩ := hbij.2 ((u, a), (v, b))
      simp only [liftParamMap_apply, Prod.mk.injEq] at h
      obtain ⟨⟨hu, rfl⟩, ⟨hv, rfl⟩⟩ := h; exact ⟨(x, y), Prod.ext hu hv⟩
    · funext ⟨x, y, z⟩
      have h := hyb (x, l1) (y, l2) (z, l3)
      simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
        liftParamMap_apply] at h ⊢
      ext <;> [exact congrArg (·.1.1) h; exact congrArg (·.2.1.1) h; exact congrArg (·.2.2.1) h]
  · rintro ⟨hbij, hyb⟩
    refine ⟨⟨fun ⟨⟨x1, a1⟩, ⟨y1, b1⟩⟩ ⟨⟨x2, a2⟩, ⟨y2, b2⟩⟩ h ↦ ?_, fun ⟨⟨u, a⟩, ⟨v, b⟩⟩ ↦ ?_⟩, ?_⟩
    · simp only [liftParamMap_apply, Prod.mk.injEq] at h; obtain ⟨⟨hx, rfl⟩, ⟨hy, rfl⟩⟩ := h
      have hxy := (hbij a1 b1).1 (Prod.ext hx hy); rw [Prod.ext_iff] at hxy
      exact Prod.ext (Prod.ext hxy.1 rfl) (Prod.ext hxy.2 rfl)
    · obtain ⟨⟨x, y⟩, h⟩ := (hbij a b).2 (u, v)
      exact ⟨((x, a), (y, b)), by simp only [liftParamMap_apply, h]⟩
    · rw [YangBaxter.isQYBESolution_iff_forall]
      rintro ⟨x, l1⟩ ⟨y, l2⟩ ⟨z, l3⟩
      have h := congrFun (hyb l1 l2 l3) (x, y, z)
      simp only [Function.comp_apply, YangBaxter.map12_apply, YangBaxter.map13_apply,
        YangBaxter.map23_apply, liftParamMap_apply] at h ⊢
      ext <;> [simpa using congrArg Prod.fst h; rfl; simpa using congrArg (·.2.1) h; rfl;
        simpa using congrArg (·.2.2) h; rfl]

/-! ### Möbius transformations, `(Möb)`-equivalence, and YB-equivalence -/

/-- A bijection on `OnePoint ℂ` is a Möbius transformation if it equals `Complex.mobiusEquiv`
for some invertible `2 × 2` complex matrix. -/
def IsMobiusTransform (g : OnePoint ℂ ≃ OnePoint ℂ) : Prop :=
  ∃ a b c d : ℂ, ∃ hdet : a * d - b * c ≠ 0, g = Complex.mobiusEquiv hdet

theorem isMobiusTransform_def (g : OnePoint ℂ ≃ OnePoint ℂ) :
    IsMobiusTransform g =
      (∃ a b c d : ℂ, ∃ hdet : a * d - b * c ≠ 0, g = Complex.mobiusEquiv hdet) := by rfl
theorem isMobiusTransform_iff (g : OnePoint ℂ ≃ OnePoint ℂ) :
    IsMobiusTransform g ↔
      ∃ a b c d : ℂ, ∃ hdet : a * d - b * c ≠ 0, g = Complex.mobiusEquiv hdet := Iff.rfl

private def mobiusGL {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]]) (by
    rw [Matrix.det_fin_two]; exact hdet)

private lemma mobiusMap_eq_gl_smul {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    Complex.mobiusMap a b c d p = (by classical exact mobiusGL hdet • p) := by
  classical
  induction p using OnePoint.rec with
  | infty =>
    rw [Complex.mobiusMap_infty, OnePoint.smul_infty_eq_ite]
    simp [mobiusGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  | coe z =>
    rw [Complex.mobiusMap_coe, OnePoint.smul_some_eq_ite]
    simp [mobiusGL, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem isMobiusTransform_refl : IsMobiusTransform (Equiv.refl (OnePoint ℂ)) := by
  refine ⟨1, 0, 0, 1, by norm_num, ?_⟩; ext p; induction p using OnePoint.rec <;> simp

theorem isMobiusTransform_symm {g : OnePoint ℂ ≃ OnePoint ℂ} (hg : IsMobiusTransform g) :
    IsMobiusTransform g.symm := by
  rcases hg with ⟨a, b, c, d, hdet, rfl⟩
  have hdet' : d * a - (-b) * (-c) ≠ 0 := by convert hdet using 1; ring
  exact ⟨d, -b, -c, a, hdet', by ext p; simp⟩

theorem isMobiusTransform_trans {g₁ g₂ : OnePoint ℂ ≃ OnePoint ℂ}
    (hg₁ : IsMobiusTransform g₁) (hg₂ : IsMobiusTransform g₂) :
    IsMobiusTransform (g₁.trans g₂) := by
  classical
  rcases hg₁ with ⟨a₁, b₁, c₁, d₁, hdet₁, rfl⟩
  rcases hg₂ with ⟨a₂, b₂, c₂, d₂, hdet₂, rfl⟩
  let a : ℂ := a₂ * a₁ + b₂ * c₁; let b : ℂ := a₂ * b₁ + b₂ * d₁
  let c : ℂ := c₂ * a₁ + d₂ * c₁; let d : ℂ := c₂ * b₁ + d₂ * d₁
  have hdet : a * d - b * c ≠ 0 := by
    convert mul_ne_zero hdet₂ hdet₁ using 1; simp only [a, b, c, d]; ring
  have hmul : mobiusGL hdet = mobiusGL hdet₂ * mobiusGL hdet₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [a, b, c, d, mobiusGL, Matrix.GeneralLinearGroup.mkOfDetNeZero,
        Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨a, b, c, d, hdet, ?_⟩
  ext p; simp only [Equiv.trans_apply, Complex.mobiusEquiv_apply]
  rw [mobiusMap_eq_gl_smul hdet₁, mobiusMap_eq_gl_smul hdet₂, mobiusMap_eq_gl_smul hdet,
    ← mul_smul, hmul]

/-- Two maps on `OnePoint ℂ × OnePoint ℂ` are `(Möb)`-equivalent if they are related by
independent Möbius transformations on the four input and output coordinates. -/
def IsMobEquiv (F Ftilde : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) : Prop :=
  ∃ g1 g2 h1 h2 : OnePoint ℂ ≃ OnePoint ℂ,
    IsMobiusTransform g1 ∧ IsMobiusTransform g2 ∧
      IsMobiusTransform h1 ∧ IsMobiusTransform h2 ∧
      Ftilde = Prod.map h1 h2 ∘ F ∘ Prod.map g1 g2

theorem isMobEquiv_def (F Ftilde : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) :
    IsMobEquiv F Ftilde = (∃ g1 g2 h1 h2 : OnePoint ℂ ≃ OnePoint ℂ,
      IsMobiusTransform g1 ∧ IsMobiusTransform g2 ∧
        IsMobiusTransform h1 ∧ IsMobiusTransform h2 ∧
        Ftilde = Prod.map h1 h2 ∘ F ∘ Prod.map g1 g2) := by rfl
theorem isMobEquiv_iff (F Ftilde : OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) :
    IsMobEquiv F Ftilde ↔ ∃ g1 g2 h1 h2 : OnePoint ℂ ≃ OnePoint ℂ,
      IsMobiusTransform g1 ∧ IsMobiusTransform g2 ∧
        IsMobiusTransform h1 ∧ IsMobiusTransform h2 ∧
        Ftilde = Prod.map h1 h2 ∘ F ∘ Prod.map g1 g2 := Iff.rfl

theorem equivalence_isMobEquiv : Equivalence IsMobEquiv where
  refl F := ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, Equiv.refl _,
    isMobiusTransform_refl, isMobiusTransform_refl,
    isMobiusTransform_refl, isMobiusTransform_refl, rfl⟩
  symm := by
    rintro F Ftilde ⟨g1, g2, h1, h2, hg1, hg2, hh1, hh2, rfl⟩
    exact ⟨g1.symm, g2.symm, h1.symm, h2.symm,
      isMobiusTransform_symm hg1, isMobiusTransform_symm hg2,
      isMobiusTransform_symm hh1, isMobiusTransform_symm hh2, by ext ⟨x, y⟩ <;> simp⟩
  trans := by
    rintro F₁ F₂ F₃ ⟨g1, g2, h1, h2, hg1, hg2, hh1, hh2, rfl⟩
      ⟨g1', g2', h1', h2', hg1', hg2', hh1', hh2', rfl⟩
    exact ⟨g1'.trans g1, g2'.trans g2, h1.trans h1', h2.trans h2',
      isMobiusTransform_trans hg1' hg1, isMobiusTransform_trans hg2' hg2,
      isMobiusTransform_trans hh1 hh1', isMobiusTransform_trans hh2 hh2',
      by ext ⟨x, y⟩ <;> simp⟩

/-- Two parameter-dependent families `F, Ftilde : Θ → Θ → X × X → X × X` are YB-equivalent if
there exists a family of bijections `φ : Θ → (X ≃ X)` conjugating `F a b` to `Ftilde a b`. -/
def IsYBEquiv {Θ X : Type*} (F Ftilde : Θ → Θ → X × X → X × X) : Prop :=
  ∃ φ : Θ → (X ≃ X), ∀ a b,
    Ftilde a b = Prod.map (φ a).symm (φ b).symm ∘ F a b ∘ Prod.map (φ a) (φ b)

theorem isYBEquiv_def {Θ X : Type*} (F Ftilde : Θ → Θ → X × X → X × X) :
    IsYBEquiv F Ftilde = (∃ φ : Θ → (X ≃ X), ∀ a b,
      Ftilde a b = Prod.map (φ a).symm (φ b).symm ∘ F a b ∘ Prod.map (φ a) (φ b)) := by rfl
theorem isYBEquiv_iff {Θ X : Type*} (F Ftilde : Θ → Θ → X × X → X × X) :
    IsYBEquiv F Ftilde ↔ ∃ φ : Θ → (X ≃ X), ∀ a b,
      Ftilde a b = Prod.map (φ a).symm (φ b).symm ∘ F a b ∘ Prod.map (φ a) (φ b) := Iff.rfl

theorem equivalence_isYBEquiv {Θ X : Type*} : Equivalence (@IsYBEquiv Θ X) where
  refl F := ⟨fun _ ↦ Equiv.refl X, fun _ _ ↦ rfl⟩
  symm := by
    rintro F Ftilde ⟨φ, hφ⟩
    exact ⟨fun a ↦ (φ a).symm, fun a b ↦ by ext ⟨x, y⟩ <;> simp [hφ a b]⟩
  trans := by
    rintro F₁ F₂ F₃ ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩
    exact ⟨fun a ↦ (φ₂ a).trans (φ₁ a), fun a b ↦ by ext ⟨x, y⟩ <;> simp [hφ₁ a b, hφ₂ a b]⟩

private lemma isParamYangBaxterMap_of_isYBEquiv {Θ X : Type*}
    {F Ftilde : Θ → Θ → X × X → X × X} (h : IsYBEquiv F Ftilde)
    (hF : IsParamYangBaxterMap F) : IsParamYangBaxterMap Ftilde := by
  rcases h with ⟨φ, hφ⟩; rcases hF with ⟨hbij, hyb⟩
  refine ⟨fun a b ↦ ?_, fun l1 l2 l3 ↦ ?_⟩
  · rw [hφ a b]
    exact (Equiv.prodCongr (φ a).symm (φ b).symm).bijective.comp
      ((hbij a b).comp (Equiv.prodCongr (φ a) (φ b)).bijective)
  · funext ⟨x, y, z⟩
    have h := congrFun (hyb l1 l2 l3) (φ l1 x, φ l2 y, φ l3 z)
    simp only [Function.comp_apply, YangBaxter.map12_def, YangBaxter.map13_def,
      YangBaxter.map23_def, hφ, Prod.map, Equiv.apply_symm_apply] at h ⊢
    exact Prod.ext (congrArg (fun t ↦ (φ l1).symm t.1) h)
      (Prod.ext (congrArg (fun t ↦ (φ l2).symm t.2.1) h)
        (congrArg (fun t ↦ (φ l3).symm t.2.2) h))

/-- Proposition 1 of `[PSTV]`: YB-equivalence preserves the parameter-dependent Yang-Baxter
property. -/
theorem isParamYangBaxterMap_iff_of_isYBEquiv {Θ X : Type*}
    {F Ftilde : Θ → Θ → X × X → X × X} (h : IsYBEquiv F Ftilde) :
    IsParamYangBaxterMap F ↔ IsParamYangBaxterMap Ftilde :=
  ⟨isParamYangBaxterMap_of_isYBEquiv h,
    isParamYangBaxterMap_of_isYBEquiv (equivalence_isYBEquiv.symm h)⟩

/-- Möbius YB-equivalence on `OnePoint ℂ`: YB-equivalence where every `φ a` is Möbius. -/
def IsMobYBEquiv {Θ : Type*}
    (F Ftilde : Θ → Θ → OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) : Prop :=
  ∃ φ : Θ → (OnePoint ℂ ≃ OnePoint ℂ), (∀ a, IsMobiusTransform (φ a)) ∧
    ∀ a b, Ftilde a b = Prod.map (φ a).symm (φ b).symm ∘ F a b ∘ Prod.map (φ a) (φ b)

theorem isMobYBEquiv_def {Θ : Type*}
    (F Ftilde : Θ → Θ → OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) :
    IsMobYBEquiv F Ftilde = (∃ φ : Θ → (OnePoint ℂ ≃ OnePoint ℂ), (∀ a, IsMobiusTransform (φ a)) ∧
      ∀ a b, Ftilde a b = Prod.map (φ a).symm (φ b).symm ∘ F a b ∘ Prod.map (φ a) (φ b)) := by rfl
theorem isMobYBEquiv_iff {Θ : Type*}
    (F Ftilde : Θ → Θ → OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ) :
    IsMobYBEquiv F Ftilde ↔ ∃ φ : Θ → (OnePoint ℂ ≃ OnePoint ℂ), (∀ a, IsMobiusTransform (φ a)) ∧
      ∀ a b, Ftilde a b = Prod.map (φ a).symm (φ b).symm ∘ F a b ∘ Prod.map (φ a) (φ b) := Iff.rfl

theorem equivalence_isMobYBEquiv {Θ : Type*} : Equivalence (@IsMobYBEquiv Θ) where
  refl F := ⟨fun _ ↦ Equiv.refl _, fun _ ↦ isMobiusTransform_refl, fun _ _ ↦ rfl⟩
  symm := by
    rintro F Ftilde ⟨φ, hmob, hconj⟩
    exact ⟨fun a ↦ (φ a).symm, fun a ↦ isMobiusTransform_symm (hmob a),
      fun a b ↦ by ext ⟨x, y⟩ <;> simp [hconj a b]⟩
  trans := by
    rintro F₁ F₂ F₃ ⟨φ₁, hm₁, hc₁⟩ ⟨φ₂, hm₂, hc₂⟩
    exact ⟨fun a ↦ (φ₂ a).trans (φ₁ a), fun a ↦ isMobiusTransform_trans (hm₂ a) (hm₁ a),
      fun a b ↦ by ext ⟨x, y⟩ <;> simp [hc₁ a b, hc₂ a b]⟩

theorem isParamYangBaxterMap_iff_of_isMobYBEquiv {Θ : Type*}
    {F Ftilde : Θ → Θ → OnePoint ℂ × OnePoint ℂ → OnePoint ℂ × OnePoint ℂ}
    (h : IsMobYBEquiv F Ftilde) :
    IsParamYangBaxterMap F ↔ IsParamYangBaxterMap Ftilde :=
  let ⟨φ, _, hconj⟩ := h; isParamYangBaxterMap_iff_of_isYBEquiv ⟨φ, hconj⟩

/-! ### Positive-quadrant restrictions and the Yang-Baxter property -/

/-- Positive real numbers `(0, ∞)` as a subtype of `ℝ`. -/
abbrev PosReal := {x : ℝ // x ∈ Set.Ioi (0 : ℝ)}

private lemma posReal_involutive {f : ℝ × ℝ → ℝ × ℝ} {F : PosReal × PosReal → PosReal × PosReal}
    (h1 : ∀ z, ((F z).1 : ℝ) = (f (z.1.1, z.2.1)).1)
    (h2 : ∀ z, ((F z).2 : ℝ) = (f (z.1.1, z.2.1)).2)
    (hf : ∀ z : PosReal × PosReal, f (f (z.1.1, z.2.1)) = (z.1.1, z.2.1)) :
    Function.Involutive F := fun z ↦
  Prod.ext (Subtype.ext (by simpa only [h1, h2, Prod.mk.eta] using congrArg Prod.fst (hf z)))
    (Subtype.ext (by simpa only [h1, h2, Prod.mk.eta] using congrArg Prod.snd (hf z)))

/-- Restriction of `HIPlus` to `PosReal × PosReal` for positive parameters. -/
def HIPlusPos (a b : PosReal) (z : PosReal × PosReal) : PosReal × PosReal :=
  let p := HIPlus a.1 b.1 (z.1.1, z.2.1)
  have hp := HIPlus_mapsTo_IoiProd a.2 b.2 (mk_mem_prod z.1.2 z.2.2)
  (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
theorem HIPlusPos_def (a b : PosReal) : HIPlusPos a b = fun z ↦
    let p := HIPlus a.1 b.1 (z.1.1, z.2.1)
    have hp := HIPlus_mapsTo_IoiProd a.2 b.2 (mk_mem_prod z.1.2 z.2.2)
    (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) := by rfl
@[simp] theorem HIPlusPos_fst_val (a b : PosReal) (z : PosReal × PosReal) :
    ((HIPlusPos a b z).1 : ℝ) = (HIPlus a.1 b.1 (z.1.1, z.2.1)).1 := by rfl
@[simp] theorem HIPlusPos_snd_val (a b : PosReal) (z : PosReal × PosReal) :
    ((HIPlusPos a b z).2 : ℝ) = (HIPlus a.1 b.1 (z.1.1, z.2.1)).2 := by rfl
theorem HIPlusPos_involutive (a b : PosReal) : Function.Involutive (HIPlusPos a b) :=
  posReal_involutive (HIPlusPos_fst_val a b) (HIPlusPos_snd_val a b)
    fun z ↦ HIPlus_involutive a.2 b.2 (mk_mem_prod z.1.2 z.2.2)
theorem HIPlusPos_bijective (a b : PosReal) : Function.Bijective (HIPlusPos a b) :=
  (HIPlusPos_involutive a b).bijective

/-- Restriction of `HIIPlus` to `PosReal × PosReal` for positive parameters. -/
def HIIPlusPos (a b : PosReal) (z : PosReal × PosReal) : PosReal × PosReal :=
  let p := HIIPlus a.1 b.1 (z.1.1, z.2.1)
  have hp := HIIPlus_mapsTo_IoiProd a.2 b.2 (mk_mem_prod z.1.2 z.2.2)
  (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
theorem HIIPlusPos_def (a b : PosReal) : HIIPlusPos a b = fun z ↦
    let p := HIIPlus a.1 b.1 (z.1.1, z.2.1)
    have hp := HIIPlus_mapsTo_IoiProd a.2 b.2 (mk_mem_prod z.1.2 z.2.2)
    (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) := by rfl
@[simp] theorem HIIPlusPos_fst_val (a b : PosReal) (z : PosReal × PosReal) :
    ((HIIPlusPos a b z).1 : ℝ) = (HIIPlus a.1 b.1 (z.1.1, z.2.1)).1 := by rfl
@[simp] theorem HIIPlusPos_snd_val (a b : PosReal) (z : PosReal × PosReal) :
    ((HIIPlusPos a b z).2 : ℝ) = (HIIPlus a.1 b.1 (z.1.1, z.2.1)).2 := by rfl
theorem HIIPlusPos_involutive (a b : PosReal) : Function.Involutive (HIIPlusPos a b) :=
  posReal_involutive (HIIPlusPos_fst_val a b) (HIIPlusPos_snd_val a b)
    fun z ↦ HIIPlus_involutive a.2 b.2 (mk_mem_prod z.1.2 z.2.2)
theorem HIIPlusPos_bijective (a b : PosReal) : Function.Bijective (HIIPlusPos a b) :=
  (HIIPlusPos_involutive a b).bijective

/-- Restriction of `HIIIA` to `PosReal × PosReal` for positive parameters. -/
def HIIIAPos (a b : PosReal) (z : PosReal × PosReal) : PosReal × PosReal :=
  let p := HIIIA a.1 b.1 (z.1.1, z.2.1)
  have hp := HIIIA_mapsTo_IoiProd a.2 b.2 (mk_mem_prod z.1.2 z.2.2)
  (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
theorem HIIIAPos_def (a b : PosReal) : HIIIAPos a b = fun z ↦
    let p := HIIIA a.1 b.1 (z.1.1, z.2.1)
    have hp := HIIIA_mapsTo_IoiProd a.2 b.2 (mk_mem_prod z.1.2 z.2.2)
    (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) := by rfl
@[simp] theorem HIIIAPos_fst_val (a b : PosReal) (z : PosReal × PosReal) :
    ((HIIIAPos a b z).1 : ℝ) = (HIIIA a.1 b.1 (z.1.1, z.2.1)).1 := by rfl
@[simp] theorem HIIIAPos_snd_val (a b : PosReal) (z : PosReal × PosReal) :
    ((HIIIAPos a b z).2 : ℝ) = (HIIIA a.1 b.1 (z.1.1, z.2.1)).2 := by rfl
theorem HIIIAPos_involutive (a b : PosReal) : Function.Involutive (HIIIAPos a b) :=
  posReal_involutive (HIIIAPos_fst_val a b) (HIIIAPos_snd_val a b)
    fun z ↦ HIIIA_involutive a.2 b.2 (mk_mem_prod z.1.2 z.2.2)
theorem HIIIAPos_bijective (a b : PosReal) : Function.Bijective (HIIIAPos a b) :=
  (HIIIAPos_involutive a b).bijective

/-- Restriction of `FGIG` (`H_{III,B}`) to `PosReal × PosReal` for positive parameters. -/
def FGIGPos (a b : PosReal) (z : PosReal × PosReal) : PosReal × PosReal :=
  let p := FGIG a.1 b.1 (z.1.1, z.2.1)
  have hp := FGIG_mapsTo_IoiProd (le_of_lt a.2) (le_of_lt b.2) (mk_mem_prod z.1.2 z.2.2)
  (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
theorem FGIGPos_def (a b : PosReal) : FGIGPos a b = fun z ↦
    let p := FGIG a.1 b.1 (z.1.1, z.2.1)
    have hp := FGIG_mapsTo_IoiProd (le_of_lt a.2) (le_of_lt b.2) (mk_mem_prod z.1.2 z.2.2)
    (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩) := by rfl
@[simp] theorem FGIGPos_fst_val (a b : PosReal) (z : PosReal × PosReal) :
    ((FGIGPos a b z).1 : ℝ) = (FGIG a.1 b.1 (z.1.1, z.2.1)).1 := by rfl
@[simp] theorem FGIGPos_snd_val (a b : PosReal) (z : PosReal × PosReal) :
    ((FGIGPos a b z).2 : ℝ) = (FGIG a.1 b.1 (z.1.1, z.2.1)).2 := by rfl

theorem FGIGPos_involutive (a b : PosReal) : Function.Involutive (FGIGPos a b) :=
  posReal_involutive (FGIGPos_fst_val a b) (FGIGPos_snd_val a b)
    fun z ↦ FGIG_involutive (le_of_lt a.2) (le_of_lt b.2) (mk_mem_prod z.1.2 z.2.2)
theorem FGIGPos_bijective (a b : PosReal) : Function.Bijective (FGIGPos a b) :=
  (FGIGPos_involutive a b).bijective

/-! #### Factored polynomial reductions for the `HIPlus` Yang-Baxter identity -/

private def hiQ1 (a b c x y z : ℝ) : ℝ :=
  (c + a * x) * sigma4 b y z + (1 + a * x) * y * sigma3 b c y z
private def hiQ2 (b c x y z : ℝ) : ℝ :=
  c * (1 + x) * sigma4 b y z + (1 + c * x) * y * sigma3 b c y z
private def hiQ3 (a b c x y z : ℝ) : ℝ :=
  a * (1 + x) * sigma4 b y z + (1 + a * x) * y * sigma3 b c y z
private def hiQ4 (a b c x y z : ℝ) : ℝ :=
  c * (1 + x) * sigma4 b y z + (1 + a * x) * y * sigma3 b c y z
private def hiR1 (a b c x y z : ℝ) : ℝ :=
  c * (1 + z) * sigma2 b x y + (1 + c * z) * y * sigma1 a b x y
private def hiR2 (a b c x y z : ℝ) : ℝ :=
  a * (1 + z) * sigma2 b x y + (1 + c * z) * y * sigma1 a b x y
private def hiR3 (a b c x y z : ℝ) : ℝ :=
  (a + c * z) * sigma2 b x y + (1 + c * z) * y * sigma1 a b x y
private def hiR4 (a b x y z : ℝ) : ℝ :=
  a * (1 + z) * sigma2 b x y + (1 + a * z) * y * sigma1 a b x y

private lemma hiQ2_ne {b c x y z : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : hiQ2 b c x y z ≠ 0 := by
  have := sigma4_pos hb.le hy hz; have := sigma3_pos hb hc hy hz; dsimp [hiQ2]; positivity
private lemma hiQ4_ne {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : hiQ4 a b c x y z ≠ 0 := by
  have := sigma4_pos hb.le hy hz; have := sigma3_pos hb hc hy hz; dsimp [hiQ4]; positivity
private lemma hiR2_ne {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : hiR2 a b c x y z ≠ 0 := by
  have := sigma2_pos hb.le hx hy; have := sigma1_pos ha hb hx hy; dsimp [hiR2]; positivity
private lemma hiR4_ne {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : hiR4 a b x y z ≠ 0 := by
  have := sigma2_pos hb.le hx hy; have := sigma1_pos ha hb hx hy; dsimp [hiR4]; positivity

private lemma hi_lhs_step2 {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let p1 := HIPlus b c (y, z); let p2 := HIPlus a c (x, p1.2)
    p2.1 = y * sigma3 b c y z * hiQ1 a b c x y z / (a * sigma4 b y z * hiQ2 b c x y z) ∧
      p2.2 = x * hiQ3 a b c x y z / hiQ4 a b c x y z := by
  have hs4 : sigma4 b y z ≠ 0 := (sigma4_pos hb.le hy hz).ne'
  have hq2 : hiQ2 b c x y z ≠ 0 := hiQ2_ne hb hc hx hy hz
  have hq4 : hiQ4 a b c x y z ≠ 0 := hiQ4_ne ha hb hc hx hy hz
  let z1 := y * sigma3 b c y z / (c * sigma4 b y z)
  have hz1 : (HIPlus b c (y, z)).2 = z1 := by rw [HIPlus_apply]; dsimp [z1]; ring
  have h1 : sigma1 a c x z1 = hiQ1 a b c x y z / sigma4 b y z := by
    dsimp [z1]; rw [sigma1_apply]; field_simp; simp only [sigma3_apply, sigma4_apply, hiQ1]; ring
  have h2 : sigma2 c x z1 = hiQ2 b c x y z / (c * sigma4 b y z) := by
    dsimp [z1]; rw [sigma2_apply]; field_simp; simp only [sigma3_apply, sigma4_apply, hiQ2]; ring
  have h3 : sigma3 a c x z1 = hiQ3 a b c x y z / sigma4 b y z := by
    dsimp [z1]; rw [sigma3_apply]; field_simp; simp only [sigma3_apply, sigma4_apply, hiQ3]; ring
  have h4 : sigma4 a x z1 = hiQ4 a b c x y z / (c * sigma4 b y z) := by
    dsimp [z1]; rw [sigma4_apply]; field_simp; simp only [sigma3_apply, sigma4_apply, hiQ4]; ring
  dsimp only; rw [hz1, HIPlus_apply, h1, h2, h3, h4]; constructor <;> (dsimp [z1]; field_simp)

private lemma hi_lhs_step3 {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let p1 := HIPlus b c (y, z); let p2 := HIPlus a c (x, p1.2)
    let p3 := HIPlus a b (p2.1, p1.1)
    p3.1 = z * hiR1 a b c x y z / hiR2 a b c x y z ∧
      p3.2 = y * hiQ1 a b c x y z * hiR3 a b c x y z / (hiQ2 b c x y z * hiR4 a b x y z) := by
  have hs1 : sigma1 b c y z ≠ 0 := (sigma1_pos hb hc hy hz).ne'
  have hs2 : sigma2 c y z ≠ 0 := (sigma2_pos hc.le hy hz).ne'
  have hs3 : sigma3 b c y z ≠ 0 := (sigma3_pos hb hc hy hz).ne'
  have hs4 : sigma4 b y z ≠ 0 := (sigma4_pos hb.le hy hz).ne'
  have hq2 : hiQ2 b c x y z ≠ 0 := hiQ2_ne hb hc hx hy hz
  have hr2 : hiR2 a b c x y z ≠ 0 := hiR2_ne ha hb hc hx hy hz
  have hr4 : hiR4 a b x y z ≠ 0 := hiR4_ne ha hb hx hy hz
  obtain ⟨hx2', _⟩ := hi_lhs_step2 ha hb hc hx hy hz
  let y1 := z * sigma1 b c y z / (b * sigma2 c y z)
  let x2 := y * sigma3 b c y z * hiQ1 a b c x y z / (a * sigma4 b y z * hiQ2 b c x y z)
  have hy1 : (HIPlus b c (y, z)).1 = y1 := by rw [HIPlus_apply]; dsimp [y1]; ring
  have h1 : sigma1 a b x2 y1 = sigma3 b c y z * hiR1 a b c x y z / hiQ2 b c x y z := by
    dsimp [x2, y1]; rw [sigma1_apply]; field_simp
    simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply, hiQ1, hiQ2, hiR1]; ring
  have h2 : sigma2 b x2 y1 = sigma3 b c y z * sigma1 b c y z * hiR2 a b c x y z /
      (a * b * sigma2 c y z * hiQ2 b c x y z) := by
    dsimp [x2, y1]; rw [sigma2_apply]; field_simp
    simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply, hiQ1, hiQ2, hiR2]; ring
  have h3 : sigma3 a b x2 y1 = sigma1 b c y z * hiR3 a b c x y z / hiQ2 b c x y z := by
    dsimp [x2, y1]; rw [sigma3_apply]; field_simp
    simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply, hiQ1, hiQ2, hiR3]; ring
  have h4 : sigma4 a x2 y1 = sigma3 b c y z * sigma1 b c y z * hiR4 a b x y z /
      (a * b * sigma4 b y z * hiQ2 b c x y z) := by
    dsimp [x2, y1]; rw [sigma4_apply]; field_simp
    simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply, hiQ1, hiQ2, hiR4]; ring
  dsimp only; rw [hx2', hy1, HIPlus_apply, h1, h2, h3, h4]
  constructor <;> (dsimp [x2, y1]; field_simp)

private lemma hi_rhs_step2 {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let q1 := HIPlus a b (x, y); let q2 := HIPlus a c (q1.1, z)
    q2.1 = z * hiR1 a b c x y z / hiR2 a b c x y z ∧
      q2.2 = y * sigma1 a b x y * hiR3 a b c x y z / (c * sigma2 b x y * hiR4 a b x y z) := by
  have hs2 : sigma2 b x y ≠ 0 := (sigma2_pos hb.le hx hy).ne'
  have hr2 : hiR2 a b c x y z ≠ 0 := hiR2_ne ha hb hc hx hy hz
  have hr4 : hiR4 a b x y z ≠ 0 := hiR4_ne ha hb hx hy hz
  let xp1 := y * sigma1 a b x y / (a * sigma2 b x y)
  have hxp1 : (HIPlus a b (x, y)).1 = xp1 := by rw [HIPlus_apply]; dsimp [xp1]; ring
  have h1 : sigma1 a c xp1 z = hiR1 a b c x y z / sigma2 b x y := by
    dsimp [xp1]; rw [sigma1_apply]; field_simp; simp only [sigma1_apply, sigma2_apply, hiR1]; ring
  have h2 : sigma2 c xp1 z = hiR2 a b c x y z / (a * sigma2 b x y) := by
    dsimp [xp1]; rw [sigma2_apply]; field_simp; simp only [sigma1_apply, sigma2_apply, hiR2]; ring
  have h3 : sigma3 a c xp1 z = hiR3 a b c x y z / sigma2 b x y := by
    dsimp [xp1]; rw [sigma3_apply]; field_simp; simp only [sigma1_apply, sigma2_apply, hiR3]; ring
  have h4 : sigma4 a xp1 z = hiR4 a b x y z / (a * sigma2 b x y) := by
    dsimp [xp1]; rw [sigma4_apply]; field_simp; simp only [sigma1_apply, sigma2_apply, hiR4]; ring
  dsimp only; rw [hxp1, HIPlus_apply, h1, h2, h3, h4]; constructor <;> (dsimp [xp1]; field_simp)

private lemma hi_rhs_step3 {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let q1 := HIPlus a b (x, y); let q2 := HIPlus a c (q1.1, z)
    let q3 := HIPlus b c (q1.2, q2.2)
    q3.1 = y * hiQ1 a b c x y z * hiR3 a b c x y z / (hiQ2 b c x y z * hiR4 a b x y z) ∧
      q3.2 = x * hiQ3 a b c x y z / hiQ4 a b c x y z := by
  have hs1 : sigma1 a b x y ≠ 0 := (sigma1_pos ha hb hx hy).ne'
  have hs2 : sigma2 b x y ≠ 0 := (sigma2_pos hb.le hx hy).ne'
  have hs3 : sigma3 a b x y ≠ 0 := (sigma3_pos ha hb hx hy).ne'
  have hs4 : sigma4 a x y ≠ 0 := (sigma4_pos ha.le hx hy).ne'
  have hq2 : hiQ2 b c x y z ≠ 0 := hiQ2_ne hb hc hx hy hz
  have hq4 : hiQ4 a b c x y z ≠ 0 := hiQ4_ne ha hb hc hx hy hz
  have hr4 : hiR4 a b x y z ≠ 0 := hiR4_ne ha hb hx hy hz
  obtain ⟨_, hzp1'⟩ := hi_rhs_step2 ha hb hc hx hy hz
  let yp1 := x * sigma3 a b x y / (b * sigma4 a x y)
  let zp1 := y * sigma1 a b x y * hiR3 a b c x y z / (c * sigma2 b x y * hiR4 a b x y z)
  have hyp1 : (HIPlus a b (x, y)).2 = yp1 := by rw [HIPlus_apply]; dsimp [yp1]; ring
  have h1 : sigma1 b c yp1 zp1 = sigma3 a b x y * hiQ1 a b c x y z / hiR4 a b x y z := by
    dsimp [yp1, zp1]; rw [sigma1_apply]; field_simp
    simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply, hiQ1, hiR3, hiR4]; ring
  have h2 : sigma2 c yp1 zp1 = sigma1 a b x y * sigma3 a b x y * hiQ2 b c x y z /
      (b * c * sigma2 b x y * hiR4 a b x y z) := by
    dsimp [yp1, zp1]; rw [sigma2_apply]; field_simp
    simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply, hiQ2, hiR3, hiR4]; ring
  have h3 : sigma3 b c yp1 zp1 = sigma1 a b x y * hiQ3 a b c x y z / hiR4 a b x y z := by
    dsimp [yp1, zp1]; rw [sigma3_apply]; field_simp
    simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply, hiQ3, hiR3, hiR4]; ring
  have h4 : sigma4 b yp1 zp1 = sigma1 a b x y * sigma3 a b x y * hiQ4 a b c x y z /
      (b * c * sigma4 a x y * hiR4 a b x y z) := by
    dsimp [yp1, zp1]; rw [sigma4_apply]; field_simp
    simp only [sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply, hiQ4, hiR3, hiR4]; ring
  dsimp only; rw [hyp1, hzp1', HIPlus_apply, h1, h2, h3, h4]
  constructor <;> (dsimp [yp1, zp1]; field_simp)

private lemma isParamYB_posReal
    {F : PosReal → PosReal → PosReal × PosReal → PosReal × PosReal}
    (hbij : ∀ a b, Function.Bijective (F a b))
    (hF : ∀ a b c x y z : PosReal,
      let p1 := F b c (y, z); let p2 := F a c (x, p1.2); let p3 := F a b (p2.1, p1.1)
      let q1 := F a b (x, y); let q2 := F a c (q1.1, z); let q3 := F b c (q1.2, q2.2)
      (p3.1 : ℝ) = q2.1 ∧ (p3.2 : ℝ) = q3.1 ∧ (p2.2 : ℝ) = q3.2) :
    IsParamYangBaxterMap F := by
  refine ⟨hbij, fun l1 l2 l3 ↦ funext fun ⟨x, y, z⟩ ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF l1 l2 l3 x y z
  simp only [Function.comp_apply, YangBaxter.map12_def, YangBaxter.map13_def,
    YangBaxter.map23_def]
  exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))

theorem HIPlusPos_isParamYangBaxterMap : IsParamYangBaxterMap HIPlusPos :=
  isParamYB_posReal HIPlusPos_bijective fun a b c x y z ↦ by
    simp only [HIPlusPos_fst_val, HIPlusPos_snd_val]
    exact ⟨(hi_lhs_step3 a.2 b.2 c.2 x.2 y.2 z.2).1.trans
        (hi_rhs_step2 a.2 b.2 c.2 x.2 y.2 z.2).1.symm,
      (hi_lhs_step3 a.2 b.2 c.2 x.2 y.2 z.2).2.trans
        (hi_rhs_step3 a.2 b.2 c.2 x.2 y.2 z.2).1.symm,
      (hi_lhs_step2 a.2 b.2 c.2 x.2 y.2 z.2).2.trans
        (hi_rhs_step3 a.2 b.2 c.2 x.2 y.2 z.2).2.symm⟩

private lemma hii_yb_real {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let p1 := HIIPlus b c (y, z); let p2 := HIIPlus a c (x, p1.2)
    let p3 := HIIPlus a b (p2.1, p1.1)
    let q1 := HIIPlus a b (x, y); let q2 := HIIPlus a c (q1.1, z)
    let q3 := HIIPlus b c (q1.2, q2.2)
    p3.1 = q2.1 ∧ p3.2 = q3.1 ∧ p2.2 = q3.2 := by
  let p1 := (c + a * x) * (1 + y + z) + y * (b + b * y + c * z)
  let p2 := c * (1 + x) * (1 + y + z) + y * (b + b * y + c * z)
  let p3 := a * (1 + x) * (1 + y + z) + y * (b + b * y + c * z)
  let s1 := c * (1 + z) * (1 + x + y) + y * (b + a * x + b * y)
  let s2 := a * (1 + z) * (1 + x + y) + y * (b + a * x + b * y)
  let s3 := (a + c * z) * (1 + x + y) + y * (b + a * x + b * y)
  have ⟨hp1, hp2, hp3, hs1, hs2, hs3⟩ :
      0 < p1 ∧ 0 < p2 ∧ 0 < p3 ∧ 0 < s1 ∧ 0 < s2 ∧ 0 < s3 := by
    dsimp [p1, p2, p3, s1, s2, s3]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  let z1 := y * (b + b * y + c * z) / (c * (1 + y + z))
  let xp1 := y * (b + a * x + b * y) / (a * (1 + x + y))
  have hz1 : (HIIPlus b c (y, z)).2 = z1 := by rw [HIIPlus_apply]; dsimp [z1]; field_simp
  have hxp1 : (HIIPlus a b (x, y)).1 = xp1 := by rw [HIIPlus_apply]; dsimp [xp1]; field_simp
  have hl1 : 1 + x + z1 = p2 / (c * (1 + y + z)) := by dsimp [z1, p2]; field_simp
  have hl2 : c + a * x + c * z1 = p1 / (1 + y + z) := by dsimp [z1, p1]; field_simp
  have hl3 : a + a * x + c * z1 = p3 / (1 + y + z) := by dsimp [z1, p3]; field_simp
  have hr1 : 1 + xp1 + z = s2 / (a * (1 + x + y)) := by dsimp [xp1, s2]; field_simp; ring
  have hr2 : c + a * xp1 + c * z = s1 / (1 + x + y) := by dsimp [xp1, s1]; field_simp; ring
  have hr3 : a + a * xp1 + c * z = s3 / (1 + x + y) := by dsimp [xp1, s3]; field_simp; ring
  let x2 := y * (b + b * y + c * z) * p1 / (a * (1 + y + z) * p2)
  let y1 := z * (c + b * y + c * z) / (b * (1 + y + z))
  let yp1 := x * (a + a * x + b * y) / (b * (1 + x + y))
  let zp1 := y * (b + a * x + b * y) * s3 / (c * (1 + x + y) * s2)
  have hL2 : HIIPlus a c (x, z1) = (x2, x * p3 / p2) := by
    rw [HIIPlus_apply, hl1, hl2, hl3]; refine Prod.ext ?_ ?_ <;> (dsimp [z1, x2]; field_simp)
  have hR2 : HIIPlus a c (xp1, z) = (z * s1 / s2, zp1) := by
    rw [HIIPlus_apply, hr1, hr2, hr3]; refine Prod.ext ?_ ?_ <;> (dsimp [xp1, zp1]; field_simp)
  have hL3d : 1 + x2 + y1 =
      (b + b * y + c * z) * (c + b * y + c * z) * s2 / (a * b * (1 + y + z) * p2) := by
    dsimp [x2, y1, p1, p2, s2]; field_simp; ring
  have hL3n1 : b + a * x2 + b * y1 = (b + b * y + c * z) * s1 / p2 := by
    dsimp [x2, y1, p1, p2, s1]; field_simp; ring
  have hL3n2 : a + a * x2 + b * y1 = (c + b * y + c * z) * s3 / p2 := by
    dsimp [x2, y1, p1, p2, s3]; field_simp; ring
  have hR3d : 1 + yp1 + zp1 =
      (a + a * x + b * y) * (b + a * x + b * y) * p2 / (b * c * (1 + x + y) * s2) := by
    dsimp [yp1, zp1, p2, s2, s3]; field_simp; ring
  have hR3n1 : c + b * yp1 + c * zp1 = (a + a * x + b * y) * p1 / s2 := by
    dsimp [yp1, zp1, p1, s2, s3]; field_simp; ring
  have hR3n2 : b + b * yp1 + c * zp1 = (b + a * x + b * y) * p3 / s2 := by
    dsimp [yp1, zp1, p3, s2, s3]; field_simp; ring
  have hy1 : (HIIPlus b c (y, z)).1 = y1 := by rw [HIIPlus_apply]; dsimp [y1]; field_simp
  have hyp1 : (HIIPlus a b (x, y)).2 = yp1 := by rw [HIIPlus_apply]; dsimp [yp1]; field_simp
  have hL3 : HIIPlus a b (x2, y1) = (z * s1 / s2, y * p1 * s3 / (p2 * s2)) := by
    rw [HIIPlus_apply, hL3d, hL3n1, hL3n2]; refine Prod.ext ?_ ?_ <;> (dsimp [x2, y1]; field_simp)
  have hR3 : HIIPlus b c (yp1, zp1) = (y * p1 * s3 / (p2 * s2), x * p3 / p2) := by
    rw [HIIPlus_apply, hR3d, hR3n1, hR3n2]; refine Prod.ext ?_ ?_ <;> (dsimp [yp1, zp1]; field_simp)
  dsimp only; rw [hz1, hL2, hy1, hL3, hxp1, hR2, hyp1, hR3]; exact ⟨rfl, rfl, rfl⟩

theorem HIIPlusPos_isParamYangBaxterMap : IsParamYangBaxterMap HIIPlusPos :=
  isParamYB_posReal HIIPlusPos_bijective fun a b c x y z ↦ by
    simpa only [HIIPlusPos_fst_val, HIIPlusPos_snd_val] using
      hii_yb_real a.2 b.2 c.2 x.2 y.2 z.2

private lemma hiiia_yb_real {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let p1 := HIIIA b c (y, z); let p2 := HIIIA a c (x, p1.2)
    let p3 := HIIIA a b (p2.1, p1.1)
    let q1 := HIIIA a b (x, y); let q2 := HIIIA a c (q1.1, z)
    let q3 := HIIIA b c (q1.2, q2.2)
    p3.1 = q2.1 ∧ p3.2 = q3.1 ∧ p2.2 = q3.2 := by
  let c1 := a * x * (y + z) + y * (b * y + c * z)
  let c2 := c * x * (y + z) + y * (b * y + c * z)
  let d1 := c * z * (x + y) + y * (a * x + b * y)
  let d2 := a * z * (x + y) + y * (a * x + b * y)
  have ⟨hc1, hc2, hd1, hd2⟩ : 0 < c1 ∧ 0 < c2 ∧ 0 < d1 ∧ 0 < d2 := by
    dsimp [c1, c2, d1, d2]; exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  let z1 := y * (b * y + c * z) / (c * (y + z))
  let xp1 := y * (a * x + b * y) / (a * (x + y))
  have hz1 : (HIIIA b c (y, z)).2 = z1 := by rw [HIIIA_apply]; dsimp [z1]; field_simp
  have hxp1 : (HIIIA a b (x, y)).1 = xp1 := by rw [HIIIA_apply]; dsimp [xp1]; field_simp
  have hl1 : a * x + c * z1 = c1 / (y + z) := by dsimp [z1, c1]; field_simp
  have hl2 : x + z1 = c2 / (c * (y + z)) := by dsimp [z1, c2]; field_simp
  have hr1 : a * xp1 + c * z = d1 / (x + y) := by dsimp [xp1, d1]; field_simp; ring
  have hr2 : xp1 + z = d2 / (a * (x + y)) := by dsimp [xp1, d2]; field_simp; ring
  let x2 := y * (b * y + c * z) * c1 / (a * (y + z) * c2)
  let y1 := z * (b * y + c * z) / (b * (y + z))
  let yp1 := x * (a * x + b * y) / (b * (x + y))
  let zp1 := y * (a * x + b * y) * d1 / (c * (x + y) * d2)
  have hL2 : HIIIA a c (x, z1) = (x2, x * c1 / c2) := by
    rw [HIIIA_apply, hl1, hl2]; refine Prod.ext ?_ ?_ <;> (dsimp [z1, x2]; field_simp)
  have hR2 : HIIIA a c (xp1, z) = (z * d1 / d2, zp1) := by
    rw [HIIIA_apply, hr1, hr2]; refine Prod.ext ?_ ?_ <;> (dsimp [xp1, zp1]; field_simp)
  have hL3n : a * x2 + b * y1 = (b * y + c * z) * d1 / c2 := by
    dsimp [x2, y1, c1, c2, d1]; field_simp; ring
  have hL3d : x2 + y1 = (b * y + c * z) ^ 2 * d2 / (a * b * (y + z) * c2) := by
    dsimp [x2, y1, c1, c2, d2]; field_simp; ring
  have hR3n : b * yp1 + c * zp1 = (a * x + b * y) * c1 / d2 := by
    dsimp [yp1, zp1, c1, d1, d2]; field_simp; ring
  have hR3d : yp1 + zp1 = (a * x + b * y) ^ 2 * c2 / (b * c * (x + y) * d2) := by
    dsimp [yp1, zp1, c2, d1, d2]; field_simp; ring
  have hy1 : (HIIIA b c (y, z)).1 = y1 := by rw [HIIIA_apply]; dsimp [y1]; field_simp
  have hyp1 : (HIIIA a b (x, y)).2 = yp1 := by rw [HIIIA_apply]; dsimp [yp1]; field_simp
  have hL3 : HIIIA a b (x2, y1) = (z * d1 / d2, y * c1 * d1 / (c2 * d2)) := by
    rw [HIIIA_apply, hL3n, hL3d]; refine Prod.ext ?_ ?_ <;> (dsimp [x2, y1]; field_simp)
  have hR3 : HIIIA b c (yp1, zp1) = (y * c1 * d1 / (c2 * d2), x * c1 / c2) := by
    rw [HIIIA_apply, hR3n, hR3d]; refine Prod.ext ?_ ?_ <;> (dsimp [yp1, zp1]; field_simp)
  dsimp only; rw [hz1, hL2, hy1, hL3, hxp1, hR2, hyp1, hR3]; exact ⟨rfl, rfl, rfl⟩

theorem HIIIAPos_isParamYangBaxterMap : IsParamYangBaxterMap HIIIAPos :=
  isParamYB_posReal HIIIAPos_bijective fun a b c x y z ↦ by
    simpa only [HIIIAPos_fst_val, HIIIAPos_snd_val] using
      hiiia_yb_real a.2 b.2 c.2 x.2 y.2 z.2

private lemma fgig_yb_real {a b c x y z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    let p1 := FGIG b c (y, z); let p2 := FGIG a c (x, p1.2)
    let p3 := FGIG a b (p2.1, p1.1)
    let q1 := FGIG a b (x, y); let q2 := FGIG a c (q1.1, z)
    let q3 := FGIG b c (q1.2, q2.2)
    p3.1 = q2.1 ∧ p3.2 = q3.1 ∧ p2.2 = q3.2 := by
  let f1 := 1 + b * c * x * y ^ 2 * z + c * x * y + c * y * z
  let f2 := 1 + a * b * x * y ^ 2 * z + a * x * y + c * y * z
  let f3 := 1 + b * c * x * y ^ 2 * z + a * x * y + c * y * z
  let f4 := 1 + a * b * x * y ^ 2 * z + a * x * y + a * y * z
  have ⟨hf1, hf2, hf3, hf4⟩ : 0 < f1 ∧ 0 < f2 ∧ 0 < f3 ∧ 0 < f4 := by
    dsimp [f1, f2, f3, f4]; exact ⟨by positivity, by positivity, by positivity, by positivity⟩
  let z1 := y * (1 + b * y * z) / (1 + c * y * z)
  let xp1 := y * (1 + b * x * y) / (1 + a * x * y)
  have hz1 : (FGIG b c (y, z)).2 = z1 := by rw [FGIG_apply]
  have hxp1 : (FGIG a b (x, y)).1 = xp1 := by rw [FGIG_apply]
  have hl1 : 1 + c * x * z1 = f1 / (1 + c * y * z) := by dsimp [z1, f1]; field_simp; ring
  have hl2 : 1 + a * x * z1 = f2 / (1 + c * y * z) := by dsimp [z1, f2]; field_simp; ring
  have hr1 : 1 + c * xp1 * z = f3 / (1 + a * x * y) := by dsimp [xp1, f3]; field_simp; ring
  have hr2 : 1 + a * xp1 * z = f4 / (1 + a * x * y) := by dsimp [xp1, f4]; field_simp; ring
  let x2 := y * (1 + b * y * z) * f1 / ((1 + c * y * z) * f2)
  let y1 := z * (1 + c * y * z) / (1 + b * y * z)
  let yp1 := x * (1 + a * x * y) / (1 + b * x * y)
  let zp1 := y * (1 + b * x * y) * f4 / ((1 + a * x * y) * f3)
  have hL2 : FGIG a c (x, z1) = (x2, x * f2 / f1) := by
    rw [FGIG_apply, hl1, hl2]; refine Prod.ext ?_ ?_ <;> (dsimp [z1, x2]; field_simp)
  have hR2 : FGIG a c (xp1, z) = (z * f3 / f4, zp1) := by
    rw [FGIG_apply, hr1, hr2]; refine Prod.ext ?_ ?_ <;> (dsimp [xp1, zp1]; field_simp)
  have hL3a : 1 + a * x2 * y1 = (1 + c * y * z) * f4 / f2 := by
    dsimp [x2, y1, f1, f2, f4]; field_simp; ring
  have hL3b : 1 + b * x2 * y1 = (1 + b * y * z) * f3 / f2 := by
    dsimp [x2, y1, f1, f2, f3]; field_simp; ring
  have hR3b : 1 + b * yp1 * zp1 = (1 + b * x * y) * f2 / f3 := by
    dsimp [yp1, zp1, f2, f3, f4]; field_simp; ring
  have hR3c : 1 + c * yp1 * zp1 = (1 + a * x * y) * f1 / f3 := by
    dsimp [yp1, zp1, f1, f3, f4]; field_simp; ring
  have hy1 : (FGIG b c (y, z)).1 = y1 := by rw [FGIG_apply]
  have hyp1 : (FGIG a b (x, y)).2 = yp1 := by rw [FGIG_apply]
  have hL3 : FGIG a b (x2, y1) = (z * f3 / f4, y * f1 * f4 / (f2 * f3)) := by
    rw [FGIG_apply, hL3a, hL3b]; refine Prod.ext ?_ ?_ <;> (dsimp [x2, y1]; field_simp)
  have hR3 : FGIG b c (yp1, zp1) = (y * f1 * f4 / (f2 * f3), x * f2 / f1) := by
    rw [FGIG_apply, hR3b, hR3c]; refine Prod.ext ?_ ?_ <;> (dsimp [yp1, zp1]; field_simp)
  dsimp only; rw [hz1, hL2, hy1, hL3, hxp1, hR2, hyp1, hR3]; exact ⟨rfl, rfl, rfl⟩

theorem FGIGPos_isParamYangBaxterMap : IsParamYangBaxterMap FGIGPos :=
  isParamYB_posReal FGIGPos_bijective fun a b c x y z ↦ by
    simpa only [FGIGPos_fst_val, FGIGPos_snd_val] using
      fgig_yb_real a.2 b.2 c.2 x.2 y.2 z.2

/-! ### Conjugacy between `H_{III,B}` and `H_{III,A}` and scaling limits (`lem:scale`) -/

/-- Conjugacy relating `F_{\mathrm{GIG}} = H_{III,B}` and `H_{III,A}` on `ℝ_+ × ℝ_+`. -/
theorem HIIIB_eq_conj_HIIIA {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    FGIG α β z =
      Prod.map (invMap ∘ scaleMap α) id (HIIIA α β (Prod.map id (invMap ∘ scaleMap β) z)) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  simp only [FGIG_apply, Prod.map_apply, Function.comp_apply, id_eq,
    invMap_apply, scaleMap_apply, HIIIA_apply]
  apply Prod.ext <;> (field_simp; ring)

/-- Lemma `lem:scale` (i): `lim_{ε ↓ 0} H_I^{+, εα, εβ} = H_{II}^{+, α, β}` pointwise on
`ℝ_+ × ℝ_+`. -/
theorem tendsto_HIPlus_scale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    Tendsto (fun ε ↦ HIPlus (ε * α) (ε * β) z) (𝓝[>] 0) (𝓝 (HIIPlus α β z)) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  let f : ℝ → ℝ × ℝ := fun ε ↦
    ((y / α) * ((β + α * x + β * y + ε * α * β * x * y) / (1 + x + y + ε * β * x * y)),
      (x / β) * ((α + α * x + β * y + ε * α * β * x * y) / (1 + x + y + ε * α * x * y)))
  have hcongr : (fun ε ↦ HIPlus (ε * α) (ε * β) (x, y)) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [HIPlus_apply, sigma1_apply, sigma2_apply, sigma3_apply, sigma4_apply, f]
    apply Prod.ext <;> field_simp
  have hcont : ContinuousAt f 0 := by
    dsimp [f]; refine ContinuousAt.prodMk
      (continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)))
      (continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)))
  have hval : f 0 = HIIPlus α β (x, y) := by simp only [f, HIIPlus_apply]; ring_nf
  rw [← hval]; exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hcongr.symm

/-- Lemma `lem:scale` (ii):
`lim_{ε ↓ 0} (θ_ε × θ_ε) ∘ H_{II}^{+, α, β} ∘ (θ_ε × θ_ε)⁻¹ = H_{III,A}^{α, β}` pointwise on
`ℝ_+ × ℝ_+`. -/
theorem tendsto_HIIPlus_scale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : ℝ × ℝ} (hz : z ∈ Ioi 0 ×ˢ Ioi 0) :
    Tendsto
      (fun ε ↦ Prod.map (scaleMap ε) (scaleMap ε)
        (HIIPlus α β (Prod.map (scaleMap ε⁻¹) (scaleMap ε⁻¹) z)))
      (𝓝[>] 0) (𝓝 (HIIIA α β z)) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_Ioi] at hz; obtain ⟨hx, hy⟩ := hz
  let f : ℝ → ℝ × ℝ := fun ε ↦
    ((y / α) * ((ε * β + α * x + β * y) / (ε + x + y)),
      (x / β) * ((ε * α + α * x + β * y) / (ε + x + y)))
  have hcongr : (fun ε ↦ Prod.map (scaleMap ε) (scaleMap ε)
      (HIIPlus α β (Prod.map (scaleMap ε⁻¹) (scaleMap ε⁻¹) (x, y)))) =ᶠ[𝓝[>] 0] f := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Prod.map_apply, scaleMap_apply, HIIPlus_apply, f]; apply Prod.ext <;> field_simp
  have hcont : ContinuousAt f 0 := by
    dsimp [f]; refine ContinuousAt.prodMk ?_ ?_ <;>
      exact continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith))
  have hval : f 0 = HIIIA α β (x, y) := by simp only [f, HIIIA_apply, zero_mul, zero_add]
  rw [← hval]; exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hcongr.symm

end

end Papers.arxiv_2212_00963
