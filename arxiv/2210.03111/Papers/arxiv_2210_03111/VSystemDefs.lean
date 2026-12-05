module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maali Alkadhem, Misha Feigin,
   "Commutativity equations and their trigonometric solutions", arXiv:2210.03111,
   https://arxiv.org/abs/2210.03111, DOI: https://doi.org/10.1098/rspa.2024.0168. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Vector Configurations, Strings, and Euclidean Trigonometric V-System Definitions

This module defines collinear subsets, collinear multiplicity weights $C_\delta^{\alpha_0}$,
maximal $\alpha$-strings $\Gamma_\alpha^s$, Euclidean trigonometric $\vee$-systems, subsystems,
reducibility, canonical bilinear forms $G_{\mathcal{A}, c}$, canonical operators $M$, dual vectors
$\alpha^\vee$, trigonometric $\vee$-systems, and rational complex Euclidean $\vee$-systems for
Maali Alkadhem and Misha Feigin, *Commutativity equations and their trigonometric solutions*
(`arXiv:2210.03111`).

## Main declarations

- `Papers.«arxiv-2210.03111».wedge2`, `Papers.«arxiv-2210.03111».wedgeForm`,
  `Papers.«arxiv-2210.03111».wedgeEvalLinear`: exterior bivectors $\alpha \wedge \beta$ in
  $\bigwedge^2_{\mathbb{C}} V$ and scalar contractions $B_{\alpha,\beta}(a,b)$.
- `Papers.«arxiv-2210.03111».collinearSet`, `Papers.«arxiv-2210.03111».collinearWeight`,
  `Papers.«arxiv-2210.03111».HasNonzeroCollinearWeights`: collinear subsets $\delta_\alpha$ and
  non-vanishing multiplicity weights $C_\delta^{\alpha_0} \neq 0$.
- `Papers.«arxiv-2210.03111».alphaString`, `Papers.«arxiv-2210.03111».IsEuclideanTrigVSystem`:
  maximal $\alpha$-strings and Euclidean trigonometric $\vee$-systems.
- `Papers.«arxiv-2210.03111».IsSubsystem`, `Papers.«arxiv-2210.03111».IsReducibleSubsystem`,
  `Papers.«arxiv-2210.03111».IsIrreducibleSubsystem`,
  `Papers.«arxiv-2210.03111».IsNonIsotropicSubsystem`: subsystems and reducibility.
- `Papers.«arxiv-2210.03111».canonicalForm`, `Papers.«arxiv-2210.03111».canonicalOp`,
  `Papers.«arxiv-2210.03111».IsWellDistributed`, `Papers.«arxiv-2210.03111».IsTrigVSystem`,
  `Papers.«arxiv-2210.03111».dualVec`, `Papers.«arxiv-2210.03111».dualBilinForm`,
  `Papers.«arxiv-2210.03111».IsRationalComplexEuclideanVSystem`: canonical forms and $\vee$-system
  variants.

## Source correspondence

- Definition `\label{Euclidean trig.V-sys defintion}` (`\eqref{Euclid.Trig.condition}`,
  `main.tex:277-284`)
- Definition `\label{Subsys. of Euclidean trig.sys}` (`main.tex:526-532`)
- `\eqref{GA.for vectors}`, `\eqref{Trig.condition.Vector}`, `\eqref{dual vector}`,
  `\eqref{new inner product}`, Section 4.2 (`main.tex:558-1037`)

## Formalization notes

None in this definitions module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_03111

open scoped BigOperators

noncomputable section

section AlphaStringRel

variable {V : Type*} [AddCommGroup V]

/-- Equivalence relation defining $\alpha$-strings: $\gamma_1 \pm \gamma_2 = m \alpha$ for some
$m \in \mathbb{Z}$. -/
def InSameAlphaString (α γ₁ γ₂ : V) : Prop :=
  ∃ m : ℤ, γ₁ + γ₂ = m • α ∨ γ₁ - γ₂ = m • α

@[simp]
theorem inSameAlphaString_iff (α γ₁ γ₂ : V) :
    InSameAlphaString α γ₁ γ₂ ↔ ∃ m : ℤ, γ₁ + γ₂ = m • α ∨ γ₁ - γ₂ = m • α := by
  rfl

theorem InSameAlphaString.refl (α γ : V) : InSameAlphaString α γ γ :=
  ⟨0, Or.inr (by simp)⟩

theorem InSameAlphaString.symm {α γ₁ γ₂ : V} (h : InSameAlphaString α γ₁ γ₂) :
    InSameAlphaString α γ₂ γ₁ := by
  rcases h with ⟨m, hsum | hdiff⟩
  · exact ⟨m, Or.inl (by rw [add_comm, hsum])⟩
  · exact ⟨-m, Or.inr (by rw [← neg_sub, hdiff, neg_zsmul])⟩

theorem InSameAlphaString.trans {α γ₁ γ₂ γ₃ : V}
    (h₁ : InSameAlphaString α γ₁ γ₂) (h₂ : InSameAlphaString α γ₂ γ₃) :
    InSameAlphaString α γ₁ γ₃ := by
  rcases h₁ with ⟨m₁, h₁a | h₁b⟩ <;> rcases h₂ with ⟨m₂, h₂a | h₂b⟩
  · refine ⟨m₁ - m₂, Or.inr ?_⟩
    rw [sub_zsmul, ← h₁a, ← h₂a]; abel
  · refine ⟨m₁ - m₂, Or.inl ?_⟩
    rw [sub_zsmul, ← h₁a, ← h₂b]; abel
  · refine ⟨m₁ + m₂, Or.inl ?_⟩
    rw [add_zsmul, ← h₁b, ← h₂a]; abel
  · refine ⟨m₁ + m₂, Or.inr ?_⟩
    rw [add_zsmul, ← h₁b, ← h₂b]; abel

end AlphaStringRel

section VSystems

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Exterior bivector $\alpha \wedge \beta \in \bigwedge^2_{\mathbb{C}} V$. -/
def wedge2 (α β : V) : ⋀[ℂ]^2 V :=
  exteriorPower.ιMulti ℂ 2 ![α, β]

theorem wedge2_def (α β : V) :
    wedge2 α β = exteriorPower.ιMulti ℂ 2 ![α, β] := by
  rfl

@[simp]
theorem wedge2_self (α : V) : wedge2 α α = 0 := by
  rw [wedge2_def]
  exact AlternatingMap.map_eq_zero_of_eq (exteriorPower.ιMulti ℂ 2) ![α, α]
    (by simp) (by decide : (0 : Fin 2) ≠ 1)

theorem wedge2_swap (α β : V) : wedge2 β α = -wedge2 α β := by
  rw [wedge2_def, wedge2_def]
  have h := AlternatingMap.map_swap (exteriorPower.ιMulti ℂ 2) ![α, β]
    (by decide : (0 : Fin 2) ≠ 1)
  convert h using 2
  ext i
  fin_cases i <;> rfl

theorem wedge2_add_right (α β γ : V) :
    wedge2 α (β + γ) = wedge2 α β + wedge2 α γ := by
  rw [wedge2_def, wedge2_def, wedge2_def]
  have h₀ : Function.update ![α, β] 1 β = ![α, β] := by
    ext i; fin_cases i <;> rfl
  have h₁ : Function.update ![α, β] 1 (β + γ) = ![α, β + γ] := by
    ext i; fin_cases i <;> rfl
  have h₂ : Function.update ![α, β] 1 γ = ![α, γ] := by
    ext i; fin_cases i <;> rfl
  rw [← h₁, AlternatingMap.map_update_add, h₀, h₂]

theorem wedge2_smul_right (α : V) (c : ℂ) (β : V) :
    wedge2 α (c • β) = c • wedge2 α β := by
  rw [wedge2_def, wedge2_def]
  have h₀ : Function.update ![α, β] 1 β = ![α, β] := by
    ext i; fin_cases i <;> rfl
  have h₁ : Function.update ![α, β] 1 (c • β) = ![α, c • β] := by
    ext i; fin_cases i <;> rfl
  rw [← h₁, AlternatingMap.map_update_smul, h₀]

theorem wedge2_zsmul_right (α : V) (m : ℤ) (β : V) :
    wedge2 α (m • β) = m • wedge2 α β := by
  have hm : (m • β : V) = (m : ℂ) • β := by simp [Int.cast_smul_eq_zsmul]
  rw [hm, wedge2_smul_right, Int.cast_smul_eq_zsmul]

@[simp]
theorem wedge2_neg_right (α β : V) :
    wedge2 α (-β) = -wedge2 α β := by
  simpa using wedge2_smul_right α (-1 : ℂ) β

@[simp]
theorem wedge2_zero_right (α : V) : wedge2 α 0 = 0 := by
  simpa using wedge2_smul_right α 0 α

theorem wedge2_add_left (α β γ : V) :
    wedge2 (α + β) γ = wedge2 α γ + wedge2 β γ := by
  rw [wedge2_swap γ (α + β), wedge2_add_right, wedge2_swap γ α, wedge2_swap γ β]
  abel

theorem wedge2_smul_left (c : ℂ) (α β : V) :
    wedge2 (c • α) β = c • wedge2 α β := by
  rw [wedge2_swap β (c • α), wedge2_smul_right, wedge2_swap α β, smul_neg, neg_neg]

@[simp]
theorem wedge2_neg_left (α β : V) :
    wedge2 (-α) β = -wedge2 α β := by
  simpa using wedge2_smul_left (-1 : ℂ) α β

@[simp]
theorem wedge2_zero_left (β : V) : wedge2 (0 : V) β = 0 := by
  simpa using wedge2_smul_left 0 β β

/-- Antisymmetric scalar pairing $B_{\alpha,\beta}(a,b) = B(\alpha,a) B(\beta,b) -
B(\alpha,b) B(\beta,a)$ induced by a bilinear form $B$ on $V$. -/
def wedgeForm (B : LinearMap.BilinForm ℂ V) (α β a b : V) : ℂ :=
  B α a * B β b - B α b * B β a

@[simp]
theorem wedgeForm_apply (B : LinearMap.BilinForm ℂ V) (α β a b : V) :
    wedgeForm B α β a b = B α a * B β b - B α b * B β a := by
  rfl

theorem wedgeForm_swap_left (B : LinearMap.BilinForm ℂ V) (α β a b : V) :
    wedgeForm B β α a b = -wedgeForm B α β a b := by
  simp only [wedgeForm_apply]
  ring

/-- Linear functional $\bigwedge^2_{\mathbb{C}} V \to \mathbb{C}$ sending $\alpha \wedge \beta$ to
$B_{\alpha,\beta}(a,b)$. -/
def wedgeEvalLinear (B : LinearMap.BilinForm ℂ V) (a b : V) : ⋀[ℂ]^2 V →ₗ[ℂ] ℂ :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ B (v 0) a * B (v 1) b - B (v 0) b * B (v 1) a
      map_update_add' := fun m i x y ↦ by
        fin_cases i <;> simp [Function.update, map_add] <;> ring
      map_update_smul' := fun m i c x ↦ by
        fin_cases i <;> simp [Function.update, map_smul] <;> ring
      map_eq_zero_of_eq' := fun v i j hij hne ↦ by
        fin_cases i <;> fin_cases j <;> simp_all <;> ring }

@[simp]
theorem wedgeEvalLinear_wedge2 (B : LinearMap.BilinForm ℂ V) (a b α β : V) :
    wedgeEvalLinear B a b (wedge2 α β) = wedgeForm B α β a b := by
  simp [wedgeEvalLinear, wedge2_def, wedgeForm_apply]

/-- Nonzero $\mathbb{C}$-collinearity of two vectors in $V$: $\gamma = k \alpha$ for some
$k \in \mathbb{C}^\times$. -/
def IsCollinear (γ α : V) : Prop :=
  ∃ k : ℂ, k ≠ 0 ∧ γ = k • α

@[simp]
theorem isCollinear_iff (γ α : V) :
    IsCollinear γ α ↔ ∃ k : ℂ, k ≠ 0 ∧ γ = k • α := by
  rfl

theorem IsCollinear.refl (α : V) : IsCollinear α α :=
  ⟨1, one_ne_zero, (one_smul ℂ α).symm⟩

theorem IsCollinear.symm {γ α : V} (h : IsCollinear γ α) : IsCollinear α γ := by
  rcases h with ⟨k, hk, rfl⟩
  exact ⟨k⁻¹, inv_ne_zero hk, (inv_smul_smul₀ hk α).symm⟩

theorem IsCollinear.trans {u v w : V} (h₁ : IsCollinear u v) (h₂ : IsCollinear v w) :
    IsCollinear u w := by
  rcases h₁ with ⟨k₁, hk₁, rfl⟩
  rcases h₂ with ⟨k₂, hk₂, rfl⟩
  exact ⟨k₁ * k₂, mul_ne_zero hk₁ hk₂, smul_smul k₁ k₂ w⟩

/-- The subset $\delta_\alpha = \{\gamma \in \mathcal{A} \mid \gamma \sim \alpha\}$ of vectors in
$\mathcal{A}$ collinear with $\alpha$. -/
def collinearSet (A : Finset V) (α : V) : Finset V :=
  by classical exact A.filter (fun γ ↦ IsCollinear γ α)

@[simp]
theorem mem_collinearSet {A : Finset V} {α γ : V} :
    γ ∈ collinearSet A α ↔ γ ∈ A ∧ IsCollinear γ α := by
  classical simp [collinearSet]

/-- Proportionality constant $k_\gamma \in \mathbb{C}$ satisfying $\gamma = k_\gamma \alpha_0$
when $\alpha_0 \neq 0$ and $\gamma \in \mathbb{C} \alpha_0$, and $0$ otherwise. -/
def collinearRatio (α₀ γ : V) : ℂ :=
  by
    classical
    exact if h : α₀ ≠ 0 ∧ ∃ k : ℂ, γ = k • α₀ then h.2.choose else 0

theorem collinearRatio_spec {α₀ γ : V} (hα₀ : α₀ ≠ 0) {k : ℂ} (hγ : γ = k • α₀) :
    collinearRatio α₀ γ = k := by
  classical
  have hex : α₀ ≠ 0 ∧ ∃ c : ℂ, γ = c • α₀ := ⟨hα₀, k, hγ⟩
  rw [collinearRatio, dite_eq_left_of_eq_true (eq_true hex)]
  have hchoose := hex.2.choose_spec
  have hsub : (hex.2.choose - k) • α₀ = 0 := by
    rw [sub_smul, ← hchoose, hγ, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hα₀)

@[simp]
theorem collinearRatio_smul {α₀ : V} (hα₀ : α₀ ≠ 0) (k : ℂ) :
    collinearRatio α₀ (k • α₀) = k :=
  collinearRatio_spec hα₀ rfl

/-- The collinear multiplicity sum $C_\delta^{\alpha_0} = \sum_{\gamma \in \delta} c_\gamma
k_\gamma^2$ for a subset $\delta \subseteq \delta_\alpha$ relative to $\alpha_0 \in \delta_\alpha$.
-/
def collinearWeight (c : V → ℂ) (δ : Finset V) (α₀ : V) : ℂ :=
  ∑ γ ∈ δ, c γ * (collinearRatio α₀ γ) ^ 2

@[simp]
theorem collinearWeight_apply (c : V → ℂ) (δ : Finset V) (α₀ : V) :
    collinearWeight c δ α₀ = ∑ γ ∈ δ, c γ * (collinearRatio α₀ γ) ^ 2 := by
  rfl

/-- Rescaling the reference vector $\alpha_0$ to $\alpha_1$ rescales $C_\delta^{\alpha_0}$ by a
nonzero square, so $C_\delta^{\alpha_0} \neq 0 \iff C_\delta^{\alpha_1} \neq 0$. -/
theorem collinearWeight_ne_zero_iff {c : V → ℂ} {δ : Finset V} {α₀ α₁ : V}
    (hα₀ : α₀ ≠ 0) (hα₁ : α₁ ≠ 0) (hcol : IsCollinear α₀ α₁)
    (hδ : ∀ γ ∈ δ, IsCollinear γ α₀) :
    collinearWeight c δ α₀ ≠ 0 ↔ collinearWeight c δ α₁ ≠ 0 := by
  rcases hcol with ⟨μ, hμ, rfl⟩
  have hrel : collinearWeight c δ α₁ = μ ^ 2 * collinearWeight c δ (μ • α₁) := by
    rw [collinearWeight_apply, collinearWeight_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rcases hδ γ hγ with ⟨k, _, rfl⟩
    have h₁ : collinearRatio (μ • α₁) (k • (μ • α₁)) = k :=
      collinearRatio_smul hα₀ k
    have h₂ : collinearRatio α₁ (k • (μ • α₁)) = k * μ := by
      rw [← mul_smul]
      exact collinearRatio_smul hα₁ (k * μ)
    rw [h₁, h₂]
    ring
  rw [hrel]
  exact ⟨fun h h0 ↦ h ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hμ)),
    fun h h0 ↦ h (by rw [h0, mul_zero])⟩

/-- Non-vanishing condition $C_\delta^{\alpha_0} \neq 0$ for every $\alpha \in S$, every nonempty
subset $\delta \subseteq \delta_\alpha$, and every $\alpha_0 \in \delta_\alpha$. -/
def HasNonzeroCollinearWeightsOn (A S : Finset V) (c : V → ℂ) : Prop :=
  ∀ α ∈ S, ∀ δ ⊆ collinearSet A α, δ.Nonempty →
    ∀ α₀ ∈ collinearSet A α, collinearWeight c δ α₀ ≠ 0

@[simp]
theorem hasNonzeroCollinearWeightsOn_iff (A S : Finset V) (c : V → ℂ) :
    HasNonzeroCollinearWeightsOn A S c ↔
      ∀ α ∈ S, ∀ δ ⊆ collinearSet A α, δ.Nonempty →
        ∀ α₀ ∈ collinearSet A α, collinearWeight c δ α₀ ≠ 0 := by
  rfl

/-- Non-vanishing condition $C_\delta^{\alpha_0} \neq 0$ across all $\alpha \in \mathcal{A}$. -/
def HasNonzeroCollinearWeights (A : Finset V) (c : V → ℂ) : Prop :=
  HasNonzeroCollinearWeightsOn A A c

@[simp]
theorem hasNonzeroCollinearWeights_iff (A : Finset V) (c : V → ℂ) :
    HasNonzeroCollinearWeights A c ↔
      ∀ α ∈ A, ∀ δ ⊆ collinearSet A α, δ.Nonempty →
        ∀ α₀ ∈ collinearSet A α, collinearWeight c δ α₀ ≠ 0 := by
  rfl

/-- Maximal $\alpha$-string $\Gamma_\alpha^\beta$ in $\mathcal{A} \setminus \delta_\alpha$
containing a non-collinear vector $\beta$. -/
def alphaString (A : Finset V) (α β : V) : Finset V :=
  by classical exact (A \ collinearSet A α).filter (fun γ ↦ InSameAlphaString α γ β)

@[simp]
theorem mem_alphaString {A : Finset V} {α β γ : V} :
    γ ∈ alphaString A α β ↔ γ ∈ A ∧ ¬IsCollinear γ α ∧ InSameAlphaString α γ β := by
  classical
  simp only [alphaString, Finset.mem_filter, Finset.mem_sdiff, mem_collinearSet, not_and]
  tauto

/-- Two maximal $\alpha$-strings in $\mathcal{A} \setminus \delta_\alpha$ are either equal or
disjoint. -/
theorem alphaString_eq_or_disjoint (A : Finset V) (α β₁ β₂ : V) :
    alphaString A α β₁ = alphaString A α β₂ ∨
      Disjoint (alphaString A α β₁) (alphaString A α β₂) := by
  classical
  by_cases h : (alphaString A α β₁ ∩ alphaString A α β₂).Nonempty
  · left
    rcases h with ⟨γ₀, hγ₀⟩
    rw [Finset.mem_inter, mem_alphaString, mem_alphaString] at hγ₀
    have h₁₂ : InSameAlphaString α β₁ β₂ := hγ₀.1.2.2.symm.trans hγ₀.2.2.2
    ext γ
    simp only [mem_alphaString]
    exact ⟨fun hg ↦ ⟨hg.1, hg.2.1, hg.2.2.trans h₁₂⟩,
      fun hg ↦ ⟨hg.1, hg.2.1, hg.2.2.trans h₁₂.symm⟩⟩
  · right
    exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)

/-- A finite configuration $(\mathcal{A}, c)$ in $(V, B)$ is a Euclidean trigonometric $\vee$-system
if $0 \notin \mathcal{A}$ and for every $\alpha \in \mathcal{A}$ and every $\alpha$-string
$\Gamma_\alpha^\beta$, $\sum_{\gamma \in \Gamma_\alpha^\beta} c_\gamma B(\alpha, \gamma)
(\alpha \wedge \gamma) = 0$ in $\bigwedge^2_{\mathbb{C}} V$. -/
def IsEuclideanTrigVSystem (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) : Prop :=
  (∀ α ∈ A, α ≠ 0) ∧
    ∀ α ∈ A, ∀ β ∈ A, ¬IsCollinear β α →
      ∑ γ ∈ alphaString A α β, c γ • B α γ • wedge2 α γ = 0

@[simp]
theorem isEuclideanTrigVSystem_iff (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) :
    IsEuclideanTrigVSystem B A c ↔
      (∀ α ∈ A, α ≠ 0) ∧
        ∀ α ∈ A, ∀ β ∈ A, ¬IsCollinear β α →
          ∑ γ ∈ alphaString A α β, c γ • B α γ • wedge2 α γ = 0 := by
  rfl

/-- Standing lattice condition: $\mathcal{A}$ lies in the $\mathbb{Z}$-lattice spanned by a
$\mathbb{C}$-basis of $V$ (a lattice of rank $\dim_{\mathbb{C}} V$). -/
def BelongsToFullRankLattice (A : Finset V) : Prop :=
  ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
    ∀ α ∈ A, ∀ i, ∃ m : ℤ, b.repr α i = m

@[simp]
theorem belongsToFullRankLattice_iff (A : Finset V) :
    BelongsToFullRankLattice A ↔
      ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ α ∈ A, ∀ i, ∃ m : ℤ, b.repr α i = m := by
  rfl

/-- Orientation of a vector $\alpha$ into the open real half-space
$\{v \mid \mathrm{Re}\, B(v, u) > 0\}$. -/
def orientSign (B : LinearMap.BilinForm ℂ V) (u α : V) : V :=
  if 0 < (B α u).re then α else -α

@[simp]
theorem orientSign_pos {B : LinearMap.BilinForm ℂ V} {u α : V} (h : 0 < (B α u).re) :
    orientSign B u α = α := by
  simp [orientSign, h]

@[simp]
theorem orientSign_not_pos {B : LinearMap.BilinForm ℂ V} {u α : V} (h : ¬0 < (B α u).re) :
    orientSign B u α = -α := by
  simp [orientSign, h]

/-- Positive half-system $(\mathcal{A}_+, c_+)$ obtained from $(\mathcal{A}, c)$ by replacing each
vector outside an open half-space $\{\mathrm{Re}\, B(\cdot, u) > 0\}$ with its opposite and summing
multiplicities of coinciding vectors. -/
def IsPositiveHalfSystem (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ)
    (Apos : Finset V) (cpos : V → ℂ) : Prop :=
  ∃ u : V, (∀ α ∈ A, (B α u).re ≠ 0) ∧
    Apos = (by classical exact A.image (orientSign B u)) ∧
    ∀ γ ∈ Apos, cpos γ = (by classical exact ∑ α ∈ A with orientSign B u α = γ, c α)

@[simp]
theorem isPositiveHalfSystem_iff (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ)
    (Apos : Finset V) (cpos : V → ℂ) :
    IsPositiveHalfSystem B A c Apos cpos ↔
      ∃ u : V, (∀ α ∈ A, (B α u).re ≠ 0) ∧
        Apos = (by classical exact A.image (orientSign B u)) ∧
        ∀ γ ∈ Apos, cpos γ = (by classical exact ∑ α ∈ A with orientSign B u α = γ, c α) := by
  rfl

/-- A subset $\mathcal{B} \subseteq \mathcal{A}$ is a subsystem if
$\mathcal{B} = \mathcal{A} \cap W$ for some linear subspace $W \subseteq V$. -/
def IsSubsystem (A B_sub : Finset V) : Prop :=
  ∃ W : Submodule ℂ V, ∀ α : V, α ∈ B_sub ↔ α ∈ A ∧ α ∈ W

@[simp]
theorem isSubsystem_iff (A B_sub : Finset V) :
    IsSubsystem A B_sub ↔ ∃ W : Submodule ℂ V, ∀ α : V, α ∈ B_sub ↔ α ∈ A ∧ α ∈ W := by
  rfl

/-- The subsystem $\mathcal{A} \cap W$ cut out by a linear subspace $W \subseteq V$. -/
def subsystemOfSubspace (A : Finset V) (W : Submodule ℂ V) : Finset V :=
  by classical exact A.filter (fun α ↦ α ∈ W)

@[simp]
theorem mem_subsystemOfSubspace {A : Finset V} {W : Submodule ℂ V} {α : V} :
    α ∈ subsystemOfSubspace A W ↔ α ∈ A ∧ α ∈ W := by
  classical simp [subsystemOfSubspace]

theorem isSubsystem_subsystemOfSubspace (A : Finset V) (W : Submodule ℂ V) :
    IsSubsystem A (subsystemOfSubspace A W) :=
  ⟨W, fun _ ↦ mem_subsystemOfSubspace⟩

/-- A subsystem $\mathcal{B}$ of $\mathcal{A}$ is reducible if it is a disjoint union
$\mathcal{B} = \mathcal{B}_1 \sqcup \mathcal{B}_2$ of two nonempty subsystems of $\mathcal{A}$. -/
def IsReducibleSubsystem (A B_sub : Finset V) : Prop :=
  ∃ B₁ B₂ : Finset V, IsSubsystem A B₁ ∧ IsSubsystem A B₂ ∧
    B₁.Nonempty ∧ B₂.Nonempty ∧ Disjoint B₁ B₂ ∧
    (by classical exact B_sub = B₁ ∪ B₂)

@[simp]
theorem isReducibleSubsystem_iff (A B_sub : Finset V) :
    IsReducibleSubsystem A B_sub ↔
      ∃ B₁ B₂ : Finset V, IsSubsystem A B₁ ∧ IsSubsystem A B₂ ∧
        B₁.Nonempty ∧ B₂.Nonempty ∧ Disjoint B₁ B₂ ∧
        (by classical exact B_sub = B₁ ∪ B₂) := by
  rfl

/-- A subsystem $\mathcal{B}$ of $\mathcal{A}$ is irreducible if it is a subsystem that is not
reducible. -/
def IsIrreducibleSubsystem (A B_sub : Finset V) : Prop :=
  IsSubsystem A B_sub ∧ ¬IsReducibleSubsystem A B_sub

@[simp]
theorem isIrreducibleSubsystem_iff (A B_sub : Finset V) :
    IsIrreducibleSubsystem A B_sub ↔ IsSubsystem A B_sub ∧ ¬IsReducibleSubsystem A B_sub := by
  rfl

/-- A subsystem $\mathcal{B} \subseteq \mathcal{A}$ is non-isotropic with respect to $B$ if the
restriction of $B$ to the linear span $\langle \mathcal{B} \rangle$ is non-degenerate. -/
def IsNonIsotropicSubsystem (B : LinearMap.BilinForm ℂ V) (A B_sub : Finset V) : Prop :=
  IsSubsystem A B_sub ∧ (B.restrict (Submodule.span ℂ (B_sub : Set V))).Nondegenerate

@[simp]
theorem isNonIsotropicSubsystem_iff (B : LinearMap.BilinForm ℂ V) (A B_sub : Finset V) :
    IsNonIsotropicSubsystem B A B_sub ↔
      IsSubsystem A B_sub ∧ (B.restrict (Submodule.span ℂ (B_sub : Set V))).Nondegenerate := by
  rfl

/-- Canonical bilinear form $G_{\mathcal{A}, c}(x, y) = \sum_{\alpha \in \mathcal{A}} c_\alpha
B(\alpha, x) B(\alpha, y)$ on $V$. -/
def canonicalForm (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) :
    LinearMap.BilinForm ℂ V :=
  LinearMap.mk₂ ℂ (fun x y ↦ ∑ α ∈ A, c α * B α x * B α y)
    (fun x₁ x₂ y ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by simp only [map_add]; ring)
    (fun r x y ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by simp only [map_smul, smul_eq_mul]; ring)
    (fun x y₁ y₂ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by simp only [map_add]; ring)
    (fun r x y ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by simp only [map_smul, smul_eq_mul]; ring)

@[simp]
theorem canonicalForm_apply (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) (x y : V) :
    canonicalForm B A c x y = ∑ α ∈ A, c α * B α x * B α y := by
  rfl

theorem canonicalForm_isSymm (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) :
    (canonicalForm B A c).IsSymm :=
  ⟨fun x y ↦ by
    simp only [canonicalForm_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by ring⟩

/-- Canonical linear operator $M_{\mathcal{A}, c}(u) = \sum_{\beta \in \mathcal{A}} c_\beta
B(\beta, u) \beta$ on $V$. -/
def canonicalOp (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) : V →ₗ[ℂ] V where
  toFun u := ∑ β ∈ A, (c β * B β u) • β
  map_add' u₁ u₂ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_add, mul_add, add_smul]
  map_smul' r u := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, smul_eq_mul, smul_smul]
    congr 1
    ring

@[simp]
theorem canonicalOp_apply (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) (u : V) :
    canonicalOp B A c u = ∑ β ∈ A, (c β * B β u) • β := by
  rfl

/-- Fundamental identity $G_{\mathcal{A}, c}(u, v) = B(M_{\mathcal{A}, c}(u), v)$. -/
theorem canonicalForm_eq_bilin_canonicalOp (B : LinearMap.BilinForm ℂ V)
    (A : Finset V) (c : V → ℂ) (u v : V) :
    canonicalForm B A c u v = B (canonicalOp B A c u) v := by
  rw [canonicalForm_apply, canonicalOp_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [LinearMap.BilinForm.smul_left]

/-- Symmetry of the canonical operator $M_{\mathcal{A}, c}$ with respect to a symmetric bilinear
form $B$: $B(M u, v) = B(u, M v)$. -/
theorem canonicalOp_symm {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm)
    (A : Finset V) (c : V → ℂ) (u v : V) :
    B (canonicalOp B A c u) v = B u (canonicalOp B A c v) := by
  rw [← canonicalForm_eq_bilin_canonicalOp B, hB.eq u (canonicalOp B A c v),
    ← canonicalForm_eq_bilin_canonicalOp B]
  exact (canonicalForm_isSymm B A c).eq u v

/-- A configuration $(\mathcal{A}, c)$ is well-distributed in a subspace $U \subseteq V$ with
respect to $B$ if $G_{\mathcal{A}, c}$ is proportional to $B$ on $U$. -/
def IsWellDistributedOn (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ)
    (U : Submodule ℂ V) : Prop :=
  ∃ μ : ℂ, ∀ u ∈ U, ∀ v ∈ U, canonicalForm B A c u v = μ * B u v

@[simp]
theorem isWellDistributedOn_iff (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ)
    (U : Submodule ℂ V) :
    IsWellDistributedOn B A c U ↔
      ∃ μ : ℂ, ∀ u ∈ U, ∀ v ∈ U, canonicalForm B A c u v = μ * B u v := by
  rfl

/-- A configuration $(\mathcal{A}, c)$ is well-distributed in $V$ if $G_{\mathcal{A}, c} = \mu B$
on all of $V$. -/
def IsWellDistributed (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) : Prop :=
  IsWellDistributedOn B A c ⊤

@[simp]
theorem isWellDistributed_iff (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) :
    IsWellDistributed B A c ↔ ∃ μ : ℂ, ∀ u v : V, canonicalForm B A c u v = μ * B u v := by
  simp [IsWellDistributed]

/-- A configuration $(\mathcal{A}, c)$ is a trigonometric $\vee$-system if $0 \notin \mathcal{A}$
and $\sum_{\beta \in \Gamma_\alpha^s} c_\beta G_{\mathcal{A}, c}(\alpha, \beta)
(\alpha \wedge \beta) = 0$ for all $\alpha \in \mathcal{A}$ and all $\alpha$-strings. -/
def IsTrigVSystem (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) : Prop :=
  (∀ α ∈ A, α ≠ 0) ∧
    ∀ α ∈ A, ∀ β ∈ A, ¬IsCollinear β α →
      ∑ γ ∈ alphaString A α β, c γ • canonicalForm B A c α γ • wedge2 α γ = 0

@[simp]
theorem isTrigVSystem_iff (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ) :
    IsTrigVSystem B A c ↔
      (∀ α ∈ A, α ≠ 0) ∧
        ∀ α ∈ A, ∀ β ∈ A, ¬IsCollinear β α →
          ∑ γ ∈ alphaString A α β, c γ • canonicalForm B A c α γ • wedge2 α γ = 0 := by
  rfl

/-- Dual vector $u^\vee \in V$ uniquely characterized (when $V$ is finite-dimensional and
$G_{\mathcal{A}, c}$ is non-degenerate) by $G_{\mathcal{A}, c}(u^\vee, x) = B(u, x)$ for all
$x \in V$. -/
def dualVec [FiniteDimensional ℂ V] (B : LinearMap.BilinForm ℂ V) (A : Finset V) (c : V → ℂ)
    (hG : (canonicalForm B A c).Nondegenerate) : V →ₗ[ℂ] V :=
  ((canonicalForm B A c).toDual hG).symm.toLinearMap.comp B

/-- Defining identity $G_{\mathcal{A}, c}(u^\vee, x) = B(u, x)$ for all $x \in V$. -/
theorem canonicalForm_dualVec_left [FiniteDimensional ℂ V] (B : LinearMap.BilinForm ℂ V)
    (A : Finset V) (c : V → ℂ) (hG : (canonicalForm B A c).Nondegenerate) (u x : V) :
    canonicalForm B A c (dualVec B A c hG u) x = B u x := by
  simp [dualVec]

/-- Dual bilinear form $\langle u, v \rangle = G_{\mathcal{A}, c}(u^\vee, v^\vee)$ induced by a
non-degenerate canonical form $G_{\mathcal{A}, c}$. -/
def dualBilinForm [FiniteDimensional ℂ V] (B : LinearMap.BilinForm ℂ V) (A : Finset V)
    (c : V → ℂ) (hG : (canonicalForm B A c).Nondegenerate) : LinearMap.BilinForm ℂ V :=
  (canonicalForm B A c).comp (dualVec B A c hG) (dualVec B A c hG)

@[simp]
theorem dualBilinForm_apply [FiniteDimensional ℂ V] (B : LinearMap.BilinForm ℂ V) (A : Finset V)
    (c : V → ℂ) (hG : (canonicalForm B A c).Nondegenerate) (u v : V) :
    dualBilinForm B A c hG u v =
      canonicalForm B A c (dualVec B A c hG u) (dualVec B A c hG v) := by
  rfl

/-- Unweighted canonical form $G_{\mathcal{A}}^r(x, y) = \sum_{\alpha \in \mathcal{A}} B(\alpha, x)
B(\alpha, y)$ of a rational $\vee$-system. -/
def rationalCanonicalForm (B : LinearMap.BilinForm ℂ V) (A : Finset V) :
    LinearMap.BilinForm ℂ V :=
  canonicalForm B A (fun _ ↦ 1)

@[simp]
theorem rationalCanonicalForm_apply (B : LinearMap.BilinForm ℂ V) (A : Finset V) (x y : V) :
    rationalCanonicalForm B A x y = ∑ α ∈ A, B α x * B α y := by
  simp [rationalCanonicalForm]

/-- A finite vector configuration $\mathcal{A} \subset V$ is a (rational) complex Euclidean
$\vee$-system with respect to $B$ if $G_{\mathcal{A}}^r$ is proportional to $B$ on $V$, and for
every $2$-dimensional subspace $\pi \subseteq V$ spanned by $\mathcal{A} \cap \pi$, either
$\mathcal{A} \cap \pi$ is reducible or $G_{\mathcal{A} \cap \pi}^r|_\pi$ is proportional to
$B|_\pi$. -/
def IsRationalComplexEuclideanVSystem (B : LinearMap.BilinForm ℂ V) (A : Finset V) : Prop :=
  IsWellDistributed B A (fun _ ↦ 1) ∧
    ∀ π : Submodule ℂ V, Module.finrank ℂ π = 2 →
      Submodule.span ℂ (subsystemOfSubspace A π : Set V) = π →
      IsReducibleSubsystem A (subsystemOfSubspace A π) ∨
        IsWellDistributedOn B (subsystemOfSubspace A π) (fun _ ↦ 1) π

@[simp]
theorem isRationalComplexEuclideanVSystem_iff (B : LinearMap.BilinForm ℂ V) (A : Finset V) :
    IsRationalComplexEuclideanVSystem B A ↔
      IsWellDistributed B A (fun _ ↦ 1) ∧
        ∀ π : Submodule ℂ V, Module.finrank ℂ π = 2 →
          Submodule.span ℂ (subsystemOfSubspace A π : Set V) = π →
          IsReducibleSubsystem A (subsystemOfSubspace A π) ∨
            IsWellDistributedOn B (subsystemOfSubspace A π) (fun _ ↦ 1) π := by
  rfl

end VSystems

end

end Papers.arxiv_2210_03111
