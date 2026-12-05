module

/- Source paper attribution (adapted work): Taras Radul, "Some remarks on characterization of
t-normed integrals on compacta", arXiv:2208.07152 (https://arxiv.org/abs/2208.07152).
Copyright © 2022 Taras Radul, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5 of
CC BY 4.0). Modified/adapted as an AI-generated Lean 4 formalization; no endorsement by the
author or arXiv is implied. -/

public import Papers.arxiv_2208_07152.HahnBanach
import Mathlib.Data.Fin.VecNotation

/-!
# Section 3 Counterexample on Three Points and Erratum Analysis (`arXiv:2208.07152`)

This module formalizes the finite three-point counterexample of Section 3 on `Fin 3`, answering in
the negative the question posed at the end of Section 2 (`main.tex`, Section 2 and Section 3):

- Generators `Papers.«arxiv-2208.07152».exPhi1`, `Papers.«arxiv-2208.07152».exPhi2`, and their join
  `Papers.«arxiv-2208.07152».exPhi3` on `Fin 3`, together with their comonotonicity
  `Papers.«arxiv-2208.07152».exPhi1_comonotone_exPhi2`.
- The generated $(\vee, \cdot)$-subspace `Papers.«arxiv-2208.07152».exSubspace` and well-defined
  monotone, $\vee$-homogeneous, and $\cdot$-homogeneous functional
  `Papers.«arxiv-2208.07152».exFunc`.
- Extension via `Papers.«arxiv-2208.07152».exists_inClassT1_extension_supMulSubspace` yielding a
  functional in $\mathcal{T}_1^\cdot(\mathrm{Fin}\ 3)$ that fails comonotone maxitivity
  (`Papers.«arxiv-2208.07152».exists_inClassT1_not_isComonotoneMaxitive_product_fin3`), lies outside
  $\mathcal{T}^\cdot(\mathrm{Fin}\ 3)$
  (`Papers.«arxiv-2208.07152».exists_inClassT1_not_inClassT_product_fin3`), and cannot be
  represented as a product t-normed integral with respect to any upper-semicontinuous capacity
  (`Papers.«arxiv-2208.07152».exists_inClassT1_not_tNormIntegral_product_fin3`).
- The source erratum witness `Papers.«arxiv-2208.07152».exPhi1Literal` and proof
  `Papers.«arxiv-2208.07152».section3_literal_phi1_two_eq_one_third_ill_defined` showing that the
  literal value $\varphi_1(2) = 1/3$ in `main.tex` collapses $\varphi_1 \vee \varphi_2 = \varphi_2$
  and renders $\mu(\varphi_1 \vee \varphi_2) = 1/2$ inconsistent with $\mu(\varphi_2) = 1/3$.
-/

public section

namespace Papers.arxiv_2208_07152

open Set TopologicalSpace unitInterval
open scoped Topology unitInterval

/-! ### Three-point generators and comonotonicity -/

section Generators

/-- First generator $\varphi_1 = (0, 1/2, 2/3)$ on `Fin 3`, whose join with $\varphi_2$ equals
$(1/3, 1/2, 1)$. -/
noncomputable def exPhi1 : C(Fin 3, I) :=
  ⟨![0, ⟨1 / 2, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩],
    continuous_of_discreteTopology⟩

/-- Second generator $\varphi_2 = (1/3, 1/3, 1)$ on `Fin 3`. -/
noncomputable def exPhi2 : C(Fin 3, I) :=
  ⟨![⟨1 / 3, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩, 1],
    continuous_of_discreteTopology⟩

/-- Join $\varphi_3 = \varphi_1 \vee \varphi_2 = (1/3, 1/2, 1)$ on `Fin 3`. -/
noncomputable def exPhi3 : C(Fin 3, I) := exPhi1 ⊔ exPhi2

lemma exPhi3_def : exPhi3 = exPhi1 ⊔ exPhi2 := by dsimp [exPhi3]

@[simp, grind =] lemma coe_exPhi1_zero : (exPhi1 0 : ℝ) = 0 := by simp [exPhi1]
@[simp, grind =] lemma coe_exPhi1_one : (exPhi1 1 : ℝ) = 1 / 2 := by simp [exPhi1]
@[simp, grind =] lemma coe_exPhi1_two : (exPhi1 2 : ℝ) = 2 / 3 := by simp [exPhi1]
@[simp, grind =] lemma coe_exPhi2_zero : (exPhi2 0 : ℝ) = 1 / 3 := by simp [exPhi2]
@[simp, grind =] lemma coe_exPhi2_one : (exPhi2 1 : ℝ) = 1 / 3 := by simp [exPhi2]
@[simp, grind =] lemma coe_exPhi2_two : (exPhi2 2 : ℝ) = 1 := by simp [exPhi2]
@[simp, grind =] lemma coe_exPhi3_zero : (exPhi3 0 : ℝ) = 1 / 3 := by
  change max (exPhi1 0 : ℝ) (exPhi2 0 : ℝ) = 1 / 3; norm_num [exPhi1, exPhi2]
@[simp, grind =] lemma coe_exPhi3_one : (exPhi3 1 : ℝ) = 1 / 2 := by
  change max (exPhi1 1 : ℝ) (exPhi2 1 : ℝ) = 1 / 2; norm_num [exPhi1, exPhi2]
@[simp, grind =] lemma coe_exPhi3_two : (exPhi3 2 : ℝ) = 1 := by
  change max (exPhi1 2 : ℝ) (exPhi2 2 : ℝ) = 1; norm_num [exPhi1, exPhi2]

/-- Explicit coordinate tuple for `exPhi3 = ![1/3, 1/2, 1]`. -/
lemma exPhi3_eq :
    (exPhi3 : Fin 3 → I) =
      ![⟨1 / 3, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩, 1] := by
  ext i; fin_cases i <;> simp

/-- The generators `exPhi1` and `exPhi2` on `Fin 3` are comonotone. -/
lemma exPhi1_comonotone_exPhi2 : Comonotone exPhi1 exPhi2 := by
  rw [comonotone_iff]
  intro x₁ x₂
  fin_cases x₁ <;> fin_cases x₂ <;> norm_num

end Generators

/-! ### Generated $(\vee, \cdot)$-subspace and monotone homogeneous functional -/

section SubspaceAndFunctional

/-- Indexed family `![exPhi1, exPhi2, exPhi3]` of the three generators on `Fin 3`. -/
noncomputable def exGen : Fin 3 → C(Fin 3, I) := ![exPhi1, exPhi2, exPhi3]

/-- Weight family `![1/3, 1/3, 1/2]` assigned to the three generators of `exSubspace`. -/
noncomputable def exWeight : Fin 3 → I :=
  ![⟨1 / 3, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩,
    ⟨1 / 2, by norm_num, by norm_num⟩]

@[simp, grind =] lemma exGen_zero : exGen 0 = exPhi1 := by simp [exGen]
@[simp, grind =] lemma exGen_one : exGen 1 = exPhi2 := by simp [exGen]
@[simp, grind =] lemma exGen_two : exGen 2 = exPhi3 := by simp [exGen]
@[simp, grind =] lemma coe_exWeight_zero : (exWeight 0 : ℝ) = 1 / 3 := by simp [exWeight]
@[simp, grind =] lemma coe_exWeight_one : (exWeight 1 : ℝ) = 1 / 3 := by simp [exWeight]
@[simp, grind =] lemma coe_exWeight_two : (exWeight 2 : ℝ) = 1 / 2 := by simp [exWeight]

/-- The $(\vee, \cdot)$-subspace $H = H_1 \cup H_2 \cup H_3 \subseteq C(\mathrm{Fin}\ 3, I)$
generated by `exPhi1`, `exPhi2`, and `exPhi3`. -/
noncomputable def exSubspace : SupMulSubspace (Fin 3) where
  carrier := {f : C(Fin 3, I) | ∃ i : Fin 3, ∃ d c : I,
    f = ContinuousMap.const (Fin 3) d ⊔ constMul c (exGen i)}
  const_mem' c := ⟨0, c, 0, by rw [constMul_zero, sup_eq_left.mpr (fun _ ↦ nonneg')]⟩
  const_sup_mem' c₀ _ hψ := by
    rcases hψ with ⟨i, d, c, rfl⟩
    exact ⟨i, c₀ ⊔ d, c, by rw [← sup_assoc, const_sup_const]⟩
  constMul_mem' c₀ _ hψ := by
    rcases hψ with ⟨i, d, c, rfl⟩
    exact ⟨i, c₀ * d, c₀ * c, by rw [constMul_sup, constMul_const, constMul_assoc]⟩

/-- Membership characterization of `exSubspace` as $H_1 \cup H_2 \cup H_3$. -/
lemma mem_exSubspace_iff {f : C(Fin 3, I)} :
    f ∈ exSubspace ↔
      (∃ d c : I, f = ContinuousMap.const (Fin 3) d ⊔ constMul c exPhi1) ∨
      (∃ d c : I, f = ContinuousMap.const (Fin 3) d ⊔ constMul c exPhi2) ∨
      (∃ d c : I, f = ContinuousMap.const (Fin 3) d ⊔ constMul c exPhi3) := by
  constructor
  · rintro ⟨i, d, c, rfl⟩
    fin_cases i
    · exact Or.inl ⟨d, c, rfl⟩
    · exact Or.inr (Or.inl ⟨d, c, rfl⟩)
    · exact Or.inr (Or.inr ⟨d, c, rfl⟩)
  · rintro (⟨d, c, rfl⟩ | ⟨d, c, rfl⟩ | ⟨d, c, rfl⟩)
    · exact ⟨0, d, c, rfl⟩
    · exact ⟨1, d, c, rfl⟩
    · exact ⟨2, d, c, rfl⟩

@[simp] lemma exPhi1_mem_exSubspace : exPhi1 ∈ exSubspace :=
  ⟨0, 0, 1, by rw [exGen_zero, constMul_one, const_zero_sup]⟩
@[simp] lemma exPhi2_mem_exSubspace : exPhi2 ∈ exSubspace :=
  ⟨1, 0, 1, by rw [exGen_one, constMul_one, const_zero_sup]⟩
@[simp] lemma exPhi3_mem_exSubspace : exPhi3 ∈ exSubspace :=
  ⟨2, 0, 1, by rw [exGen_two, constMul_one, const_zero_sup]⟩

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by fin_cases i <;> [exact h0; exact h1; exact h2]

private lemma exWeight_mono_of_le {i j : Fin 3} {d₁ c₁ d₂ c₂ : I}
    (hle : ContinuousMap.const (Fin 3) d₁ ⊔ constMul c₁ (exGen i) ≤
      ContinuousMap.const (Fin 3) d₂ ⊔ constMul c₂ (exGen j)) :
    d₁ ⊔ (c₁ * exWeight i) ≤ d₂ ⊔ (c₂ * exWeight j) := by
  have hd₁ : 0 ≤ (d₁ : ℝ) := nonneg d₁
  have hd₂ : 0 ≤ (d₂ : ℝ) := nonneg d₂
  have hc₁ : 0 ≤ (c₁ : ℝ) := nonneg c₁
  rw [← Subtype.coe_le_coe]
  induction i using fin3_cases <;> induction j using fin3_cases
  · have h0 : max (d₁ : ℝ) (c₁ * (exGen 0 0 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 0 0 : ℝ)) := hle 0
    have h2 : max (d₁ : ℝ) (c₁ * (exGen 0 2 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 0 2 : ℝ)) := hle 2
    simp only [exGen_zero, coe_exPhi1_zero, mul_zero, max_eq_left hd₁, max_eq_left hd₂] at h0
    rw [exGen_zero, coe_exPhi1_two] at h2
    change max (d₁ : ℝ) (c₁ * (exWeight 0 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exWeight 0 : ℝ))
    rw [coe_exWeight_zero]
    rcases le_or_gt (c₁ : ℝ) (c₂ : ℝ) with hc | hc
    · exact max_le (h0.trans (le_max_left _ _)) (le_max_of_le_right (by linarith))
    · have h2' : (c₁ : ℝ) * (2 / 3) ≤ max (d₂ : ℝ) (c₂ * (2 / 3)) :=
        (le_max_right _ _).trans h2
      have hc₁d₂ : (c₁ : ℝ) * (2 / 3) ≤ d₂ := (le_max_iff.mp h2').resolve_right (by linarith)
      exact max_le (h0.trans (le_max_left _ _)) (le_max_of_le_left (by linarith))
  · have h1 : max (d₁ : ℝ) (c₁ * (exGen 0 1 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 1 1 : ℝ)) := hle 1
    simp only [exGen_zero, exGen_one, coe_exPhi1_one, coe_exPhi2_one] at h1
    change max (d₁ : ℝ) (c₁ * (exWeight 0 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exWeight 1 : ℝ))
    rw [coe_exWeight_zero, coe_exWeight_one]
    exact (max_le_max le_rfl (by linarith)).trans h1
  · have h1 : max (d₁ : ℝ) (c₁ * (exGen 0 1 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 2 1 : ℝ)) := hle 1
    simp only [exGen_zero, exGen_two, coe_exPhi1_one, coe_exPhi3_one] at h1
    change max (d₁ : ℝ) (c₁ * (exWeight 0 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exWeight 2 : ℝ))
    rw [coe_exWeight_zero, coe_exWeight_two]
    exact (max_le_max le_rfl (by linarith)).trans h1
  · have h0 : max (d₁ : ℝ) (c₁ * (exGen 1 0 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 0 0 : ℝ)) := hle 0
    simp only [exGen_one, exGen_zero, coe_exPhi2_zero, coe_exPhi1_zero, mul_zero,
      max_eq_left hd₂] at h0
    change max (d₁ : ℝ) (c₁ * (exWeight 1 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exWeight 0 : ℝ))
    rw [coe_exWeight_one, coe_exWeight_zero]
    exact h0.trans (le_max_left _ _)
  · exact hle 1
  · have h1 : max (d₁ : ℝ) (c₁ * (exGen 1 1 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 2 1 : ℝ)) := hle 1
    simpa [exGen_one, exGen_two, coe_exPhi2_one, coe_exPhi3_one,
      coe_exWeight_one, coe_exWeight_two] using h1
  · have h0 : max (d₁ : ℝ) (c₁ * (exGen 2 0 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 0 0 : ℝ)) := hle 0
    have h2 : max (d₁ : ℝ) (c₁ * (exGen 2 2 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 0 2 : ℝ)) := hle 2
    simp only [exGen_two, exGen_zero, coe_exPhi3_zero, coe_exPhi1_zero, mul_zero,
      max_eq_left hd₂] at h0
    simp only [exGen_two, exGen_zero, coe_exPhi3_two, coe_exPhi1_two, mul_one] at h2
    change max (d₁ : ℝ) (c₁ * (exWeight 2 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exWeight 0 : ℝ))
    rw [coe_exWeight_two, coe_exWeight_zero]
    have hd₁d₂ : (d₁ : ℝ) ≤ d₂ := (le_max_left _ _).trans h0
    have hc₁_cases : (c₁ : ℝ) * (1 / 2) ≤ max (d₂ : ℝ) (c₂ * (1 / 3)) := by
      rcases le_or_gt ((c₁ : ℝ) * (1 / 2)) d₂ with hle_d₂ | hgt_d₂
      · exact le_max_of_le_left hle_d₂
      · have hd₂c₁ : (d₂ : ℝ) < c₁ := by linarith
        have h2' : (c₁ : ℝ) ≤ max (d₂ : ℝ) (c₂ * (2 / 3)) := (le_max_right _ _).trans h2
        have hc₁c₂ : (c₁ : ℝ) ≤ c₂ * (2 / 3) := (le_max_iff.mp h2').resolve_left hd₂c₁.not_ge
        exact le_max_of_le_right (by linarith)
    exact max_le (hd₁d₂.trans (le_max_left _ _)) hc₁_cases
  · have h1 : max (d₁ : ℝ) (c₁ * (exGen 2 1 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 1 1 : ℝ)) := hle 1
    simpa [exGen_two, exGen_one, coe_exPhi3_one, coe_exPhi2_one,
      coe_exWeight_two, coe_exWeight_one] using h1
  · have h1 : max (d₁ : ℝ) (c₁ * (exGen 2 1 : ℝ)) ≤ max (d₂ : ℝ) (c₂ * (exGen 2 1 : ℝ)) := hle 1
    simpa [exGen_two, coe_exPhi3_one, coe_exWeight_two] using h1

/-- The monotone $(\vee, \cdot)$-homogeneous functional $\mu : H \to [0, 1]$ defined by
$\mu(d_X \vee (c_X \cdot \varphi_i)) = d \vee (c \cdot m_i)$ with weights
$(m_1, m_2, m_3) = (1/3, 1/3, 1/2)$. -/
noncomputable def exFunc (f : exSubspace) : I :=
  f.2.choose_spec.choose ⊔ (f.2.choose_spec.choose_spec.choose * exWeight f.2.choose)

/-- Exact evaluation formula for `exFunc` on any generator representation
$d_X \vee (c_X \cdot \varphi_i) \in \mathrm{exSubspace}$. -/
lemma exFunc_spec (f : exSubspace) {i : Fin 3} {d c : I}
    (hf : (f : C(Fin 3, I)) = ContinuousMap.const (Fin 3) d ⊔ constMul c (exGen i)) :
    exFunc f = d ⊔ (c * exWeight i) := by
  dsimp only [exFunc]
  have hrep := f.2.choose_spec.choose_spec.choose_spec
  have heq : ContinuousMap.const (Fin 3) f.2.choose_spec.choose ⊔
      constMul f.2.choose_spec.choose_spec.choose (exGen f.2.choose) =
      ContinuousMap.const (Fin 3) d ⊔ constMul c (exGen i) :=
    hrep.symm.trans hf
  exact le_antisymm (exWeight_mono_of_le heq.le) (exWeight_mono_of_le heq.symm.le)

@[simp] lemma exFunc_exPhi1 : (exFunc ⟨exPhi1, exPhi1_mem_exSubspace⟩ : ℝ) = 1 / 3 := by
  have h : exPhi1 = ContinuousMap.const (Fin 3) 0 ⊔ constMul 1 (exGen 0) := by
    rw [exGen_zero, constMul_one, const_zero_sup]
  rw [exFunc_spec ⟨exPhi1, exPhi1_mem_exSubspace⟩ h]
  change max (0 : ℝ) (1 * (1 / 3)) = 1 / 3; norm_num

@[simp] lemma exFunc_exPhi2 : (exFunc ⟨exPhi2, exPhi2_mem_exSubspace⟩ : ℝ) = 1 / 3 := by
  have h : exPhi2 = ContinuousMap.const (Fin 3) 0 ⊔ constMul 1 (exGen 1) := by
    rw [exGen_one, constMul_one, const_zero_sup]
  rw [exFunc_spec ⟨exPhi2, exPhi2_mem_exSubspace⟩ h]
  change max (0 : ℝ) (1 * (1 / 3)) = 1 / 3; norm_num

@[simp] lemma exFunc_exPhi3 : (exFunc ⟨exPhi3, exPhi3_mem_exSubspace⟩ : ℝ) = 1 / 2 := by
  have h : exPhi3 = ContinuousMap.const (Fin 3) 0 ⊔ constMul 1 (exGen 2) := by
    rw [exGen_two, constMul_one, const_zero_sup]
  rw [exFunc_spec ⟨exPhi3, exPhi3_mem_exSubspace⟩ h]
  change max (0 : ℝ) (1 * (1 / 2)) = 1 / 2; norm_num

/-- Monotonicity of `exFunc` on `exSubspace`. -/
lemma exFunc_mono : ∀ ⦃f g : exSubspace⦄, (f : C(Fin 3, I)) ≤ g → exFunc f ≤ exFunc g := by
  intro f g hle
  rcases f.2 with ⟨i, d₁, c₁, hf⟩
  rcases g.2 with ⟨j, d₂, c₂, hg⟩
  rw [exFunc_spec f hf, exFunc_spec g hg]
  exact exWeight_mono_of_le (hf ▸ hg ▸ hle)

/-- Product homogeneity of `exFunc` on `exSubspace`. -/
lemma exFunc_constMul (c₀ : I) (f : exSubspace) :
    exFunc ⟨constMul c₀ (f : C(Fin 3, I)), exSubspace.constMul_mem c₀ f.2⟩ = c₀ * exFunc f := by
  rcases f.2 with ⟨i, d, c, hf⟩
  let f' : exSubspace := ⟨constMul c₀ (f : C(Fin 3, I)), exSubspace.constMul_mem c₀ f.2⟩
  have hf' : (f' : C(Fin 3, I)) =
      ContinuousMap.const (Fin 3) (c₀ * d) ⊔ constMul (c₀ * c) (exGen i) := by
    change constMul c₀ (f : C(Fin 3, I)) = _
    rw [hf, constMul_sup, constMul_const, constMul_assoc]
  rw [exFunc_spec f' hf', exFunc_spec f hf]
  apply Subtype.ext
  change max ((c₀ : ℝ) * d) ((c₀ * c) * exWeight i) = c₀ * max (d : ℝ) (c * exWeight i)
  rw [mul_max_of_nonneg _ _ (nonneg c₀), mul_assoc]

/-- Join homogeneity of `exFunc` on `exSubspace`. -/
lemma exFunc_const_sup (c₀ : I) (f : exSubspace) :
    exFunc ⟨ContinuousMap.const (Fin 3) c₀ ⊔ f, exSubspace.const_sup_mem c₀ f.2⟩ =
      c₀ ⊔ exFunc f := by
  rcases f.2 with ⟨i, d, c, hf⟩
  let f' : exSubspace :=
    ⟨ContinuousMap.const (Fin 3) c₀ ⊔ f, exSubspace.const_sup_mem c₀ f.2⟩
  have hf' : (f' : C(Fin 3, I)) =
      ContinuousMap.const (Fin 3) (c₀ ⊔ d) ⊔ constMul c (exGen i) := by
    change ContinuousMap.const (Fin 3) c₀ ⊔ f = _
    rw [hf, ← sup_assoc, const_sup_const]
  rw [exFunc_spec f' hf', exFunc_spec f hf, sup_assoc]

end SubspaceAndFunctional

/-! ### Main Section 3 non-representability results -/

section NonRepresentability

/-- There exists a functional $\mu_1 \in \mathcal{T}_1^\cdot(\mathrm{Fin}\ 3)$ that fails to be
comonotonically maxitive. -/
theorem exists_inClassT1_not_isComonotoneMaxitive_product_fin3 :
    ∃ μ₁ : C(Fin 3, I) → I,
      InClassT1 TNorm.product TNorm.continuous_product μ₁ ∧ ¬ IsComonotoneMaxitive μ₁ := by
  obtain ⟨μ₁, hT1, hext⟩ := exists_inClassT1_extension_supMulSubspace exSubspace exFunc
    exFunc_mono exFunc_constMul exFunc_const_sup
  refine ⟨μ₁, hT1, fun hcm ↦ ?_⟩
  have hsup := hcm exPhi1_comonotone_exPhi2
  rw [← exPhi3_def, hext ⟨exPhi3, exPhi3_mem_exSubspace⟩,
    hext ⟨exPhi1, exPhi1_mem_exSubspace⟩, hext ⟨exPhi2, exPhi2_mem_exSubspace⟩] at hsup
  have hval := congrArg Subtype.val hsup
  change (exFunc ⟨exPhi3, exPhi3_mem_exSubspace⟩ : ℝ) =
    max (exFunc ⟨exPhi1, exPhi1_mem_exSubspace⟩ : ℝ)
      (exFunc ⟨exPhi2, exPhi2_mem_exSubspace⟩ : ℝ) at hval
  simp only [exFunc_exPhi3, exFunc_exPhi1, exFunc_exPhi2] at hval
  norm_num at hval

/-- The class $\mathcal{T}_1^\cdot(\mathrm{Fin}\ 3)$ is strictly larger than
$\mathcal{T}^\cdot(\mathrm{Fin}\ 3)$: there exists a monotone, $\vee$-homogeneous, and
$\cdot$-homogeneous functional on $C(\mathrm{Fin}\ 3, I)$ outside $\mathcal{T}^\cdot$. -/
theorem exists_inClassT1_not_inClassT_product_fin3 :
    ∃ μ₁ : C(Fin 3, I) → I,
      InClassT1 TNorm.product TNorm.continuous_product μ₁ ∧
      ¬ InClassT TNorm.product TNorm.continuous_product μ₁ := by
  obtain ⟨μ₁, hT1, hncm⟩ := exists_inClassT1_not_isComonotoneMaxitive_product_fin3
  exact ⟨μ₁, hT1, fun hT ↦ hncm hT.2.2.1⟩

/-- Negative answer on `Fin 3` to the Section 2 question: there exists a functional
$\mu_1 \in \mathcal{T}_1^\cdot(\mathrm{Fin}\ 3)$ that is not the product t-normed integral with
respect to any upper-semicontinuous capacity on `Fin 3`. -/
theorem exists_inClassT1_not_tNormIntegral_product_fin3 :
    ∃ μ₁ : C(Fin 3, I) → I,
      InClassT1 TNorm.product TNorm.continuous_product μ₁ ∧
      ¬ ∃ ν : USCCapacity (Fin 3),
        ∀ φ : C(Fin 3, I), μ₁ φ = tNormIntegral TNorm.product ν φ := by
  obtain ⟨μ₁, hT1, hnT⟩ := exists_inClassT1_not_inClassT_product_fin3
  refine ⟨μ₁, hT1, fun ⟨ν, hν⟩ ↦ hnT ?_⟩
  have heq : μ₁ = tNormIntegral TNorm.product ν := funext hν
  rw [heq]
  exact tNormIntegral_inClassT TNorm.product TNorm.continuous_product ν

end NonRepresentability

/-! ### Source erratum counterexample for literal $\varphi_1(2) = 1/3$ -/

section ErratumCounterexample

/-- Literal generator $\varphi_1$ with values $(0, 1/3, 2/3)$ on `Fin 3`. -/
noncomputable def exPhi1Literal : C(Fin 3, I) :=
  ⟨![0, ⟨1 / 3, by norm_num, by norm_num⟩, ⟨2 / 3, by norm_num, by norm_num⟩],
    continuous_of_discreteTopology⟩

@[simp, grind =] lemma coe_exPhi1Literal_zero : (exPhi1Literal 0 : ℝ) = 0 := by simp [exPhi1Literal]
@[simp, grind =] lemma coe_exPhi1Literal_one : (exPhi1Literal 1 : ℝ) = 1 / 3 := by
  simp [exPhi1Literal]
@[simp, grind =] lemma coe_exPhi1Literal_two : (exPhi1Literal 2 : ℝ) = 2 / 3 := by
  simp [exPhi1Literal]

/-- Under the literal value $\varphi_1(1) = 1/3$, the join $\varphi_1 \vee \varphi_2$ collapses
to $\varphi_2$. -/
@[simp]
lemma exPhi1Literal_sup_exPhi2 : exPhi1Literal ⊔ exPhi2 = exPhi2 := by
  ext i
  fin_cases i
  · change max (exPhi1Literal 0 : ℝ) (exPhi2 0 : ℝ) = exPhi2 0; norm_num
  · change max (exPhi1Literal 1 : ℝ) (exPhi2 1 : ℝ) = exPhi2 1; norm_num
  · change max (exPhi1Literal 2 : ℝ) (exPhi2 2 : ℝ) = exPhi2 2; norm_num

/-- At index `1`, the literal join `exPhi1Literal ⊔ exPhi2` evaluates to $1/3$. -/
lemma coe_exPhi1Literal_sup_exPhi2_one : ((exPhi1Literal ⊔ exPhi2) 1 : ℝ) = 1 / 3 := by
  rw [exPhi1Literal_sup_exPhi2, coe_exPhi2_one]

/-- At index `1`, the literal join `exPhi1Literal ⊔ exPhi2` does not equal $1/2$. -/
lemma exPhi1Literal_sup_exPhi2_one_ne_half : ((exPhi1Literal ⊔ exPhi2) 1 : ℝ) ≠ 1 / 2 := by
  rw [coe_exPhi1Literal_sup_exPhi2_one]; norm_num

/-- Because `exPhi1Literal ⊔ exPhi2 = exPhi2`, no functional $\mu : C(\mathrm{Fin}\ 3, I) \to I$
can simultaneously satisfy $\mu(\varphi_2) = 1/3$ and $\mu(\varphi_1 \vee \varphi_2) = 1/2$. -/
theorem section3_literal_phi1_two_eq_one_third_ill_defined :
    ¬ ∃ μ : C(Fin 3, I) → I,
      (μ exPhi2 : ℝ) = 1 / 3 ∧ (μ (exPhi1Literal ⊔ exPhi2) : ℝ) = 1 / 2 := by
  rintro ⟨μ, h2, hsup⟩
  rw [exPhi1Literal_sup_exPhi2, h2] at hsup
  norm_num at hsup

end ErratumCounterexample

end Papers.arxiv_2208_07152
