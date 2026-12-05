module

/- Source paper attribution (adapted work): Taras Radul, "Some remarks on characterization of
t-normed integrals on compacta", arXiv:2208.07152 (https://arxiv.org/abs/2208.07152).
Copyright © 2022 Taras Radul, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5 of
CC BY 4.0). Modified/adapted as an AI-generated Lean 4 formalization; no endorsement by the
author or arXiv is implied. -/

public import Papers.arxiv_2208_07152.Defs
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Capacities, Comonotone Functions, and t-Normed Integrals on Compacta

Foundational API on top of `Papers.«arxiv-2208.07152».Defs` for t-norm distributivity
(`tNorm_sup_right`, `tNorm_sup_left`, `tNorm_exists_eq_of_le_left`,
`tNorm_exists_eq_of_le_right`), `tNormConstMul`, `levelSet`, `FunComonotone`, `Comonotone`,
`diracUSCCapacity`, `possibilityUSCCapacity`, `Papers.«arxiv-2208.07152».tNormIntegral`,
`Papers.«arxiv-2208.07152».sugenoIntegral`, functional classes (`InClassT`, `InClassT1`,
`InClassB`), and comonotone ramp interpolation
`Papers.«arxiv-2208.07152».exists_comonotone_of_lt_lt_one` (`\label{Comon}`).
-/

public section

namespace Papers.arxiv_2208_07152

open Set TopologicalSpace unitInterval
open scoped Topology unitInterval

/-! ### Triangular norm distributivity and minimum preimages -/

section TNormHelpers

/-- Right join-distributivity of any t-norm: $(t \vee s) \ast l = (t \ast l) \vee (s \ast l)$. -/
lemma tNorm_sup_right (T : TNorm) (t s l : I) : T (t ⊔ s) l = T t l ⊔ T s l :=
  (T.mono_left l).map_sup t s

/-- Left join-distributivity of any t-norm: $l \ast (t \vee s) = (l \ast t) \vee (l \ast s)$. -/
lemma tNorm_sup_left (T : TNorm) (l t s : I) : T l (t ⊔ s) = T l t ⊔ T l s :=
  (T.mono_right l).map_sup t s

/-- For a continuous t-norm $T$ and $t \le c$ in $[0, 1]$, there exists a least $s \in [0, 1]$
such that $T(c, s) = t$. -/
lemma tNorm_exists_eq_of_le_left (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    {c t : I} (ht : t ≤ c) : ∃ s : I, T c s = t ∧ ∀ y : I, t ≤ T c y → s ≤ y := by
  have hk : Continuous (fun y : I ↦ T c y) := hT.comp (continuous_const.prodMk continuous_id)
  let A : Set I := (fun y : I ↦ T c y) ⁻¹' Ici t
  have hs₀_mem : sInf A ∈ A :=
    (isClosed_Ici.preimage hk).csInf_mem ⟨1, by simp [ht]⟩ (OrderBot.bddBelow A)
  have hs₀_le : ∀ y : I, t ≤ T c y → sInf A ≤ y := fun y hy ↦ csInf_le (OrderBot.bddBelow A) hy
  obtain ⟨s₁, hs₁_Icc, hs₁_eq⟩ :=
    intermediate_value_Icc (nonneg' (t := sInf A)) hk.continuousOn ⟨by simp, hs₀_mem⟩
  exact ⟨sInf A, le_antisymm hs₁_Icc.2 (hs₀_le s₁ hs₁_eq.symm.le) ▸ hs₁_eq, hs₀_le⟩

/-- For a continuous t-norm $T$ and $t \le c$ in $[0, 1]$, there exists a least $s \in [0, 1]$
such that $T(s, c) = t$. -/
lemma tNorm_exists_eq_of_le_right (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    {c t : I} (ht : t ≤ c) : ∃ s : I, T s c = t ∧ ∀ y : I, t ≤ T y c → s ≤ y := by
  obtain ⟨s, hs, hmin⟩ := tNorm_exists_eq_of_le_left T hT ht
  exact ⟨s, by rw [T.comm, hs], fun y hy ↦ hmin y (by rwa [T.comm])⟩

end TNormHelpers

/-! ### Pointwise t-norm scalar action and closed superlevel sets on `C(X, I)` -/

section ActionsAPI

variable {X : Type*} [TopologicalSpace X]

@[simp, grind =] lemma tNormConstMul_one_left (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (φ : C(X, I)) :
    tNormConstMul T hT 1 φ = φ := by ext x; simp
@[simp, grind =] lemma tNormConstMul_zero_left (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (φ : C(X, I)) :
    tNormConstMul T hT 0 φ = ContinuousMap.const X 0 := by ext x; simp
@[simp, grind =] lemma tNormConstMul_const (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (c d : I) :
    tNormConstMul T hT c (ContinuousMap.const X d) = ContinuousMap.const X (T c d) := by ext x; simp
@[simp, grind =] lemma tNormConstMul_one_right (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (c : I) :
    tNormConstMul T hT c (1 : C(X, I)) = ContinuousMap.const X c := by ext x; simp
@[simp, grind =] lemma tNormConstMul_sup (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (c : I) (φ ψ : C(X, I)) :
    tNormConstMul T hT c (φ ⊔ ψ) = tNormConstMul T hT c φ ⊔ tNormConstMul T hT c ψ := by
  ext x; simp [tNorm_sup_left]
lemma tNormConstMul_assoc (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2) (c d : I)
    (φ : C(X, I)) : tNormConstMul T hT c (tNormConstMul T hT d φ) =
      tNormConstMul T hT (T c d) φ := by ext x; simp [T.assoc]
lemma tNormConstMul_mono_left (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    {c₁ c₂ : I} (hc : c₁ ≤ c₂) (φ : C(X, I)) :
    tNormConstMul T hT c₁ φ ≤ tNormConstMul T hT c₂ φ := fun _ ↦ T.mono hc le_rfl
lemma tNormConstMul_mono_right (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2) (c : I)
    {φ ψ : C(X, I)} (hφψ : φ ≤ ψ) :
    tNormConstMul T hT c φ ≤ tNormConstMul T hT c ψ := fun x ↦ T.mono le_rfl (hφψ x)
@[simp, grind =] lemma levelSet_zero (φ : C(X, I)) : levelSet φ 0 = ⊤ := by ext x; simp

/-- Superlevel sets $\varphi_t$ are antitone in the threshold $t \in [0, 1]$. -/
lemma levelSet_antitone (φ : C(X, I)) : Antitone (levelSet φ) := fun _ _ hst _ hx ↦ hst.trans hx

/-- Superlevel sets $\varphi_t$ are monotone in the function $\varphi \in C(X, I)$. -/
lemma levelSet_mono_fun {φ ψ : C(X, I)} (h : φ ≤ ψ) (t : I) : levelSet φ t ≤ levelSet ψ t :=
  fun x hx ↦ le_trans hx (h x)

@[simp] lemma levelSet_const_of_le {c t : I} (h : t ≤ c) :
    levelSet (ContinuousMap.const X c) t = ⊤ := by ext x; simp [h]
@[simp] lemma levelSet_const_of_gt {c t : I} (h : c < t) :
    levelSet (ContinuousMap.const X c) t = ⊥ := by ext x; simp [h.not_ge]
@[simp, grind =] lemma levelSet_one (t : I) : levelSet (1 : C(X, I)) t = ⊤ := by
  ext x; simp [le_one']
@[simp, grind =] lemma levelSet_sup (φ ψ : C(X, I)) (t : I) :
    levelSet (φ ⊔ ψ) t = levelSet φ t ⊔ levelSet ψ t := by ext x; simp [le_sup_iff]

end ActionsAPI

/-! ### Comonotone functions -/

namespace FunComonotone

variable {X : Type*} {φ ψ χ : X → I}

@[symm] lemma symm (h : FunComonotone φ ψ) : FunComonotone ψ φ :=
  fun x₁ x₂ ↦ by rw [mul_comm]; exact h x₁ x₂
@[simp] lemma refl (φ : X → I) : FunComonotone φ φ :=
  fun x₁ x₂ ↦ mul_self_nonneg ((φ x₁ : ℝ) - φ x₂)
@[simp] lemma const_left (c : I) (ψ : X → I) : FunComonotone (fun _ ↦ c) ψ := fun _ _ ↦ by simp
@[simp] lemma const_right (φ : X → I) (c : I) : FunComonotone φ (fun _ ↦ c) := fun _ _ ↦ by simp
lemma le_of_lt (h : FunComonotone φ ψ) {x₁ x₂ : X} (hlt : φ x₁ < φ x₂) : ψ x₁ ≤ ψ x₂ := by
  by_contra! hgt
  have h1 : (φ x₁ : ℝ) - φ x₂ < 0 := sub_neg.mpr hlt
  have h2 : 0 < (ψ x₁ : ℝ) - ψ x₂ := sub_pos.mpr hgt
  exact (mul_neg_of_neg_of_pos h1 h2).not_ge (h x₁ x₂)
lemma iff_lt_imp_le : FunComonotone φ ψ ↔ ∀ x₁ x₂ : X, φ x₁ < φ x₂ → ψ x₁ ≤ ψ x₂ := by
  refine ⟨fun h _ _ ↦ h.le_of_lt, fun h x₁ x₂ ↦ ?_⟩
  rcases lt_trichotomy (φ x₁) (φ x₂) with hlt | heq | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr (h x₁ x₂ hlt))
  · simp [heq]
  · exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr (h x₂ x₁ hgt))
lemma comp_monotone_left (h : FunComonotone φ ψ) {g : I → I} (hg : Monotone g) :
    FunComonotone (g ∘ φ) ψ := by
  intro x₁ x₂; rcases lt_trichotomy (φ x₁) (φ x₂) with hlt | heq | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hg hlt.le)) (sub_nonpos.mpr (h.le_of_lt hlt))
  · simp [Function.comp_apply, heq]
  · exact mul_nonneg (sub_nonneg.mpr (hg hgt.le)) (sub_nonneg.mpr (h.le_of_lt hgt))
lemma comp_monotone_right (h : FunComonotone φ ψ) {g : I → I} (hg : Monotone g) :
    FunComonotone φ (g ∘ ψ) := (h.symm.comp_monotone_left hg).symm

/-- For any monotone map $g : I \to I$, $g \circ \varphi$ is comonotone with $\varphi$. -/
lemma comp_monotone (φ : X → I) {g : I → I} (hg : Monotone g) : FunComonotone (g ∘ φ) φ :=
  (refl φ).comp_monotone_left hg

lemma sup_left (hφ : FunComonotone φ χ) (hψ : FunComonotone ψ χ) : FunComonotone (φ ⊔ ψ) χ := by
  rw [iff_lt_imp_le]; intro x₁ x₂ hlt; simp only [Pi.sup_apply] at hlt
  rcases le_total (φ x₂) (ψ x₂) with hle | hle
  · rw [sup_eq_right.mpr hle] at hlt; exact hψ.le_of_lt (le_sup_right.trans_lt hlt)
  · rw [sup_eq_left.mpr hle] at hlt; exact hφ.le_of_lt (le_sup_left.trans_lt hlt)
lemma sup_right (hψ : FunComonotone φ ψ) (hχ : FunComonotone φ χ) : FunComonotone φ (ψ ⊔ χ) :=
  (sup_left hψ.symm hχ.symm).symm

end FunComonotone

namespace Comonotone

variable {X : Type*} [TopologicalSpace X] {φ ψ χ : C(X, I)}

@[symm] lemma symm (h : Comonotone φ ψ) : Comonotone ψ φ := FunComonotone.symm h
@[simp] lemma refl (φ : C(X, I)) : Comonotone φ φ := FunComonotone.refl φ
@[simp] lemma const_left (c : I) (ψ : C(X, I)) : Comonotone (ContinuousMap.const X c) ψ :=
  FunComonotone.const_left c ψ
@[simp] lemma const_right (φ : C(X, I)) (c : I) : Comonotone φ (ContinuousMap.const X c) :=
  FunComonotone.const_right φ c
@[simp] lemma one_left (ψ : C(X, I)) : Comonotone (1 : C(X, I)) ψ := const_left 1 ψ
@[simp] lemma one_right (φ : C(X, I)) : Comonotone φ 1 := const_right φ 1
lemma le_of_lt (h : Comonotone φ ψ) {x₁ x₂ : X} (hlt : φ x₁ < φ x₂) : ψ x₁ ≤ ψ x₂ :=
  FunComonotone.le_of_lt h hlt
lemma comp_monotone_left (h : Comonotone φ ψ) {g : C(I, I)} (hg : Monotone g) :
    Comonotone (g.comp φ) ψ := FunComonotone.comp_monotone_left h hg
lemma comp_monotone_right (h : Comonotone φ ψ) {g : C(I, I)} (hg : Monotone g) :
    Comonotone φ (g.comp ψ) := FunComonotone.comp_monotone_right h hg

/-- Any continuous monotone post-composition $g \circ \varphi$ is comonotone with $\varphi$. -/
lemma comp_monotone (φ : C(X, I)) {g : C(I, I)} (hg : Monotone g) : Comonotone (g.comp φ) φ :=
  (refl φ).comp_monotone_left hg

/-- Two continuous monotone post-compositions of the same $\varphi \in C(X, I)$ are mutually
comonotone. -/
lemma comp_monotone_both (φ : C(X, I)) {g₁ g₂ : C(I, I)} (hg₁ : Monotone g₁)
    (hg₂ : Monotone g₂) : Comonotone (g₁.comp φ) (g₂.comp φ) :=
  ((refl φ).comp_monotone_left hg₁).comp_monotone_right hg₂

lemma tNormConstMul_left (h : Comonotone φ ψ) (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (c : I) :
    Comonotone (tNormConstMul T hT c φ) ψ := FunComonotone.comp_monotone_left h (T.mono_right c)
lemma tNormConstMul_right (h : Comonotone φ ψ) (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (c : I) :
    Comonotone φ (tNormConstMul T hT c ψ) := FunComonotone.comp_monotone_right h (T.mono_right c)
lemma constInf_left (h : Comonotone φ ψ) (c : I) : Comonotone (constInf c φ) ψ :=
  FunComonotone.comp_monotone_left h (TNorm.godel.mono_right c)
lemma constInf_right (h : Comonotone φ ψ) (c : I) : Comonotone φ (constInf c ψ) :=
  FunComonotone.comp_monotone_right h (TNorm.godel.mono_right c)
lemma constMul_left (h : Comonotone φ ψ) (c : I) : Comonotone (constMul c φ) ψ :=
  FunComonotone.comp_monotone_left h (TNorm.product.mono_right c)
lemma constMul_right (h : Comonotone φ ψ) (c : I) : Comonotone φ (constMul c ψ) :=
  FunComonotone.comp_monotone_right h (TNorm.product.mono_right c)
lemma sup_left (hφ : Comonotone φ χ) (hψ : Comonotone ψ χ) : Comonotone (φ ⊔ ψ) χ :=
  FunComonotone.sup_left hφ hψ
lemma sup_right (hψ : Comonotone φ ψ) (hχ : Comonotone φ χ) : Comonotone φ (ψ ⊔ χ) :=
  FunComonotone.sup_right hψ hχ

/-- If $f, g \in C(X, I)$ are comonotone, then at every threshold $t \in [0, 1]$ one superlevel set
is contained in the other: $f_t \subseteq g_t$ or $g_t \subseteq f_t$. -/
lemma levelSet_subset_or_subset {f g : C(X, I)} (hfg : Comonotone f g) (t : I) :
    levelSet f t ≤ levelSet g t ∨ levelSet g t ≤ levelSet f t := by
  by_contra! h; obtain ⟨h₁, h₂⟩ := h; rw [IsConcreteLE.not_le_iff_exists] at h₁ h₂
  obtain ⟨x₁, hx₁f, hx₁g⟩ := h₁; obtain ⟨x₂, hx₂g, hx₂f⟩ := h₂
  simp only [mem_levelSet_iff, not_le] at hx₁f hx₁g hx₂g hx₂f
  exact (hx₁g.trans_le hx₂g).not_ge (hfg.le_of_lt (hx₂f.trans_le hx₁f))

end Comonotone

/-! ### Concrete upper-semicontinuous capacities -/

section ConcreteCapacities

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The Dirac upper-semicontinuous capacity concentrated at $x \in X$, assigning $1$ to closed sets
containing $x$ and $0$ otherwise. -/
noncomputable def diracUSCCapacity (x : X) : USCCapacity X where
  toFun F := @ite _ (x ∈ F) (Classical.propDecidable _) 1 0
  map_top' := by
    have hx : x ∈ (⊤ : Closeds X) := by rw [← SetLike.mem_coe, Closeds.coe_top]; trivial
    simp [hx]
  map_bot' := by
    have hx : x ∉ (⊥ : Closeds X) := by
      rw [← SetLike.mem_coe, Closeds.coe_bot]; exact notMem_empty x
    simp [hx]
  mono' F G hFG := by
    change (@ite I (x ∈ F) (Classical.propDecidable _) 1 0) ≤
      @ite I (x ∈ G) (Classical.propDecidable _) 1 0
    split_ifs with hxF hxG hxG <;>
      first | exact le_rfl | exact nonneg' | exact absurd (hFG hxF) hxG
  upperSemicontinuous' F a ha := by
    split_ifs at ha with hxF
    · exact absurd ha (not_lt_of_ge le_one')
    · refine ⟨⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩, ?_, fun B hB ↦ ?_⟩
      · intro y hyF hyx; rw [mem_singleton_iff] at hyx; exact hxF (hyx ▸ hyF)
      · simpa [show x ∉ B.toCloseds from fun hx ↦ hB hx (mem_singleton x)] using ha

@[simp, grind =] lemma diracUSCCapacity_apply (x : X) (F : Closeds X) [Decidable (x ∈ F)] :
    diracUSCCapacity x F = if x ∈ F then 1 else 0 := by
  change (@ite I (x ∈ F) (Classical.propDecidable _) 1 0) = _; split_ifs <;> rfl
lemma diracUSCCapacity_apply_of_mem {x : X} {F : Closeds X} (hx : x ∈ F) :
    diracUSCCapacity x F = 1 := by classical simp [hx]
lemma diracUSCCapacity_apply_of_notMem {x : X} {F : Closeds X} (hx : x ∉ F) :
    diracUSCCapacity x F = 0 := by classical simp [hx]

/-- Distinct points in a $T_2$ space induce distinct Dirac capacities. -/
lemma diracUSCCapacity_injective : Function.Injective (diracUSCCapacity (X := X)) := by
  intro x y hxy
  have heval := DFunLike.congr_fun hxy ⟨{y}, isClosed_singleton⟩
  have hy : diracUSCCapacity y ⟨{y}, isClosed_singleton⟩ = 1 :=
    diracUSCCapacity_apply_of_mem (mem_singleton y)
  rw [hy] at heval; by_contra hne
  have hx : diracUSCCapacity x ⟨{y}, isClosed_singleton⟩ = 0 :=
    diracUSCCapacity_apply_of_notMem (by simp [hne])
  exact zero_ne_one (hx ▸ heval)

/-- The possibility capacity on a nonempty $T_2$ space, assigning $1$ to every nonempty closed set
and $0$ to $\emptyset$. -/
noncomputable def possibilityUSCCapacity [Nonempty X] : USCCapacity X where
  toFun F := @ite _ (F = ⊥) (Classical.propDecidable _) 0 1
  map_top' := by
    have htop : (⊤ : Closeds X) ≠ ⊥ := fun h ↦ univ_nonempty.ne_empty (congrArg SetLike.coe h)
    simp [htop]
  map_bot' := by simp
  mono' F G hFG := by
    change (@ite I (F = ⊥) (Classical.propDecidable _) 0 1) ≤
      @ite I (G = ⊥) (Classical.propDecidable _) 0 1
    split_ifs with hF hG hG <;>
      first | exact le_rfl | exact nonneg' | (subst hG; exact absurd (le_bot_iff.mp hFG) hF)
  upperSemicontinuous' F a ha := by
    split_ifs at ha with hF
    · subst hF; refine ⟨⊥, subset_rfl, fun B hB ↦ ?_⟩
      have hBbot : B.toCloseds = ⊥ := by ext y; simp only [Compacts.coe_toCloseds, Closeds.coe_bot,
        mem_empty_iff_false, iff_false]; exact fun hy ↦ hB hy
      simpa [hBbot] using ha
    · exact absurd ha (not_lt_of_ge le_one')

@[simp, grind =] lemma possibilityUSCCapacity_apply [Nonempty X] (F : Closeds X)
    [Decidable (F = ⊥)] : possibilityUSCCapacity F = if F = ⊥ then 0 else 1 := by
  change (@ite I (F = ⊥) (Classical.propDecidable _) 0 1) = _; split_ifs <;> rfl
lemma possibilityUSCCapacity_apply_of_ne_bot [Nonempty X] {F : Closeds X} (hF : F ≠ ⊥) :
    possibilityUSCCapacity F = 1 := by classical simp [hF]

/-- Any nonempty $T_2$ space admits an upper-semicontinuous capacity. -/
noncomputable instance instInhabitedUSCCapacity [Nonempty X] : Inhabited (USCCapacity X) :=
  ⟨possibilityUSCCapacity⟩

/-- On any $T_2$ space with at least two points (such as `Fin 3` or `unitInterval`), the space of
upper-semicontinuous capacities is nontrivial. -/
instance USCCapacity.instNontrivial [Nontrivial X] : Nontrivial (USCCapacity X) :=
  diracUSCCapacity_injective.nontrivial

end ConcreteCapacities

/-! ### t-Normed integral bounds, upper-semicontinuity, and attainment -/

section TNormIntegralAPI

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Every level term $T(\nu(f_t), t)$ is bounded above by `tNormIntegral T ν f`. -/
lemma le_tNormIntegral (T : TNorm) (ν : USCCapacity X) (f : C(X, I)) (t : I) :
    T (ν (levelSet f t)) t ≤ tNormIntegral T ν f :=
  le_csSup (OrderTop.bddAbove _) (mem_range_self t)

/-- Upper-bound characterization of `tNormIntegral`: $\int_X^{\vee\ast} f\,d\nu \le a$ if and only
if $T(\nu(f_t), t) \le a$ for every $t \in [0, 1]$. -/
lemma tNormIntegral_le_iff {T : TNorm} {ν : USCCapacity X} {f : C(X, I)} {a : I} :
    tNormIntegral T ν f ≤ a ↔ ∀ t : I, T (ν (levelSet f t)) t ≤ a :=
  (csSup_le_iff (OrderTop.bddAbove _) (range_nonempty _)).trans forall_mem_range

@[simp, grind =] lemma tNormIntegral_diracUSCCapacity (T : TNorm) (x : X) (f : C(X, I)) :
    tNormIntegral T (diracUSCCapacity x) f = f x := by
  refine le_antisymm (tNormIntegral_le_iff.mpr fun t ↦ ?_) ?_
  · classical rw [diracUSCCapacity_apply]; split_ifs with hxt
    · rw [T.one_left]; exact hxt
    · rw [T.zero_left]; exact nonneg'
  · calc f x = T (diracUSCCapacity x (levelSet f (f x))) (f x) := by
          rw [diracUSCCapacity_apply_of_mem (le_rfl : x ∈ levelSet f (f x)), T.one_left]
      _ ≤ tNormIntegral T (diracUSCCapacity x) f := le_tNormIntegral T _ f (f x)

@[simp, grind =] lemma tNormIntegral_const (T : TNorm) (ν : USCCapacity X) (c : I) :
    tNormIntegral T ν (ContinuousMap.const X c) = c := by
  refine le_antisymm (tNormIntegral_le_iff.mpr fun t ↦ ?_) ?_
  · rcases le_or_gt t c with htc | hct
    · exact (T.le_right _ t).trans htc
    · rw [levelSet_const_of_gt hct, ν.map_bot, T.zero_left]; exact nonneg'
  · calc c = T (ν (levelSet (ContinuousMap.const X c) c)) c := by
          rw [levelSet_const_of_le le_rfl, ν.map_top, T.one_left]
      _ ≤ tNormIntegral T ν (ContinuousMap.const X c) := le_tNormIntegral T ν _ c

/-- On a compact $T_2$ space, the level-capacity function $t \mapsto \nu(f_t)$ is
upper-semicontinuous on $[0, 1]$. -/
lemma upperSemicontinuous_capacity_levelSet [CompactSpace X] (ν : USCCapacity X) (f : C(X, I)) :
    UpperSemicontinuous (fun t : I ↦ ν (levelSet f t)) := by
  intro t₀ a ha; obtain ⟨O, hFO, hOB⟩ := ν.upperSemicontinuous (levelSet f t₀) a ha
  have hK_compact : IsCompact (O : Set X)ᶜ := O.isOpen.isClosed_compl.isCompact
  rcases (O : Set X)ᶜ.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine Filter.Eventually.of_forall fun t ↦ hOB ⟨levelSet f t, (levelSet f t).isClosed.isCompact⟩
      ((compl_empty_iff.mp hK_empty) ▸ subset_univ _)
  · obtain ⟨x₀, hx₀K, hx₀_max⟩ := hK_compact.exists_isMaxOn hK_ne f.continuous.continuousOn
    have hx₀_lt : f x₀ < t₀ := by by_contra! hge; exact hx₀K (hFO hge)
    filter_upwards [Ioi_mem_nhds hx₀_lt] with t ht
    refine hOB ⟨levelSet f t, (levelSet f t).isClosed.isCompact⟩ fun x hxB ↦ ?_
    by_contra hxO; exact (lt_of_le_of_lt (le_trans hxB (hx₀_max hxO)) ht).false

/-- On a compact $T_2$ space, for any continuous t-norm $T$, the integrand term
$t \mapsto T(\nu(f_t), t)$ is upper-semicontinuous on $[0, 1]$. -/
lemma upperSemicontinuous_tNormIntegralTerm [CompactSpace X] (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (ν : USCCapacity X) (f : C(X, I)) :
    UpperSemicontinuous (fun t : I ↦ T (ν (levelSet f t)) t) := by
  have hg := upperSemicontinuous_capacity_levelSet ν f; intro t₀ b hb
  obtain ⟨U, V, hU_open, hgU, hV_open, htV, hUV⟩ :=
    mem_nhds_prod_iff'.mp (hT.continuousAt (Iio_mem_nhds hb))
  rcases eq_or_lt_of_le (le_one' (t := ν (levelSet f t₀))) with hg1 | hg_lt1
  · filter_upwards [hV_open.mem_nhds htV] with t ht
    calc T (ν (levelSet f t)) t ≤ T 1 t := T.mono le_one' le_rfl
      _ = T (ν (levelSet f t₀)) t := by rw [hg1]
      _ < b := (hUV (⟨hgU, ht⟩ : (ν (levelSet f t₀), t) ∈ U ×ˢ V)).out
  · obtain ⟨u₁, hgu₁, hIco⟩ := exists_Ico_subset_of_mem_nhds (hU_open.mem_nhds hgU) ⟨1, hg_lt1⟩
    filter_upwards [hg t₀ u₁ hgu₁, hV_open.mem_nhds htV] with t hgt ht
    have hsup_mem : ν (levelSet f t₀) ⊔ ν (levelSet f t) ∈ U :=
      hIco ⟨le_sup_left, sup_lt_iff.mpr ⟨hgu₁, hgt⟩⟩
    exact (T.mono le_sup_right le_rfl).trans_lt
      ((hUV (⟨hsup_mem, ht⟩ : (ν (levelSet f t₀) ⊔ ν (levelSet f t), t) ∈ U ×ˢ V)).out)

/-- On a compact $T_2$ space and for a continuous t-norm $T$, the supremum defining
$\int_X^{\vee\ast} f\,d\nu = \max\{\nu(f_t) \ast t \mid t \in [0, 1]\}$ is attained at some
threshold $t \in [0, 1]$. -/
theorem exists_tNormIntegral_eq [CompactSpace X] (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (ν : USCCapacity X) (f : C(X, I)) :
    ∃ t : I, T (ν (levelSet f t)) t = tNormIntegral T ν f := by
  obtain ⟨t₀, -, ht₀⟩ := (upperSemicontinuous_tNormIntegralTerm T hT ν f).upperSemicontinuousOn
    univ |>.exists_isMaxOn univ_nonempty isCompact_univ
  exact ⟨t₀, le_antisymm (le_tNormIntegral T ν f t₀)
    (tNormIntegral_le_iff.mpr fun t ↦ ht₀ (mem_univ t))⟩

/-- Attainment of the supremum defining the Sugeno integral on a compact $T_2$ space. -/
lemma exists_sugenoIntegral_eq [CompactSpace X] (ν : USCCapacity X) (f : C(X, I)) :
    ∃ t : I, TNorm.godel (ν (levelSet f t)) t = sugenoIntegral ν f :=
  exists_tNormIntegral_eq TNorm.godel TNorm.continuous_godel ν f

end TNormIntegralAPI

/-! ### Functional classes and sufficiency of the t-normed integral -/

section FunctionalClassesAPI

variable {X : Type*} [TopologicalSpace X]

/-- Every comonotonically maxitive functional is monotone on comonotone pairs. -/
lemma IsComonotoneMaxitive.mono_of_comonotone {μ : C(X, I) → I} (hμ : IsComonotoneMaxitive μ)
    {φ ψ : C(X, I)} (hle : φ ≤ ψ) (hcom : Comonotone φ ψ) : μ φ ≤ μ ψ := by
  calc μ φ ≤ μ φ ⊔ μ ψ := le_sup_left
    _ = μ (φ ⊔ ψ) := (hμ hcom).symm
    _ = μ ψ := congrArg μ (sup_eq_right.mpr hle)

lemma IsTHomogeneous.map_const_of_isNormed {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2}
    {μ : C(X, I) → I} (hHom : IsTHomogeneous T hT μ) (hNorm : IsNormed μ) (c : I) :
    μ (ContinuousMap.const X c) = c := by
  rw [← tNormConstMul_one_right T hT c, hHom c 1, hNorm, T.one_right]
lemma isTHomogeneous_godel_iff {hT : Continuous fun p : I × I ↦ TNorm.godel p.1 p.2}
    {μ : C(X, I) → I} : IsTHomogeneous TNorm.godel hT μ ↔ IsInfHomogeneous μ := by
  simp [isTHomogeneous_iff, isInfHomogeneous_iff]
lemma isTHomogeneous_product_iff {hT : Continuous fun p : I × I ↦ TNorm.product p.1 p.2}
    {μ : C(X, I) → I} : IsTHomogeneous TNorm.product hT μ ↔ IsMulHomogeneous μ := by
  simp [isTHomogeneous_iff, isMulHomogeneous_iff]
lemma IsJoinHomogeneous.isNormed {μ : C(X, I) → I} (h : IsJoinHomogeneous μ) : IsNormed μ := by
  have h1 : ContinuousMap.const X (1 : I) ⊔ (1 : C(X, I)) = 1 := by ext x; simp
  have hval := h 1 1; rwa [h1, sup_eq_left.mpr le_one'] at hval
lemma InClassB.map_const {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2}
    {μ : C(X, I) → I} (hB : InClassB T hT μ) (c : I) : μ (ContinuousMap.const X c) = c :=
  hB.2.2.map_const_of_isNormed hB.1 c
lemma InClassB.isJoinHomogeneous {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2}
    {μ : C(X, I) → I} (hB : InClassB T hT μ) : IsJoinHomogeneous μ :=
  fun c φ ↦ by rw [hB.2.1 (Comonotone.const_left c φ), hB.map_const c]
lemma InClassT.inClassB {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2}
    {μ : C(X, I) → I} (h : InClassT T hT μ) : InClassB T hT μ := ⟨h.1, h.2.2.1, h.2.2.2⟩
lemma InClassT.inClassT1 {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2}
    {μ : C(X, I) → I} (h : InClassT T hT μ) : InClassT1 T hT μ :=
  ⟨h.2.1, h.inClassB.isJoinHomogeneous, h.2.2.2⟩

end FunctionalClassesAPI

section Sufficiency

variable {X : Type*} [TopologicalSpace X] [T2Space X]

@[simp, grind =] lemma tNormIntegral_one (T : TNorm) (ν : USCCapacity X) :
    tNormIntegral T ν 1 = 1 := tNormIntegral_const T ν 1

/-- The t-normed integral with respect to any upper-semicontinuous capacity is normed. -/
theorem tNormIntegral_isNormed (T : TNorm) (ν : USCCapacity X) :
    IsNormed (tNormIntegral T ν) := tNormIntegral_one T ν

/-- The t-normed integral with respect to any upper-semicontinuous capacity is monotone. -/
theorem tNormIntegral_monotone (T : TNorm) (ν : USCCapacity X) :
    Monotone (tNormIntegral T ν) := fun _ ψ hφψ ↦ tNormIntegral_le_iff.mpr fun t ↦
  (T.mono (ν.mono (levelSet_mono_fun hφψ t)) le_rfl).trans (le_tNormIntegral T ν ψ t)

/-- The t-normed integral with respect to any upper-semicontinuous capacity preserves $\vee$ for
comonotone functions. -/
theorem tNormIntegral_isComonotoneMaxitive (T : TNorm) (ν : USCCapacity X) :
    IsComonotoneMaxitive (tNormIntegral T ν) := by
  intro φ ψ hcom
  refine le_antisymm (tNormIntegral_le_iff.mpr fun t ↦ ?_)
    (sup_le (tNormIntegral_monotone T ν le_sup_left) (tNormIntegral_monotone T ν le_sup_right))
  rw [levelSet_sup]
  rcases hcom.levelSet_subset_or_subset t with hsub | hsub
  · rw [sup_eq_right.mpr hsub]; exact (le_tNormIntegral T ν ψ t).trans le_sup_right
  · rw [sup_eq_left.mpr hsub]; exact (le_tNormIntegral T ν φ t).trans le_sup_left

/-- For any continuous t-norm $T$, the t-normed integral with respect to an upper-semicontinuous
capacity is $T$-homogeneous. -/
theorem tNormIntegral_isTHomogeneous (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (ν : USCCapacity X) : IsTHomogeneous T hT (tNormIntegral T ν) := by
  intro c φ; let ψ : C(X, I) := tNormConstMul T hT c φ
  refine le_antisymm (tNormIntegral_le_iff.mpr fun t ↦ ?_) ?_
  · rcases le_or_gt t c with htc | hct
    · obtain ⟨s, hcs_eq, hs_min⟩ := tNorm_exists_eq_of_le_left T hT htc
      calc T (ν (levelSet ψ t)) t = T (ν (levelSet ψ t)) (T c s) := by rw [hcs_eq]
        _ ≤ T (ν (levelSet φ s)) (T c s) := T.mono (ν.mono fun x hx ↦ hs_min (φ x) hx) le_rfl
        _ = T c (T (ν (levelSet φ s)) s) := by rw [← T.assoc, T.comm _ c, T.assoc]
        _ ≤ T c (tNormIntegral T ν φ) := T.mono le_rfl (le_tNormIntegral T ν φ s)
    · have hbot : levelSet ψ t = ⊥ := by
        ext x; simp only [coe_levelSet, mem_preimage, mem_Ici, tNormConstMul_apply, Closeds.coe_bot,
          mem_empty_iff_false, iff_false, not_le, ψ]; exact (T.le_left c (φ x)).trans_lt hct
      rw [hbot, ν.map_bot, T.zero_left]; exact nonneg'
  · have hk : Continuous (fun y : I ↦ T c y) := hT.comp (continuous_const.prodMk continuous_id)
    let S : Set I := range fun s : I ↦ T (ν (levelSet φ s)) s
    have hS_sub : S ⊆ (fun y : I ↦ T c y) ⁻¹' Iic (tNormIntegral T ν ψ) := by
      rintro _ ⟨s, rfl⟩
      calc T c (T (ν (levelSet φ s)) s) = T (ν (levelSet φ s)) (T c s) := by
            rw [← T.assoc, T.comm c _, T.assoc]
        _ ≤ T (ν (levelSet ψ (T c s))) (T c s) :=
            T.mono (ν.mono fun x hx ↦ T.mono le_rfl hx) le_rfl
        _ ≤ tNormIntegral T ν ψ := le_tNormIntegral T ν ψ (T c s)
    exact closure_minimal hS_sub (isClosed_Iic.preimage hk)
      (csSup_mem_closure (range_nonempty _) (OrderTop.bddAbove S))

/-- Sufficiency of the t-normed integral for class $\mathcal{T}^\ast(X)$. -/
theorem tNormIntegral_inClassT (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (ν : USCCapacity X) : InClassT T hT (tNormIntegral T ν) :=
  ⟨tNormIntegral_isNormed T ν, tNormIntegral_monotone T ν,
    tNormIntegral_isComonotoneMaxitive T ν, tNormIntegral_isTHomogeneous T hT ν⟩

/-- Sufficiency of the t-normed integral for class $\mathcal{T}_1^\ast(X)$. -/
theorem tNormIntegral_inClassT1 (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (ν : USCCapacity X) : InClassT1 T hT (tNormIntegral T ν) :=
  (tNormIntegral_inClassT T hT ν).inClassT1

/-- Sufficiency of the t-normed integral for class $\mathcal{B}$. -/
theorem tNormIntegral_inClassB (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (ν : USCCapacity X) : InClassB T hT (tNormIntegral T ν) :=
  (tNormIntegral_inClassT T hT ν).inClassB

/-- The Sugeno integral is both $\vee$-homogeneous and $\wedge$-homogeneous. -/
theorem sugenoIntegral_isJoinAndInfHomogeneous (ν : USCCapacity X) :
    IsJoinHomogeneous (sugenoIntegral ν) ∧ IsInfHomogeneous (sugenoIntegral ν) := by
  have hT1 := tNormIntegral_inClassT1 TNorm.godel TNorm.continuous_godel ν
  exact ⟨hT1.2.1, isTHomogeneous_godel_iff.mp hT1.2.2⟩

end Sufficiency

/-! ### Upper-envelope test sets $\Upsilon_A$ and the comonotone ramp lemma -/

section ComonotoneRamp

variable {X : Type*} [TopologicalSpace X]

@[simp, grind =] lemma Upsilon_empty : Upsilon (∅ : Set X) = univ := by ext φ; simp
lemma one_mem_Upsilon (A : Set X) : (1 : C(X, I)) ∈ Upsilon A := fun _ _ ↦ rfl
lemma Upsilon_antitone : Antitone (Upsilon (X := X)) := fun _ _ hAB _ hφ a ha ↦ hφ a (hAB ha)

/-- Continuous piecewise-linear ramp $r_{\delta,\xi} \in C(I, I)$ fixing points $\le \delta$ and
mapping points $\ge \xi$ to $1$ whenever $\delta < \xi < 1$. -/
noncomputable def comonotoneRamp (δ ξ : ℝ) : C(I, I) where
  toFun t := ⟨min 1 (max (t : ℝ) ((t : ℝ) + (1 - ξ) / (ξ - δ) * ((t : ℝ) - δ))),
    le_min zero_le_one ((nonneg t).trans (le_max_left _ _)), min_le_left 1 _⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.min (continuous_subtype_val.max
    (continuous_subtype_val.add (continuous_const.mul
      (continuous_subtype_val.sub continuous_const))))) _

@[simp, grind =] lemma coe_comonotoneRamp (δ ξ : ℝ) (t : I) :
    (comonotoneRamp δ ξ t : ℝ) =
      min 1 (max (t : ℝ) ((t : ℝ) + (1 - ξ) / (ξ - δ) * ((t : ℝ) - δ))) := by
  dsimp [comonotoneRamp]

/-- For $\delta < \xi < 1$, `comonotoneRamp δ ξ` is monotone on $[0, 1]$. -/
lemma monotone_comonotoneRamp {δ ξ : ℝ} (hδξ : δ < ξ) (hξ1 : ξ < 1) :
    Monotone (comonotoneRamp δ ξ) := by
  intro t₁ t₂ ht; rw [← Subtype.coe_le_coe, coe_comonotoneRamp, coe_comonotoneRamp]
  have ht' : (t₁ : ℝ) ≤ t₂ := ht
  have hk : 0 ≤ (1 - ξ) / (ξ - δ) := (div_pos (sub_pos.mpr hξ1) (sub_pos.mpr hδξ)).le
  exact min_le_min le_rfl (max_le_max ht'
    (add_le_add ht' (mul_le_mul_of_nonneg_left (sub_le_sub_right ht' δ) hk)))

/-- On $[0, \delta] \cap [0, 1]$, `comonotoneRamp δ ξ` is the identity when $\delta < \xi < 1$. -/
lemma comonotoneRamp_of_le {δ ξ : ℝ} (hδξ : δ < ξ) (hξ1 : ξ < 1) {t : I} (ht : (t : ℝ) ≤ δ) :
    comonotoneRamp δ ξ t = t := by
  apply Subtype.ext; rw [coe_comonotoneRamp]
  have hnonpos : (1 - ξ) / (ξ - δ) * ((t : ℝ) - δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (div_pos (sub_pos.mpr hξ1) (sub_pos.mpr hδξ)).le (sub_nonpos.mpr ht)
  rw [max_eq_left (by linarith), min_eq_right (le_one t)]

/-- On $[\xi, 1] \cap [0, 1]$, `comonotoneRamp δ ξ` equals $1$ when $\delta < \xi < 1$. -/
lemma comonotoneRamp_of_ge {δ ξ : ℝ} (hδξ : δ < ξ) (hξ1 : ξ < 1) {t : I} (ht : ξ ≤ (t : ℝ)) :
    comonotoneRamp δ ξ t = 1 := by
  apply Subtype.ext; rw [coe_comonotoneRamp]
  have hsub_pos : 0 < ξ - δ := sub_pos.mpr hδξ
  have hge_one : 1 ≤ (t : ℝ) + (1 - ξ) / (ξ - δ) * ((t : ℝ) - δ) := calc
    (1 : ℝ) = ξ + (1 - ξ) / (ξ - δ) * (ξ - δ) := by rw [div_mul_cancel₀ _ hsub_pos.ne']; ring
    _ ≤ (t : ℝ) + (1 - ξ) / (ξ - δ) * ((t : ℝ) - δ) := add_le_add ht
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht δ) (div_pos (sub_pos.mpr hξ1) hsub_pos).le)
  exact min_eq_left (hge_one.trans (le_max_right _ _))

lemma le_comonotoneRamp (δ ξ : ℝ) (t : I) : t ≤ comonotoneRamp δ ξ t := by
  rw [← Subtype.coe_le_coe, coe_comonotoneRamp]; exact le_min (le_one t) (le_max_left _ _)

/-- Composing $\varphi \in C(X, I)$ with `comonotoneRamp δ ξ` for $\delta < \xi < 1$ yields a
map in $\Upsilon_{\{x \mid \xi \le \varphi(x)\}}$ equal to $\varphi$ on $\{\varphi \le \delta\}$
and comonotone with $\varphi$. -/
lemma comonotoneRamp_comp_spec (φ : C(X, I)) {δ ξ : ℝ} (hδξ : δ < ξ) (hξ1 : ξ < 1) :
    (comonotoneRamp δ ξ).comp φ ∈ Upsilon {x : X | ξ ≤ (φ x : ℝ)} ∧
      (∀ x : X, (φ x : ℝ) ≤ δ → ((comonotoneRamp δ ξ).comp φ) x = φ x) ∧
      Comonotone ((comonotoneRamp δ ξ).comp φ) φ :=
  ⟨fun _ hx ↦ comonotoneRamp_of_ge hδξ hξ1 hx, fun _ hx ↦ comonotoneRamp_of_le hδξ hξ1 hx,
    Comonotone.comp_monotone φ (monotone_comonotoneRamp hδξ hξ1)⟩

/-- Comonotone interpolation lemma: for any $\varphi \in C(X, I)$ and real numbers
$\delta < \xi < 1$, there exists $\psi \in \Upsilon_{\{x \mid \xi \le \varphi(x)\}}$ such that
$\psi(x) = \varphi(x)$ whenever $\varphi(x) \le \delta$ and $\psi$ is comonotone with $\varphi$. -/
theorem exists_comonotone_of_lt_lt_one (φ : C(X, I)) {δ ξ : ℝ} (hδξ : δ < ξ) (hξ1 : ξ < 1) :
    ∃ ψ ∈ Upsilon {x : X | ξ ≤ (φ x : ℝ)},
      (∀ x : X, (φ x : ℝ) ≤ δ → ψ x = φ x) ∧ Comonotone ψ φ :=
  ⟨(comonotoneRamp δ ξ).comp φ, comonotoneRamp_comp_spec φ hδξ hξ1⟩

/-- Unit-interval specialization of `exists_comonotone_of_lt_lt_one` directly in terms of the
closed superlevel set $\varphi_\xi$. -/
lemma exists_comonotone_mem_Upsilon_levelSet (φ : C(X, I)) {δ ξ : I} (hδξ : δ < ξ) (hξ1 : ξ < 1) :
    ∃ ψ ∈ Upsilon (levelSet φ ξ : Set X), (∀ x : X, φ x ≤ δ → ψ x = φ x) ∧ Comonotone ψ φ :=
  exists_comonotone_of_lt_lt_one φ (Subtype.coe_lt_coe.mpr hδξ) (Subtype.coe_lt_coe.mpr hξ1)
end ComonotoneRamp

/-! ### Non-vacuity witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness on `unitInterval`: distinct Dirac capacities at $0$ and $1$
produce distinct functionals in $\mathcal{T}^\cdot(I)$. -/
lemma exists_ne_inClassT_product_unitInterval :
    ∃ μ₁ μ₂ : C(I, I) → I, InClassT TNorm.product TNorm.continuous_product μ₁ ∧
      InClassT TNorm.product TNorm.continuous_product μ₂ ∧ μ₁ ≠ μ₂ := by
  refine ⟨tNormIntegral TNorm.product (diracUSCCapacity (0 : I)),
    tNormIntegral TNorm.product (diracUSCCapacity (1 : I)),
    tNormIntegral_inClassT TNorm.product TNorm.continuous_product _,
    tNormIntegral_inClassT TNorm.product TNorm.continuous_product _, fun h ↦ ?_⟩
  have heval := congrFun h (ContinuousMap.id I)
  simp only [tNormIntegral_diracUSCCapacity, ContinuousMap.id_apply] at heval
  exact zero_ne_one heval

/-- Concrete non-vacuity witness on `Fin 3`: distinct Dirac capacities produce distinct functionals
in $\mathcal{T}^\cdot(\{0, 1, 2\})$. -/
lemma exists_ne_inClassT_product_fin3 :
    ∃ μ₁ μ₂ : C(Fin 3, I) → I, InClassT TNorm.product TNorm.continuous_product μ₁ ∧
      InClassT TNorm.product TNorm.continuous_product μ₂ ∧ μ₁ ≠ μ₂ := by
  refine ⟨tNormIntegral TNorm.product (diracUSCCapacity (0 : Fin 3)),
    tNormIntegral TNorm.product (diracUSCCapacity (1 : Fin 3)),
    tNormIntegral_inClassT TNorm.product TNorm.continuous_product _,
    tNormIntegral_inClassT TNorm.product TNorm.continuous_product _, fun h ↦ ?_⟩
  let φ : C(Fin 3, I) := ⟨fun i ↦ if i = 1 then 1 else 0, continuous_of_discreteTopology⟩
  have heval := congrFun h φ; simp only [tNormIntegral_diracUSCCapacity, φ] at heval
  change (if (0 : Fin 3) = 1 then (1 : I) else 0) = if (1 : Fin 3) = 1 then 1 else 0 at heval
  simp at heval

/-- Concrete non-vacuity witness on `unitInterval` for `exists_comonotone_of_lt_lt_one` applied to
`ContinuousMap.id I` with $\delta = 1/4$ and $\xi = 3/4$. -/
lemma exists_comonotone_of_lt_lt_one_witness_unitInterval :
    ∃ ψ ∈ Upsilon {x : I | (3 / 4 : ℝ) ≤ (ContinuousMap.id I x : ℝ)},
      (∀ x : I, (ContinuousMap.id I x : ℝ) ≤ 1 / 4 → ψ x = ContinuousMap.id I x) ∧
      Comonotone ψ (ContinuousMap.id I) :=
  exists_comonotone_of_lt_lt_one (ContinuousMap.id I)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
end NonVacuity

end Papers.arxiv_2208_07152
