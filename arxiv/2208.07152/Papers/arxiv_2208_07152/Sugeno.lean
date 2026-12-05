module

/- Source paper attribution (adapted work): Taras Radul, "Some remarks on characterization of
t-normed integrals on compacta", arXiv:2208.07152 (https://arxiv.org/abs/2208.07152).
Copyright © 2022 Taras Radul, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5 of
CC BY 4.0). Modified/adapted as an AI-generated Lean 4 formalization; no endorsement by the
author or arXiv is implied. -/

public import Papers.arxiv_2208_07152.Basic

import Mathlib.Topology.UrysohnsLemma

/-!
# Characterization of the Sugeno Integral on Compacta

This module proves that join-homogeneity and inf-homogeneity characterize the Sugeno integral among
functionals $C(X, I) \to I$ on compact Hausdorff spaces, without assuming monotonicity or
comonotone maxitivity a priori.

## Main declarations

- `Papers.«arxiv-2208.07152».le_sugenoIntegral`, `Papers.«arxiv-2208.07152».sugenoIntegral_le_iff`,
  `Papers.«arxiv-2208.07152».sugenoIntegral_diracUSCCapacity`,
  `Papers.«arxiv-2208.07152».sugenoIntegral_const`, `Papers.«arxiv-2208.07152».sugenoIntegral_one`,
  `Papers.«arxiv-2208.07152».sugenoIntegral_monotone`,
  `Papers.«arxiv-2208.07152».sugenoIntegral_possibilityUSCCapacity`: basic API for
  `Papers.«arxiv-2208.07152».sugenoIntegral`.
- `Papers.«arxiv-2208.07152».isNormed_of_isJoinHomogeneous_real`,
  `Papers.«arxiv-2208.07152».monotone_of_isJoinHomogeneous_isInfHomogeneous_real`,
  `Papers.«arxiv-2208.07152».monotone_of_isJoinHomogeneous_isInfHomogeneous`: join-homogeneity
  yields the normalization $\mu(1_X) = 1$, and together with inf-homogeneity implies monotonicity
  on both $C(X, \mathbb{R})$ and $C(X, I)$.
- `Papers.«arxiv-2208.07152».sugenoCapacity`, `Papers.«arxiv-2208.07152».sugenoCapacity_def`,
  `Papers.«arxiv-2208.07152».sugenoCapacity_apply_bot`,
  `Papers.«arxiv-2208.07152».sugenoCapacity_apply_of_ne_bot`,
  `Papers.«arxiv-2208.07152».sugenoCapacity_le_of_mem_Upsilon`,
  `Papers.«arxiv-2208.07152».sugenoIntegral_sugenoCapacity`: canonical upper-semicontinuous capacity
  $\nu(F) = \inf \{\mu(\varphi) \mid \varphi \in \Upsilon_F\}$ representing a join- and
  inf-homogeneous functional on a nonempty $T_2$ space.
- `Papers.«arxiv-2208.07152».sugenoIntegral_unique`,
  `Papers.«arxiv-2208.07152».sugenoCapacity_sugenoIntegral`,
  `Papers.«arxiv-2208.07152».sugenoIntegral_characterization`,
  `Papers.«arxiv-2208.07152».inClassT_godel_iff`: uniqueness and characterization of the Sugeno
  integral on compact Hausdorff spaces via join- and inf-homogeneity.
- Concrete non-vacuity witnesses on `unitInterval`:
  `Papers.«arxiv-2208.07152».sugenoIntegral_characterization_witness_unitInterval` and
`Papers.«arxiv-2208.07152».monotone_of_isJoinHomogeneous_isInfHomogeneous_real_witness_unitInterval`
  for `sugenoIntegral_characterization` and
  `monotone_of_isJoinHomogeneous_isInfHomogeneous_real`.

## Source correspondence

From `main.tex`:

- Lemma `\label{mon}` (`lines 137–152`): `Papers.«arxiv-2208.07152».IsJoinHomogeneous.isNormed` (in
  `Basic`), `Papers.«arxiv-2208.07152».isNormed_of_isJoinHomogeneous_real`,
  `Papers.«arxiv-2208.07152».monotone_of_isJoinHomogeneous_isInfHomogeneous`,
  `Papers.«arxiv-2208.07152».monotone_of_isJoinHomogeneous_isInfHomogeneous_real`
- Theorem `\label{?}` (`line 156`): `Papers.«arxiv-2208.07152».sugenoIntegral_unique`,
  `Papers.«arxiv-2208.07152».sugenoIntegral_characterization`
-/

public section

namespace Papers.arxiv_2208_07152

open Set TopologicalSpace unitInterval
open scoped Topology unitInterval

private lemma exists_between_I {a b : I} (hab : a < b) : ∃ c : I, a < c ∧ c < b := by
  obtain ⟨c, hac, hcb⟩ := exists_between (Subtype.coe_lt_coe.mpr hab)
  exact ⟨⟨c, (nonneg a).trans hac.le, hcb.le.trans (le_one b)⟩, hac, hcb⟩

private noncomputable def projIccMap : C(ℝ, I) :=
  ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

private lemma projIccMap_sup (c : I) (r : ℝ) :
    projIccMap ((c : ℝ) ⊔ r) = c ⊔ projIccMap r := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one ((c : ℝ) ⊔ r) =
    c ⊔ Set.projIcc (0 : ℝ) 1 zero_le_one r
  rw [(Set.monotone_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).map_sup,
    Set.projIcc_val zero_le_one c]

private lemma projIccMap_inf (c : I) (r : ℝ) :
    projIccMap ((c : ℝ) ⊓ r) = c ⊓ projIccMap r := by
  change Set.projIcc (0 : ℝ) 1 zero_le_one ((c : ℝ) ⊓ r) =
    c ⊓ Set.projIcc (0 : ℝ) 1 zero_le_one r
  rw [(Set.monotone_projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).map_inf,
    Set.projIcc_val zero_le_one c]

private def coeUnitMap : C(I, ℝ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-! ### Sugeno integral API -/

section SugenoIntegralAPI

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Every level term $\nu(f_t) \wedge t$ is bounded above by `sugenoIntegral ν f`. -/
lemma le_sugenoIntegral (ν : USCCapacity X) (f : C(X, I)) (t : I) :
    ν (levelSet f t) ⊓ t ≤ sugenoIntegral ν f := by
  rw [sugenoIntegral_def]
  exact le_tNormIntegral TNorm.godel ν f t

/-- Upper-bound characterization of `sugenoIntegral`: $\int_X^{\vee\wedge} f\,d\nu \le a$ if and
only if $\nu(f_t) \wedge t \le a$ for every $t \in [0, 1]$. -/
lemma sugenoIntegral_le_iff {ν : USCCapacity X} {f : C(X, I)} {a : I} :
    sugenoIntegral ν f ≤ a ↔ ∀ t : I, ν (levelSet f t) ⊓ t ≤ a := by
  rw [sugenoIntegral_def, tNormIntegral_le_iff]
  rfl

@[simp, grind =] lemma sugenoIntegral_diracUSCCapacity (x : X) (f : C(X, I)) :
    sugenoIntegral (diracUSCCapacity x) f = f x := by
  rw [sugenoIntegral_def, tNormIntegral_diracUSCCapacity]

@[simp, grind =] lemma sugenoIntegral_const (ν : USCCapacity X) (c : I) :
    sugenoIntegral ν (ContinuousMap.const X c) = c := by
  rw [sugenoIntegral_def, tNormIntegral_const]

@[simp, grind =] lemma sugenoIntegral_one (ν : USCCapacity X) :
    sugenoIntegral ν 1 = 1 := sugenoIntegral_const ν 1

/-- The Sugeno integral with respect to any upper-semicontinuous capacity is monotone. -/
lemma sugenoIntegral_monotone (ν : USCCapacity X) : Monotone (sugenoIntegral ν) := by
  intro φ ψ hφψ
  rw [sugenoIntegral_def, sugenoIntegral_def]
  exact tNormIntegral_monotone TNorm.godel ν hφψ

@[simp, grind =] lemma sugenoIntegral_possibilityUSCCapacity [Nonempty X] (f : C(X, I)) :
    sugenoIntegral (possibilityUSCCapacity (X := X)) f = sSup (range f) := by
  refine le_antisymm (sugenoIntegral_le_iff.mpr fun t ↦ ?_) ?_
  · by_cases hx : ∃ x : X, x ∈ levelSet f t
    · obtain ⟨x, hx⟩ := hx
      have hx' : t ≤ f x := hx
      exact inf_le_right.trans (hx'.trans (le_csSup (OrderTop.bddAbove _) (mem_range_self x)))
    · have hbot : levelSet f t = ⊥ := by
        ext x
        simp only [Closeds.coe_bot, mem_empty_iff_false, iff_false]
        exact fun hmem ↦ hx ⟨x, hmem⟩
      rw [hbot, USCCapacity.map_bot]
      exact inf_le_left.trans nonneg'
  · refine csSup_le (range_nonempty f) ?_
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ levelSet f (f x) := le_rfl
    have hne : levelSet f (f x) ≠ ⊥ := fun h ↦ by
      have hbot : x ∈ (⊥ : Closeds X) := h ▸ hx
      exact hbot
    calc
      f x = possibilityUSCCapacity (levelSet f (f x)) ⊓ f x := by
        rw [possibilityUSCCapacity_apply_of_ne_bot hne, inf_eq_right.mpr le_one']
      _ ≤ sugenoIntegral (possibilityUSCCapacity (X := X)) f := le_sugenoIntegral _ f (f x)

end SugenoIntegralAPI

/-! ### Normalization and monotonicity from join- and inf-homogeneity -/

section MonotonicityFromHomogeneity

variable {X : Type*} [TopologicalSpace X]

/-- Any $\vee$-homogeneous functional $\mu : C(X, \mathbb{R}) \to I$ satisfies $\mu(1_X) = 1$. -/
lemma isNormed_of_isJoinHomogeneous_real {μ : C(X, ℝ) → I}
    (hjoin : ∀ (c : I) (φ : C(X, ℝ)), μ (ContinuousMap.const X (c : ℝ) ⊔ φ) = c ⊔ μ φ) :
    μ 1 = 1 := by
  have h1 : ContinuousMap.const X ((1 : I) : ℝ) ⊔ (1 : C(X, ℝ)) = 1 := by ext x; simp
  have hval := hjoin 1 1
  rwa [h1, sup_eq_left.mpr le_one'] at hval

/-- Any $\vee$-homogeneous and $\wedge$-homogeneous functional $\mu : C(X, \mathbb{R}) \to I$ on
a topological space is monotone. -/
theorem monotone_of_isJoinHomogeneous_isInfHomogeneous_real {μ : C(X, ℝ) → I}
    (hjoin : ∀ (c : I) (φ : C(X, ℝ)), μ (ContinuousMap.const X (c : ℝ) ⊔ φ) = c ⊔ μ φ)
    (hinf : ∀ (c : I) (φ : C(X, ℝ)), μ (ContinuousMap.const X (c : ℝ) ⊓ φ) = c ⊓ μ φ) :
    Monotone μ := by
  intro ψ φ hψφ
  by_contra! hlt
  set b := μ φ
  set a := μ ψ
  obtain ⟨c, hbc, hca⟩ := exists_between_I hlt
  obtain ⟨d, hcd, hda⟩ := exists_between_I hca
  let ξ : C(X, ℝ) := (φ ⊓ ContinuousMap.const X (d : ℝ)) ⊔ ψ
  have hξ_inf : ContinuousMap.const X (c : ℝ) ⊓ ξ =
      ContinuousMap.const X (c : ℝ) ⊓ φ := by
    ext x
    simp only [ξ, ContinuousMap.inf_apply, ContinuousMap.sup_apply, ContinuousMap.const_apply]
    rw [inf_sup_left, inf_comm (c : ℝ) (φ x ⊓ (d : ℝ)), inf_assoc,
      inf_eq_right.mpr (Subtype.coe_le_coe.mpr hcd.le), inf_comm]
    exact sup_eq_left.mpr (inf_le_inf_left (c : ℝ) (hψφ x))
  have hξ_sup : ContinuousMap.const X (d : ℝ) ⊔ ξ =
      ContinuousMap.const X (d : ℝ) ⊔ ψ := by
    ext x
    simp only [ξ, ContinuousMap.sup_apply, ContinuousMap.inf_apply, ContinuousMap.const_apply]
    calc
      (d : ℝ) ⊔ ((φ x ⊓ d) ⊔ ψ x) = ((d : ℝ) ⊔ (φ x ⊓ d)) ⊔ ψ x := (sup_assoc _ _ _).symm
      _ = (d : ℝ) ⊔ ψ x := by rw [sup_eq_left.mpr (inf_le_right : φ x ⊓ (d : ℝ) ≤ d)]
  have hμξ_inf : c ⊓ μ ξ = b := by
    calc
      c ⊓ μ ξ = μ (ContinuousMap.const X (c : ℝ) ⊓ ξ) := (hinf c ξ).symm
      _ = μ (ContinuousMap.const X (c : ℝ) ⊓ φ) := by rw [hξ_inf]
      _ = c ⊓ b := hinf c φ
      _ = b := inf_eq_right.mpr hbc.le
  have hμξ_sup : d ⊔ μ ξ = a := by
    calc
      d ⊔ μ ξ = μ (ContinuousMap.const X (d : ℝ) ⊔ ξ) := (hjoin d ξ).symm
      _ = μ (ContinuousMap.const X (d : ℝ) ⊔ ψ) := by rw [hξ_sup]
      _ = d ⊔ a := hjoin d ψ
      _ = a := sup_eq_right.mpr hda.le
  have hμξ_eq_b : μ ξ = b := by
    rcases le_or_gt c (μ ξ) with h | h
    · exact absurd ((inf_eq_left.mpr h).symm.trans hμξ_inf) hbc.ne'
    · rwa [inf_eq_right.mpr h.le] at hμξ_inf
  have hμξ_eq_a : μ ξ = a := by
    rcases le_or_gt (μ ξ) d with h | h
    · exact absurd ((sup_eq_left.mpr h).symm.trans hμξ_sup) hda.ne
    · rwa [sup_eq_right.mpr h.le] at hμξ_sup
  exact hlt.ne (hμξ_eq_b.symm.trans hμξ_eq_a)

/-- Any $\vee$-homogeneous and $\wedge$-homogeneous functional $\mu : C(X, I) \to I$ on a
topological space is monotone. -/
theorem monotone_of_isJoinHomogeneous_isInfHomogeneous {μ : C(X, I) → I}
    (hjoin : IsJoinHomogeneous μ) (hinf : IsInfHomogeneous μ) : Monotone μ := by
  let μR : C(X, ℝ) → I := fun φ ↦ μ (projIccMap.comp φ)
  have hjoinR : ∀ (c : I) (φ : C(X, ℝ)),
      μR (ContinuousMap.const X (c : ℝ) ⊔ φ) = c ⊔ μR φ := by
    intro c φ
    have hcomp : projIccMap.comp (ContinuousMap.const X (c : ℝ) ⊔ φ) =
        ContinuousMap.const X c ⊔ projIccMap.comp φ :=
      ContinuousMap.ext fun x ↦ projIccMap_sup c (φ x)
    dsimp only [μR]
    rw [hcomp, hjoin]
  have hinfR : ∀ (c : I) (φ : C(X, ℝ)),
      μR (ContinuousMap.const X (c : ℝ) ⊓ φ) = c ⊓ μR φ := by
    intro c φ
    have hcomp : projIccMap.comp (ContinuousMap.const X (c : ℝ) ⊓ φ) =
        constInf c (projIccMap.comp φ) :=
      ContinuousMap.ext fun x ↦ projIccMap_inf c (φ x)
    dsimp only [μR]
    rw [hcomp, hinf]
  have hmonoR : Monotone μR := monotone_of_isJoinHomogeneous_isInfHomogeneous_real hjoinR hinfR
  intro ψ φ hψφ
  have hre : projIccMap.comp (coeUnitMap.comp ψ) = ψ ∧
      projIccMap.comp (coeUnitMap.comp φ) = φ :=
    ⟨ContinuousMap.ext fun x ↦ Set.projIcc_val zero_le_one (ψ x),
      ContinuousMap.ext fun x ↦ Set.projIcc_val zero_le_one (φ x)⟩
  have hleR : coeUnitMap.comp ψ ≤ coeUnitMap.comp φ := fun x ↦ hψφ x
  have hμ_le := hmonoR hleR
  dsimp only [μR] at hμ_le
  rwa [hre.1, hre.2] at hμ_le

private lemma exists_mem_Upsilon_levelSet_lt {μ : C(X, I) → I}
    (hjoin : IsJoinHomogeneous μ) (hinf : IsInfHomogeneous μ) (φ : C(X, I)) {δ s : I}
    (hφδ : μ φ < δ) (hδs : δ < s) (hs1 : s < 1) :
    ∃ ψ ∈ Upsilon (levelSet φ s : Set X), μ ψ < δ := by
  obtain ⟨ψ, hψ_ups, hψ_eq, -⟩ := exists_comonotone_mem_Upsilon_levelSet φ hδs hs1
  have hψ_le : constInf δ ψ ≤ φ := by
    rw [ContinuousMap.le_def]
    intro x
    rw [constInf_apply]
    rcases le_or_gt (φ x) δ with hx | hx
    · rw [hψ_eq x hx]; exact inf_le_right
    · exact inf_le_left.trans hx.le
  have hmono := monotone_of_isJoinHomogeneous_isInfHomogeneous hjoin hinf
  have hinf_lt : δ ⊓ μ ψ < δ := calc
    δ ⊓ μ ψ = μ (constInf δ ψ) := (hinf δ ψ).symm
    _ ≤ μ φ := hmono hψ_le
    _ < δ := hφδ
  have hμψ_lt : μ ψ < δ := by
    by_contra! hge
    rw [inf_eq_left.mpr hge] at hinf_lt
    exact hinf_lt.false
  exact ⟨ψ, hψ_ups, hμψ_lt⟩

end MonotonicityFromHomogeneity

/-! ### Canonical representing capacity -/

section SugenoCapacity

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The canonical upper-semicontinuous capacity $\nu(F) = \inf \{\mu(\varphi) \mid \varphi \in
\Upsilon_F\}$ (for $F \neq \emptyset$, and $\nu(\emptyset) = 0$) associated with a
$\vee$-homogeneous and $\wedge$-homogeneous functional $\mu : C(X, I) \to I$ on a nonempty
$T_2$ space. -/
noncomputable def sugenoCapacity [Nonempty X] (μ : C(X, I) → I)
    (hjoin : IsJoinHomogeneous μ) (hinf : IsInfHomogeneous μ) : USCCapacity X where
  toFun F := @ite _ (F = ⊥) (Classical.propDecidable _) 0 (sInf (μ '' Upsilon (F : Set X)))
  map_top' := by
    classical
    have htop : (⊤ : Closeds X) ≠ ⊥ := fun h ↦ univ_nonempty.ne_empty (congrArg SetLike.coe h)
    change (@ite I ((⊤ : Closeds X) = ⊥) (Classical.propDecidable _) 0
      (sInf (μ '' Upsilon ((⊤ : Closeds X) : Set X)))) = 1
    simp only [htop, ↓reduceIte]
    refine le_antisymm ?_ (le_csInf ⟨μ 1, 1, one_mem_Upsilon _, rfl⟩ ?_)
    · exact csInf_le (OrderBot.bddBelow _) ⟨1, one_mem_Upsilon _, hjoin.isNormed⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      have hφ1 : φ = 1 := ContinuousMap.ext fun x ↦ hφ x (mem_univ x)
      rw [hφ1, hjoin.isNormed]
  map_bot' := by simp only [↓reduceIte]
  mono' F G hFG := by
    classical
    change (@ite I (F = ⊥) (Classical.propDecidable _) 0 _) ≤
      (@ite I (G = ⊥) (Classical.propDecidable _) 0 _)
    split_ifs with hF hG hG
    · exact le_rfl
    · exact nonneg'
    · exact absurd (le_bot_iff.mp (hFG.trans hG.le)) hF
    · exact csInf_le_csInf (OrderBot.bddBelow _) ⟨μ 1, 1, one_mem_Upsilon _, rfl⟩
        (image_mono (Upsilon_antitone hFG))
  upperSemicontinuous' F a ha := by
    classical
    change (@ite I (F = ⊥) (Classical.propDecidable _) 0 _) < a at ha
    split_ifs at ha with hF
    · refine ⟨⊥, by rw [hF]; exact subset_rfl, fun B hB ↦ ?_⟩
      have hBbot : B.toCloseds = ⊥ := by
        ext y
        simp only [Compacts.coe_toCloseds, Closeds.coe_bot, mem_empty_iff_false, iff_false]
        exact fun hy ↦ hB hy
      change (@ite I (B.toCloseds = ⊥) (Classical.propDecidable _) 0 _) < a
      simp only [hBbot, ↓reduceIte]
      exact ha
    · have hne : (μ '' Upsilon (F : Set X)).Nonempty := ⟨μ 1, 1, one_mem_Upsilon _, rfl⟩
      obtain ⟨_, ⟨φ, hφ, rfl⟩, hφa⟩ := exists_lt_of_csInf_lt hne ha
      obtain ⟨δ, hφδ, hδa⟩ := exists_between_I hφa
      obtain ⟨ξ, hδξ, hξ1⟩ := exists_between_I (hδa.trans_le le_one')
      obtain ⟨ψ, hψ_ups, hμψ_lt⟩ := exists_mem_Upsilon_levelSet_lt hjoin hinf φ hφδ hδξ hξ1
      refine ⟨⟨φ ⁻¹' Ioi ξ, isOpen_Ioi.preimage φ.continuous⟩, fun x hx ↦ ?_, fun B hB ↦ ?_⟩
      · change ξ < φ x
        rw [hφ x hx]
        exact hξ1
      · split_ifs with hBbot
        · exact (nonneg' : (0 : I) ≤ μ φ).trans_lt hφa
        · have hψB : ψ ∈ Upsilon (B.toCloseds : Set X) := fun x hx ↦
            hψ_ups x (le_of_lt (hB hx))
          have hmem : μ ψ ∈ μ '' Upsilon (B.toCloseds : Set X) := ⟨ψ, hψB, rfl⟩
          exact (csInf_le (OrderBot.bddBelow _) hmem).trans_lt (hμψ_lt.trans hδa)

lemma sugenoCapacity_def [Nonempty X] (μ : C(X, I) → I)
    (hjoin : IsJoinHomogeneous μ) (hinf : IsInfHomogeneous μ) (F : Closeds X) :
    sugenoCapacity μ hjoin hinf F =
      @ite _ (F = ⊥) (Classical.propDecidable _) 0 (sInf (μ '' Upsilon (F : Set X))) := by
  change (@ite I (F = ⊥) (Classical.propDecidable _) 0 _) = _
  rfl

lemma sugenoCapacity_apply_bot [Nonempty X] (μ : C(X, I) → I)
    (hjoin : IsJoinHomogeneous μ) (hinf : IsInfHomogeneous μ) :
    sugenoCapacity μ hjoin hinf ⊥ = 0 := (sugenoCapacity μ hjoin hinf).map_bot

lemma sugenoCapacity_apply_of_ne_bot [Nonempty X] {μ : C(X, I) → I}
    (hjoin : IsJoinHomogeneous μ) (hinf : IsInfHomogeneous μ) {F : Closeds X} (hF : F ≠ ⊥) :
    sugenoCapacity μ hjoin hinf F = sInf (μ '' Upsilon (F : Set X)) := by
  classical
  change (@ite I (F = ⊥) (Classical.propDecidable _) 0 _) = _
  simp [hF]

lemma sugenoCapacity_le_of_mem_Upsilon [Nonempty X] {μ : C(X, I) → I}
    (hjoin : IsJoinHomogeneous μ) (hinf : IsInfHomogeneous μ) {F : Closeds X}
    {φ : C(X, I)} (hφ : φ ∈ Upsilon (F : Set X)) :
    sugenoCapacity μ hjoin hinf F ≤ μ φ := by
  by_cases hF : F = ⊥
  · rw [hF, sugenoCapacity_apply_bot]
    exact nonneg'
  · rw [sugenoCapacity_apply_of_ne_bot hjoin hinf hF]
    exact csInf_le (OrderBot.bddBelow _) ⟨φ, hφ, rfl⟩

/-- Representation of any $\vee$-homogeneous and $\wedge$-homogeneous functional
$\mu : C(X, I) \to I$ on a nonempty $T_2$ space as the Sugeno integral with respect to
`sugenoCapacity μ hjoin hinf`. -/
theorem sugenoIntegral_sugenoCapacity [Nonempty X] (μ : C(X, I) → I)
    (hjoin : IsJoinHomogeneous μ) (hinf : IsInfHomogeneous μ) (φ : C(X, I)) :
    sugenoIntegral (sugenoCapacity μ hjoin hinf) φ = μ φ := by
  let ν := sugenoCapacity μ hjoin hinf
  have hmono : Monotone μ := monotone_of_isJoinHomogeneous_isInfHomogeneous hjoin hinf
  have hconst : ∀ c : I, μ (ContinuousMap.const X c) = c :=
    fun c ↦ ((isTHomogeneous_godel_iff (hT := TNorm.continuous_godel)).mpr
      hinf).map_const_of_isNormed hjoin.isNormed c
  have hle_of_lt_one : ∀ s : I, μ φ < s → s < 1 → ν (levelSet φ s) ≤ μ φ := by
    intro s hμs hs1
    by_contra! hlt
    obtain ⟨δ, hμδ, hδ_min⟩ := exists_between_I (lt_min hμs hlt)
    have hδs : δ < s := hδ_min.trans_le (min_le_left _ _)
    have hδν : δ < ν (levelSet φ s) := hδ_min.trans_le (min_le_right _ _)
    obtain ⟨χ, hχ_ups, hμχ_lt⟩ := exists_mem_Upsilon_levelSet_lt hjoin hinf φ hμδ hδs hs1
    have hν_le : ν (levelSet φ s) ≤ μ χ := sugenoCapacity_le_of_mem_Upsilon hjoin hinf hχ_ups
    exact (hν_le.trans_lt hμχ_lt).not_ge hδν.le
  refine le_antisymm (sugenoIntegral_le_iff.mpr fun t ↦ ?_) ?_
  · rcases le_or_gt t (μ φ) with ht | ht
    · exact inf_le_right.trans ht
    · rcases eq_or_lt_of_le (le_one' (t := t)) with rfl | ht1
      · obtain ⟨s, hμs, hs1⟩ := exists_between_I ht
        calc
          ν (levelSet φ 1) ⊓ 1 ≤ ν (levelSet φ 1) := inf_le_left
          _ ≤ ν (levelSet φ s) := ν.mono (levelSet_antitone φ hs1.le)
          _ ≤ μ φ := hle_of_lt_one s hμs hs1
      · exact inf_le_left.trans (hle_of_lt_one t ht ht1)
  · by_contra! hlt
    obtain ⟨c, hbc, hca⟩ := exists_between_I hlt
    have hνc : ν (levelSet φ c) ⊓ c < c := (le_sugenoIntegral ν φ c).trans_lt hbc
    have hν_lt : ν (levelSet φ c) < c := by
      by_contra! hge
      rw [inf_eq_right.mpr hge] at hνc
      exact hνc.false
    by_cases hbot : levelSet φ c = ⊥
    · have hφ_le : φ ≤ ContinuousMap.const X c := by
        intro x
        by_contra! hcx
        have hx : x ∈ (⊥ : Closeds X) := hbot ▸ (hcx.le : x ∈ levelSet φ c)
        exact hx
      exact (hmono hφ_le).not_gt ((hconst c).symm ▸ hca)
    · have hinf_lt : sInf (μ '' Upsilon (levelSet φ c : Set X)) < c := by
        rwa [← sugenoCapacity_apply_of_ne_bot hjoin hinf hbot]
      have hne : (μ '' Upsilon (levelSet φ c : Set X)).Nonempty := ⟨μ 1, 1, one_mem_Upsilon _, rfl⟩
      obtain ⟨_, ⟨χ, hχ_ups, rfl⟩, hχc⟩ := exists_lt_of_csInf_lt hne hinf_lt
      have hφ_le : φ ≤ ContinuousMap.const X c ⊔ χ := by
        rw [ContinuousMap.le_def]
        intro x
        rcases le_or_gt c (φ x) with hcx | hcx
        · have hx1 : χ x = 1 := hχ_ups x hcx
          rw [ContinuousMap.sup_apply, ContinuousMap.const_apply, hx1, sup_eq_right.mpr le_one']
          exact le_one'
        · exact (hcx.le : φ x ≤ c).trans le_sup_left
      have hμ_le : μ φ ≤ c := calc
        μ φ ≤ μ (ContinuousMap.const X c ⊔ χ) := hmono hφ_le
        _ = c ⊔ μ χ := hjoin c χ
        _ = c := sup_eq_left.mpr hχc.le
      exact hμ_le.not_gt hca

end SugenoCapacity

/-! ### Uniqueness and characterization of the Sugeno integral -/

section SugenoCharacterization

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private lemma le_of_forall_sugenoIntegral_le {ν₁ ν₂ : USCCapacity X}
    (h : ∀ φ : C(X, I), sugenoIntegral ν₁ φ ≤ sugenoIntegral ν₂ φ) :
    ∀ F : Closeds X, ν₁ F ≤ ν₂ F := by
  intro F
  by_contra! hlt
  obtain ⟨a, h₂a, ha₁⟩ := exists_between_I hlt
  obtain ⟨O, hFO, hOB⟩ := ν₂.upperSemicontinuous F a h₂a
  obtain ⟨f, hfO, hfF, hf01⟩ :=
    exists_continuous_zero_one_of_isClosed O.isOpen.isClosed_compl F.isClosed
      (disjoint_compl_left_iff_subset.mpr hFO)
  let φ : C(X, I) := ⟨fun x ↦ ⟨f x, hf01 x⟩, f.continuous.subtype_mk _⟩
  have h1 : ν₁ F ≤ sugenoIntegral ν₁ φ := by
    have hlev : F ≤ levelSet φ 1 := fun x hx ↦ by
      change (1 : I) ≤ ⟨f x, hf01 x⟩
      exact Subtype.coe_le_coe.mp (hfF hx).ge
    calc
      ν₁ F ≤ ν₁ (levelSet φ 1) := ν₁.mono hlev
      _ = ν₁ (levelSet φ 1) ⊓ 1 := (inf_eq_left.mpr le_one').symm
      _ ≤ sugenoIntegral ν₁ φ := le_sugenoIntegral ν₁ φ 1
  have h2 : sugenoIntegral ν₂ φ ≤ a := by
    refine sugenoIntegral_le_iff.mpr fun t ↦ ?_
    rcases eq_or_lt_of_le (nonneg' (t := t)) with rfl | ht0
    · exact inf_le_right.trans nonneg'
    · have hsub : (levelSet φ t : Set X) ⊆ O := fun x hx ↦ by
        by_contra hxO
        have hfx0 : f x = 0 := hfO hxO
        have htx : (t : ℝ) ≤ f x := hx
        rw [hfx0] at htx
        exact (unitInterval.coe_pos.mpr ht0).not_ge htx
      let B : Compacts X := ⟨levelSet φ t, (levelSet φ t).isClosed.isCompact⟩
      have hνB : ν₂ (levelSet φ t) < a := hOB B hsub
      exact inf_le_left.trans hνB.le
  exact (h1.trans ((h φ).trans h2)).not_gt ha₁

/-- Two upper-semicontinuous capacities on a compact Hausdorff space whose Sugeno integrals agree
on every $\varphi \in C(X, I)$ are equal. -/
theorem sugenoIntegral_unique {ν₁ ν₂ : USCCapacity X}
    (h : ∀ φ : C(X, I), sugenoIntegral ν₁ φ = sugenoIntegral ν₂ φ) : ν₁ = ν₂ :=
  USCCapacity.ext fun F ↦
    le_antisymm (le_of_forall_sugenoIntegral_le (fun φ ↦ (h φ).le) F)
      (le_of_forall_sugenoIntegral_le (fun φ ↦ (h φ).ge) F)

/-- On a nonempty compact Hausdorff space, `sugenoCapacity` is left inverse to `sugenoIntegral`. -/
@[simp, grind =] lemma sugenoCapacity_sugenoIntegral [Nonempty X] (ν : USCCapacity X)
    (hjoin : IsJoinHomogeneous (sugenoIntegral ν))
    (hinf : IsInfHomogeneous (sugenoIntegral ν)) :
    sugenoCapacity (sugenoIntegral ν) hjoin hinf = ν :=
  sugenoIntegral_unique fun φ ↦
    sugenoIntegral_sugenoCapacity (sugenoIntegral ν) hjoin hinf φ

/-- Characterization of the Sugeno integral on compact Hausdorff spaces: a functional
$\mu : C(X, I) \to I$ is $\vee$-homogeneous and $\wedge$-homogeneous if and only if there exists a
unique upper-semicontinuous capacity $\nu$ such that $\mu = \int_X^{\vee\wedge} -\,d\nu$. -/
theorem sugenoIntegral_characterization (μ : C(X, I) → I) :
    (IsJoinHomogeneous μ ∧ IsInfHomogeneous μ) ↔
      ∃! ν : USCCapacity X, ∀ φ : C(X, I), μ φ = sugenoIntegral ν φ := by
  constructor
  · rintro ⟨hjoin, hinf⟩
    by_cases hne : Nonempty X
    · refine ⟨sugenoCapacity μ hjoin hinf,
        fun φ ↦ (sugenoIntegral_sugenoCapacity μ hjoin hinf φ).symm,
        fun ν hν ↦ ?_⟩
      exact sugenoIntegral_unique fun φ ↦
        ((hν φ).symm.trans (sugenoIntegral_sugenoCapacity μ hjoin hinf φ).symm)
    · have hempty : IsEmpty X := not_nonempty_iff.mp hne
      let z : C(X, I) := ContinuousMap.const X 0
      have hz1 : z = 1 := by ext x; exact isEmptyElim x
      have h0 : μ z = 0 := by
        have hz_inf : constInf 0 z = z := by ext x; exact isEmptyElim x
        calc
          μ z = μ (constInf 0 z) := by rw [hz_inf]
          _ = 0 ⊓ μ z := hinf 0 z
          _ = 0 := inf_eq_left.mpr nonneg'
      have h1 : μ z = 1 := by rw [hz1, hjoin.isNormed]
      exact absurd (h0.symm.trans h1) zero_ne_one
  · rintro ⟨ν, hν, -⟩
    have hμ : μ = sugenoIntegral ν := funext hν
    rw [hμ]
    exact sugenoIntegral_isJoinAndInfHomogeneous ν

/-- For the Gödel t-norm, membership in $\mathcal{T}^\wedge(X)$ on a compact Hausdorff space is
equivalent to $\vee$-homogeneity and $\wedge$-homogeneity. -/
lemma inClassT_godel_iff (μ : C(X, I) → I) :
    InClassT TNorm.godel TNorm.continuous_godel μ ↔
      IsJoinHomogeneous μ ∧ IsInfHomogeneous μ := by
  refine ⟨fun h ↦ ⟨h.inClassB.isJoinHomogeneous, isTHomogeneous_godel_iff.mp h.2.2.2⟩,
    fun h ↦ ?_⟩
  obtain ⟨ν, hν, -⟩ := (sugenoIntegral_characterization μ).mp h
  have hμ : μ = tNormIntegral TNorm.godel ν := by
    funext φ
    rw [hν φ, sugenoIntegral_def]
  simpa [hμ] using tNormIntegral_inClassT TNorm.godel TNorm.continuous_godel ν

end SugenoCharacterization

/-! ### Non-vacuity witnesses on the unit interval -/

section NonVacuity

/-- Concrete non-vacuity witness on `unitInterval`: applying `sugenoIntegral_characterization` to
the Sugeno integrals of the possibility capacity and the Dirac capacity at $0$ yields two distinct
join- and inf-homogeneous functionals with distinct unique representing capacities. -/
lemma sugenoIntegral_characterization_witness_unitInterval :
    (IsJoinHomogeneous (sugenoIntegral (possibilityUSCCapacity (X := I))) ∧
      IsInfHomogeneous (sugenoIntegral (possibilityUSCCapacity (X := I)))) ∧
    (∃! ν : USCCapacity I, ∀ φ : C(I, I),
      sugenoIntegral (possibilityUSCCapacity (X := I)) φ = sugenoIntegral ν φ) ∧
    (IsJoinHomogeneous (sugenoIntegral (diracUSCCapacity (0 : I))) ∧
      IsInfHomogeneous (sugenoIntegral (diracUSCCapacity (0 : I)))) ∧
    (∃! ν : USCCapacity I, ∀ φ : C(I, I),
      sugenoIntegral (diracUSCCapacity (0 : I)) φ = sugenoIntegral ν φ) ∧
    sugenoIntegral (possibilityUSCCapacity (X := I)) ≠
      sugenoIntegral (diracUSCCapacity (0 : I)) := by
  have hposs := sugenoIntegral_isJoinAndInfHomogeneous (possibilityUSCCapacity (X := I))
  have hdirac := sugenoIntegral_isJoinAndInfHomogeneous (diracUSCCapacity (0 : I))
  refine ⟨hposs, (sugenoIntegral_characterization _).mp hposs, hdirac,
    (sugenoIntegral_characterization _).mp hdirac, fun h ↦ ?_⟩
  have heval := congrFun h (ContinuousMap.id I)
  simp only [sugenoIntegral_possibilityUSCCapacity, sugenoIntegral_diracUSCCapacity,
    ContinuousMap.id_apply] at heval
  have htop : sSup (range (ContinuousMap.id I)) = 1 :=
    le_antisymm (csSup_le (range_nonempty _) fun _ _ ↦ le_one')
      (le_csSup (OrderTop.bddAbove _) ⟨1, rfl⟩)
  exact one_ne_zero (htop ▸ heval)

/-- Concrete non-vacuity witness on `unitInterval` for
`monotone_of_isJoinHomogeneous_isInfHomogeneous_real`: clamped evaluation functionals at $0$ and $1$
on $C(I, \mathbb{R})$ are distinct, join-homogeneous, inf-homogeneous, and monotone. -/
theorem monotone_of_isJoinHomogeneous_isInfHomogeneous_real_witness_unitInterval :
    ∃ μ₁ μ₂ : C(I, ℝ) → I,
      (∀ (c : I) (φ : C(I, ℝ)), μ₁ (ContinuousMap.const I (c : ℝ) ⊔ φ) = c ⊔ μ₁ φ) ∧
      (∀ (c : I) (φ : C(I, ℝ)), μ₁ (ContinuousMap.const I (c : ℝ) ⊓ φ) = c ⊓ μ₁ φ) ∧
      Monotone μ₁ ∧
      (∀ (c : I) (φ : C(I, ℝ)), μ₂ (ContinuousMap.const I (c : ℝ) ⊔ φ) = c ⊔ μ₂ φ) ∧
      (∀ (c : I) (φ : C(I, ℝ)), μ₂ (ContinuousMap.const I (c : ℝ) ⊓ φ) = c ⊓ μ₂ φ) ∧
      Monotone μ₂ ∧
      μ₁ ≠ μ₂ := by
  let μ₁ : C(I, ℝ) → I := fun φ ↦ projIccMap (φ 0)
  let μ₂ : C(I, ℝ) → I := fun φ ↦ projIccMap (φ 1)
  have hjoin₁ : ∀ (c : I) (φ : C(I, ℝ)),
      μ₁ (ContinuousMap.const I (c : ℝ) ⊔ φ) = c ⊔ μ₁ φ :=
    fun c φ ↦ projIccMap_sup c (φ 0)
  have hinf₁ : ∀ (c : I) (φ : C(I, ℝ)),
      μ₁ (ContinuousMap.const I (c : ℝ) ⊓ φ) = c ⊓ μ₁ φ :=
    fun c φ ↦ projIccMap_inf c (φ 0)
  have hjoin₂ : ∀ (c : I) (φ : C(I, ℝ)),
      μ₂ (ContinuousMap.const I (c : ℝ) ⊔ φ) = c ⊔ μ₂ φ :=
    fun c φ ↦ projIccMap_sup c (φ 1)
  have hinf₂ : ∀ (c : I) (φ : C(I, ℝ)),
      μ₂ (ContinuousMap.const I (c : ℝ) ⊓ φ) = c ⊓ μ₂ φ :=
    fun c φ ↦ projIccMap_inf c (φ 1)
  refine ⟨μ₁, μ₂, hjoin₁, hinf₁,
    monotone_of_isJoinHomogeneous_isInfHomogeneous_real hjoin₁ hinf₁,
    hjoin₂, hinf₂,
    monotone_of_isJoinHomogeneous_isInfHomogeneous_real hjoin₂ hinf₂, fun h ↦ ?_⟩
  have heval := congrFun h coeUnitMap
  have h0 : μ₁ coeUnitMap = 0 := Set.projIcc_val zero_le_one (0 : I)
  have h1 : μ₂ coeUnitMap = 1 := Set.projIcc_val zero_le_one (1 : I)
  exact zero_ne_one (h0.symm.trans (heval.trans h1))

end NonVacuity

end Papers.arxiv_2208_07152
