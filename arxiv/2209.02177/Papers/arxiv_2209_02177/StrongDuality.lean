module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: The Hung Tran, Ewa Bednarczuk, "Duality for
   Composite Optimization Problem within the Framework of Abstract Convexity", arXiv:2209.02177v1,
   https://arxiv.org/abs/2209.02177v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02177.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Data.EReal.Operations

/-!
# Strong Duality for the Conjugate Dual (`arXiv:2209.02177`, Section 5)

Formalizes Section 5 of The Hung Tran and Ewa Bednarczuk, *Duality for Composite Optimization
Problem within the Framework of Abstract Convexity* (`arXiv:2209.02177`), characterizing zero
duality gap and dual solvability via epigraph decompositions of abstract conjugates, together with
verified counterexamples and sharp repairs for Corollary 5.3(c) and Corollary 5.3(d).

## Main declarations

* Definition 5.1: `phiConjugateEpi`, `epiSum`, `mem_effectiveDomain_of_mem_phiConjugateEpi`.
* Theorem 5.2 (`\label{thm:epi-zero gap}`): `strongDuality_of_epi_decomp`,
  `epi_decomp_of_strongDuality`, `add_comp_mem_phiConjugateEpi`, `strongDuality_iff_epi_decomp`,
  and Remark L1170 (`strongDuality_at_zero_of_epi_decomp`).
* Corollary 5.3 (`\label{cor:epi zero gap}`): `epiSum_subset_phiConjugateEpi`,
  `cor_epi_forward_of_cond_a`, `cor_epi_forward_of_cond_b`,
  `cor_epi_converse_of_cond_c_repaired`, `cor_epi_converse_cond_c_counterexample`,
  `cor_epi_converse_of_cond_d_repaired`, `cor_epi_converse_of_cond_d_eq`,
  `cor_epi_converse_cond_d_counterexample`.
* Remarks L1332--1333: `neg_mem_of_sub_closed`,
  `mem_phiConjugateEpi_iff_sub_const_mem_phiSupport`.

## Source correspondence

Corresponds to `paper3_main.tex` (`arXiv:2209.02177`, L1048--1349):
* Definition 5.1 (L1052--1062): `phiConjugateEpi`, `epiSum`,
  `mem_effectiveDomain_of_mem_phiConjugateEpi`.
* Theorem 5.2 (`\label{thm:epi-zero gap}`, L1073--1155) & Remark (L1170--1182):
  `strongDuality_of_epi_decomp`, `epi_decomp_of_strongDuality`, `add_comp_mem_phiConjugateEpi`,
  `strongDuality_iff_epi_decomp`, `strongDuality_at_zero_of_epi_decomp`.
* Corollary 5.3 (`\label{cor:epi zero gap}`, L1188--1326): `cor_epi_forward_of_cond_a`,
  `cor_epi_forward_of_cond_b`, `cor_epi_converse_of_cond_c_repaired`,
  `cor_epi_converse_cond_c_counterexample`, `cor_epi_converse_of_cond_d_repaired`,
  `cor_epi_converse_of_cond_d_eq`, `cor_epi_converse_cond_d_counterexample`.
* Remark (L1332--1333): `neg_mem_of_sub_closed`,
  `mem_phiConjugateEpi_iff_sub_const_mem_phiSupport`.

## Formalization notes

* Corollary 5.3(c) (L1203, L1278--1298): the inequality-only condition `φ₁ ≤ φ - ψ ∘ L`,
  `φ₂ ≤ ψ ∘ L` does not imply `φ₁ + φ₂ = φ`; disproved in
  `cor_epi_converse_cond_c_counterexample` and repaired with `φ₁ + φ₂ = φ` in
  `cor_epi_converse_of_cond_c_repaired`.
* Corollary 5.3(d) (L1204--1209, L1300--1326): the proof yields `(φ, r + ε₁ + ε₂)` rather than
  `(φ, r)`; disproved in `cor_epi_converse_cond_d_counterexample` and repaired via vertical-shift
  membership in `cor_epi_converse_of_cond_d_repaired` (and exact equality under vertical closure
  in `cor_epi_converse_of_cond_d_eq`).
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2209_02177

/-! ### Definition 5.1: Conjugate Epigraph and Minkowski Sum -/

section EpigraphDefs

variable {X Y : Type*}

/-- **Definition 5.1 (L1052--1062)**: the restricted epigraph
`epi f^*_Φ = {(φ, r) ∈ Φ × ℝ | f^*(φ) ≤ r}` of the abstract conjugate of `f : X → EReal`. -/
def phiConjugateEpi (Φ : Set (X → ℝ)) (f : X → EReal) : Set ((X → ℝ) × ℝ) :=
  {p | p.1 ∈ Φ ∧ p ∈ Convex.epigraph (Convex.phiConjugate f)}

/-- Definitional expansion of `phiConjugateEpi`. -/
theorem phiConjugateEpi_def (Φ : Set (X → ℝ)) (f : X → EReal) :
    phiConjugateEpi Φ f = {p | p.1 ∈ Φ ∧ p ∈ Convex.epigraph (Convex.phiConjugate f)} := by
  unfold phiConjugateEpi; rfl

@[simp, grind =]
theorem mem_phiConjugateEpi_iff {Φ : Set (X → ℝ)} {f : X → EReal} {p : (X → ℝ) × ℝ} :
    p ∈ phiConjugateEpi Φ f ↔ p.1 ∈ Φ ∧ Convex.phiConjugate f p.1 ≤ (p.2 : EReal) := by
  rw [phiConjugateEpi_def]; simp

/-- The Minkowski sum of two epigraph subsets of `(X → ℝ) × ℝ`. -/
def epiSum (A B : Set ((X → ℝ) × ℝ)) : Set ((X → ℝ) × ℝ) :=
  {p | ∃ a ∈ A, ∃ b ∈ B, p.1 = a.1 + b.1 ∧ p.2 = a.2 + b.2}

/-- Definitional expansion of `epiSum`. -/
theorem epiSum_def (A B : Set ((X → ℝ) × ℝ)) :
    epiSum A B = {p | ∃ a ∈ A, ∃ b ∈ B, p.1 = a.1 + b.1 ∧ p.2 = a.2 + b.2} := by
  unfold epiSum; rfl

@[simp, grind =]
theorem mem_epiSum_iff {A B : Set ((X → ℝ) × ℝ)} {p : (X → ℝ) × ℝ} :
    p ∈ epiSum A B ↔ ∃ a ∈ A, ∃ b ∈ B, p.1 = a.1 + b.1 ∧ p.2 = a.2 + b.2 := by
  rw [epiSum_def]; rfl

/-- **Definition 5.1 consequence (L1062)**: when `f` is proper, every `(φ, r) ∈ epi f^*_Φ`
satisfies `φ ∈ Φ` and `φ ∈ dom f^*`. -/
theorem mem_effectiveDomain_of_mem_phiConjugateEpi {Φ : Set (X → ℝ)} {f : X → EReal}
    (hf_prop : Convex.IsProper f) {φ : X → ℝ} {r : ℝ} (hmem : (φ, r) ∈ phiConjugateEpi Φ f) :
    φ ∈ Φ ∧ φ ∈ Convex.effectiveDomain (Convex.phiConjugate f) := by
  rcases mem_phiConjugateEpi_iff.1 hmem with ⟨hφ, hle⟩
  exact ⟨hφ, hf_prop.phiConjugate_ne_bot φ, ne_top_of_le_ne_top (EReal.coe_ne_top r) hle⟩

/-- Private weak-duality bound (Theorem 4.1) for a single dual variable `ψ`. -/
private theorem weak_duality_pointwise {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) (φ : X → ℝ) (ψ : Y → ℝ) :
    Convex.phiConjugate (fun x ↦ f x + g (L x)) φ ≤
      Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ + Convex.phiConjugate g ψ := by
  refine Convex.phiConjugate_le_iff.2 fun x ↦ ?_
  cases hfx : f x with
  | bot => exact absurd hfx (hf_bot x)
  | top => rw [EReal.top_add_of_ne_bot (hg_bot (L x))]; simp [sub_eq_add_neg]
  | coe rf =>
    cases hgx : g (L x) with
    | bot => exact absurd hgx (hg_bot (L x))
    | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot rf)]; simp [sub_eq_add_neg]
    | coe rg =>
      have h1 := Convex.sub_le_phiConjugate (fun z ↦ f z + (ψ (L z) : EReal)) φ x
      have h2 := Convex.sub_le_phiConjugate g ψ (L x)
      rw [hfx] at h1; rw [hgx] at h2
      have hsplit : (φ x : EReal) - ((rf : EReal) + (rg : EReal)) =
          ((φ x : EReal) - ((rf : EReal) + (ψ (L x) : EReal))) +
            ((ψ (L x) : EReal) - (rg : EReal)) := by norm_cast; ring
      rw [hsplit]
      exact add_le_add h1 h2

/-- Private helper: if some `ψ₀ ∈ Ψ` achieves the reverse weak-duality inequality at `φ`, then
strong duality and attainment at `ψ₀` hold. -/
private theorem strongDuality_of_exists_le {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) (φ : X → ℝ) {Ψ : Set (Y → ℝ)}
    {ψ₀ : Y → ℝ} (hψ₀ : ψ₀ ∈ Ψ)
    (hle : Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ + Convex.phiConjugate g ψ₀ ≤
      Convex.phiConjugate (fun x ↦ f x + g (L x)) φ) :
    Convex.phiConjugate (fun x ↦ f x + g (L x)) φ =
        ⨅ ψ ∈ Ψ,
          (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
            Convex.phiConjugate g ψ) ∧
      ∃ ψ₁ ∈ Ψ,
        Convex.phiConjugate (fun x ↦ f x + (ψ₁ (L x) : EReal)) φ +
          Convex.phiConjugate g ψ₁ =
          Convex.phiConjugate (fun x ↦ f x + g (L x)) φ := by
  have hatt : Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
      Convex.phiConjugate g ψ₀ = Convex.phiConjugate (fun x ↦ f x + g (L x)) φ :=
    le_antisymm hle (weak_duality_pointwise hf_bot hg_bot L φ ψ₀)
  have hweak : Convex.phiConjugate (fun x ↦ f x + g (L x)) φ ≤
      ⨅ ψ ∈ Ψ,
        (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ + Convex.phiConjugate g ψ) :=
    le_iInf₂ fun ψ _ ↦ weak_duality_pointwise hf_bot hg_bot L φ ψ
  have hinf_le : (⨅ ψ ∈ Ψ,
      (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
        Convex.phiConjugate g ψ)) ≤ Convex.phiConjugate (fun x ↦ f x + g (L x)) φ :=
    (biInf_le (fun ψ : Y → ℝ ↦
      Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
        Convex.phiConjugate g ψ) hψ₀).trans hatt.le
  exact ⟨le_antisymm hweak hinf_le, ψ₀, hψ₀, hatt⟩

/-- Under feasibility `dom g ∩ L(dom f) ≠ ∅`, `(f + g ∘ L)^*(φ) ≠ ⊥`. -/
private theorem composite_phiConjugate_ne_bot {f : X → EReal} {g : Y → EReal} {L : X → Y}
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty) (φ : X → ℝ) :
    Convex.phiConjugate (fun x ↦ f x + g (L x)) φ ≠ ⊥ := by
  obtain ⟨_, hy, x, hx, rfl⟩ := hfeas
  exact Convex.phiConjugate_ne_bot_of_ne_top (x := x) (EReal.add_ne_top hx.2 hy.2) φ

/-- When `f` is proper, `(f + ψ ∘ L)^*(φ) ≠ ⊥`. -/
private theorem add_coe_phiConjugate_ne_bot {f : X → EReal} (hf_prop : Convex.IsProper f)
    (L : X → Y) (ψ : Y → ℝ) (φ : X → ℝ) :
    Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hf_prop
  exact Convex.phiConjugate_ne_bot_of_ne_top (x := x)
    (EReal.add_ne_top hx.2 (EReal.coe_ne_top _)) φ

/-- Helper: if `a + (c : EReal) ≤ (r : EReal)`, then `a ≤ ((r - c : ℝ) : EReal)`. -/
private theorem ereal_le_sub_of_add_coe_le {a : EReal} {c r : ℝ}
    (h : a + (c : EReal) ≤ (r : EReal)) : a ≤ ((r - c : ℝ) : EReal) := by
  cases a with
  | bot => exact bot_le
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)] at h
    exact absurd h (not_le_of_gt (EReal.coe_lt_top r))
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- Helper: if `a + b ≤ (r : EReal)` with `a ≠ ⊥`, then `b ≠ ⊤`. -/
private theorem ereal_ne_top_right_of_add_le_coe {a b : EReal} {r : ℝ}
    (ha : a ≠ ⊥) (h : a + b ≤ (r : EReal)) : b ≠ ⊤ := by
  intro hb
  rw [hb, EReal.add_top_of_ne_bot ha] at h
  exact not_le_of_gt (EReal.coe_lt_top r) h

end EpigraphDefs

/-! ### Theorem 5.2: Epigraph Characterization of Strong Duality -/

section Theorem52

variable {X Y : Type*}

/-- **Theorem 5.2, `(i) ⇒ (ii)` (`\label{thm:epi-zero gap}`, L1073--1123)**: if every
`(φ, c) ∈ epi (f + g ∘ L)^*_Φ` decomposes as `(φ' + ψ ∘ L, c₁ + c₂)` with `(φ', c₁) ∈ epi f^*_Φ`
and `(ψ, c₂) ∈ epi g^*_Ψ`, then strong duality and attainment hold at every `φ ∈ Φ`. -/
theorem strongDuality_of_epi_decomp {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hΨ_ne : Ψ.Nonempty)
    (hdecomp : ∀ p ∈ phiConjugateEpi Φ (fun x ↦ f x + g (L x)),
      ∃ a ∈ phiConjugateEpi Φ f, ∃ b ∈ phiConjugateEpi Ψ g,
        p.1 = a.1 + b.1 ∘ L ∧ p.2 = a.2 + b.2) :
    ∀ φ ∈ Φ,
      Convex.phiConjugate (fun x ↦ f x + g (L x)) φ =
          ⨅ ψ ∈ Ψ,
            (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
              Convex.phiConjugate g ψ) ∧
        ∃ ψ₀ ∈ Ψ,
          Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
            Convex.phiConjugate g ψ₀ =
            Convex.phiConjugate (fun x ↦ f x + g (L x)) φ := by
  intro φ hφ
  cases hval : Convex.phiConjugate (fun x ↦ f x + g (L x)) φ with
  | bot => exact absurd hval (composite_phiConjugate_ne_bot hfeas φ)
  | top =>
    obtain ⟨ψ₀, hψ₀⟩ := hΨ_ne
    have hres := strongDuality_of_exists_le hf_bot hg_bot L φ hψ₀ (hval ▸ le_top)
    rwa [hval] at hres
  | coe r =>
    have hmem : (φ, r) ∈ phiConjugateEpi Φ (fun x ↦ f x + g (L x)) :=
      mem_phiConjugateEpi_iff.2 ⟨hφ, hval.le⟩
    obtain ⟨⟨φ', c₁⟩, ha, ⟨ψ₀, c₂⟩, hb, hφ_eq, hr_eq⟩ := hdecomp (φ, r) hmem
    rcases mem_phiConjugateEpi_iff.1 ha with ⟨_, hc₁⟩
    rcases mem_phiConjugateEpi_iff.1 hb with ⟨hψ₀, hc₂⟩
    dsimp only at hφ_eq hr_eq hc₁ hc₂ hψ₀
    have hsub_eq : (fun x ↦ φ x - ψ₀ (L x)) = φ' := by
      ext x
      have hx := congrFun hφ_eq x
      simp only [Pi.add_apply, Function.comp_apply] at hx
      linarith
    have hle : Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
        Convex.phiConjugate g ψ₀ ≤ Convex.phiConjugate (fun x ↦ f x + g (L x)) φ := by
      rw [hval, Convex.phiConjugate_add_coe, hsub_eq, hr_eq, EReal.coe_add]
      exact add_le_add hc₁ hc₂
    have hres := strongDuality_of_exists_le hf_bot hg_bot L φ hψ₀ hle
    rwa [hval] at hres

/-- **Theorem 5.2, `(ii) ⇒ (i)` (`\label{thm:epi-zero gap}`, L1134--1155)**: if strong duality
with attainment holds at every `φ ∈ Φ` and `\label{eq:CP cond 1}` holds for every `φ ∈ Φ` and
every attainer `ψBar ∈ Ψ`, then every `(φ, r) ∈ epi (f + g ∘ L)^*_Φ` admits the epigraph
decomposition of Theorem 5.2(i). -/
theorem epi_decomp_of_strongDuality {f : X → EReal} {g : Y → EReal}
    (hf_prop : Convex.IsProper f) (hg_prop : Convex.IsProper g) (L : X → Y)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)}
    (hii : ∀ φ ∈ Φ,
      Convex.phiConjugate (fun x ↦ f x + g (L x)) φ =
          ⨅ ψ ∈ Ψ,
            (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
              Convex.phiConjugate g ψ) ∧
        ∃ ψ₀ ∈ Ψ,
          Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
            Convex.phiConjugate g ψ₀ =
            Convex.phiConjugate (fun x ↦ f x + g (L x)) φ)
    (hcond1 : ∀ φ ∈ Φ, ∀ ψBar ∈ Ψ,
      Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ +
          Convex.phiConjugate g ψBar =
        Convex.phiConjugate (fun x ↦ f x + g (L x)) φ →
      (fun x ↦ φ x - ψBar (L x)) ∈ Φ) :
    ∀ p ∈ phiConjugateEpi Φ (fun x ↦ f x + g (L x)),
      ∃ a ∈ phiConjugateEpi Φ f, ∃ b ∈ phiConjugateEpi Ψ g,
        p.1 = a.1 + b.1 ∘ L ∧ p.2 = a.2 + b.2 := by
  rintro ⟨φ, r⟩ hmem
  rcases mem_phiConjugateEpi_iff.1 hmem with ⟨hφ, hle⟩
  obtain ⟨_, ψBar, hψBar, hatt⟩ := hii φ hφ
  have hsum_le : Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ +
      Convex.phiConjugate g ψBar ≤ (r : EReal) := hatt.le.trans hle
  have hg_ne_top := ereal_ne_top_right_of_add_le_coe
    (add_coe_phiConjugate_ne_bot hf_prop L ψBar φ) hsum_le
  set c₂ : ℝ := (Convex.phiConjugate g ψBar).toReal
  have hc₂_eq : Convex.phiConjugate g ψBar = (c₂ : EReal) :=
    (EReal.coe_toReal hg_ne_top (hg_prop.phiConjugate_ne_bot ψBar)).symm
  rw [hc₂_eq] at hsum_le
  have hc₁_le : Convex.phiConjugate f (fun x ↦ φ x - ψBar (L x)) ≤ ((r - c₂ : ℝ) : EReal) := by
    rw [← Convex.phiConjugate_add_coe]
    exact ereal_le_sub_of_add_coe_le hsum_le
  refine ⟨(fun x ↦ φ x - ψBar (L x), r - c₂),
    mem_phiConjugateEpi_iff.2 ⟨hcond1 φ hφ ψBar hψBar hatt, hc₁_le⟩,
    (ψBar, c₂), mem_phiConjugateEpi_iff.2 ⟨hψBar, hc₂_eq.le⟩, ?_, by ring⟩
  ext x; simp [Pi.add_apply, Function.comp_apply]

/-- **Theorem 5.2 / Remark L1180 (`\label{eq:CP cond}`, L1124--1132)**: if `(φ, c_f) ∈ epi f^*_Φ`,
`(ψ, c_g) ∈ epi g^*_Ψ`, and `φ + ψ ∘ L ∈ Φ`, then `(φ + ψ ∘ L, c_f + c_g) ∈ epi (f + g ∘ L)^*_Φ`.
-/
theorem add_comp_mem_phiConjugateEpi {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} {φ : X → ℝ} {ψ : Y → ℝ} {c_f c_g : ℝ}
    (hφ : (φ, c_f) ∈ phiConjugateEpi Φ f) (hψ : (ψ, c_g) ∈ phiConjugateEpi Ψ g)
    (hclosed : (fun x ↦ φ x + ψ (L x)) ∈ Φ) :
    (fun x ↦ φ x + ψ (L x), c_f + c_g) ∈ phiConjugateEpi Φ (fun x ↦ f x + g (L x)) := by
  rcases mem_phiConjugateEpi_iff.1 hφ with ⟨_, hc_f⟩
  rcases mem_phiConjugateEpi_iff.1 hψ with ⟨_, hc_g⟩
  refine mem_phiConjugateEpi_iff.2 ⟨hclosed, ?_⟩
  calc Convex.phiConjugate (fun x ↦ f x + g (L x)) (fun x ↦ φ x + ψ (L x))
      ≤ Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) (fun x ↦ φ x + ψ (L x)) +
          Convex.phiConjugate g ψ := weak_duality_pointwise hf_bot hg_bot L _ ψ
    _ = Convex.phiConjugate f φ + Convex.phiConjugate g ψ := by
          rw [Convex.phiConjugate_add_coe]
          congr 2; ext x; ring
    _ ≤ (c_f : EReal) + (c_g : EReal) := add_le_add hc_f hc_g
    _ = ((c_f + c_g : ℝ) : EReal) := (EReal.coe_add c_f c_g).symm

/-- **Theorem 5.2 (combined equivalence, `\label{thm:epi-zero gap}` & Remark L1180)**: under
`\label{eq:CP cond}` and `\label{eq:CP cond 1}`, the epigraph equality
`epi (f + g ∘ L)^*_Φ = epi f^*_Φ + B` (where `B = {(ψ ∘ L, c) | (ψ, c) ∈ epi g^*_Ψ}`) is
equivalent to strong duality with attainment at every `φ ∈ Φ`. -/
theorem strongDuality_iff_epi_decomp {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hΨ_ne : Ψ.Nonempty)
    (hcond : ∀ φ ∈ Φ, ∀ ψ ∈ Ψ, (fun x ↦ φ x + ψ (L x)) ∈ Φ)
    (hcond1 : ∀ φ ∈ Φ, ∀ ψ ∈ Ψ, (fun x ↦ φ x - ψ (L x)) ∈ Φ) :
    phiConjugateEpi Φ (fun x ↦ f x + g (L x)) =
        epiSum (phiConjugateEpi Φ f)
          ((fun q : (Y → ℝ) × ℝ ↦ (q.1 ∘ L, q.2)) '' phiConjugateEpi Ψ g) ↔
      ∀ φ ∈ Φ,
        Convex.phiConjugate (fun x ↦ f x + g (L x)) φ =
            ⨅ ψ ∈ Ψ,
              (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
                Convex.phiConjugate g ψ) ∧
          ∃ ψ₀ ∈ Ψ,
            Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
              Convex.phiConjugate g ψ₀ =
              Convex.phiConjugate (fun x ↦ f x + g (L x)) φ := by
  constructor
  · intro heq
    refine strongDuality_of_epi_decomp hf_bot hg_bot L hfeas hΨ_ne fun p hp ↦ ?_
    rw [heq] at hp
    rcases mem_epiSum_iff.1 hp with ⟨a, ha, _, ⟨b, hb, rfl⟩, h1, h2⟩
    exact ⟨a, ha, b, hb, h1, h2⟩
  · intro hii
    obtain ⟨_, hy, x₀, hx₀, rfl⟩ := hfeas
    refine Subset.antisymm ?_ ?_
    · intro p hp
      obtain ⟨a, ha, b, hb, h1, h2⟩ :=
        epi_decomp_of_strongDuality ⟨x₀, hx₀⟩ ⟨L x₀, hy⟩ L hii
          (fun φ hφ ψBar hψBar _ ↦ hcond1 φ hφ ψBar hψBar) p hp
      exact mem_epiSum_iff.2 ⟨a, ha, (b.1 ∘ L, b.2), ⟨b, hb, rfl⟩, h1, h2⟩
    · rintro ⟨φ, r⟩ hp
      rcases mem_epiSum_iff.1 hp with ⟨⟨φ', c₁⟩, ha, _, ⟨⟨ψ, c₂⟩, hb, rfl⟩, h1, h2⟩
      have hmem := add_comp_mem_phiConjugateEpi hf_bot hg_bot L ha hb
        (hcond φ' (mem_phiConjugateEpi_iff.1 ha).1 ψ (mem_phiConjugateEpi_iff.1 hb).1)
      have hpair : (φ, r) = (fun x ↦ φ' x + ψ (L x), c₁ + c₂) := Prod.ext h1 h2
      rwa [hpair]

/-- **Remark L1170**: evaluating Theorem 5.2 at `0 ∈ Φ` gives strong duality `val(CP) = val(DCP)`
and dual solvability for the conjugate dual problem `(DCP)`. -/
theorem strongDuality_at_zero_of_epi_decomp [AddCommGroup Y] {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (h0 : (0 : X → ℝ) ∈ Φ) (hΨ_ne : Ψ.Nonempty)
    (hdecomp : ∀ p ∈ phiConjugateEpi Φ (fun x ↦ f x + g (L x)),
      ∃ a ∈ phiConjugateEpi Φ f, ∃ b ∈ phiConjugateEpi Ψ g,
        p.1 = a.1 + b.1 ∘ L ∧ p.2 = a.2 + b.2) :
    primalVal f g L = dualVal f g L Ψ ∧
      ∃ ψ₀ ∈ Ψ, -couplingConjugate f g L 0 ψ₀ = primalVal f g L := by
  obtain ⟨heq, ψ₀, hψ₀, hatt⟩ :=
    strongDuality_of_epi_decomp hf_bot hg_bot L hfeas hΨ_ne hdecomp 0 h0
  refine ⟨?_, ψ₀, hψ₀, ?_⟩
  · rw [primalVal_eq_neg_phiConjugate_zero, dualVal_eq_neg_iInf hf_bot hg_bot L Ψ, heq]
  · rw [couplingConjugate_eq_add hf_bot hg_bot L 0 ψ₀, hatt, ← primalVal_eq_neg_phiConjugate_zero]

end Theorem52

/-! ### Corollary 5.3: Epigraph Additivity, Counterexamples, and Sharp Repairs -/

section Corollary53

variable {X Y : Type*}

/-- **Corollary 5.3 proof (L1259--1268)**: when `Φ` is closed under addition,
`epi f^*_Φ + epi (g ∘ L)^*_Φ ⊆ epi (f + g ∘ L)^*_Φ`. -/
theorem epiSum_subset_phiConjugateEpi {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y) {Φ : Set (X → ℝ)}
    (hΦ_add : ∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ + φ₂ ∈ Φ) :
    epiSum (phiConjugateEpi Φ f) (phiConjugateEpi Φ (g ∘ L)) ⊆
      phiConjugateEpi Φ (fun x ↦ f x + g (L x)) := by
  rintro ⟨φ, r⟩ hp
  rcases mem_epiSum_iff.1 hp with ⟨⟨φ₁, c₁⟩, ha, ⟨φ₂, c₂⟩, hb, h1, h2⟩
  rcases mem_phiConjugateEpi_iff.1 ha with ⟨hφ₁, hc₁⟩
  rcases mem_phiConjugateEpi_iff.1 hb with ⟨hφ₂, hc₂⟩
  refine mem_phiConjugateEpi_iff.2 ⟨h1 ▸ hΦ_add φ₁ hφ₁ φ₂ hφ₂, ?_⟩
  rw [h1, h2, EReal.coe_add]
  refine (Convex.phiConjugate_le_iff.2 fun x ↦ ?_).trans (add_le_add hc₁ hc₂)
  cases hfx : f x with
  | bot => exact absurd hfx (hf_bot x)
  | top => rw [EReal.top_add_of_ne_bot (hg_bot (L x))]; simp [sub_eq_add_neg]
  | coe rf =>
    cases hgx : g (L x) with
    | bot => exact absurd hgx (hg_bot (L x))
    | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot rf)]; simp [sub_eq_add_neg]
    | coe rg =>
      have hle1 := Convex.sub_le_phiConjugate f φ₁ x
      have hle2 := Convex.sub_le_phiConjugate (g ∘ L) φ₂ x
      rw [hfx] at hle1; rw [Function.comp_apply, hgx] at hle2
      have hsplit : (((φ₁ + φ₂) x : ℝ) : EReal) - ((rf : EReal) + (rg : EReal)) =
          ((φ₁ x : EReal) - (rf : EReal)) + ((φ₂ x : EReal) - (rg : EReal)) := by
        simp only [Pi.add_apply]; norm_cast; ring
      rw [hsplit]
      exact add_le_add hle1 hle2

/-- **Corollary 5.3(a) (`\label{cor:epi zero gap}`, L1201, L1216--1248)**: under condition (a) and
the epigraph inclusion `epi (f + g ∘ L)^*_Φ ⊆ epi f^*_Φ + epi (g ∘ L)^*_Φ`, strong duality with
attainment holds at every `φ ∈ Φ`. -/
theorem cor_epi_forward_of_cond_a {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)} (hΨ_ne : Ψ.Nonempty)
    (hepi : phiConjugateEpi Φ (fun x ↦ f x + g (L x)) ⊆
      epiSum (phiConjugateEpi Φ f) (phiConjugateEpi Φ (g ∘ L)))
    (ha : ∀ p ∈ phiConjugateEpi Φ (g ∘ L),
      ∃ ψ ∈ Ψ, (∀ x, p.1 x ≤ ψ (L x)) ∧ Convex.phiConjugate g ψ ≤ (p.2 : EReal)) :
    ∀ φ ∈ Φ,
      Convex.phiConjugate (fun x ↦ f x + g (L x)) φ =
          ⨅ ψ ∈ Ψ,
            (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
              Convex.phiConjugate g ψ) ∧
        ∃ ψ₀ ∈ Ψ,
          Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
            Convex.phiConjugate g ψ₀ =
            Convex.phiConjugate (fun x ↦ f x + g (L x)) φ := by
  intro φ hφ
  cases hval : Convex.phiConjugate (fun x ↦ f x + g (L x)) φ with
  | bot => exact absurd hval (composite_phiConjugate_ne_bot hfeas φ)
  | top =>
    obtain ⟨ψ₀, hψ₀⟩ := hΨ_ne
    have hres := strongDuality_of_exists_le hf_bot hg_bot L φ hψ₀ (hval ▸ le_top)
    rwa [hval] at hres
  | coe r =>
    have hmem : (φ, r) ∈ phiConjugateEpi Φ (fun x ↦ f x + g (L x)) :=
      mem_phiConjugateEpi_iff.2 ⟨hφ, hval.le⟩
    rcases mem_epiSum_iff.1 (hepi hmem) with ⟨⟨φ₁, c₁⟩, h1, ⟨φ₂, c₂⟩, h2, hφ_eq, hr_eq⟩
    obtain ⟨ψ₀, hψ₀, hle_ψ₀, hg_le⟩ := ha (φ₂, c₂) h2
    dsimp only at hφ_eq hr_eq hle_ψ₀ hg_le
    have hφ_sub : (fun x ↦ φ x - ψ₀ (L x)) ≤ φ₁ := fun x ↦ by
      have hx := congrFun hφ_eq x
      simp only [Pi.add_apply] at hx
      linarith [hle_ψ₀ x]
    have hle : Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
        Convex.phiConjugate g ψ₀ ≤ Convex.phiConjugate (fun x ↦ f x + g (L x)) φ := by
      rw [hval, Convex.phiConjugate_add_coe, hr_eq, EReal.coe_add]
      exact add_le_add
        ((Convex.phiConjugate_mono_elem f hφ_sub).trans (mem_phiConjugateEpi_iff.1 h1).2) hg_le
    have hres := strongDuality_of_exists_le hf_bot hg_bot L φ hψ₀ hle
    rwa [hval] at hres

/-- **Corollary 5.3(b) (`\label{cor:epi zero gap}`, L1202, L1249--1257)**: condition (b) directly
implies strong duality with attainment at every `φ ∈ Φ` (hence in particular `(i) ⇒ (ii)`). -/
theorem cor_epi_forward_of_cond_b {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)}
    (hb : ∃ ψ ∈ Ψ, Convex.phiConjugate g ψ ≤ 0 ∧ ∀ x, g (L x) ≤ (ψ (L x) : EReal)) :
    ∀ φ ∈ Φ,
      Convex.phiConjugate (fun x ↦ f x + g (L x)) φ =
          ⨅ ψ ∈ Ψ,
            (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
              Convex.phiConjugate g ψ) ∧
        ∃ ψ₀ ∈ Ψ,
          Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
            Convex.phiConjugate g ψ₀ =
            Convex.phiConjugate (fun x ↦ f x + g (L x)) φ := by
  obtain ⟨ψ₀, hψ₀, hg_le, hdom⟩ := hb
  intro φ _
  refine strongDuality_of_exists_le hf_bot hg_bot L φ hψ₀ ?_
  have hanti : Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ ≤
      Convex.phiConjugate (fun x ↦ f x + g (L x)) φ :=
    Convex.phiConjugate_antitone (fun x ↦ add_le_add (le_refl _) (hdom x)) φ
  simpa only [add_zero] using add_le_add hanti hg_le

/-- **Corollary 5.3(c), repaired (`\label{cor:epi zero gap}`, L1203, L1278--1298)**: when `Φ` is
closed under addition, strong duality with attainment holds, and the decomposition in (c) is
strengthened with `φ₁ + φ₂ = p.1`, exact epigraph additivity holds. -/
theorem cor_epi_converse_of_cond_c_repaired {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (L : X → Y)
    (hfeas : (Convex.effectiveDomain g ∩ L '' Convex.effectiveDomain f).Nonempty)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)}
    (hΦ_add : ∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ + φ₂ ∈ Φ)
    (hii : ∀ φ ∈ Φ,
      Convex.phiConjugate (fun x ↦ f x + g (L x)) φ =
          ⨅ ψ ∈ Ψ,
            (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
              Convex.phiConjugate g ψ) ∧
        ∃ ψ₀ ∈ Ψ,
          Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
            Convex.phiConjugate g ψ₀ =
            Convex.phiConjugate (fun x ↦ f x + g (L x)) φ)
    (hc : ∀ p ∈ phiConjugateEpi Φ (fun x ↦ f x + g (L x)), ∀ ψBar ∈ Ψ,
      Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) p.1 +
          Convex.phiConjugate g ψBar =
        Convex.phiConjugate (fun x ↦ f x + g (L x)) p.1 →
      ∃ φ₁ ∈ Φ, ∃ φ₂ ∈ Φ,
        φ₁ + φ₂ = p.1 ∧ (∀ x, φ₁ x ≤ p.1 x - ψBar (L x)) ∧ (∀ x, φ₂ x ≤ ψBar (L x))) :
    phiConjugateEpi Φ (fun x ↦ f x + g (L x)) =
      epiSum (phiConjugateEpi Φ f) (phiConjugateEpi Φ (g ∘ L)) := by
  obtain ⟨_, hy₀, x₀, hx₀, rfl⟩ := hfeas
  refine Subset.antisymm ?_ (epiSum_subset_phiConjugateEpi hf_bot hg_bot L hΦ_add)
  rintro ⟨φ, r⟩ hmem
  rcases mem_phiConjugateEpi_iff.1 hmem with ⟨hφ, hle⟩
  obtain ⟨_, ψBar, hψBar, hatt⟩ := hii φ hφ
  obtain ⟨φ₁, hφ₁, φ₂, hφ₂, hsum_φ, hle1, hle2⟩ := hc (φ, r) hmem ψBar hψBar hatt
  have hf_le : Convex.phiConjugate f φ₁ ≤
      Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ := by
    rw [Convex.phiConjugate_add_coe]; exact Convex.phiConjugate_mono_elem f hle1
  have hg_le : Convex.phiConjugate (g ∘ L) φ₂ ≤ Convex.phiConjugate g ψBar :=
    Convex.phiConjugate_le_iff.2 fun x ↦
      (EReal.sub_le_sub (EReal.coe_le_coe_iff.2 (hle2 x)) (le_refl _)).trans
        (Convex.sub_le_phiConjugate g ψBar (L x))
  have hadd_le : Convex.phiConjugate f φ₁ + Convex.phiConjugate (g ∘ L) φ₂ ≤ (r : EReal) :=
    (add_le_add hf_le hg_le).trans (hatt.le.trans hle)
  have hg_ne_top := ereal_ne_top_right_of_add_le_coe
    (Convex.phiConjugate_ne_bot_of_ne_top hx₀.2 φ₁) hadd_le
  set c₂ : ℝ := (Convex.phiConjugate (g ∘ L) φ₂).toReal
  have hc₂_eq : Convex.phiConjugate (g ∘ L) φ₂ = (c₂ : EReal) :=
    (EReal.coe_toReal hg_ne_top (Convex.phiConjugate_ne_bot_of_ne_top (x := x₀) hy₀.2 φ₂)).symm
  rw [hc₂_eq] at hadd_le
  exact mem_epiSum_iff.2 ⟨(φ₁, r - c₂),
    mem_phiConjugateEpi_iff.2 ⟨hφ₁, ereal_le_sub_of_add_coe_le hadd_le⟩,
    (φ₂, c₂), mem_phiConjugateEpi_iff.2 ⟨hφ₂, hc₂_eq.le⟩, hsum_φ.symm, by ring⟩

/-- **Counterexample to unamended Corollary 5.3(c) (L1203, L1278--1298)**: on `X = Y = ℝ` with
`L = id`, `Φ = {const}`, `Ψ = {a · sin + c}`, `f = sin`, `g = -sin`, all standing assumptions,
strong duality `(ii)`, and unamended `(c)` hold, yet `(0, 0) ∈ epi (f + g)^*_Φ` fails to lie in
`epi f^*_Φ + epi g^*_Φ`. -/
theorem cor_epi_converse_cond_c_counterexample :
    let Φ : Set (ℝ → ℝ) := {φ | ∃ c : ℝ, φ = fun _ ↦ c}
    let Ψ : Set (ℝ → ℝ) := {ψ | ∃ (a c : ℝ), ψ = fun x ↦ a * Real.sin x + c}
    let f : ℝ → EReal := fun x ↦ ((Real.sin x : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ ((-Real.sin y : ℝ) : EReal)
    (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧ Convex.IsProper f ∧ Convex.IsProper g ∧
      (Convex.effectiveDomain g ∩ id '' Convex.effectiveDomain f).Nonempty ∧
      Ψ.Nonempty ∧ (∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ + φ₂ ∈ Φ) ∧
      (∀ φ ∈ Φ,
        Convex.phiConjugate (fun x ↦ f x + g (id x)) φ =
            ⨅ ψ ∈ Ψ,
              (Convex.phiConjugate (fun x ↦ f x + (ψ (id x) : EReal)) φ +
                Convex.phiConjugate g ψ) ∧
          ∃ ψ₀ ∈ Ψ,
            Convex.phiConjugate (fun x ↦ f x + (ψ₀ (id x) : EReal)) φ +
              Convex.phiConjugate g ψ₀ =
              Convex.phiConjugate (fun x ↦ f x + g (id x)) φ) ∧
      (∀ p ∈ phiConjugateEpi Φ (fun x ↦ f x + g (id x)), ∀ ψ ∈ Ψ,
        ∃ φ₁ ∈ Φ, ∃ φ₂ ∈ Φ,
          (∀ x, φ₁ x ≤ p.1 x - ψ (id x)) ∧ (∀ x, φ₂ x ≤ ψ (id x))) ∧
      ((0 : ℝ → ℝ), (0 : ℝ)) ∈ phiConjugateEpi Φ (fun x ↦ f x + g (id x)) ∧
      ((0 : ℝ → ℝ), (0 : ℝ)) ∉ epiSum (phiConjugateEpi Φ f) (phiConjugateEpi Φ (g ∘ id)) := by
  intro Φ Ψ f g
  have hf_bot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ y, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hfg_zero : ∀ x : ℝ, f x + g (id x) = 0 := fun x ↦ by
    change ((Real.sin x : ℝ) : EReal) + ((-Real.sin x : ℝ) : EReal) = 0
    rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
  refine ⟨hf_bot, hg_bot, ⟨0, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    ⟨0, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    ⟨0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, 0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, rfl⟩,
    ⟨fun _ ↦ 0, 0, 0, by ext x; simp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, by ext x; simp⟩
  · intro φ _
    let ψ₀ : ℝ → ℝ := fun y ↦ -Real.sin y
    have hψ₀ : ψ₀ ∈ Ψ := ⟨-1, 0, by ext y; simp [ψ₀]⟩
    refine strongDuality_of_exists_le hf_bot hg_bot id φ hψ₀ ?_
    have hgψ₀ : Convex.phiConjugate g ψ₀ ≤ 0 := Convex.phiConjugate_le_iff.2 fun y ↦ by
      change ((-Real.sin y : ℝ) : EReal) - ((-Real.sin y : ℝ) : EReal) ≤ 0
      rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
    simpa only [add_zero] using add_le_add
      (le_refl (Convex.phiConjugate (fun x ↦ f x + g (id x)) φ)) hgψ₀
  · rintro ⟨_, r⟩ hmem _ ⟨a, d, rfl⟩
    rcases (mem_phiConjugateEpi_iff.1 hmem).1 with ⟨c, rfl⟩
    refine ⟨fun _ ↦ c - |a| - d, ⟨c - |a| - d, rfl⟩,
      fun _ ↦ -|a| + d, ⟨-|a| + d, rfl⟩, fun x ↦ ?_, fun x ↦ ?_⟩
    · have hbd : |a * Real.sin x| ≤ |a| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one x)
      dsimp only [id_eq]; linarith [(abs_le.1 hbd).2]
    · have hbd : |a * Real.sin x| ≤ |a| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_sin_le_one x)
      dsimp only [id_eq]; linarith [(abs_le.1 hbd).1]
  · refine mem_phiConjugateEpi_iff.2 ⟨⟨0, by ext x; simp⟩, ?_⟩
    exact Convex.phiConjugate_le_iff.2 fun x ↦ by rw [hfg_zero x]; simp
  · intro hsum
    rcases mem_epiSum_iff.1 hsum with ⟨⟨φ₁, c₁⟩, h1, ⟨φ₂, c₂⟩, h2, hφ_eq, hr_eq⟩
    rcases mem_phiConjugateEpi_iff.1 h1 with ⟨⟨d₁, rfl⟩, hc₁⟩
    rcases mem_phiConjugateEpi_iff.1 h2 with ⟨⟨d₂, rfl⟩, hc₂⟩
    have hd : d₁ + d₂ = 0 := by simpa using (congrFun hφ_eq 0).symm
    have h1_pt := (Convex.sub_le_phiConjugate f (fun _ ↦ d₁) (-(Real.pi / 2))).trans hc₁
    have h2_pt := (Convex.sub_le_phiConjugate (g ∘ id) (fun _ ↦ d₂) (Real.pi / 2)).trans hc₂
    simp only [f, g, Function.comp_apply, id_eq, Real.sin_neg, Real.sin_pi_div_two] at h1_pt h2_pt
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h1_pt h2_pt
    linarith

/-- **Corollary 5.3(d), repaired (`\label{cor:epi zero gap}`, L1204--1209, L1300--1326)**: when
`Φ - Φ ⊆ Φ`, strong duality with attainment holds, and condition (d) holds at attainers `ψBar`,
every `(φ, r) ∈ epi (f + g ∘ L)^*_Φ` has every strictly raised shift `(φ, r + δ)` (`δ > 0`) in
`epi f^*_Φ + epi (g ∘ L)^*_Φ`. -/
theorem cor_epi_converse_of_cond_d_repaired {f : X → EReal} {g : Y → EReal}
    (hf_prop : Convex.IsProper f) (L : X → Y) {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)}
    (hΦ_sub : ∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ - φ₂ ∈ Φ)
    (hii : ∀ φ ∈ Φ,
      Convex.phiConjugate (fun x ↦ f x + g (L x)) φ =
          ⨅ ψ ∈ Ψ,
            (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
              Convex.phiConjugate g ψ) ∧
        ∃ ψ₀ ∈ Ψ,
          Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
            Convex.phiConjugate g ψ₀ =
            Convex.phiConjugate (fun x ↦ f x + g (L x)) φ)
    (hd : ∀ φ ∈ Φ, ∀ ψBar ∈ Ψ,
      Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ +
          Convex.phiConjugate g ψBar =
        Convex.phiConjugate (fun x ↦ f x + g (L x)) φ →
      ∀ ε₁ > 0, ∀ ε₂ > 0,
        ∃ x₀ : X, ∃ φ₂ ∈ Convex.phiEpsSubdiff Φ (g ∘ L) ε₂ x₀,
          ∀ z : X, ψBar (L z) - φ₂ z < ψBar (L x₀) - φ₂ x₀ + ε₁) :
    ∀ p ∈ phiConjugateEpi Φ (fun x ↦ f x + g (L x)), ∀ δ > 0,
      (p.1, p.2 + δ) ∈ epiSum (phiConjugateEpi Φ f) (phiConjugateEpi Φ (g ∘ L)) := by
  rintro ⟨φ, r⟩ hmem δ hδ
  rcases mem_phiConjugateEpi_iff.1 hmem with ⟨hφ, hle⟩
  obtain ⟨_, ψBar, hψBar, hatt⟩ := hii φ hφ
  obtain ⟨x₀, φ₂, hφ₂_sub, hsup_lt⟩ :=
    hd φ hφ ψBar hψBar hatt (δ / 2) (half_pos hδ) (δ / 2) (half_pos hδ)
  rcases Convex.mem_phiEpsSubdiff_iff.1 hφ₂_sub with ⟨hφ₂_Φ, hx₀_dom, _⟩
  have hfy := (Convex.mem_phiEpsSubdiff_iff_add_phiConjugate_le hx₀_dom hφ₂_Φ).1 hφ₂_sub
  set rg : ℝ := (g (L x₀)).toReal
  have hrg : g (L x₀) = (rg : EReal) := (EReal.coe_toReal hx₀_dom.2 hx₀_dom.1).symm
  have hsum_le : Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ +
      Convex.phiConjugate g ψBar ≤ (r : EReal) := hatt.le.trans hle
  have hf_ne_bot := add_coe_phiConjugate_ne_bot hf_prop L ψBar φ
  have hg_ne_bot : Convex.phiConjugate g ψBar ≠ ⊥ :=
    Convex.phiConjugate_ne_bot_of_ne_top (x := L x₀) hx₀_dom.2 ψBar
  set a : ℝ := (Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ).toReal
  set b : ℝ := (Convex.phiConjugate g ψBar).toReal
  have hf_ne_top : Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ ≠ ⊤ :=
    ereal_ne_top_right_of_add_le_coe hg_ne_bot (by rwa [add_comm])
  have ha_eq : Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ = (a : EReal) :=
    (EReal.coe_toReal hf_ne_top hf_ne_bot).symm
  have hb_eq : Convex.phiConjugate g ψBar = (b : EReal) :=
    (EReal.coe_toReal (ereal_ne_top_right_of_add_le_coe hf_ne_bot hsum_le) hg_ne_bot).symm
  have hab_le : a + b ≤ r := by
    rw [ha_eq, hb_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsum_le; exact hsum_le
  have hb_ge : ψBar (L x₀) - rg ≤ b := by
    have hpt := Convex.sub_le_phiConjugate g ψBar (L x₀)
    rw [hrg, hb_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hpt; exact hpt
  have hφ₂_le : Convex.phiConjugate (g ∘ L) φ₂ ≤ ((φ₂ x₀ + δ / 2 - rg : ℝ) : EReal) := by
    rw [Function.comp_apply, hrg, add_comm, ← EReal.coe_add] at hfy
    exact ereal_le_sub_of_add_coe_le hfy
  set c₂ : ℝ := (Convex.phiConjugate (g ∘ L) φ₂).toReal
  have hc₂_eq : Convex.phiConjugate (g ∘ L) φ₂ = (c₂ : EReal) :=
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hφ₂_le)
      (Convex.phiConjugate_ne_bot_of_ne_top (x := x₀) hx₀_dom.2 φ₂)).symm
  have hc₂_le : c₂ ≤ φ₂ x₀ + δ / 2 - rg := EReal.coe_le_coe_iff.1 (hc₂_eq ▸ hφ₂_le)
  have hφ₁_le : Convex.phiConjugate f (φ - φ₂) ≤ ((r + δ - c₂ : ℝ) : EReal) := by
    refine Convex.phiConjugate_le_iff.2 fun z ↦ ?_
    have hz_pt := Convex.sub_le_phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ z
    rw [ha_eq] at hz_pt
    cases hfz : f z with
    | bot => rw [hfz] at hz_pt; simp [sub_eq_add_neg] at hz_pt
    | top => simp [sub_eq_add_neg]
    | coe rf =>
      rw [hfz, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hz_pt
      rw [Pi.sub_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [hsup_lt z]
  refine mem_epiSum_iff.2 ⟨(φ - φ₂, r + δ - c₂),
    mem_phiConjugateEpi_iff.2 ⟨hΦ_sub φ hφ φ₂ hφ₂_Φ, hφ₁_le⟩,
    (φ₂, c₂), mem_phiConjugateEpi_iff.2 ⟨hφ₂_Φ, hc₂_eq.le⟩, ?_, by ring⟩
  ext x; simp

/-- **Corollary 5.3(d), exact equality under vertical closure**: combining
`cor_epi_converse_of_cond_d_repaired` with vertical closure of `epi f^*_Φ + epi (g ∘ L)^*_Φ` and
`Φ + Φ ⊆ Φ` yields exact epigraph additivity. -/
theorem cor_epi_converse_of_cond_d_eq {f : X → EReal} {g : Y → EReal}
    (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ y, g y ≠ ⊥) (hf_prop : Convex.IsProper f) (L : X → Y)
    {Φ : Set (X → ℝ)} {Ψ : Set (Y → ℝ)}
    (hΦ_add : ∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ + φ₂ ∈ Φ)
    (hΦ_sub : ∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ - φ₂ ∈ Φ)
    (hii : ∀ φ ∈ Φ,
      Convex.phiConjugate (fun x ↦ f x + g (L x)) φ =
          ⨅ ψ ∈ Ψ,
            (Convex.phiConjugate (fun x ↦ f x + (ψ (L x) : EReal)) φ +
              Convex.phiConjugate g ψ) ∧
        ∃ ψ₀ ∈ Ψ,
          Convex.phiConjugate (fun x ↦ f x + (ψ₀ (L x) : EReal)) φ +
            Convex.phiConjugate g ψ₀ =
            Convex.phiConjugate (fun x ↦ f x + g (L x)) φ)
    (hd : ∀ φ ∈ Φ, ∀ ψBar ∈ Ψ,
      Convex.phiConjugate (fun x ↦ f x + (ψBar (L x) : EReal)) φ +
          Convex.phiConjugate g ψBar =
        Convex.phiConjugate (fun x ↦ f x + g (L x)) φ →
      ∀ ε₁ > 0, ∀ ε₂ > 0,
        ∃ x₀ : X, ∃ φ₂ ∈ Convex.phiEpsSubdiff Φ (g ∘ L) ε₂ x₀,
          ∀ z : X, ψBar (L z) - φ₂ z < ψBar (L x₀) - φ₂ x₀ + ε₁)
    (hclosed : ∀ φ r,
      (∀ δ > 0, (φ, r + δ) ∈ epiSum (phiConjugateEpi Φ f) (phiConjugateEpi Φ (g ∘ L))) →
      (φ, r) ∈ epiSum (phiConjugateEpi Φ f) (phiConjugateEpi Φ (g ∘ L))) :
    phiConjugateEpi Φ (fun x ↦ f x + g (L x)) =
      epiSum (phiConjugateEpi Φ f) (phiConjugateEpi Φ (g ∘ L)) :=
  Subset.antisymm
    (fun ⟨φ, r⟩ hp ↦ hclosed φ r fun δ hδ ↦
      cor_epi_converse_of_cond_d_repaired hf_prop L hΦ_sub hii hd (φ, r) hp δ hδ)
    (epiSum_subset_phiConjugateEpi hf_bot hg_bot L hΦ_add)

/-- Helper: `z ↦ m * arctan z + d` comes within any `ε > 0` of its supremum on `ℝ`. -/
private theorem exists_arctan_near_sup (m d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ,
      (⨆ z : ℝ, ((m * Real.arctan z + d : ℝ) : EReal)) <
        ((m * Real.arctan x₀ + d + ε : ℝ) : EReal) := by
  by_cases hm : m = 0
  · refine ⟨0, (iSup_le (a := (d : EReal)) fun z ↦ by simp [hm]).trans_lt
      (EReal.coe_lt_coe_iff.2 (by simp [hm]; linarith))⟩
  · set a : ℝ := |m|
    have ha : 0 < a := abs_pos.2 hm
    set θ : ℝ := max 0 (Real.pi / 2 - ε / (2 * a))
    have hθ_nonneg : 0 ≤ θ := le_max_left _ _
    have hθ_lt : θ < Real.pi / 2 := max_lt (by positivity)
      (sub_lt_self _ (div_pos hε (by positivity)))
    set s : ℝ := if 0 < m then 1 else -1
    have hms : m * (s * θ) = a * θ := by
      by_cases hpos : 0 < m
      · simp only [s, hpos, ↓reduceIte, a, abs_of_pos hpos]; ring
      · have hneg : m < 0 := lt_of_le_of_ne (not_lt.1 hpos) hm
        simp only [s, hpos, ↓reduceIte, a, abs_of_neg hneg]; ring
    have hsθ_lo : -(Real.pi / 2) < s * θ := by
      by_cases hpos : 0 < m <;> simp only [s, hpos, ↓reduceIte] <;> linarith
    have hsθ_hi : s * θ < Real.pi / 2 := by
      by_cases hpos : 0 < m <;> simp only [s, hpos, ↓reduceIte] <;> linarith
    refine ⟨Real.tan (s * θ), ?_⟩
    have hsup_le : (⨆ z : ℝ, ((m * Real.arctan z + d : ℝ) : EReal)) ≤
        ((a * (Real.pi / 2) + d : ℝ) : EReal) := by
      refine iSup_le fun z ↦ EReal.coe_le_coe_iff.2 ?_
      have habs : |m * Real.arctan z| ≤ a * (Real.pi / 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan z).le, (Real.arctan_lt_pi_div_two z).le⟩)
          ha.le
      linarith [(abs_le.1 habs).2]
    refine hsup_le.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
    rw [Real.arctan_tan hsθ_lo hsθ_hi, hms]
    have hθ_ge : Real.pi / 2 - ε / (2 * a) ≤ θ := le_max_right _ _
    have hprod : a * (Real.pi / 2 - ε / (2 * a)) = a * (Real.pi / 2) - ε / 2 := by
      field_simp [ha.ne']
    nlinarith

/-- **Counterexample to unamended Corollary 5.3(d) (L1204--1209, L1300--1326)**: on `X = Y = ℝ`
with `L = id`, `Φ = {q · arctan + c | q ∈ ℚ}`, `Ψ = {a · arctan + c | a ∈ ℝ}`,
`f(x) = -√2 · arctan x`, `g(y) = √2 · arctan y`, all standing assumptions, `Φ - Φ ⊆ Φ`, strong
duality `(ii)`, and condition `(d)` in its strong supremum form hold, yet
`(0, 0) ∈ epi (f + g)^*_Φ` does not belong to `epi f^*_Φ + epi g^*_Φ`. -/
theorem cor_epi_converse_cond_d_counterexample :
    ∃ (Φ Ψ : Set (ℝ → ℝ)) (f g : ℝ → EReal),
      (∀ x, f x ≠ ⊥) ∧ (∀ y, g y ≠ ⊥) ∧ Convex.IsProper f ∧ Convex.IsProper g ∧
      (Convex.effectiveDomain g ∩ id '' Convex.effectiveDomain f).Nonempty ∧
      Ψ.Nonempty ∧
      (∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ + φ₂ ∈ Φ) ∧
      (∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ - φ₂ ∈ Φ) ∧
      (∀ φ ∈ Φ,
        Convex.phiConjugate (fun x ↦ f x + g (id x)) φ =
            ⨅ ψ ∈ Ψ,
              (Convex.phiConjugate (fun x ↦ f x + (ψ (id x) : EReal)) φ +
                Convex.phiConjugate g ψ) ∧
          ∃ ψ₀ ∈ Ψ,
            Convex.phiConjugate (fun x ↦ f x + (ψ₀ (id x) : EReal)) φ +
              Convex.phiConjugate g ψ₀ =
              Convex.phiConjugate (fun x ↦ f x + g (id x)) φ) ∧
      (∀ ψ ∈ Ψ, ∀ ε₁ > 0, ∀ ε₂ > 0,
        ∃ x₀ : ℝ, ∃ φ₂ ∈ Convex.phiEpsSubdiff Φ (g ∘ id) ε₂ x₀,
          (⨆ z : ℝ, ((ψ (id z) - φ₂ z : ℝ) : EReal)) <
            ((ψ (id x₀) - φ₂ x₀ + ε₁ : ℝ) : EReal)) ∧
      ((0 : ℝ → ℝ), (0 : ℝ)) ∈ phiConjugateEpi Φ (fun x ↦ f x + g (id x)) ∧
      ((0 : ℝ → ℝ), (0 : ℝ)) ∉ epiSum (phiConjugateEpi Φ f) (phiConjugateEpi Φ (g ∘ id)) := by
  let Φ : Set (ℝ → ℝ) := {φ | ∃ (q : ℚ) (c : ℝ), φ = fun x ↦ (q : ℝ) * Real.arctan x + c}
  let Ψ : Set (ℝ → ℝ) := {ψ | ∃ (a c : ℝ), ψ = fun x ↦ a * Real.arctan x + c}
  let f : ℝ → EReal := fun x ↦ ((-Real.sqrt 2 * Real.arctan x : ℝ) : EReal)
  let g : ℝ → EReal := fun y ↦ ((Real.sqrt 2 * Real.arctan y : ℝ) : EReal)
  have hf_bot : ∀ x, f x ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hg_bot : ∀ y, g y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hfg_zero : ∀ x : ℝ, f x + g (id x) = 0 := fun x ↦ by
    change ((-Real.sqrt 2 * Real.arctan x : ℝ) : EReal) +
      ((Real.sqrt 2 * Real.arctan x : ℝ) : EReal) = 0
    rw [← EReal.coe_add]; norm_cast; ring
  refine ⟨Φ, Ψ, f, g, hf_bot, hg_bot, ⟨0, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    ⟨0, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩,
    ⟨0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, 0, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, rfl⟩,
    ⟨fun _ ↦ 0, 0, 0, by ext x; simp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨q₁, c₁, rfl⟩ _ ⟨q₂, c₂, rfl⟩
    exact ⟨q₁ + q₂, c₁ + c₂, by ext x; simp only [Pi.add_apply, Rat.cast_add]; ring⟩
  · rintro _ ⟨q₁, c₁, rfl⟩ _ ⟨q₂, c₂, rfl⟩
    exact ⟨q₁ - q₂, c₁ - c₂, by ext x; simp only [Pi.sub_apply, Rat.cast_sub]; ring⟩
  · intro φ _
    let ψ₀ : ℝ → ℝ := fun y ↦ Real.sqrt 2 * Real.arctan y
    have hψ₀ : ψ₀ ∈ Ψ := ⟨Real.sqrt 2, 0, by ext y; simp [ψ₀]⟩
    refine strongDuality_of_exists_le hf_bot hg_bot id φ hψ₀ ?_
    have hgψ₀ : Convex.phiConjugate g ψ₀ ≤ 0 := Convex.phiConjugate_le_iff.2 fun y ↦ by
      change ((Real.sqrt 2 * Real.arctan y : ℝ) : EReal) -
        ((Real.sqrt 2 * Real.arctan y : ℝ) : EReal) ≤ 0
      rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
    simpa only [add_zero] using add_le_add
      (le_refl (Convex.phiConjugate (fun x ↦ f x + g (id x)) φ)) hgψ₀
  · rintro _ ⟨a, d, rfl⟩ ε₁ hε₁ ε₂ hε₂
    have hpi : 0 < Real.pi := Real.pi_pos
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn
      (lt_add_of_pos_right (Real.sqrt 2) (div_pos hε₂ hpi))
    let φ₂ : ℝ → ℝ := fun x ↦ (q : ℝ) * Real.arctan x
    have hφ₂_Φ : φ₂ ∈ Φ := ⟨q, 0, by ext x; simp [φ₂]⟩
    have hsub_all : ∀ x₀ : ℝ, φ₂ ∈ Convex.phiEpsSubdiff Φ (g ∘ id) ε₂ x₀ := fun x₀ ↦ by
      refine Convex.mem_phiEpsSubdiff_iff.2
        ⟨hφ₂_Φ, ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, fun y ↦ ?_⟩
      simp only [Function.comp_apply, g, φ₂]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hdiff : Real.arctan y - Real.arctan x₀ < Real.pi := by
        linarith [Real.arctan_lt_pi_div_two y, Real.neg_pi_div_two_lt_arctan x₀]
      have hmul : ((q : ℝ) - Real.sqrt 2) * (Real.arctan y - Real.arctan x₀) <
          ((q : ℝ) - Real.sqrt 2) * Real.pi :=
        mul_lt_mul_of_pos_left hdiff (sub_pos.2 hq_gt)
      have hbd : ((q : ℝ) - Real.sqrt 2) * Real.pi < ε₂ :=
        (lt_div_iff₀ hpi).1 (by linarith)
      dsimp only [id_eq]; linarith
    obtain ⟨x₀, hx₀⟩ := exists_arctan_near_sup (a - (q : ℝ)) d hε₁
    refine ⟨x₀, φ₂, hsub_all x₀, ?_⟩
    have hrew : ∀ z : ℝ, (a * Real.arctan z + d) - φ₂ z = (a - (q : ℝ)) * Real.arctan z + d :=
      fun z ↦ by simp only [φ₂]; ring
    simpa only [id_eq, hrew] using hx₀
  · refine mem_phiConjugateEpi_iff.2 ⟨⟨0, 0, by ext x; simp⟩, ?_⟩
    exact Convex.phiConjugate_le_iff.2 fun x ↦ by rw [hfg_zero x]; simp
  · intro hsum
    rcases mem_epiSum_iff.1 hsum with ⟨⟨φ₁, c₁⟩, h1, ⟨φ₂, c₂⟩, h2, hφ_eq, hr_eq⟩
    rcases mem_phiConjugateEpi_iff.1 h1 with ⟨⟨q₁, d₁, rfl⟩, hc₁⟩
    rcases mem_phiConjugateEpi_iff.1 h2 with ⟨⟨q₂, d₂, rfl⟩, hc₂⟩
    have hd : d₁ + d₂ = 0 := by
      have h0 := congrFun hφ_eq 0
      simp only [Pi.zero_apply, Pi.add_apply, Real.arctan_zero, mul_zero, zero_add] at h0
      exact h0.symm
    have hq : (q₁ : ℝ) + (q₂ : ℝ) = 0 := by
      have h1_val := congrFun hφ_eq 1
      simp only [Pi.zero_apply, Pi.add_apply, Real.arctan_one] at h1_val
      have hpi4 : 0 < Real.pi / 4 := by positivity
      nlinarith
    set α : ℝ := (q₂ : ℝ) - Real.sqrt 2
    have hα_ne : α ≠ 0 := fun h0 ↦ irrational_sqrt_two.ne_rat q₂ (by linarith)
    have h1_le : ∀ x : ℝ, (-α) * Real.arctan x + d₁ ≤ c₁ := fun x ↦ by
      have hpt := (Convex.sub_le_phiConjugate f (fun z ↦ (q₁ : ℝ) * Real.arctan z + d₁) x).trans hc₁
      simp only [f] at hpt
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hpt
      have heq : (q₁ : ℝ) * Real.arctan x + d₁ - -Real.sqrt 2 * Real.arctan x =
          (-α) * Real.arctan x + d₁ := by dsimp only [α]; linear_combination hq * Real.arctan x
      linarith
    have h2_le : ∀ x : ℝ, α * Real.arctan x + d₂ ≤ c₂ := fun x ↦ by
      have hpt :=
        (Convex.sub_le_phiConjugate (g ∘ id) (fun z ↦ (q₂ : ℝ) * Real.arctan z + d₂) x).trans hc₂
      simp only [g, Function.comp_apply, id_eq] at hpt
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hpt
      have heq : (q₂ : ℝ) * Real.arctan x + d₂ - Real.sqrt 2 * Real.arctan x =
          α * Real.arctan x + d₂ := by dsimp only [α]; ring
      linarith
    have hpi4 : 0 < Real.pi / 4 := by positivity
    rcases lt_or_gt_of_ne hα_ne with hα_neg | hα_pos
    · have ha := h1_le 1; have hb := h2_le (-1)
      simp only [Real.arctan_one, Real.arctan_neg] at ha hb; nlinarith
    · have ha := h1_le (-1); have hb := h2_le 1
      simp only [Real.arctan_one, Real.arctan_neg] at ha hb; nlinarith

end Corollary53

/-! ### Remarks on Symmetry and Conjugate Epigraph vs. Support Set -/

section Remarks

variable {X : Type*}

/-- **Remark L1332**: if `0 ∈ Φ` and `Φ - Φ ⊆ Φ`, then `Φ` is symmetric (`φ ∈ Φ → -φ ∈ Φ`). -/
theorem neg_mem_of_sub_closed {Φ : Set (X → ℝ)} (h0 : (0 : X → ℝ) ∈ Φ)
    (hsub : ∀ φ₁ ∈ Φ, ∀ φ₂ ∈ Φ, φ₁ - φ₂ ∈ Φ) {φ : X → ℝ} (hφ : φ ∈ Φ) : -φ ∈ Φ := by
  simpa only [zero_sub] using hsub 0 h0 φ hφ

/-- **Remark L1333**: when `Φ` is closed under addition of constants and `f` never takes `⊥`,
`(φ, r) ∈ epi f^*_Φ` if and only if `φ - r ∈ supp_Φ f`. -/
theorem mem_phiConjugateEpi_iff_sub_const_mem_phiSupport {Φ : Set (X → ℝ)}
    (hΦ : Convex.IsClosedUnderAddConst Φ) {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥)
    {φ : X → ℝ} {r : ℝ} :
    (φ, r) ∈ phiConjugateEpi Φ f ↔ (fun x ↦ φ x - r) ∈ Convex.phiSupport Φ f := by
  rw [mem_phiConjugateEpi_iff, Convex.mem_phiSupport_iff]
  constructor
  · rintro ⟨hφ, hle⟩
    refine ⟨hΦ.sub_const hφ r, fun x ↦ ?_⟩
    have hx := (Convex.sub_le_phiConjugate f φ x).trans hle
    cases hfx : f x with
    | bot => exact absurd hfx (hbot x)
    | top => exact le_top
    | coe s =>
      rw [hfx, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hx
      exact EReal.coe_le_coe_iff.2 (by linarith)
  · rintro ⟨hsub_mem, hle⟩
    have hφ : φ ∈ Φ := by
      simpa only [sub_add_cancel] using
        (Convex.isClosedUnderAddConst_def Φ).1 hΦ (fun x ↦ φ x - r) hsub_mem r
    refine ⟨hφ, Convex.phiConjugate_le_iff.2 fun x ↦ ?_⟩
    have hx := hle x
    cases hfx : f x with
    | bot => exact absurd hfx (hbot x)
    | top => simp [sub_eq_add_neg]
    | coe s =>
      rw [hfx, EReal.coe_le_coe_iff] at hx
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

end Remarks

end Papers.arxiv_2209_02177

end
