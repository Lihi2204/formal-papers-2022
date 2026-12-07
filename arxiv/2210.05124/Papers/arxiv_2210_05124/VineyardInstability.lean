module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/


public import Papers.arxiv_2210_05124.MonodromySections

/-!
# Vineyard Instability (Appendix A.1)

Formalization of Appendix A.1 of Hickok (`arXiv:2210.05124v2`),
constructing arbitrarily close `1`-parameter paths `instabilityPathPlus` and `instabilityPathMinus`
above and below `(0, 0)` whose persistence vines separate by strictly more than any prescribed
`R > 0`, proved under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2210_05124.instabilityPathPlus`,
  `Papers.arxiv_2210_05124.instabilityPathMinus`,
  `Papers.arxiv_2210_05124.instabilityFiltrationPlus`,
  `Papers.arxiv_2210_05124.instabilityFiltrationMinus`,
  `Papers.arxiv_2210_05124.exists_delta_instabilityPaths_eps_close`,
  `Papers.arxiv_2210_05124.instabilityVinePlus`, `Papers.arxiv_2210_05124.instabilityVineMinus`,
  `Papers.arxiv_2210_05124.hasVineDecomposition_instabilityFiltrationPlus`,
  `Papers.arxiv_2210_05124.hasVineDecomposition_instabilityFiltrationMinus`,
  `Papers.arxiv_2210_05124.hasMultisetVineDecomposition_instabilityFiltrationPlus`,
  `Papers.arxiv_2210_05124.hasMultisetVineDecomposition_instabilityFiltrationMinus`,
  `Papers.arxiv_2210_05124.vineyard_instability`.

## Source correspondence
- `theory.tex` (`arXiv:2210.05124v2`), Appendix A.1.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2210_05124

open Set Topology

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  obtain ⟨k, hk⟩ := i; interval_cases k <;> [left; right] <;> rfl

private lemma mem_pd_pullback {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} {hf : IsMonodromyFiltration f}
    {X : Type*} [TopologicalSpace X] {φ : X → ℝ × ℝ} {x : X} {q : ℕ} {z : EReal × EReal} :
    z ∈ persistenceDiagramSet ((monodromyPullbackFiltration hf φ).finite_faces x)
      ((monodromyPullbackFiltration hf φ).isFaceMonotone x) q ↔
      z ∈ persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone (φ x)) q :=
  Iff.rfl

/-! ### 4. Appendix A.1: Vineyard Instability -/

section VineyardInstability

/-- Upper detour path `γ⁺_δ : ℝ → ℝ × ℝ` around the origin. -/
@[expose] noncomputable def instabilityPathPlus (δ t : ℝ) : ℝ × ℝ :=
  if t ≤ -δ then (t, t) else if t ≤ 0 then (-δ, δ + 2 * t)
  else if t ≤ δ then (-δ + 2 * t, δ) else (t, t)

/-- Lower detour path `γ⁻_δ : ℝ → ℝ × ℝ` around the origin. -/
@[expose] noncomputable def instabilityPathMinus (δ t : ℝ) : ℝ × ℝ :=
  if t ≤ -δ then (t, t) else if t ≤ 0 then (δ + 2 * t, -δ)
  else if t ≤ δ then (δ, -δ + 2 * t) else (t, t)

private lemma continuous_detour {δ : ℝ} (p₁ p₂ : ℝ → ℝ × ℝ)
    (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    (hj1 : 0 ≤ δ → p₁ (-δ) = (-δ, -δ)) (hj2 : 0 ≤ δ → p₁ 0 = p₂ 0) (hj3 : 0 ≤ δ → p₂ δ = (δ, δ)) :
    Continuous fun t : ℝ ↦
      if t ≤ -δ then (t, t) else if t ≤ 0 then p₁ t else if t ≤ δ then p₂ t else (t, t) := by
  by_cases hδ : 0 ≤ δ
  · have h3 : Continuous fun t : ℝ ↦ if t ≤ δ then p₂ t else (t, t) :=
      Continuous.if_le hp₂ (continuous_id.prodMk continuous_id) continuous_id continuous_const
        fun t ht ↦ by rw [ht, hj3 hδ]
    have h2 : Continuous fun t : ℝ ↦ if t ≤ 0 then p₁ t else if t ≤ δ then p₂ t else (t, t) :=
      Continuous.if_le hp₁ h3 continuous_id continuous_const fun t ht ↦ by
        rw [ht, ite_eq_left_iff.mpr fun h ↦ (h hδ).elim, hj2 hδ]
    exact Continuous.if_le (continuous_id.prodMk continuous_id) h2 continuous_id continuous_const
      fun t ht ↦ by rw [ht, ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim, hj1 hδ]
  · have hlt : δ < 0 := lt_of_not_ge hδ
    have heq : (fun t : ℝ ↦
        if t ≤ -δ then (t, t) else if t ≤ 0 then p₁ t else if t ≤ δ then p₂ t else (t, t)) =
        fun t ↦ (t, t) := by funext t; split_ifs <;> first | rfl | (exfalso; linarith)
    rw [heq]; exact continuous_id.prodMk continuous_id

theorem continuous_instabilityPathPlus (δ : ℝ) : Continuous (instabilityPathPlus δ) :=
  continuous_detour _ _
    (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
    ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)
    (fun _ ↦ Prod.ext rfl (by ring)) (fun _ ↦ by simp) (fun _ ↦ Prod.ext (by ring) rfl)

theorem continuous_instabilityPathMinus (δ : ℝ) : Continuous (instabilityPathMinus δ) :=
  continuous_detour _ _
    ((continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const)
    (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
    (fun _ ↦ Prod.ext (by ring) rfl) (fun _ ↦ by simp) (fun _ ↦ Prod.ext rfl (by ring))

private lemma detour_eq_diag_of_abs_ge {δ t : ℝ} (p₁ p₂ : ℝ → ℝ × ℝ)
    (hp₂ : 0 ≤ δ → p₂ δ = (δ, δ)) (ht : δ ≤ |t|) :
    (if t ≤ -δ then (t, t) else if t ≤ 0 then p₁ t else if t ≤ δ then p₂ t else (t, t)) =
      (t, t) := by
  split_ifs with h1 h2 h3 <;> try rfl
  · rcases le_or_gt t 0 with ht0 | ht0
    · rw [abs_of_nonpos ht0] at ht; exfalso; linarith
    · exfalso; linarith
  · rcases le_or_gt t 0 with ht0 | ht0
    · exfalso; linarith
    · rw [abs_of_pos ht0] at ht; have : t = δ := le_antisymm h3 ht
      rw [this]; exact hp₂ (by linarith)

theorem instabilityPathPlus_eq_of_abs_ge {δ t : ℝ} (ht : δ ≤ |t|) :
    instabilityPathPlus δ t = (t, t) :=
  detour_eq_diag_of_abs_ge (fun t ↦ (-δ, δ + 2 * t)) (fun t ↦ (-δ + 2 * t, δ))
    (fun _ ↦ Prod.ext (by ring) rfl) ht

theorem instabilityPathMinus_eq_of_abs_ge {δ t : ℝ} (ht : δ ≤ |t|) :
    instabilityPathMinus δ t = (t, t) :=
  detour_eq_diag_of_abs_ge (fun t ↦ (δ + 2 * t, -δ)) (fun t ↦ (δ, -δ + 2 * t))
    (fun _ ↦ Prod.ext rfl (by ring)) ht

private lemma instabilityPathPlus_eq_of_Ioo_neg {δ t : ℝ} (ht1 : -δ < t) (ht2 : t < 0) :
    instabilityPathPlus δ t = (-δ, δ + 2 * t) := by
  dsimp only [instabilityPathPlus]; split_ifs <;> first | rfl | (exfalso; linarith)

private lemma instabilityPathMinus_eq_of_Ioo_neg {δ t : ℝ} (ht1 : -δ < t) (ht2 : t < 0) :
    instabilityPathMinus δ t = (δ + 2 * t, -δ) := by
  dsimp only [instabilityPathMinus]; split_ifs <;> first | rfl | (exfalso; linarith)

private lemma instabilityPath_dist_le {δ t : ℝ} (hδ : 0 < δ) (ht : |t| < δ) :
    dist (instabilityPathPlus δ t) (0, 0) ≤ δ ∧
      dist (instabilityPathMinus δ t) (0, 0) ≤ δ := by
  obtain ⟨htl, htr⟩ := abs_lt.mp ht; rcases lt_or_ge t 0 with ht0 | ht0
  · rw [instabilityPathPlus_eq_of_Ioo_neg htl ht0, instabilityPathMinus_eq_of_Ioo_neg htl ht0]
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ]
    have h2 : |δ + 2 * t| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨max_le le_rfl h2, max_le h2 le_rfl⟩
  · have hp : instabilityPathPlus δ t = (-δ + 2 * t, δ) := by
      dsimp only [instabilityPathPlus]; split_ifs with h1 h2 h3
      · exfalso; linarith
      · have : t = 0 := le_antisymm h2 ht0; subst this; simp
      · rfl
      · exfalso; linarith
    have hm : instabilityPathMinus δ t = (δ, -δ + 2 * t) := by
      dsimp only [instabilityPathMinus]; split_ifs with h1 h2 h3
      · exfalso; linarith
      · have : t = 0 := le_antisymm h2 ht0; subst this; simp
      · rfl
      · exfalso; linarith
    rw [hp, hm]; simp only [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hδ]
    have h2 : |-δ + 2 * t| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨max_le h2 le_rfl, max_le le_rfl h2⟩

/-- `1`-parameter fibered filtration `f⁺_δ(σ, t) = f(σ, γ⁺_δ(t))`. -/
@[expose] noncomputable def instabilityFiltrationPlus {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (δ : ℝ) : FiberedFiltration ℝ (Fin 4) :=
  monodromyPullbackFiltration hf (instabilityPathPlus δ)

/-- `1`-parameter fibered filtration `f⁻_δ(σ, t) = f(σ, γ⁻_δ(t))`. -/
@[expose] noncomputable def instabilityFiltrationMinus {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (δ : ℝ) : FiberedFiltration ℝ (Fin 4) :=
  monodromyPullbackFiltration hf (instabilityPathMinus δ)

theorem isContinuous_instabilityFiltrationPlus {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (δ : ℝ) : (instabilityFiltrationPlus hf δ).IsContinuous :=
  isContinuous_monodromyPullbackFiltration hf (continuous_instabilityPathPlus δ)

theorem isContinuous_instabilityFiltrationMinus {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (δ : ℝ) : (instabilityFiltrationMinus hf δ).IsContinuous :=
  isContinuous_monodromyPullbackFiltration hf (continuous_instabilityPathMinus δ)

/-- For any continuous monodromy filtration `f` and `ε > 0`, there is `δ > 0` such that
`f⁺_δ` and `f⁻_δ` are `ε`-perturbations of each other across all simplices and times `t : ℝ`. -/
theorem exists_delta_instabilityPaths_eps_close {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ σ ∈ monodromyComplex, ∀ t : ℝ,
      |f σ (instabilityPathPlus δ t) - f σ (instabilityPathMinus δ t)| < ε := by
  classical
  have hface : ∀ σ : TauCeti.SetLike.Face monodromyComplex, ∃ d : ℝ, 0 < d ∧
      ∀ p : ℝ × ℝ, dist p (0, 0) < d → |f σ.1 p - f σ.1 (0, 0)| < ε / 2 := fun σ ↦
    Metric.continuousAt_iff.mp (hf.continuous σ.1 σ.2).continuousAt (ε / 2) (half_pos hε)
  choose d hd_pos hd_ball using hface
  let D : Finset ℝ := Finset.univ.image d
  have hD_ne : D.Nonempty := ⟨d monoA, Finset.mem_image_of_mem d (Finset.mem_univ _)⟩
  let m : ℝ := D.min' hD_ne
  have hm_pos : 0 < m := by
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp (Finset.min'_mem D hD_ne)
    dsimp only [m]; rw [← hσ]; exact hd_pos σ
  refine ⟨m / 2, half_pos hm_pos, fun σ hσ t ↦ ?_⟩
  rcases le_or_gt (m / 2) |t| with ht | ht
  · rw [instabilityPathPlus_eq_of_abs_ge ht, instabilityPathMinus_eq_of_abs_ge ht, sub_self,
      abs_zero]; exact hε
  · obtain ⟨hp1, hp2⟩ := instabilityPath_dist_le (half_pos hm_pos) ht
    have hm_le : m ≤ d ⟨σ, hσ⟩ :=
      Finset.min'_le D _ (Finset.mem_image_of_mem d (Finset.mem_univ ⟨σ, hσ⟩))
    have h1 := hd_ball ⟨σ, hσ⟩ _ (by linarith : dist (instabilityPathPlus (m / 2) t) (0, 0) < _)
    have h2 := hd_ball ⟨σ, hσ⟩ _ (by linarith : dist (instabilityPathMinus (m / 2) t) (0, 0) < _)
    calc |f σ (instabilityPathPlus (m / 2) t) - f σ (instabilityPathMinus (m / 2) t)|
        = |(f σ (instabilityPathPlus (m / 2) t) - f σ (0, 0)) -
            (f σ (instabilityPathMinus (m / 2) t) - f σ (0, 0))| := by ring_nf
      _ ≤ |f σ (instabilityPathPlus (m / 2) t) - f σ (0, 0)| +
            |f σ (instabilityPathMinus (m / 2) t) - f σ (0, 0)| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

private lemma instabilityPathPlus_nonpos_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -(δ / 2)) :
    (instabilityPathPlus δ t).1 ≤ 0 ∧ (instabilityPathPlus δ t).2 ≤ 0 := by
  dsimp only [instabilityPathPlus]; split_ifs <;> constructor <;> linarith

private lemma instabilityPathPlus_nonneg_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : -(δ / 2) ≤ t) :
    0 ≤ (instabilityPathPlus δ t).1 ∨ 0 ≤ (instabilityPathPlus δ t).2 := by
  dsimp only [instabilityPathPlus]; split_ifs with h1 h2 h3
  exacts [(by linarith), Or.inr (by linarith), Or.inr hδ.le, Or.inl (by linarith [not_le.mp h3])]

private lemma instabilityPathMinus_nonpos_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -(δ / 2)) :
    (instabilityPathMinus δ t).1 ≤ 0 ∧ (instabilityPathMinus δ t).2 ≤ 0 := by
  dsimp only [instabilityPathMinus]; split_ifs <;> constructor <;> linarith

private lemma instabilityPathMinus_nonneg_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : -(δ / 2) ≤ t) :
    0 ≤ (instabilityPathMinus δ t).1 ∨ 0 ≤ (instabilityPathMinus δ t).2 := by
  dsimp only [instabilityPathMinus]; split_ifs with h1 h2 h3
  exacts [(by linarith), Or.inl (by linarith), Or.inl hδ.le, Or.inl (by linarith [not_le.mp h3])]

private lemma instabilityPathPlus_at_half {δ : ℝ} (hδ : 0 < δ) :
    instabilityPathPlus δ (-(δ / 2)) = (-δ, 0) := by
  rw [instabilityPathPlus_eq_of_Ioo_neg (by linarith) (by linarith)]; exact Prod.ext rfl (by ring)

private lemma instabilityPathMinus_at_half {δ : ℝ} (hδ : 0 < δ) :
    instabilityPathMinus δ (-(δ / 2)) = (0, -δ) := by
  rw [instabilityPathMinus_eq_of_Ioo_neg (by linarith) (by linarith)]; exact Prod.ext (by ring) rfl

private noncomputable def mkMonoVineSection {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {γ : ℝ → ℝ × ℝ} (hγ : Continuous γ) (c : ℝ)
    (σ₁ τ₁ σ₂ τ₂ : TauCeti.SetLike.Face monodromyComplex)
    (hjoin : f σ₁.1 (γ c) = f σ₂.1 (γ c) ∧ f τ₁.1 (γ c) = f τ₂.1 (γ c))
    (hmem : ∀ t : ℝ, (if t ≤ c then ((f σ₁.1 (γ t) : EReal), (f τ₁.1 (γ t) : EReal))
      else ((f σ₂.1 (γ t) : EReal), (f τ₂.1 (γ t) : EReal))) ∈
      persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone (γ t)) 1) :
    GlobalSection (monodromyPullbackFiltration hf γ) 1 where
  toFun t := ⟨(t, if t ≤ c then ((f σ₁.1 (γ t) : EReal), (f τ₁.1 (γ t) : EReal))
    else ((f σ₂.1 (γ t) : EReal), (f τ₂.1 (γ t) : EReal))), hmem t⟩
  continuous_toFun :=
    (continuous_id.prodMk (Continuous.if_le
      ((continuous_coe_real_ereal.comp ((hf.continuous σ₁.1 σ₁.2).comp hγ)).prodMk
        (continuous_coe_real_ereal.comp ((hf.continuous τ₁.1 τ₁.2).comp hγ)))
      ((continuous_coe_real_ereal.comp ((hf.continuous σ₂.1 σ₂.2).comp hγ)).prodMk
        (continuous_coe_real_ereal.comp ((hf.continuous τ₂.1 τ₂.2).comp hγ)))
      continuous_id continuous_const fun t ht ↦ by
        dsimp only [id] at ht; rw [ht]
        simp only [Function.comp_apply, hjoin.1, hjoin.2])).subtype_mk _
  proj_apply _ := rfl

private lemma mem_pd_instability_cases {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {γ : ℝ → ℝ × ℝ} {c : ℝ}
    (hnonpos : ∀ t, t ≤ c → (γ t).1 ≤ 0 ∧ (γ t).2 ≤ 0)
    (hnonneg : ∀ t, ¬ t ≤ c → 0 ≤ (γ t).1 ∨ 0 ≤ (γ t).2)
    (σ₁ τ₁ σ₂ τ₂ : TauCeti.SetLike.Face monodromyComplex)
    (hle : ∀ p : ℝ × ℝ, ((f σ₁.1 p : EReal), (f τ₁.1 p : EReal)) ∈
      ({((f monoA.1 p : EReal), (f monoD.1 p : EReal)),
        ((f monoB.1 p : EReal), (f monoC.1 p : EReal))} : Set (EReal × EReal)))
    (hgt : ∀ p : ℝ × ℝ, ((f σ₂.1 p : EReal), (f τ₂.1 p : EReal)) ∈
      ({((f monoA.1 p : EReal), (f monoC.1 p : EReal)),
        ((f monoB.1 p : EReal), (f monoD.1 p : EReal))} : Set (EReal × EReal))) (t : ℝ) :
    (if t ≤ c then ((f σ₁.1 (γ t) : EReal), (f τ₁.1 (γ t) : EReal))
      else ((f σ₂.1 (γ t) : EReal), (f τ₂.1 (γ t) : EReal))) ∈
      persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone (γ t)) 1 := by
  split_ifs with ht
  · obtain ⟨hx, hy⟩ := hnonpos t ht
    rw [persistenceDiagramSet_monodromy_of_nonpos hf hx hy]; exact Or.inr (hle (γ t))
  · rw [persistenceDiagramSet_monodromy_of_nonneg hf (hnonneg t ht)]; exact Or.inr (hgt (γ t))

/-- Explicit global sections forming the vineyard of `f⁺_δ`. -/
noncomputable def instabilityVinePlus {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) :
    Fin 2 → GlobalSection (instabilityFiltrationPlus hf δ) 1
  | 0 => mkMonoVineSection hf (continuous_instabilityPathPlus δ) (-(δ / 2))
      monoA monoD monoB monoD
      ⟨by rw [instabilityPathPlus_at_half hδ]; exact hf.a_eq_b_of_snd_zero (-δ), rfl⟩
      (mem_pd_instability_cases hf (fun _ ↦ instabilityPathPlus_nonpos_of_le hδ)
        (fun _ ht ↦ instabilityPathPlus_nonneg_of_ge hδ (not_le.mp ht).le)
        monoA monoD monoB monoD (fun _ ↦ by simp) (fun _ ↦ by simp))
  | 1 => mkMonoVineSection hf (continuous_instabilityPathPlus δ) (-(δ / 2))
      monoB monoC monoA monoC
      ⟨by rw [instabilityPathPlus_at_half hδ]; exact (hf.a_eq_b_of_snd_zero (-δ)).symm, rfl⟩
      (mem_pd_instability_cases hf (fun _ ↦ instabilityPathPlus_nonpos_of_le hδ)
        (fun _ ht ↦ instabilityPathPlus_nonneg_of_ge hδ (not_le.mp ht).le)
        monoB monoC monoA monoC (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- Explicit global sections forming the vineyard of `f⁻_δ`. -/
noncomputable def instabilityVineMinus {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) :
    Fin 2 → GlobalSection (instabilityFiltrationMinus hf δ) 1
  | 0 => mkMonoVineSection hf (continuous_instabilityPathMinus δ) (-(δ / 2))
      monoA monoD monoA monoC
      ⟨rfl, by rw [instabilityPathMinus_at_half hδ]; exact (hf.c_eq_d_of_fst_zero (-δ)).symm⟩
      (mem_pd_instability_cases hf (fun _ ↦ instabilityPathMinus_nonpos_of_le hδ)
        (fun _ ht ↦ instabilityPathMinus_nonneg_of_ge hδ (not_le.mp ht).le)
        monoA monoD monoA monoC (fun _ ↦ by simp) (fun _ ↦ by simp))
  | 1 => mkMonoVineSection hf (continuous_instabilityPathMinus δ) (-(δ / 2))
      monoB monoC monoB monoD
      ⟨rfl, by rw [instabilityPathMinus_at_half hδ]; exact hf.c_eq_d_of_fst_zero (-δ)⟩
      (mem_pd_instability_cases hf (fun _ ↦ instabilityPathMinus_nonpos_of_le hδ)
        (fun _ ht ↦ instabilityPathMinus_nonneg_of_ge hδ (not_le.mp ht).le)
        monoB monoC monoB monoD (fun _ ↦ by simp) (fun _ ↦ by simp))

@[simp] lemma instabilityVinePlus_zero_snd {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (instabilityVinePlus hf hδ 0 t).1.2 = if t ≤ -(δ / 2)
      then ((f monoA.1 (instabilityPathPlus δ t) : EReal),
        (f monoD.1 (instabilityPathPlus δ t) : EReal))
      else ((f monoB.1 (instabilityPathPlus δ t) : EReal),
        (f monoD.1 (instabilityPathPlus δ t) : EReal)) := by
  rw [instabilityVinePlus]; rfl

@[simp] lemma instabilityVinePlus_one_snd {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (instabilityVinePlus hf hδ 1 t).1.2 = if t ≤ -(δ / 2)
      then ((f monoB.1 (instabilityPathPlus δ t) : EReal),
        (f monoC.1 (instabilityPathPlus δ t) : EReal))
      else ((f monoA.1 (instabilityPathPlus δ t) : EReal),
        (f monoC.1 (instabilityPathPlus δ t) : EReal)) := by
  rw [instabilityVinePlus]; rfl

@[simp] lemma instabilityVineMinus_zero_snd {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (instabilityVineMinus hf hδ 0 t).1.2 = if t ≤ -(δ / 2)
      then ((f monoA.1 (instabilityPathMinus δ t) : EReal),
        (f monoD.1 (instabilityPathMinus δ t) : EReal))
      else ((f monoA.1 (instabilityPathMinus δ t) : EReal),
        (f monoC.1 (instabilityPathMinus δ t) : EReal)) := by
  rw [instabilityVineMinus]; rfl

@[simp] lemma instabilityVineMinus_one_snd {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (instabilityVineMinus hf hδ 1 t).1.2 = if t ≤ -(δ / 2)
      then ((f monoB.1 (instabilityPathMinus δ t) : EReal),
        (f monoC.1 (instabilityPathMinus δ t) : EReal))
      else ((f monoB.1 (instabilityPathMinus δ t) : EReal),
        (f monoD.1 (instabilityPathMinus δ t) : EReal)) := by
  rw [instabilityVineMinus]; rfl

private lemma range_fin_two {α : Type*} (g : Fin 2 → α) : Set.range g = {g 0, g 1} := by
  ext z; simp only [Set.mem_range, Fin.exists_fin_two, Fin.isValue, Set.mem_insert_iff,
    Set.mem_singleton_iff]; exact or_congr eq_comm eq_comm

private lemma pd_pullback_eq {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (γ : ℝ → ℝ × ℝ) (t : ℝ) (q : ℕ) :
    persistenceDiagramSet ((monodromyPullbackFiltration hf γ).finite_faces t)
        ((monodromyPullbackFiltration hf γ).isFaceMonotone t) q =
      persistenceDiagramSet finite_faces_monodromyComplex (hf.faceMonotone (γ t)) q :=
  Set.ext fun _ ↦ mem_pd_pullback

/-- The `1`-parameter filtration `instabilityFiltrationPlus hf δ` admits a vine decomposition. -/
theorem hasVineDecomposition_instabilityFiltrationPlus {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) :
    HasVineDecomposition (instabilityFiltrationPlus hf δ) 1 := by
  refine ⟨2, instabilityVinePlus hf hδ, fun t ↦ ?_⟩; rw [range_fin_two]
  change persistenceDiagramSet
      ((monodromyPullbackFiltration hf (instabilityPathPlus δ)).finite_faces t)
    ((monodromyPullbackFiltration hf (instabilityPathPlus δ)).isFaceMonotone t) 1 = _
  rw [pd_pullback_eq hf (instabilityPathPlus δ) t 1]
  by_cases ht : t ≤ -(δ / 2)
  · obtain ⟨hx, hy⟩ := instabilityPathPlus_nonpos_of_le hδ ht
    rw [persistenceDiagramSet_monodromy_of_nonpos hf hx hy]; simp [ht]
  · rw [persistenceDiagramSet_monodromy_of_nonneg hf
      (instabilityPathPlus_nonneg_of_ge hδ (not_le.mp ht).le)]; simp [ht, Set.pair_comm]

/-- The `1`-parameter filtration `instabilityFiltrationMinus hf δ` admits a vine decomposition. -/
theorem hasVineDecomposition_instabilityFiltrationMinus {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) :
    HasVineDecomposition (instabilityFiltrationMinus hf δ) 1 := by
  refine ⟨2, instabilityVineMinus hf hδ, fun t ↦ ?_⟩; rw [range_fin_two]
  change persistenceDiagramSet
      ((monodromyPullbackFiltration hf (instabilityPathMinus δ)).finite_faces t)
    ((monodromyPullbackFiltration hf (instabilityPathMinus δ)).isFaceMonotone t) 1 = _
  rw [pd_pullback_eq hf (instabilityPathMinus δ) t 1]
  by_cases ht : t ≤ -(δ / 2)
  · obtain ⟨hx, hy⟩ := instabilityPathMinus_nonpos_of_le hδ ht
    rw [persistenceDiagramSet_monodromy_of_nonpos hf hx hy]; simp [ht]
  · rw [persistenceDiagramSet_monodromy_of_nonneg hf
      (instabilityPathMinus_nonneg_of_ge hδ (not_le.mp ht).le)]; simp [ht]

private lemma offDiag_pullback_eq {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (γ : ℝ → ℝ × ℝ) (t : ℝ) (q : ℕ) :
    offDiagPersistenceMultiset ((monodromyPullbackFiltration hf γ).finite_faces t)
        ((monodromyPullbackFiltration hf γ).isFaceMonotone t) q =
      offDiagPersistenceMultiset finite_faces_monodromyComplex (hf.faceMonotone (γ t)) q := by
  rfl

private lemma offDiag_monodromy_of_template {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (p : ℝ × ℝ) {e₁ e₂ : BirthDeathEntry monodromyComplex}
    (he : e₁ ≠ e₂)
    (ht : birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {e₁, e₂})
    (h1 : evalBirthDeathEntry (fun σ ↦ f σ p) e₁ ∉ diagramDiagonal)
    (h2 : evalBirthDeathEntry (fun σ ↦ f σ p) e₂ ∉ diagramDiagonal) :
    offDiagPersistenceMultiset finite_faces_monodromyComplex (hf.faceMonotone p) 1 =
      {evalBirthDeathEntry (fun σ ↦ f σ p) e₁,
        evalBirthDeathEntry (fun σ ↦ f σ p) e₂} := by
  classical
  have hfm := filter_map_evalBirthDeathEntry_eq_offDiagPersistenceMultiset
    finite_faces_monodromyComplex (hf.faceMonotone p)
    (isCompatibleSimplexIndexing_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1
  rw [ht, Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr he), Finset.singleton_val,
    Multiset.map_cons, Multiset.map_singleton] at hfm
  have hflt : Multiset.filter (· ∉ diagramDiagonal)
      (evalBirthDeathEntry (fun σ ↦ f σ p) e₁ ::ₘ {evalBirthDeathEntry (fun σ ↦ f σ p) e₂}) =
      {evalBirthDeathEntry (fun σ ↦ f σ p) e₁, evalBirthDeathEntry (fun σ ↦ f σ p) e₂} :=
    Multiset.filter_eq_self.mpr fun z hz ↦ by
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  exact hfm.symm.trans hflt

private lemma multiset_fin2_eq {α : Type*} (g : Fin 2 → α) :
    Finset.univ.val.map g = {g 0, g 1} := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [huniv, Finset.insert_val_of_notMem (by decide), Finset.singleton_val, Multiset.map_cons,
    Multiset.map_singleton]
  rfl

private lemma offDiag_monodromy_of_nonpos {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hx : p.1 ≤ 0) (hy : p.2 ≤ 0) :
    offDiagPersistenceMultiset finite_faces_monodromyComplex (hf.faceMonotone p) 1 =
      {((f monoA.1 p : EReal), (f monoD.1 p : EReal)),
        ((f monoB.1 p : EReal), (f monoC.1 p : EReal))} := by
  rcases p with ⟨x, y⟩
  have hne : ((monoA, some monoD) : BirthDeathEntry monodromyComplex) ≠ (monoB, some monoC) :=
    fun h ↦ monoA_ne_monoB (congrArg Prod.fst h)
  have ht : birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone (x, y))) 1 = {(monoA, some monoD), (monoB, some monoC)} := by
    rcases lt_or_eq_of_le hx with hx' | hx0 <;> rcases lt_or_eq_of_le hy with hy' | hy0
    · exact birthDeathTemplate_monodromy_q3 hf hx' hy'
    · exact birthDeathTemplate_monodromy_axis23 hf hx' hy0
    · exact birthDeathTemplate_monodromy_axis34 hf hx0 hy'
    · subst hx0; subst hy0; exact birthDeathTemplate_monodromy_origin hf
  simpa using offDiag_monodromy_of_template hf (x, y) hne ht
    (by rw [evalBirthDeathEntry_some, mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]
        exact ne_of_lt (hf.a_lt_d (x, y)))
    (by rw [evalBirthDeathEntry_some, mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]
        exact ne_of_lt (hf.b_lt_c (x, y)))

private lemma offDiag_monodromy_of_nonneg {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {p : ℝ × ℝ} (hp : 0 < p.1 ∨ 0 < p.2) :
    offDiagPersistenceMultiset finite_faces_monodromyComplex (hf.faceMonotone p) 1 =
      {((f monoA.1 p : EReal), (f monoC.1 p : EReal)),
        ((f monoB.1 p : EReal), (f monoD.1 p : EReal))} := by
  have hne : ((monoA, some monoC) : BirthDeathEntry monodromyComplex) ≠ (monoB, some monoD) :=
    fun h ↦ monoA_ne_monoB (congrArg Prod.fst h)
  have ht : birthDeathTemplate (isFaceCompatibleOrder_induced isFaceCompatibleOrder_monodromyIdx0
      (hf.faceMonotone p)) 1 = {(monoA, some monoC), (monoB, some monoD)} := by
    rcases hp with hx | hy
    · rcases lt_trichotomy p.2 0 with hy | hy | hy
      · exact birthDeathTemplate_monodromy_q4 hf hx hy
      · exact birthDeathTemplate_monodromy_axis14 hf hx hy
      · exact birthDeathTemplate_monodromy_q1 hf hx hy
    · rcases lt_trichotomy p.1 0 with hx | hx | hx
      · exact birthDeathTemplate_monodromy_q2 hf hx hy
      · exact birthDeathTemplate_monodromy_axis12 hf hx hy
      · exact birthDeathTemplate_monodromy_q1 hf hx hy
  simpa using offDiag_monodromy_of_template hf p hne ht
    (by rw [evalBirthDeathEntry_some, mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]
        exact ne_of_lt (hf.a_lt_c p))
    (by rw [evalBirthDeathEntry_some, mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]
        exact ne_of_lt (hf.b_lt_d p))

/-- The `1`-parameter filtration `instabilityFiltrationPlus hf δ` admits a multiset-level vine
decomposition. -/
theorem hasMultisetVineDecomposition_instabilityFiltrationPlus
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) :
    HasMultisetVineDecomposition (instabilityFiltrationPlus hf δ) 1 := by
  classical
  refine ⟨2, instabilityVinePlus hf hδ, fun t ↦ ?_⟩
  rw [multiset_fin2_eq]
  change (Multiset.filter (· ∉ diagramDiagonal)
      {(instabilityVinePlus hf hδ 0 t).1.2, (instabilityVinePlus hf hδ 1 t).1.2}) =
    offDiagPersistenceMultiset
      ((monodromyPullbackFiltration hf (instabilityPathPlus δ)).finite_faces t)
      ((monodromyPullbackFiltration hf (instabilityPathPlus δ)).isFaceMonotone t) 1
  rw [offDiag_pullback_eq hf (instabilityPathPlus δ) t 1, instabilityVinePlus_zero_snd,
    instabilityVinePlus_one_snd]
  by_cases ht : t ≤ -(δ / 2)
  · obtain ⟨hx, hy⟩ := instabilityPathPlus_nonpos_of_le hδ ht
    simp only [ht, ↓reduceIte, offDiag_monodromy_of_nonpos hf hx hy]
    refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]
    · exact ne_of_lt (hf.a_lt_d _)
    · exact ne_of_lt (hf.b_lt_c _)
  · have hpos : 0 < (instabilityPathPlus δ t).1 ∨ 0 < (instabilityPathPlus δ t).2 := by
      have hgt : -(δ / 2) < t := not_le.mp ht
      dsimp only [instabilityPathPlus]; split_ifs with h1 h2 h3
      · exfalso; linarith
      · exact Or.inr (by linarith)
      · exact Or.inr hδ
      · exact Or.inl (by linarith)
    simp only [ht, ↓reduceIte, offDiag_monodromy_of_nonneg hf hpos]
    rw [Multiset.pair_comm]
    refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]
    · exact ne_of_lt (hf.a_lt_c _)
    · exact ne_of_lt (hf.b_lt_d _)

/-- The `1`-parameter filtration `instabilityFiltrationMinus hf δ` admits a multiset-level vine
decomposition. -/
theorem hasMultisetVineDecomposition_instabilityFiltrationMinus
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) :
    HasMultisetVineDecomposition (instabilityFiltrationMinus hf δ) 1 := by
  classical
  refine ⟨2, instabilityVineMinus hf hδ, fun t ↦ ?_⟩
  rw [multiset_fin2_eq]
  change (Multiset.filter (· ∉ diagramDiagonal)
      {(instabilityVineMinus hf hδ 0 t).1.2, (instabilityVineMinus hf hδ 1 t).1.2}) =
    offDiagPersistenceMultiset
      ((monodromyPullbackFiltration hf (instabilityPathMinus δ)).finite_faces t)
      ((monodromyPullbackFiltration hf (instabilityPathMinus δ)).isFaceMonotone t) 1
  rw [offDiag_pullback_eq hf (instabilityPathMinus δ) t 1, instabilityVineMinus_zero_snd,
    instabilityVineMinus_one_snd]
  by_cases ht : t ≤ -(δ / 2)
  · obtain ⟨hx, hy⟩ := instabilityPathMinus_nonpos_of_le hδ ht
    simp only [ht, ↓reduceIte, offDiag_monodromy_of_nonpos hf hx hy]
    refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]
    · exact ne_of_lt (hf.a_lt_d _)
    · exact ne_of_lt (hf.b_lt_c _)
  · have hpos : 0 < (instabilityPathMinus δ t).1 ∨ 0 < (instabilityPathMinus δ t).2 := by
      have hgt : -(δ / 2) < t := not_le.mp ht
      dsimp only [instabilityPathMinus]; split_ifs with h1 h2 h3
      · exfalso; linarith
      · exact Or.inl (by linarith)
      · exact Or.inl hδ
      · exact Or.inl (by linarith)
    simp only [ht, ↓reduceIte, offDiag_monodromy_of_nonneg hf hpos]
    refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> rw [mem_diagramDiagonal_iff, EReal.coe_eq_coe_iff]
    · exact ne_of_lt (hf.a_lt_c _)
    · exact ne_of_lt (hf.b_lt_d _)

/-- Real `(birth, death)` coordinates of an extended-plane persistence point. -/
@[expose] noncomputable def realDiagCoords (z : EReal × EReal) : ℝ × ℝ := (z.1.toReal, z.2.toReal)

/-- Embedding `(t, b, d) ∈ ℝ^3` of a vine point at parameter `t`. -/
@[expose] noncomputable def vinePoint3D (t : ℝ) (z : EReal × EReal) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, z.1.toReal, z.2.toReal]

private lemma norm_sq_vinePoint3D_sub (t b₁ d₁ b₂ d₂ : ℝ) :
    dist (vinePoint3D t ((b₁ : EReal), (d₁ : EReal)))
        (vinePoint3D t ((b₂ : EReal), (d₂ : EReal))) ^ 2 =
      |b₁ - b₂| ^ 2 + |d₁ - d₂| ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp only [vinePoint3D, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    EReal.toReal_coe, sub_self, sq_abs]
  ring

/-- Exact squared Euclidean distance identities between the `+` and `-` vines outside `(-δ, δ)`. -/
theorem instabilityVine_dist_sq_eq {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) {δ : ℝ} (hδ : 0 < δ) :
    (∀ t : ℝ, δ ≤ t →
      dist (vinePoint3D t (instabilityVinePlus hf hδ 0 t).1.2)
          (vinePoint3D t (instabilityVineMinus hf hδ 0 t).1.2) ^ 2 =
        |f monoB.1 (t, t) - f monoA.1 (t, t)| ^ 2 + |f monoD.1 (t, t) - f monoC.1 (t, t)| ^ 2 ∧
      dist (vinePoint3D t (instabilityVinePlus hf hδ 1 t).1.2)
          (vinePoint3D t (instabilityVineMinus hf hδ 1 t).1.2) ^ 2 =
        |f monoA.1 (t, t) - f monoB.1 (t, t)| ^ 2 + |f monoC.1 (t, t) - f monoD.1 (t, t)| ^ 2) ∧
    (∀ t : ℝ, t ≤ -δ →
      dist (vinePoint3D t (instabilityVinePlus hf hδ 0 t).1.2)
          (vinePoint3D t (instabilityVineMinus hf hδ 1 t).1.2) ^ 2 =
        |f monoA.1 (t, t) - f monoB.1 (t, t)| ^ 2 + |f monoD.1 (t, t) - f monoC.1 (t, t)| ^ 2 ∧
      dist (vinePoint3D t (instabilityVinePlus hf hδ 1 t).1.2)
          (vinePoint3D t (instabilityVineMinus hf hδ 0 t).1.2) ^ 2 =
        |f monoB.1 (t, t) - f monoA.1 (t, t)| ^ 2 + |f monoC.1 (t, t) - f monoD.1 (t, t)| ^ 2) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hnot : ¬ t ≤ -(δ / 2) := not_le.mpr (by linarith)
    have habs : δ ≤ |t| := by rw [abs_of_pos (lt_of_lt_of_le hδ ht)]; exact ht
    simp only [instabilityVinePlus_zero_snd, instabilityVinePlus_one_snd,
      instabilityVineMinus_zero_snd, instabilityVineMinus_one_snd,
      ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
      instabilityPathPlus_eq_of_abs_ge habs, instabilityPathMinus_eq_of_abs_ge habs]
    exact ⟨norm_sq_vinePoint3D_sub _ _ _ _ _, norm_sq_vinePoint3D_sub _ _ _ _ _⟩
  · have hle : t ≤ -(δ / 2) := by linarith
    have habs : δ ≤ |t| := by rw [abs_of_neg (by linarith)]; linarith
    simp only [instabilityVinePlus_zero_snd, instabilityVinePlus_one_snd,
      instabilityVineMinus_zero_snd, instabilityVineMinus_one_snd,
      ite_eq_left_iff.mpr fun h ↦ (h hle).elim,
      instabilityPathPlus_eq_of_abs_ge habs, instabilityPathMinus_eq_of_abs_ge habs]
    exact ⟨norm_sq_vinePoint3D_sub _ _ _ _ _, norm_sq_vinePoint3D_sub _ _ _ _ _⟩

private lemma perm_fin_two_cases (φ : Equiv.Perm (Fin 2)) :
    (φ 0 = 0 ∧ φ 1 = 1) ∨ (φ 0 = 1 ∧ φ 1 = 0) := by
  have hne : φ 0 ≠ φ 1 := φ.injective.ne (by decide)
  rcases fin2_cases (φ 0) with h0 | h0 <;> rcases fin2_cases (φ 1) with h1 | h1
  exacts [(hne (h0.trans h1.symm)).elim, Or.inl ⟨h0, h1⟩,
    Or.inr ⟨h0, h1⟩, (hne (h0.trans h1.symm)).elim]

/-- Arbitrarily large vineyard instability: for every `ε > 0`
and `R > 0`, there exist `M > 0` and `δ > 0` such that `f⁺_δ` and `f⁻_δ` for
`monodromyFiltration M` are `ε`-perturbations, admit `2`-vine decompositions, yet under every
bijection `φ : Equiv.Perm (Fin 2)` each matched vine pair separates by strictly more than `R`
in both `ℝ^3` and `(birth, death)` coordinates. -/
theorem vineyard_instability {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ (M : ℝ) (hM : 0 < M) (δ : ℝ) (hδ : 0 < δ),
      (∀ σ ∈ monodromyComplex, ∀ t : ℝ,
        |monodromyFiltration M σ (instabilityPathPlus δ t) -
          monodromyFiltration M σ (instabilityPathMinus δ t)| < ε) ∧
      ∀ (φ : Equiv.Perm (Fin 2)) (i : Fin 2), ∃ t : ℝ,
        R < dist (vinePoint3D t (instabilityVinePlus
          (isMonodromyFiltration_monodromyFiltration hM) hδ i t).1.2)
          (vinePoint3D t (instabilityVineMinus
            (isMonodromyFiltration_monodromyFiltration hM) hδ (φ i) t).1.2) ∧
        R < dist (realDiagCoords (instabilityVinePlus
          (isMonodromyFiltration_monodromyFiltration hM) hδ i t).1.2)
          (realDiagCoords (instabilityVineMinus
            (isMonodromyFiltration_monodromyFiltration hM) hδ (φ i) t).1.2) := by
  let M : ℝ := R + 1
  have hM : 0 < M := by linarith
  obtain ⟨δ, hδ, hclose⟩ :=
    exists_delta_instabilityPaths_eps_close (isMonodromyFiltration_monodromyFiltration hM) hε
  refine ⟨M, hM, δ, hδ, hclose, fun φ i ↦ ?_⟩
  let tp : ℝ := max δ 1; let tm : ℝ := min (-δ) (-1)
  have htp_pos : 1 ≤ tp := le_max_right δ 1; have htp_ge : δ ≤ tp := le_max_left δ 1
  have htm_neg : tm ≤ -1 := min_le_right (-δ) (-1); have htm_le : tm ≤ -δ := min_le_left (-δ) (-1)
  have hfrac_p : (1 / 2 : ℝ) ≤ tp / (1 + |tp|) := by
    rw [abs_of_pos (by linarith), le_div_iff₀ (by positivity)]; linarith
  have hfrac_m : tm / (1 + |tm|) ≤ -(1 / 2 : ℝ) := by
    rw [abs_of_neg (by linarith), div_le_iff₀ (by linarith)]; linarith
  have hdiff_p : M ≤ |monodromyFiltration M monoB.1 (tp, tp) -
      monodromyFiltration M monoA.1 (tp, tp)| := by
    rw [monodromyFiltration_monoB, monodromyFiltration_monoA]
    rw [show 2 * M - M * (tp / (1 + |tp|)) - (2 * M + M * (tp / (1 + |tp|))) =
        -(2 * M * (tp / (1 + |tp|))) by ring, abs_neg, abs_of_nonneg (by nlinarith)]; nlinarith
  have hdiff_m : M ≤ |monodromyFiltration M monoA.1 (tm, tm) -
      monodromyFiltration M monoB.1 (tm, tm)| := by
    rw [monodromyFiltration_monoA, monodromyFiltration_monoB]
    rw [show 2 * M + M * (tm / (1 + |tm|)) - (2 * M - M * (tm / (1 + |tm|))) =
        2 * M * (tm / (1 + |tm|)) by ring, abs_of_nonpos (by nlinarith)]; nlinarith
  have hlt_vine3D : ∀ {t a1 d1 a2 d2 : ℝ}, M ≤ |a1 - a2| →
      R < dist (vinePoint3D t ((a1 : EReal), (d1 : EReal)))
          (vinePoint3D t ((a2 : EReal), (d2 : EReal))) := fun {t a1 d1 a2 d2} hM_le ↦ by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_
    rw [norm_sq_vinePoint3D_sub]
    have : R ^ 2 < M ^ 2 := by nlinarith
    have : M ^ 2 ≤ |a1 - a2| ^ 2 := by nlinarith [abs_nonneg (a1 - a2)]
    linarith [sq_nonneg |d1 - d2|]
  have hlt_real : ∀ {a1 d1 a2 d2 : ℝ}, M ≤ |a1 - a2| →
      R < dist (realDiagCoords ((a1 : EReal), (d1 : EReal)))
          (realDiagCoords ((a2 : EReal), (d2 : EReal))) := fun hM_le ↦ by
    simp only [realDiagCoords, EReal.toReal_coe, Prod.dist_eq, Real.dist_eq]
    exact lt_max_iff.mpr (Or.inl (by linarith))
  have hnot_tp : ¬ tp ≤ -(δ / 2) := not_le.mpr (by linarith)
  have hle_tm : tm ≤ -(δ / 2) := by linarith
  have habs_tp : δ ≤ |tp| := by rw [abs_of_pos (by linarith)]; exact htp_ge
  have habs_tm : δ ≤ |tm| := by rw [abs_of_neg (by linarith)]; linarith
  rcases perm_fin_two_cases φ with ⟨hφ0, hφ1⟩ | ⟨hφ0, hφ1⟩
  · refine ⟨tp, ?_⟩
    rcases fin2_cases i with rfl | rfl
    · simp only [hφ0, instabilityVinePlus_zero_snd, instabilityVineMinus_zero_snd,
        ite_eq_right_iff.mpr fun h ↦ (hnot_tp h).elim, instabilityPathPlus_eq_of_abs_ge habs_tp,
        instabilityPathMinus_eq_of_abs_ge habs_tp]
      exact ⟨hlt_vine3D hdiff_p, hlt_real hdiff_p⟩
    · simp only [hφ1, instabilityVinePlus_one_snd, instabilityVineMinus_one_snd,
        ite_eq_right_iff.mpr fun h ↦ (hnot_tp h).elim, instabilityPathPlus_eq_of_abs_ge habs_tp,
        instabilityPathMinus_eq_of_abs_ge habs_tp]
      rw [abs_sub_comm] at hdiff_p; exact ⟨hlt_vine3D hdiff_p, hlt_real hdiff_p⟩
  · refine ⟨tm, ?_⟩
    rcases fin2_cases i with rfl | rfl
    · simp only [hφ0, instabilityVinePlus_zero_snd, instabilityVineMinus_one_snd,
        ite_eq_left_iff.mpr fun h ↦ (h hle_tm).elim, instabilityPathPlus_eq_of_abs_ge habs_tm,
        instabilityPathMinus_eq_of_abs_ge habs_tm]
      exact ⟨hlt_vine3D hdiff_m, hlt_real hdiff_m⟩
    · simp only [hφ1, instabilityVinePlus_one_snd, instabilityVineMinus_zero_snd,
        ite_eq_left_iff.mpr fun h ↦ (h hle_tm).elim, instabilityPathPlus_eq_of_abs_ge habs_tm,
        instabilityPathMinus_eq_of_abs_ge habs_tm]
      rw [abs_sub_comm] at hdiff_m; exact ⟨hlt_vine3D hdiff_m, hlt_real hdiff_m⟩

end VineyardInstability

end Papers.arxiv_2210_05124

end
