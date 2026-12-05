module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Ghosh, Soumen Mondal, "Integration
   of Bicomplex Valued Function along Hyperbolic Curve", arXiv:2207.08354,
   https://arxiv.org/abs/2207.08354v1, DOI: https://doi.org/10.11568/kjm.2023.31.3.323. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08354.BicomplexSmoothness

/-!
# Bicomplex Riemann–Stieltjes Integration

This module formalizes the Riemann–Stieltjes $\mathbb{D}$-integral
$\int_{[\alpha, \beta]_{\mathbb{D}}} f(\tau)\, d\Gamma(\tau)$ from Section 3 (Theorem 1,
Remarks 1–2, Propositions 4–5, and Theorem 2) of Chinmay Ghosh and Soumen Mondal, *Integration of
Bicomplex Valued Function along Hyperbolic Curve* (`arXiv:2207.08354v1`), in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2207_08354.bicomplexStieltjesSum`,
  `Papers.arxiv_2207_08354.IsValidDTag`,
  `Papers.arxiv_2207_08354.HasBicomplexStieltjesIntegral`,
  `Papers.arxiv_2207_08354.BicomplexStieltjesIntegrable`,
  `Papers.arxiv_2207_08354.bicomplexStieltjesIntegral`: tagged Riemann–Stieltjes
  $\mathbb{D}$-sums and the $\varepsilon_{\mathbb{D}}$–$\delta_{\mathbb{D}}$ mesh-limit integral
  on closed $\mathbb{D}$-intervals.
* `Papers.arxiv_2207_08354.bicomplexStieltjesIntegrable_of_isDContinuousHypOn_isDBoundedVariation`
  (Theorem 1): existence of the Riemann–Stieltjes $\mathbb{D}$-integral for $\mathbb{D}$-continuous
  product-type integrands against product-type integrators of $\mathbb{D}$-bounded variation.
* `Papers.arxiv_2207_08354.bicomplexStieltjesIntegral_mkProductHypFun`: idempotent coordinate
  decomposition of the Riemann–Stieltjes $\mathbb{D}$-integral (Remarks 1–2).
* `Papers.arxiv_2207_08354.bicomplexStieltjesIntegral_linear_left`,
  `Papers.arxiv_2207_08354.bicomplexStieltjesIntegral_linear_right`: $\mathbb{BC}$-bilinearity
  (Proposition 4).
* `Papers.arxiv_2207_08354.bicomplexStieltjesIntegral_sum_chain`: partition additivity
  (Proposition 5).
* `Papers.arxiv_2207_08354.bicomplexStieltjesIntegral_eq_hypIntervalIntegral_mul_dDeriv`:
  reduction to $\int_{[\alpha, \beta]_{\mathbb{D}}} f(\tau) \Gamma'(\tau)\, d\tau$ for piecewise
  $\mathbb{D}$-smooth integrators (Theorem 2).

## Source correspondence

* Section 3, Theorem 1 and Remarks 1–2 (`arXiv:2207.08354v1`, pp. 11–12):
  `HasBicomplexStieltjesIntegral`, `BicomplexStieltjesIntegrable`, `bicomplexStieltjesIntegral`,
  `bicomplexStieltjesIntegrable_of_isDContinuousHypOn_isDBoundedVariation`,
  `bicomplexStieltjesIntegral_mkProductHypFun`.
* Section 3, Proposition 4 (`arXiv:2207.08354v1`, pp. 12–13):
  `bicomplexStieltjesIntegral_linear_left`, `bicomplexStieltjesIntegral_linear_right`.
* Section 3, Proposition 5 (`arXiv:2207.08354v1`, pp. 13–14):
  `bicomplexStieltjesIntegral_sum_chain`.
* Section 3, Theorem 2 (`arXiv:2207.08354v1`, pp. 14–15):
  `bicomplexStieltjesIntegral_eq_hypIntervalIntegral_mul_dDeriv`.

## Formalization Notes

* In Theorem 1 (`arXiv:2207.08354v1`, p. 11), $\varepsilon_{\mathbb{D}} \succ_{\mathbb{D}} 0$
  and $\delta_{\mathbb{D}} \succ_{\mathbb{D}} 0$ require membership in
  $\mathbb{D}^+ \setminus \mathbb{O}_0$ (`dStrongPos`) for the same reason as in Section 2
  Definitions 4–6.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08354

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

private lemma hypCoord₁_smul_dE₁_add_smul_dE₂ (x y : ℝ) :
    hypCoord₁ (x • dE₁ + y • dE₂) = x := by simp

private lemma hypCoord₂_smul_dE₁_add_smul_dE₂ (x y : ℝ) :
    hypCoord₂ (x • dE₁ + y • dE₂) = y := by simp

private lemma bcCoord₁_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₁ (z₁ • bcE₁ + z₂ • bcE₂) = z₁ := by simp

private lemma bcCoord₂_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₂ (z₁ • bcE₁ + z₂ • bcE₂) = z₂ := by simp

/-- Tagged Riemann–Stieltjes `𝔻`-sum `∑ k, f(τ_k) * (Γ(ζ_{k+1}) - Γ(ζ_k))` over `P` and `τ`. -/
def bicomplexStieltjesSum (f Γ : Hyperbolic → Bicomplex) {α β : Hyperbolic}
    (P : DPartition α β) (τ : Fin P.n → Hyperbolic) : Bicomplex :=
  ∑ k : Fin P.n, f (τ k) * (Γ (P.pts k.succ) - Γ (P.pts k.castSucc))

/-- Unfolding formula for `bicomplexStieltjesSum`. -/
theorem bicomplexStieltjesSum_def (f Γ : Hyperbolic → Bicomplex) {α β : Hyperbolic}
    (P : DPartition α β) (τ : Fin P.n → Hyperbolic) :
    bicomplexStieltjesSum f Γ P τ =
      ∑ k : Fin P.n, f (τ k) * (Γ (P.pts k.succ) - Γ (P.pts k.castSucc)) := rfl

/-- Validity of a hyperbolic tag tuple `τ` for `P : DPartition α β`:
`ζ_k ≤_𝔻 τ_k ≤_𝔻 ζ_{k+1}` for every `k`. -/
def IsValidDTag {α β : Hyperbolic} (P : DPartition α β) (τ : Fin P.n → Hyperbolic) : Prop :=
  ∀ k : Fin P.n, τ k ∈ dIcc (P.pts k.castSucc) (P.pts k.succ)

/-- Left-endpoint tag `τ_k = ζ_k` is valid for any `P : DPartition α β`. -/
theorem isValidDTag_castSucc {α β : Hyperbolic} (P : DPartition α β) :
    IsValidDTag P (fun k ↦ P.pts k.castSucc) := fun _ ↦
  (mem_dIcc_iff _ _ _).mpr ⟨le_rfl, (le_iff_hypCoord _ _).mpr
    ⟨(P.strictMono_coord₁ Fin.castSucc_lt_succ).le,
      (P.strictMono_coord₂ Fin.castSucc_lt_succ).le⟩⟩

/-- Every valid hyperbolic tag belongs to `[α, β]_𝔻`. -/
theorem IsValidDTag.mem_dIcc {α β : Hyperbolic} {P : DPartition α β}
    {τ : Fin P.n → Hyperbolic} (hτ : IsValidDTag P τ) (k : Fin P.n) : τ k ∈ dIcc α β := by
  have hk := (mem_dIcc_iff _ _ _).mp (hτ k)
  exact (mem_dIcc_iff _ _ _).mpr
    ⟨(P.pts_mem_dIcc k.castSucc).1.trans hk.1, hk.2.trans (P.pts_mem_dIcc k.succ).2⟩

/-- Coordinate decomposition of `bicomplexStieltjesSum` for product-type functions. -/
theorem bicomplexStieltjesSum_mkProductHypFun (f₁ f₂ γ₁ γ₂ : ℝ → ℂ) {α β : Hyperbolic}
    (P : DPartition α β) (τ : Fin P.n → Hyperbolic) :
    bicomplexStieltjesSum (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) P τ =
      (realStieltjesSum f₁ γ₁ P.coordPartition₁ (fun k ↦ hypCoord₁ (τ k))) • bcE₁ +
        (realStieltjesSum f₂ γ₂ P.coordPartition₂ (fun k ↦ hypCoord₂ (τ k))) • bcE₂ := by
  apply ext_bcCoord
  · rw [bicomplexStieltjesSum_def, realStieltjesSum_def]
    simp only [bcCoord₁_sum, bcCoord₁_mul, bcCoord₁_sub, bcCoord₁_mkProductHypFun, bcCoord₁_add,
      bcCoord₁_smul, bcCoord₁_bcE₁, mul_one, bcCoord₁_bcE₂, mul_zero, add_zero]
    rfl
  · rw [bicomplexStieltjesSum_def, realStieltjesSum_def]
    simp only [bcCoord₂_sum, bcCoord₂_mul, bcCoord₂_sub, bcCoord₂_mkProductHypFun, bcCoord₂_add,
      bcCoord₂_smul, bcCoord₂_bcE₁, mul_zero, bcCoord₂_bcE₂, mul_one, zero_add]
    rfl

/-- Predicate asserting that `I ∈ 𝔹ℂ` is the Riemann–Stieltjes `𝔻`-integral
`\int_{[\alpha, \beta]_{\mathbb{D}}} f\, d\Gamma` (`0` when `[α, β]_𝔻` is degenerate). -/
def HasBicomplexStieltjesIntegral (f Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic)
    (I : Bicomplex) : Prop :=
  @ite _ (IsNondegenerateDInterval α β) (Classical.propDecidable _)
    (∀ ε ∈ dStrongPos, ∃ δ ∈ dStrongPos, ∀ (P : DPartition α β) (τ : Fin P.n → Hyperbolic),
      dMesh P < δ → IsValidDTag P τ → dModulus (I - bicomplexStieltjesSum f Γ P τ) < ε)
    (I = 0)

/-- Characterization of `HasBicomplexStieltjesIntegral` on nondegenerate `[α, β]_𝔻`. -/
theorem hasBicomplexStieltjesIntegral_iff_of_nondegenerate {f Γ : Hyperbolic → Bicomplex}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β) {I : Bicomplex} :
    HasBicomplexStieltjesIntegral f Γ α β I ↔
      ∀ ε ∈ dStrongPos, ∃ δ ∈ dStrongPos, ∀ (P : DPartition α β) (τ : Fin P.n → Hyperbolic),
        dMesh P < δ → IsValidDTag P τ → dModulus (I - bicomplexStieltjesSum f Γ P τ) < ε := by
  unfold HasBicomplexStieltjesIntegral; exact iff_of_eq (ite_eq_left hαβ)

/-- Characterization of `HasBicomplexStieltjesIntegral` on degenerate `[α, β]_𝔻`. -/
theorem hasBicomplexStieltjesIntegral_iff_of_not_nondegenerate {f Γ : Hyperbolic → Bicomplex}
    {α β : Hyperbolic} (hαβ : ¬ IsNondegenerateDInterval α β) {I : Bicomplex} :
    HasBicomplexStieltjesIntegral f Γ α β I ↔ I = 0 := by
  unfold HasBicomplexStieltjesIntegral; exact iff_of_eq (ite_eq_right hαβ)

/-- On degenerate `[α, β]_𝔻`, `0` is the bicomplex Riemann–Stieltjes integral. -/
theorem hasBicomplexStieltjesIntegral_of_not_nondegenerate (f Γ : Hyperbolic → Bicomplex)
    {α β : Hyperbolic} (hαβ : ¬ IsNondegenerateDInterval α β) :
    HasBicomplexStieltjesIntegral f Γ α β 0 := by
  rw [hasBicomplexStieltjesIntegral_iff_of_not_nondegenerate hαβ]

/-- Uniqueness of the bicomplex Riemann–Stieltjes integral. -/
theorem HasBicomplexStieltjesIntegral.unique {f Γ : Hyperbolic → Bicomplex}
    {α β : Hyperbolic} {I₁ I₂ : Bicomplex}
    (h₁ : HasBicomplexStieltjesIntegral f Γ α β I₁)
    (h₂ : HasBicomplexStieltjesIntegral f Γ α β I₂) : I₁ = I₂ := by
  by_cases hαβ : IsNondegenerateDInterval α β
  · rw [hasBicomplexStieltjesIntegral_iff_of_nondegenerate hαβ] at h₁ h₂
    by_contra hne
    have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
    have hpos : 0 < ‖bcCoord₁ I₁ - bcCoord₁ I₂‖ ∨ 0 < ‖bcCoord₂ I₁ - bcCoord₂ I₂‖ := by
      by_contra hall; push Not at hall
      exact hne (ext_bcCoord (sub_eq_zero.mp (norm_le_zero_iff.mp hall.1))
        (sub_eq_zero.mp (norm_le_zero_iff.mp hall.2)))
    let r := max ‖bcCoord₁ I₁ - bcCoord₁ I₂‖ ‖bcCoord₂ I₁ - bcCoord₂ I₂‖
    have hr : 0 < r := by
      rcases hpos with h | h
      · exact lt_of_lt_of_le h (le_max_left _ _)
      · exact lt_of_lt_of_le h (le_max_right _ _)
    let ε : Hyperbolic := (r / 4) • dE₁ + (r / 4) • dE₂
    have hε : ε ∈ dStrongPos := by simp [ε]; linarith
    obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ ε hε
    obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ ε hε
    rw [mem_dStrongPos_iff] at hδ₁ hδ₂
    obtain ⟨N₁, hN₁, hm₁⟩ := RealPartition.exists_uniform_mesh_lt hlt.1 (lt_min hδ₁.1 hδ₂.1)
    obtain ⟨N₂, hN₂, hm₂⟩ := RealPartition.exists_uniform_mesh_lt hlt.2 (lt_min hδ₁.2 hδ₂.2)
    let N := max N₁ N₂
    have hN : 1 ≤ N := le_trans hN₁ (le_max_left N₁ N₂)
    let P₁ := RealPartition.uniform hlt.1 N hN
    let P₂ := RealPartition.uniform hlt.2 N hN
    let P := DPartition.ofRealPartitions P₁ P₂ rfl
    let τ : Fin P.n → Hyperbolic := fun k ↦ P.pts k.castSucc
    have hm₁' : P₁.mesh < min (hypCoord₁ δ₁) (hypCoord₁ δ₂) := by
      rw [RealPartition.mesh_uniform] at hm₁ ⊢
      exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sub_pos.mpr hlt.1).le
        (by positivity) (by exact_mod_cast le_max_left N₁ N₂)) hm₁
    have hm₂' : P₂.mesh < min (hypCoord₂ δ₁) (hypCoord₂ δ₂) := by
      rw [RealPartition.mesh_uniform] at hm₂ ⊢
      exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sub_pos.mpr hlt.2).le
        (by positivity) (by exact_mod_cast le_max_right N₁ N₂)) hm₂
    have hP1 : hypCoord₁ (dMesh P) = P₁.mesh := by
      rw [DPartition.hypCoord₁_dMesh_eq_mesh]
      exact DPartition.ofRealPartitions_coordPartition₁_mesh P₁ P₂ rfl
    have hP2 : hypCoord₂ (dMesh P) = P₂.mesh := by
      rw [DPartition.hypCoord₂_dMesh_eq_mesh]
      exact DPartition.ofRealPartitions_coordPartition₂_mesh P₁ P₂ rfl
    have hP_δ₁ : dMesh P < δ₁ := by
      rw [lt_iff_le_and_ne]
      refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
      · rw [hP1]; exact le_of_lt (lt_of_lt_of_le hm₁' (min_le_left _ _))
      · rw [hP2]; exact le_of_lt (lt_of_lt_of_le hm₂' (min_le_left _ _))
      · have hc := congrArg hypCoord₁ heq; rw [hP1] at hc
        linarith [min_le_left (hypCoord₁ δ₁) (hypCoord₁ δ₂)]
    have hP_δ₂ : dMesh P < δ₂ := by
      rw [lt_iff_le_and_ne]
      refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
      · rw [hP1]; exact le_of_lt (lt_of_lt_of_le hm₁' (min_le_right _ _))
      · rw [hP2]; exact le_of_lt (lt_of_lt_of_le hm₂' (min_le_right _ _))
      · have hc := congrArg hypCoord₁ heq; rw [hP1] at hc
        linarith [min_le_right (hypCoord₁ δ₁) (hypCoord₁ δ₂)]
    have b₁ := H₁ P τ hP_δ₁ (isValidDTag_castSucc P)
    have b₂ := H₂ P τ hP_δ₂ (isValidDTag_castSucc P)
    have hle1 := ((le_iff_hypCoord _ _).mp b₁.le).1
    have hle2 := ((le_iff_hypCoord _ _).mp b₁.le).2
    have hle1' := ((le_iff_hypCoord _ _).mp b₂.le).1
    have hle2' := ((le_iff_hypCoord _ _).mp b₂.le).2
    simp only [ε, hypCoord₁_dModulus, hypCoord₂_dModulus, bcCoord₁_sub, bcCoord₂_sub,
      hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂] at hle1 hle2 hle1' hle2'
    have hn1 : ‖bcCoord₁ I₁ - bcCoord₁ I₂‖ < r := by
      have htri := norm_sub_le (bcCoord₁ I₁ - bcCoord₁ (bicomplexStieltjesSum f Γ P τ))
        (bcCoord₁ I₂ - bcCoord₁ (bicomplexStieltjesSum f Γ P τ))
      have heq : (bcCoord₁ I₁ - bcCoord₁ (bicomplexStieltjesSum f Γ P τ)) -
          (bcCoord₁ I₂ - bcCoord₁ (bicomplexStieltjesSum f Γ P τ)) = bcCoord₁ I₁ - bcCoord₁ I₂ := by
        ring
      rw [heq] at htri; linarith [hr]
    have hn2 : ‖bcCoord₂ I₁ - bcCoord₂ I₂‖ < r := by
      have htri := norm_sub_le (bcCoord₂ I₁ - bcCoord₂ (bicomplexStieltjesSum f Γ P τ))
        (bcCoord₂ I₂ - bcCoord₂ (bicomplexStieltjesSum f Γ P τ))
      have heq : (bcCoord₂ I₁ - bcCoord₂ (bicomplexStieltjesSum f Γ P τ)) -
          (bcCoord₂ I₂ - bcCoord₂ (bicomplexStieltjesSum f Γ P τ)) = bcCoord₂ I₁ - bcCoord₂ I₂ := by
        ring
      rw [heq] at htri; linarith [hr]
    exact lt_irrefl r (max_lt hn1 hn2)
  · rw [hasBicomplexStieltjesIntegral_iff_of_not_nondegenerate hαβ] at h₁ h₂; rw [h₁, h₂]

/-- Integrability predicate for the bicomplex Riemann–Stieltjes integral on `[α, β]_𝔻`. -/
def BicomplexStieltjesIntegrable (f Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Prop :=
  ∃ I : Bicomplex, HasBicomplexStieltjesIntegral f Γ α β I

/-- Value of the bicomplex Riemann–Stieltjes integral
`\int_{[\alpha, \beta]_{\mathbb{D}}} f\, d\Gamma` (`0` if not integrable). -/
def bicomplexStieltjesIntegral (f Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Bicomplex :=
  @dite _ (BicomplexStieltjesIntegrable f Γ α β) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- If `BicomplexStieltjesIntegrable f Γ α β` holds, `bicomplexStieltjesIntegral` satisfies
`HasBicomplexStieltjesIntegral`. -/
theorem BicomplexStieltjesIntegrable.hasBicomplexStieltjesIntegral
    {f Γ : Hyperbolic → Bicomplex} {α β : Hyperbolic}
    (h : BicomplexStieltjesIntegrable f Γ α β) :
    HasBicomplexStieltjesIntegral f Γ α β (bicomplexStieltjesIntegral f Γ α β) := by
  unfold bicomplexStieltjesIntegral; rw [dite_eq_left h]; exact h.choose_spec

/-- If `HasBicomplexStieltjesIntegral f Γ α β I` holds, then
`bicomplexStieltjesIntegral f Γ α β = I`. -/
theorem HasBicomplexStieltjesIntegral.bicomplexStieltjesIntegral_eq
    {f Γ : Hyperbolic → Bicomplex} {α β : Hyperbolic} {I : Bicomplex}
    (h : HasBicomplexStieltjesIntegral f Γ α β I) :
    bicomplexStieltjesIntegral f Γ α β = I :=
  (BicomplexStieltjesIntegrable.hasBicomplexStieltjesIntegral ⟨I, h⟩).unique h

/-- On degenerate `[α, β]_𝔻`, `bicomplexStieltjesIntegral f Γ α β = 0`. -/
theorem bicomplexStieltjesIntegral_of_not_nondegenerate (f Γ : Hyperbolic → Bicomplex)
    {α β : Hyperbolic} (hαβ : ¬ IsNondegenerateDInterval α β) :
    bicomplexStieltjesIntegral f Γ α β = 0 :=
  (hasBicomplexStieltjesIntegral_of_not_nondegenerate f Γ hαβ).bicomplexStieltjesIntegral_eq

/-- Componentwise sufficiency for `HasBicomplexStieltjesIntegral` of product-type functions. -/
theorem hasBicomplexStieltjesIntegral_mkProductHypFun_of_components
    {f₁ f₂ γ₁ γ₂ : ℝ → ℂ} {α β : Hyperbolic} {I₁ I₂ : ℂ}
    (hαβ : IsNondegenerateDInterval α β)
    (h₁ : HasComplexStieltjesIntegral f₁ γ₁ (hypCoord₁ α) (hypCoord₁ β) I₁)
    (h₂ : HasComplexStieltjesIntegral f₂ γ₂ (hypCoord₂ α) (hypCoord₂ β) I₂) :
    HasBicomplexStieltjesIntegral (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β
      (I₁ • bcE₁ + I₂ • bcE₂) := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  rw [hasComplexStieltjesIntegral_iff_of_lt hlt.1] at h₁
  rw [hasComplexStieltjesIntegral_iff_of_lt hlt.2] at h₂
  rw [hasBicomplexStieltjesIntegral_iff_of_nondegenerate hαβ]
  intro ε hε
  rw [mem_dStrongPos_iff] at hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁ (hypCoord₁ ε) hε.1
  obtain ⟨δ₂, hδ₂, H₂⟩ := h₂ (hypCoord₂ ε) hε.2
  refine ⟨(δ₁ / 2) • dE₁ + (δ₂ / 2) • dE₂, by simp [half_pos hδ₁, half_pos hδ₂],
    fun P τ hP hτ ↦ ?_⟩
  have hP_le := (le_iff_hypCoord _ _).mp hP.le
  have hm₁ : P.coordPartition₁.mesh < δ₁ := by
    have h1 := hP_le.1
    rw [DPartition.hypCoord₁_dMesh_eq_mesh, hypCoord₁_smul_dE₁_add_smul_dE₂] at h1
    linarith [half_pos hδ₁]
  have hm₂ : P.coordPartition₂.mesh < δ₂ := by
    have h2 := hP_le.2
    rw [DPartition.hypCoord₂_dMesh_eq_mesh, hypCoord₂_smul_dE₁_add_smul_dE₂] at h2
    linarith [half_pos hδ₂]
  have hτ₁ : IsValidTag P.coordPartition₁ (fun k ↦ hypCoord₁ (τ k)) := fun k ↦ by
    have hk := (mem_dIcc_iff _ _ _).mp (hτ k)
    exact ⟨((le_iff_hypCoord _ _).mp hk.1).1, ((le_iff_hypCoord _ _).mp hk.2).1⟩
  have hτ₂ : IsValidTag P.coordPartition₂ (fun k ↦ hypCoord₂ (τ k)) := fun k ↦ by
    have hk := (mem_dIcc_iff _ _ _).mp (hτ k)
    exact ⟨((le_iff_hypCoord _ _).mp hk.1).2, ((le_iff_hypCoord _ _).mp hk.2).2⟩
  have b₁ := H₁ P.coordPartition₁ (fun k ↦ hypCoord₁ (τ k)) hm₁ hτ₁
  have b₂ := H₂ P.coordPartition₂ (fun k ↦ hypCoord₂ (τ k)) hm₂ hτ₂
  rw [lt_iff_le_and_ne]
  refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
  · simp only [hypCoord₁_dModulus, bcCoord₁_sub, bcCoord₁_smul_bcE₁_add_smul_bcE₂,
      bicomplexStieltjesSum_mkProductHypFun]
    exact b₁.le
  · simp only [hypCoord₂_dModulus, bcCoord₂_sub, bcCoord₂_smul_bcE₁_add_smul_bcE₂,
      bicomplexStieltjesSum_mkProductHypFun]
    exact b₂.le
  · have hc := congrArg hypCoord₁ heq
    simp only [hypCoord₁_dModulus, bcCoord₁_sub, bcCoord₁_smul_bcE₁_add_smul_bcE₂,
      bicomplexStieltjesSum_mkProductHypFun] at hc
    linarith

/-- If `Γ` is a product-type function of `𝔻`-bounded variation on `[α, β]_𝔻` and `f` is a
`𝔻`-continuous product-type function on `[α, β]_𝔻`, then `f` is Riemann–Stieltjes `𝔻`-integrable
with respect to `Γ` on `[α, β]_𝔻`. -/
theorem bicomplexStieltjesIntegrable_of_isDContinuousHypOn_isDBoundedVariation
    {f Γ : Hyperbolic → Bicomplex} {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β)
    (hf_prod : IsProductTypeHypFunOn f (dIcc α β))
    (hf_cont : IsDContinuousHypOn f (dIcc α β))
    (hΓ_prod : IsProductTypeHypFunOn Γ (dIcc α β))
    (hΓ_bv : IsDBoundedVariation Γ α β) :
    BicomplexStieltjesIntegrable f Γ α β := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hne₁ := Set.nonempty_Icc.mpr hlt.1.le
  have hne₂ := Set.nonempty_Icc.mpr hlt.2.le
  rcases hf_prod with ⟨f₁, f₂, hf_eq⟩
  rcases hΓ_prod with ⟨γ₁, γ₂, hΓ_eq⟩
  have hf_cont' : IsDContinuousHypOn (mkProductHypFun f₁ f₂) (dIcc α β) := by
    rw [isDContinuousHypOn_iff_continuousOn] at hf_cont ⊢
    exact hf_cont.congr fun _ hτ ↦ (hf_eq hτ).symm
  rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂] at hf_cont'
  have hΓ_bv' : IsDBoundedVariation (mkProductHypFun γ₁ γ₂) α β := by
    rcases hΓ_bv with ⟨M, hM0, hM⟩
    refine ⟨M, hM0, fun P ↦ ?_⟩
    have hpeq : dPartVar (mkProductHypFun γ₁ γ₂) P = dPartVar Γ P := by
      rw [dPartVar_def, dPartVar_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hΓ_eq (P.pts_mem_dIcc k.succ), hΓ_eq (P.pts_mem_dIcc k.castSucc)]
    rw [hpeq]; exact hM P
  obtain ⟨hγ₁_bv, hγ₂_bv⟩ := (isDBoundedVariation_iff_components γ₁ γ₂ hαβ).mp hΓ_bv'
  have hint₁ := hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hf_cont'.1 hγ₁_bv
  have hint₂ := hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hf_cont'.2 hγ₂_bv
  have hint_mk := hasBicomplexStieltjesIntegral_mkProductHypFun_of_components hαβ hint₁ hint₂
  refine ⟨complexStieltjesIntegral f₁ γ₁ (hypCoord₁ α) (hypCoord₁ β) • bcE₁ +
    complexStieltjesIntegral f₂ γ₂ (hypCoord₂ α) (hypCoord₂ β) • bcE₂, ?_⟩
  rw [hasBicomplexStieltjesIntegral_iff_of_nondegenerate hαβ] at hint_mk ⊢
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := hint_mk ε hε
  refine ⟨δ, hδ, fun P τ hP hτ ↦ ?_⟩
  have hsum_eq : bicomplexStieltjesSum f Γ P τ =
      bicomplexStieltjesSum (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) P τ := by
    rw [bicomplexStieltjesSum_def, bicomplexStieltjesSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hf_eq (hτ.mem_dIcc k), hΓ_eq (P.pts_mem_dIcc k.succ), hΓ_eq (P.pts_mem_dIcc k.castSucc)]
  rw [hsum_eq]; exact H P τ hP hτ

/-- Idempotent decomposition of the Riemann–Stieltjes `𝔻`-integral:
`\int_{[\alpha, \beta]_{\mathbb{D}}} (f_1 \mathbf{e}_1 + f_2 \mathbf{e}_2)\,
d(\gamma_1 \mathbf{e}_1 + \gamma_2 \mathbf{e}_2) = (\int_{\alpha_1}^{\beta_1} f_1\, d\gamma_1)
\mathbf{e}_1 + (\int_{\alpha_2}^{\beta_2} f_2\, d\gamma_2) \mathbf{e}_2`. -/
theorem bicomplexStieltjesIntegral_mkProductHypFun {f₁ f₂ γ₁ γ₂ : ℝ → ℂ} {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β)
    (hf₁ : ContinuousOn f₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)))
    (hf₂ : ContinuousOn f₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)))
    (hγ₁ : BoundedVariationOn γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)))
    (hγ₂ : BoundedVariationOn γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β))) :
    bicomplexStieltjesIntegral (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β =
      (complexStieltjesIntegral f₁ γ₁ (hypCoord₁ α) (hypCoord₁ β)) • bcE₁ +
        (complexStieltjesIntegral f₂ γ₂ (hypCoord₂ α) (hypCoord₂ β)) • bcE₂ :=
  (hasBicomplexStieltjesIntegral_mkProductHypFun_of_components hαβ
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hf₁ hγ₁)
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn
      hf₂ hγ₂)).bicomplexStieltjesIntegral_eq

/-- Linearity of the Riemann–Stieltjes `𝔻`-integral in the integrand:
`\int_{[\alpha, \beta]_{\mathbb{D}}} (af + bg)\, d\Gamma = a \int f\, d\Gamma +
b \int g\, d\Gamma`. -/
theorem bicomplexStieltjesIntegral_linear_left {f g Γ : Hyperbolic → Bicomplex}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hf_prod : IsProductTypeHypFunOn f (dIcc α β))
    (hf_cont : IsDContinuousHypOn f (dIcc α β))
    (hg_prod : IsProductTypeHypFunOn g (dIcc α β))
    (hg_cont : IsDContinuousHypOn g (dIcc α β))
    (hΓ_prod : IsProductTypeHypFunOn Γ (dIcc α β))
    (hΓ_bv : IsDBoundedVariation Γ α β) (a b : Bicomplex) :
    bicomplexStieltjesIntegral (fun τ ↦ a * f τ + b * g τ) Γ α β =
      a * bicomplexStieltjesIntegral f Γ α β + b * bicomplexStieltjesIntegral g Γ α β := by
  have hint_f := (bicomplexStieltjesIntegrable_of_isDContinuousHypOn_isDBoundedVariation
    hαβ hf_prod hf_cont hΓ_prod hΓ_bv).hasBicomplexStieltjesIntegral
  have hint_g := (bicomplexStieltjesIntegrable_of_isDContinuousHypOn_isDBoundedVariation
    hαβ hg_prod hg_cont hΓ_prod hΓ_bv).hasBicomplexStieltjesIntegral
  suffices HasBicomplexStieltjesIntegral (fun τ ↦ a * f τ + b * g τ) Γ α β
      (a * bicomplexStieltjesIntegral f Γ α β + b * bicomplexStieltjesIntegral g Γ α β) from
    this.bicomplexStieltjesIntegral_eq
  rw [hasBicomplexStieltjesIntegral_iff_of_nondegenerate hαβ] at hint_f hint_g ⊢
  intro ε hε
  rw [mem_dStrongPos_iff] at hε
  let M₁ := ‖bcCoord₁ a‖ + 1
  let M₂ := ‖bcCoord₂ a‖ + 1
  let N₁ := ‖bcCoord₁ b‖ + 1
  let N₂ := ‖bcCoord₂ b‖ + 1
  let ε₁ : Hyperbolic :=
    (hypCoord₁ ε / (4 * M₁)) • dE₁ + (hypCoord₂ ε / (4 * M₂)) • dE₂
  let ε₂ : Hyperbolic :=
    (hypCoord₁ ε / (4 * N₁)) • dE₁ + (hypCoord₂ ε / (4 * N₂)) • dE₂
  have hε₁ : ε₁ ∈ dStrongPos := by
    simp only [ε₁, mem_dStrongPos_iff, hypCoord₁_smul_dE₁_add_smul_dE₂,
      hypCoord₂_smul_dE₁_add_smul_dE₂]
    exact ⟨div_pos hε.1 (by positivity), div_pos hε.2 (by positivity)⟩
  have hε₂ : ε₂ ∈ dStrongPos := by
    simp only [ε₂, mem_dStrongPos_iff, hypCoord₁_smul_dE₁_add_smul_dE₂,
      hypCoord₂_smul_dE₁_add_smul_dE₂]
    exact ⟨div_pos hε.1 (by positivity), div_pos hε.2 (by positivity)⟩
  obtain ⟨δ₁, hδ₁, H₁⟩ := hint_f ε₁ hε₁
  obtain ⟨δ₂, hδ₂, H₂⟩ := hint_g ε₂ hε₂
  rw [mem_dStrongPos_iff] at hδ₁ hδ₂
  refine ⟨(min (hypCoord₁ δ₁) (hypCoord₁ δ₂) / 2) • dE₁ +
      (min (hypCoord₂ δ₁) (hypCoord₂ δ₂) / 2) • dE₂,
    by simp [half_pos (lt_min hδ₁.1 hδ₂.1), half_pos (lt_min hδ₁.2 hδ₂.2)],
    fun P τ hP hτ ↦ ?_⟩
  have hP_le := (le_iff_hypCoord _ _).mp hP.le
  have hP_δ₁ : dMesh P < δ₁ := by
    rw [lt_iff_le_and_ne]
    refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · have h1 := hP_le.1; simp at h1
      linarith [min_le_left (hypCoord₁ δ₁) (hypCoord₁ δ₂), half_pos (lt_min hδ₁.1 hδ₂.1)]
    · have h2 := hP_le.2; simp at h2
      linarith [min_le_left (hypCoord₂ δ₁) (hypCoord₂ δ₂), half_pos (lt_min hδ₁.2 hδ₂.2)]
    · have hc := congrArg hypCoord₁ heq; have h1 := hP_le.1; simp at h1
      linarith [min_le_left (hypCoord₁ δ₁) (hypCoord₁ δ₂), half_pos (lt_min hδ₁.1 hδ₂.1)]
  have hP_δ₂ : dMesh P < δ₂ := by
    rw [lt_iff_le_and_ne]
    refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · have h1 := hP_le.1; simp at h1
      linarith [min_le_right (hypCoord₁ δ₁) (hypCoord₁ δ₂), half_pos (lt_min hδ₁.1 hδ₂.1)]
    · have h2 := hP_le.2; simp at h2
      linarith [min_le_right (hypCoord₂ δ₁) (hypCoord₂ δ₂), half_pos (lt_min hδ₁.2 hδ₂.2)]
    · have hc := congrArg hypCoord₁ heq; have h1 := hP_le.1; simp at h1
      linarith [min_le_right (hypCoord₁ δ₁) (hypCoord₁ δ₂), half_pos (lt_min hδ₁.1 hδ₂.1)]
  have hsum_lin : bicomplexStieltjesSum (fun τ ↦ a * f τ + b * g τ) Γ P τ =
      a * bicomplexStieltjesSum f Γ P τ + b * bicomplexStieltjesSum g Γ P τ := by
    simp only [bicomplexStieltjesSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  let Df := bicomplexStieltjesIntegral f Γ α β - bicomplexStieltjesSum f Γ P τ
  let Dg := bicomplexStieltjesIntegral g Γ α β - bicomplexStieltjesSum g Γ P τ
  have hdiff_eq :
      (a * bicomplexStieltjesIntegral f Γ α β + b * bicomplexStieltjesIntegral g Γ α β) -
        bicomplexStieltjesSum (fun τ ↦ a * f τ + b * g τ) Γ P τ = a * Df + b * Dg := by
    dsimp only [Df, Dg]; rw [hsum_lin]; ring
  have b₁ := (le_iff_hypCoord _ _).mp (H₁ P τ hP_δ₁ hτ).le
  have b₂ := (le_iff_hypCoord _ _).mp (H₂ P τ hP_δ₂ hτ).le
  simp only [ε₁, ε₂, hypCoord₁_dModulus, hypCoord₂_dModulus,
    hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂] at b₁ b₂
  have hbound₁ : ‖bcCoord₁ a * bcCoord₁ Df + bcCoord₁ b * bcCoord₁ Dg‖ ≤ hypCoord₁ ε / 2 := by
    calc
      ‖bcCoord₁ a * bcCoord₁ Df + bcCoord₁ b * bcCoord₁ Dg‖ ≤
          ‖bcCoord₁ a‖ * ‖bcCoord₁ Df‖ + ‖bcCoord₁ b‖ * ‖bcCoord₁ Dg‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M₁ * (hypCoord₁ ε / (4 * M₁)) + N₁ * (hypCoord₁ ε / (4 * N₁)) :=
        add_le_add (mul_le_mul (by linarith) b₁.1 (norm_nonneg _) (by positivity))
          (mul_le_mul (by linarith) b₂.1 (norm_nonneg _) (by positivity))
      _ = hypCoord₁ ε / 2 := by
        have hM1 : M₁ ≠ 0 := by positivity
        have hN1 : N₁ ≠ 0 := by positivity
        field_simp; ring
  have hbound₂ : ‖bcCoord₂ a * bcCoord₂ Df + bcCoord₂ b * bcCoord₂ Dg‖ ≤ hypCoord₂ ε / 2 := by
    calc
      ‖bcCoord₂ a * bcCoord₂ Df + bcCoord₂ b * bcCoord₂ Dg‖ ≤
          ‖bcCoord₂ a‖ * ‖bcCoord₂ Df‖ + ‖bcCoord₂ b‖ * ‖bcCoord₂ Dg‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M₂ * (hypCoord₂ ε / (4 * M₂)) + N₂ * (hypCoord₂ ε / (4 * N₂)) :=
        add_le_add (mul_le_mul (by linarith) b₁.2 (norm_nonneg _) (by positivity))
          (mul_le_mul (by linarith) b₂.2 (norm_nonneg _) (by positivity))
      _ = hypCoord₂ ε / 2 := by
        have hM2 : M₂ ≠ 0 := by positivity
        have hN2 : N₂ ≠ 0 := by positivity
        field_simp; ring
  rw [hdiff_eq, lt_iff_le_and_ne]
  refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
  · simp only [hypCoord₁_dModulus, bcCoord₁_add, bcCoord₁_mul]; linarith [hε.1]
  · simp only [hypCoord₂_dModulus, bcCoord₂_add, bcCoord₂_mul]; linarith [hε.2]
  · have hc := congrArg hypCoord₁ heq
    simp only [hypCoord₁_dModulus, bcCoord₁_add, bcCoord₁_mul] at hc
    linarith [hε.1]

/-- Linearity of the Riemann–Stieltjes `𝔻`-integral in the integrator:
`\int_{[\alpha, \beta]_{\mathbb{D}}} f\, d(a\Gamma + b\Lambda) = a \int f\, d\Gamma +
b \int f\, d\Lambda`. -/
theorem bicomplexStieltjesIntegral_linear_right {f Γ Λ : Hyperbolic → Bicomplex}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hf_prod : IsProductTypeHypFunOn f (dIcc α β))
    (hf_cont : IsDContinuousHypOn f (dIcc α β))
    (hΓ_prod : IsProductTypeHypFunOn Γ (dIcc α β))
    (hΓ_bv : IsDBoundedVariation Γ α β)
    (hΛ_prod : IsProductTypeHypFunOn Λ (dIcc α β))
    (hΛ_bv : IsDBoundedVariation Λ α β) (a b : Bicomplex) :
    bicomplexStieltjesIntegral f (fun τ ↦ a * Γ τ + b * Λ τ) α β =
      a * bicomplexStieltjesIntegral f Γ α β + b * bicomplexStieltjesIntegral f Λ α β := by
  have hint_Γ := (bicomplexStieltjesIntegrable_of_isDContinuousHypOn_isDBoundedVariation
    hαβ hf_prod hf_cont hΓ_prod hΓ_bv).hasBicomplexStieltjesIntegral
  have hint_Λ := (bicomplexStieltjesIntegrable_of_isDContinuousHypOn_isDBoundedVariation
    hαβ hf_prod hf_cont hΛ_prod hΛ_bv).hasBicomplexStieltjesIntegral
  suffices HasBicomplexStieltjesIntegral f (fun τ ↦ a * Γ τ + b * Λ τ) α β
      (a * bicomplexStieltjesIntegral f Γ α β + b * bicomplexStieltjesIntegral f Λ α β) from
    this.bicomplexStieltjesIntegral_eq
  rw [hasBicomplexStieltjesIntegral_iff_of_nondegenerate hαβ] at hint_Γ hint_Λ ⊢
  intro ε hε
  rw [mem_dStrongPos_iff] at hε
  let M₁ := ‖bcCoord₁ a‖ + 1
  let M₂ := ‖bcCoord₂ a‖ + 1
  let N₁ := ‖bcCoord₁ b‖ + 1
  let N₂ := ‖bcCoord₂ b‖ + 1
  let ε₁ : Hyperbolic :=
    (hypCoord₁ ε / (4 * M₁)) • dE₁ + (hypCoord₂ ε / (4 * M₂)) • dE₂
  let ε₂ : Hyperbolic :=
    (hypCoord₁ ε / (4 * N₁)) • dE₁ + (hypCoord₂ ε / (4 * N₂)) • dE₂
  have hε₁ : ε₁ ∈ dStrongPos := by
    simp only [ε₁, mem_dStrongPos_iff, hypCoord₁_smul_dE₁_add_smul_dE₂,
      hypCoord₂_smul_dE₁_add_smul_dE₂]
    exact ⟨div_pos hε.1 (by positivity), div_pos hε.2 (by positivity)⟩
  have hε₂ : ε₂ ∈ dStrongPos := by
    simp only [ε₂, mem_dStrongPos_iff, hypCoord₁_smul_dE₁_add_smul_dE₂,
      hypCoord₂_smul_dE₁_add_smul_dE₂]
    exact ⟨div_pos hε.1 (by positivity), div_pos hε.2 (by positivity)⟩
  obtain ⟨δ₁, hδ₁, H₁⟩ := hint_Γ ε₁ hε₁
  obtain ⟨δ₂, hδ₂, H₂⟩ := hint_Λ ε₂ hε₂
  rw [mem_dStrongPos_iff] at hδ₁ hδ₂
  refine ⟨(min (hypCoord₁ δ₁) (hypCoord₁ δ₂) / 2) • dE₁ +
      (min (hypCoord₂ δ₁) (hypCoord₂ δ₂) / 2) • dE₂,
    by simp [half_pos (lt_min hδ₁.1 hδ₂.1), half_pos (lt_min hδ₁.2 hδ₂.2)],
    fun P τ hP hτ ↦ ?_⟩
  have hP_le := (le_iff_hypCoord _ _).mp hP.le
  have hP_δ₁ : dMesh P < δ₁ := by
    rw [lt_iff_le_and_ne]
    refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · have h1 := hP_le.1; simp at h1
      linarith [min_le_left (hypCoord₁ δ₁) (hypCoord₁ δ₂), half_pos (lt_min hδ₁.1 hδ₂.1)]
    · have h2 := hP_le.2; simp at h2
      linarith [min_le_left (hypCoord₂ δ₁) (hypCoord₂ δ₂), half_pos (lt_min hδ₁.2 hδ₂.2)]
    · have hc := congrArg hypCoord₁ heq; have h1 := hP_le.1; simp at h1
      linarith [min_le_left (hypCoord₁ δ₁) (hypCoord₁ δ₂), half_pos (lt_min hδ₁.1 hδ₂.1)]
  have hP_δ₂ : dMesh P < δ₂ := by
    rw [lt_iff_le_and_ne]
    refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · have h1 := hP_le.1; simp at h1
      linarith [min_le_right (hypCoord₁ δ₁) (hypCoord₁ δ₂), half_pos (lt_min hδ₁.1 hδ₂.1)]
    · have h2 := hP_le.2; simp at h2
      linarith [min_le_right (hypCoord₂ δ₁) (hypCoord₂ δ₂), half_pos (lt_min hδ₁.2 hδ₂.2)]
    · have hc := congrArg hypCoord₁ heq; have h1 := hP_le.1; simp at h1
      linarith [min_le_right (hypCoord₁ δ₁) (hypCoord₁ δ₂), half_pos (lt_min hδ₁.1 hδ₂.1)]
  have hsum_lin : bicomplexStieltjesSum f (fun τ ↦ a * Γ τ + b * Λ τ) P τ =
      a * bicomplexStieltjesSum f Γ P τ + b * bicomplexStieltjesSum f Λ P τ := by
    simp only [bicomplexStieltjesSum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  let DΓ := bicomplexStieltjesIntegral f Γ α β - bicomplexStieltjesSum f Γ P τ
  let DΛ := bicomplexStieltjesIntegral f Λ α β - bicomplexStieltjesSum f Λ P τ
  have hdiff_eq :
      (a * bicomplexStieltjesIntegral f Γ α β + b * bicomplexStieltjesIntegral f Λ α β) -
        bicomplexStieltjesSum f (fun τ ↦ a * Γ τ + b * Λ τ) P τ = a * DΓ + b * DΛ := by
    dsimp only [DΓ, DΛ]; rw [hsum_lin]; ring
  have b₁ := (le_iff_hypCoord _ _).mp (H₁ P τ hP_δ₁ hτ).le
  have b₂ := (le_iff_hypCoord _ _).mp (H₂ P τ hP_δ₂ hτ).le
  simp only [ε₁, ε₂, hypCoord₁_dModulus, hypCoord₂_dModulus,
    hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂] at b₁ b₂
  have hbound₁ : ‖bcCoord₁ a * bcCoord₁ DΓ + bcCoord₁ b * bcCoord₁ DΛ‖ ≤ hypCoord₁ ε / 2 := by
    calc
      ‖bcCoord₁ a * bcCoord₁ DΓ + bcCoord₁ b * bcCoord₁ DΛ‖ ≤
          ‖bcCoord₁ a‖ * ‖bcCoord₁ DΓ‖ + ‖bcCoord₁ b‖ * ‖bcCoord₁ DΛ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M₁ * (hypCoord₁ ε / (4 * M₁)) + N₁ * (hypCoord₁ ε / (4 * N₁)) :=
        add_le_add (mul_le_mul (by linarith) b₁.1 (norm_nonneg _) (by positivity))
          (mul_le_mul (by linarith) b₂.1 (norm_nonneg _) (by positivity))
      _ = hypCoord₁ ε / 2 := by
        have hM1 : M₁ ≠ 0 := by positivity
        have hN1 : N₁ ≠ 0 := by positivity
        field_simp; ring
  have hbound₂ : ‖bcCoord₂ a * bcCoord₂ DΓ + bcCoord₂ b * bcCoord₂ DΛ‖ ≤ hypCoord₂ ε / 2 := by
    calc
      ‖bcCoord₂ a * bcCoord₂ DΓ + bcCoord₂ b * bcCoord₂ DΛ‖ ≤
          ‖bcCoord₂ a‖ * ‖bcCoord₂ DΓ‖ + ‖bcCoord₂ b‖ * ‖bcCoord₂ DΛ‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M₂ * (hypCoord₂ ε / (4 * M₂)) + N₂ * (hypCoord₂ ε / (4 * N₂)) :=
        add_le_add (mul_le_mul (by linarith) b₁.2 (norm_nonneg _) (by positivity))
          (mul_le_mul (by linarith) b₂.2 (norm_nonneg _) (by positivity))
      _ = hypCoord₂ ε / 2 := by
        have hM2 : M₂ ≠ 0 := by positivity
        have hN2 : N₂ ≠ 0 := by positivity
        field_simp; ring
  rw [hdiff_eq, lt_iff_le_and_ne]
  refine ⟨(le_iff_hypCoord _ _).mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
  · simp only [hypCoord₁_dModulus, bcCoord₁_add, bcCoord₁_mul]; linarith [hε.1]
  · simp only [hypCoord₂_dModulus, bcCoord₂_add, bcCoord₂_mul]; linarith [hε.2]
  · have hc := congrArg hypCoord₁ heq
    simp only [hypCoord₁_dModulus, bcCoord₁_add, bcCoord₁_mul] at hc
    linarith [hε.1]

/-- Partition additivity of the bicomplex Riemann–Stieltjes integral:
`\int_{[\alpha, \beta]_{\mathbb{D}}} f\, d\Gamma =
\sum_{k=1}^n \int_{[\zeta_{k-1}, \zeta_k]_{\mathbb{D}}} f\, d\Gamma`. -/
theorem bicomplexStieltjesIntegral_sum_chain {f Γ : Hyperbolic → Bicomplex}
    {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hf_prod : IsProductTypeHypFunOn f (dIcc α β))
    (hf_cont : IsDContinuousHypOn f (dIcc α β))
    (hΓ_prod : IsProductTypeHypFunOn Γ (dIcc α β))
    (hΓ_bv : IsDBoundedVariation Γ α β) (P : DPartition α β) :
    bicomplexStieltjesIntegral f Γ α β =
      ∑ k : Fin P.n, bicomplexStieltjesIntegral f Γ (P.pts k.castSucc) (P.pts k.succ) := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hne₁ := Set.nonempty_Icc.mpr hlt.1.le
  have hne₂ := Set.nonempty_Icc.mpr hlt.2.le
  rcases hf_prod with ⟨f₁, f₂, hf_eq⟩
  rcases hΓ_prod with ⟨γ₁, γ₂, hΓ_eq⟩
  have hf_cont' : IsDContinuousHypOn (mkProductHypFun f₁ f₂) (dIcc α β) := by
    rw [isDContinuousHypOn_iff_continuousOn] at hf_cont ⊢
    exact hf_cont.congr fun _ hτ ↦ (hf_eq hτ).symm
  rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂] at hf_cont'
  have hΓ_bv' : IsDBoundedVariation (mkProductHypFun γ₁ γ₂) α β := by
    rcases hΓ_bv with ⟨M, hM0, hM⟩
    refine ⟨M, hM0, fun Q ↦ ?_⟩
    have hpeq : dPartVar (mkProductHypFun γ₁ γ₂) Q = dPartVar Γ Q := by
      rw [dPartVar_def, dPartVar_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hΓ_eq (Q.pts_mem_dIcc k.succ), hΓ_eq (Q.pts_mem_dIcc k.castSucc)]
    rw [hpeq]; exact hM Q
  obtain ⟨hγ₁_bv, hγ₂_bv⟩ := (isDBoundedVariation_iff_components γ₁ γ₂ hαβ).mp hΓ_bv'
  have hcongr_int : ∀ (u v : Hyperbolic), IsNondegenerateDInterval u v → dIcc u v ⊆ dIcc α β →
      bicomplexStieltjesIntegral f Γ u v =
        bicomplexStieltjesIntegral (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) u v := by
    intro u v huv hsub
    have hsub₁ : Set.Icc (hypCoord₁ u) (hypCoord₁ v) ⊆ Set.Icc (hypCoord₁ α) (hypCoord₁ β) :=
      Set.Icc_subset_Icc
        ((le_iff_hypCoord _ _).mp ((mem_dIcc_iff _ _ _).mp
          (hsub (Set.left_mem_Icc.mpr huv.le))).1).1
        ((le_iff_hypCoord _ _).mp ((mem_dIcc_iff _ _ _).mp
          (hsub (Set.right_mem_Icc.mpr huv.le))).2).1
    have hsub₂ : Set.Icc (hypCoord₂ u) (hypCoord₂ v) ⊆ Set.Icc (hypCoord₂ α) (hypCoord₂ β) :=
      Set.Icc_subset_Icc
        ((le_iff_hypCoord _ _).mp ((mem_dIcc_iff _ _ _).mp
          (hsub (Set.left_mem_Icc.mpr huv.le))).1).2
        ((le_iff_hypCoord _ _).mp ((mem_dIcc_iff _ _ _).mp
          (hsub (Set.right_mem_Icc.mpr huv.le))).2).2
    have hmk := hasBicomplexStieltjesIntegral_mkProductHypFun_of_components huv
      (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn
        (hf_cont'.1.mono hsub₁) (hγ₁_bv.mono hsub₁))
      (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn
        (hf_cont'.2.mono hsub₂) (hγ₂_bv.mono hsub₂))
    have hmk' : HasBicomplexStieltjesIntegral (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) u v
        (bicomplexStieltjesIntegral (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) u v) :=
      hmk.bicomplexStieltjesIntegral_eq ▸ hmk
    suffices HasBicomplexStieltjesIntegral f Γ u v
        (bicomplexStieltjesIntegral (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) u v) from
      this.bicomplexStieltjesIntegral_eq
    rw [hasBicomplexStieltjesIntegral_iff_of_nondegenerate huv] at hmk' ⊢
    intro ε hε
    obtain ⟨δ, hδ, H⟩ := hmk' ε hε
    refine ⟨δ, hδ, fun Q τ hQ hτ ↦ ?_⟩
    have hsum_eq : bicomplexStieltjesSum f Γ Q τ =
        bicomplexStieltjesSum (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) Q τ := by
      rw [bicomplexStieltjesSum_def, bicomplexStieltjesSum_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hf_eq (hsub (hτ.mem_dIcc k)), hΓ_eq (hsub (Q.pts_mem_dIcc k.succ)),
        hΓ_eq (hsub (Q.pts_mem_dIcc k.castSucc))]
    rw [hsum_eq]; exact H Q τ hQ hτ
  rw [hcongr_int α β hαβ Subset.rfl,
    bicomplexStieltjesIntegral_mkProductHypFun hαβ hf_cont'.1 hf_cont'.2 hγ₁_bv hγ₂_bv,
    complexStieltjesIntegral_sum_chain P.coordPartition₁.pts P.coordPartition₁.strictMono.monotone
      P.coordPartition₁.pts_zero P.coordPartition₁.pts_last hf_cont'.1 hγ₁_bv,
    complexStieltjesIntegral_sum_chain P.coordPartition₂.pts P.coordPartition₂.strictMono.monotone
      P.coordPartition₂.pts_zero P.coordPartition₂.pts_last hf_cont'.2 hγ₂_bv,
    Finset.sum_smul, Finset.sum_smul]
  change (∑ k : Fin P.n,
        complexStieltjesIntegral f₁ γ₁ (P.coordPartition₁.pts k.castSucc)
          (P.coordPartition₁.pts k.succ) • bcE₁) +
      (∑ k : Fin P.n,
        complexStieltjesIntegral f₂ γ₂ (P.coordPartition₂.pts k.castSucc)
          (P.coordPartition₂.pts k.succ) • bcE₂) = _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub_k : IsNondegenerateDInterval (P.pts k.castSucc) (P.pts k.succ) :=
    (isNondegenerateDInterval_iff _ _).mpr
      ⟨P.strictMono_coord₁ Fin.castSucc_lt_succ, P.strictMono_coord₂ Fin.castSucc_lt_succ⟩
  have hsub_dIcc : dIcc (P.pts k.castSucc) (P.pts k.succ) ⊆ dIcc α β :=
    Set.Icc_subset_Icc (P.pts_mem_dIcc k.castSucc).1 (P.pts_mem_dIcc k.succ).2
  have hsub₁ : Set.Icc (hypCoord₁ (P.pts k.castSucc)) (hypCoord₁ (P.pts k.succ)) ⊆
      Set.Icc (hypCoord₁ α) (hypCoord₁ β) :=
    Set.Icc_subset_Icc (P.coordPartition₁.pts_mem_Icc k.castSucc).1
      (P.coordPartition₁.pts_mem_Icc k.succ).2
  have hsub₂ : Set.Icc (hypCoord₂ (P.pts k.castSucc)) (hypCoord₂ (P.pts k.succ)) ⊆
      Set.Icc (hypCoord₂ α) (hypCoord₂ β) :=
    Set.Icc_subset_Icc (P.coordPartition₂.pts_mem_Icc k.castSucc).1
      (P.coordPartition₂.pts_mem_Icc k.succ).2
  rw [hcongr_int _ _ hsub_k hsub_dIcc,
    bicomplexStieltjesIntegral_mkProductHypFun hsub_k
      (hf_cont'.1.mono hsub₁) (hf_cont'.2.mono hsub₂)
      (hγ₁_bv.mono hsub₁) (hγ₂_bv.mono hsub₂)]
  rfl

/-- If `Γ = γ₁ e₁ + γ₂ e₂` is piecewise `𝔻`-smooth on nondegenerate `[α, β]_𝔻` and
`f = f₁ e₁ + f₂ e₂` is `𝔻`-continuous on `[α, β]_𝔻`, then
`\int_{[\alpha, \beta]_{\mathbb{D}}} f\, d\Gamma = \int_{[\alpha, \beta]_{\mathbb{D}}} f(\tau)
\Gamma'(\tau)\, d\tau`. -/
theorem bicomplexStieltjesIntegral_eq_hypIntervalIntegral_mul_dDeriv
    {f₁ f₂ γ₁ γ₂ : ℝ → ℂ} {α β : Hyperbolic} (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsPiecewiseDSmoothOn (mkProductHypFun γ₁ γ₂) α β)
    (hf : IsDContinuousHypOn (mkProductHypFun f₁ f₂) (dIcc α β)) :
    bicomplexStieltjesIntegral (mkProductHypFun f₁ f₂) (mkProductHypFun γ₁ γ₂) α β =
      hypIntervalIntegral
        (fun τ ↦ mkProductHypFun f₁ f₂ τ * dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) τ)
        α β := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hne₁ := Set.nonempty_Icc.mpr hlt.1.le
  have hne₂ := Set.nonempty_Icc.mpr hlt.2.le
  rw [dIcc_eq_hypProductSet, isDContinuousHypOn_mkProductHypFun_iff hne₁ hne₂] at hf
  obtain ⟨hc₁, hc₂⟩ := (isPiecewiseDSmoothOn_mkProductHypFun_iff hαβ).mp hΓ
  obtain ⟨S₁, hS₁⟩ := derivWithin_eq_deriv_off_finset hlt.1 hc₁
  obtain ⟨S₂, hS₂⟩ := derivWithin_eq_deriv_off_finset hlt.2 hc₂
  let s₁ := Set.Icc (hypCoord₁ α) (hypCoord₁ β)
  let s₂ := Set.Icc (hypCoord₂ α) (hypCoord₂ β)
  have hd₁_α := differentiableWithinAt_left_of_isPiecewiseC1On hlt.1 hc₁
  have hd₂_α := differentiableWithinAt_left_of_isPiecewiseC1On hlt.2 hc₂
  have hae₁ : ∀ᵐ t ∂volume, t ∈ Set.uIoc (hypCoord₁ α) (hypCoord₁ β) →
      bcCoord₁ (mkProductHypFun f₁ f₂ (t • dE₁ + hypCoord₂ α • dE₂) *
        dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) (t • dE₁ + hypCoord₂ α • dE₂)) =
      f₁ t * deriv γ₁ t := by
    have hnull : volume ((insert (hypCoord₁ β) S₁ : Finset ℝ) : Set ℝ) = 0 :=
      (insert (hypCoord₁ β) S₁).finite_toSet.measure_zero volume
    have hcompl : ((insert (hypCoord₁ β) S₁ : Finset ℝ) : Set ℝ)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr hnull
    filter_upwards [hcompl] with t htS ht_mem
    simp only [Set.mem_compl_iff, Finset.coe_insert, Set.mem_insert_iff, not_or] at htS
    rw [Set.uIoc_of_le hlt.1.le] at ht_mem
    have ht_icc : t ∈ s₁ := ⟨ht_mem.1.le, ht_mem.2⟩
    have ht_oo : t ∈ Set.Ioo (hypCoord₁ α) (hypCoord₁ β) :=
      ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 htS.1⟩
    let τ := t • dE₁ + hypCoord₂ α • dE₂
    have hτ : τ ∈ dIcc α β := by simp [τ, ht_icc.1, ht_icc.2, hlt.2.le]
    have hw : HasDDerivWithinAt (mkProductHypFun γ₁ γ₂)
        (derivWithin γ₁ s₁ t • bcE₁ + derivWithin γ₂ s₂ (hypCoord₂ α) • bcE₂) (dIcc α β) τ := by
      rw [hasDDerivWithinAt_dIcc_mkProductHypFun_iff hαβ hτ]
      simp only [τ, hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂,
        bcCoord₁_smul_bcE₁_add_smul_bcE₂, bcCoord₂_smul_bcE₁_add_smul_bcE₂]
      exact ⟨(hS₁ t ht_icc htS.2).hasDerivWithinAt, hd₂_α.hasDerivWithinAt⟩
    change bcCoord₁ (mkProductHypFun f₁ f₂ τ *
      dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) τ) = f₁ t * deriv γ₁ t
    rw [hw.dDerivWithin_eq hαβ hτ, derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)]
    simp [τ]
  have hae₂ : ∀ᵐ s ∂volume, s ∈ Set.uIoc (hypCoord₂ α) (hypCoord₂ β) →
      bcCoord₂ (mkProductHypFun f₁ f₂ (hypCoord₁ α • dE₁ + s • dE₂) *
        dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) (hypCoord₁ α • dE₁ + s • dE₂)) =
      f₂ s * deriv γ₂ s := by
    have hnull : volume ((insert (hypCoord₂ β) S₂ : Finset ℝ) : Set ℝ) = 0 :=
      (insert (hypCoord₂ β) S₂).finite_toSet.measure_zero volume
    have hcompl : ((insert (hypCoord₂ β) S₂ : Finset ℝ) : Set ℝ)ᶜ ∈ ae volume :=
      compl_mem_ae_iff.mpr hnull
    filter_upwards [hcompl] with s hsS hs_mem
    simp only [Set.mem_compl_iff, Finset.coe_insert, Set.mem_insert_iff, not_or] at hsS
    rw [Set.uIoc_of_le hlt.2.le] at hs_mem
    have hs_icc : s ∈ s₂ := ⟨hs_mem.1.le, hs_mem.2⟩
    have hs_oo : s ∈ Set.Ioo (hypCoord₂ α) (hypCoord₂ β) :=
      ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hsS.1⟩
    let τ := hypCoord₁ α • dE₁ + s • dE₂
    have hτ : τ ∈ dIcc α β := by simp [τ, hs_icc.1, hs_icc.2, hlt.1.le]
    have hw : HasDDerivWithinAt (mkProductHypFun γ₁ γ₂)
        (derivWithin γ₁ s₁ (hypCoord₁ α) • bcE₁ + derivWithin γ₂ s₂ s • bcE₂) (dIcc α β) τ := by
      rw [hasDDerivWithinAt_dIcc_mkProductHypFun_iff hαβ hτ]
      simp only [τ, hypCoord₁_smul_dE₁_add_smul_dE₂, hypCoord₂_smul_dE₁_add_smul_dE₂,
        bcCoord₁_smul_bcE₁_add_smul_bcE₂, bcCoord₂_smul_bcE₁_add_smul_bcE₂]
      exact ⟨hd₁_α.hasDerivWithinAt, (hS₂ s hs_icc hsS.2).hasDerivWithinAt⟩
    change bcCoord₂ (mkProductHypFun f₁ f₂ τ *
      dDerivWithin (mkProductHypFun γ₁ γ₂) (dIcc α β) τ) = f₂ s * deriv γ₂ s
    rw [hw.dDerivWithin_eq hαβ hτ, derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2)]
    simp [τ]
  rw [bicomplexStieltjesIntegral_mkProductHypFun hαβ hf.1 hf.2
      (isPiecewiseC1On_boundedVariationOn hlt.1.le hc₁)
      (isPiecewiseC1On_boundedVariationOn hlt.2.le hc₂),
    complexStieltjesIntegral_eq_intervalIntegral_deriv hlt.1.le hc₁ hf.1,
    complexStieltjesIntegral_eq_intervalIntegral_deriv hlt.2.le hc₂ hf.2,
    hypIntervalIntegral_def, intervalIntegral.integral_congr_ae hae₁,
    intervalIntegral.integral_congr_ae hae₂]

end Papers.arxiv_2207_08354

end
