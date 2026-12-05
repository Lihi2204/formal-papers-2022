module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otfried Cheong, Xavier Goaoc, Andreas F.
   Holmsen, "No weak epsilon nets for lines and convex sets in space", arXiv:2202.02719 (v12),
   https://arxiv.org/abs/2202.02719, DOI: https://doi.org/10.1007/s00454-023-00573-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2202_02719.LineSpace

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-!
# The Hyperbolic Paraboloid and its Stability Configuration

Formalization of the hyperbolic paraboloid $\Sigma = \{(x, y, z) \in \mathbb{R}^3 \mid z = xy\}$,
its two families of rulings $\lambda_\alpha$ and $\ell_\beta$, the line--paraboloid intersection
dichotomy, the explicit $n$-line configuration `stabConfig n`, and the countable effective
polytope realization.

## Main declarations

- `Papers.arxiv_2202_02719.hyperbolicParaboloid`, `Papers.arxiv_2202_02719.lambdaRuling`,
  `Papers.arxiv_2202_02719.ellRuling`: the saddle surface $z = xy$ and its two ruling families,
  together with membership, containment, disjointness, injectivity, and intersection APIs.
- `Papers.arxiv_2202_02719.inter_hyperbolicParaboloid_trichotomy`,
  `Papers.arxiv_2202_02719.eq_ellRuling_or_inter_hyperbolicParaboloid_ncard_le_two`,
  `Papers.arxiv_2202_02719.finite_y_coords_inter_hyperbolicParaboloid`: any affine line not in
  the $\lambda$-ruling family is either an $\ell$-ruling or meets $\Sigma$ in at most $2$ points,
  and hence has at most $2$ distinct $y$-coordinates in $\ell \cap \Sigma$.
- `Papers.arxiv_2202_02719.hyperbolaPt`, `Papers.arxiv_2202_02719.stabConfig`,
  `Papers.arxiv_2202_02719.stabPolytope`: the configuration of $n$ $\lambda$-rulings and the
  explicit rational-parameter convex polytopes spanned by points on
  $\Sigma \cap \{z = \beta x + s\}$.
- `Papers.arxiv_2202_02719.stabConfig_effective`, `Papers.arxiv_2202_02719.stabConfig_spec`,
  `Papers.arxiv_2202_02719.stab_lemma`, `Papers.arxiv_2202_02719.exists_countable_stabFamily`:
  the main stability property for `stabConfig n` and its countable family refinement.

## Source correspondence

Formalizes Section 2 and Remark 7(ii) of `arXiv:2202.02719`
(`arXiv:2202.02719v12`):

- : `stabConfig`, `stabConfig_card`, `stabConfig_spec`, `stab_lemma`.
- Remark 7(ii): `stabPolytope`, `stabConfig_effective`, `exists_countable_stabFamily`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_02719

private lemma fin3_ext {x y : EuclideanSpace ℝ (Fin 3)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

section Rulings

/-- The hyperbolic paraboloid `{(x, y, z) ∈ ℝ³ | z = x * y}`. -/
def hyperbolicParaboloid : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 2 = p 0 * p 1}

/-- Definitional characterization of `hyperbolicParaboloid`. -/
theorem hyperbolicParaboloid_def :
    hyperbolicParaboloid = {p : EuclideanSpace ℝ (Fin 3) | p 2 = p 0 * p 1} := rfl

/-- Membership in `hyperbolicParaboloid`. -/
@[simp, grind =] theorem mem_hyperbolicParaboloid_iff (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ hyperbolicParaboloid ↔ p 2 = p 0 * p 1 := Iff.rfl

/-- The first-family ruling `λ_α = {(α, t, α * t) | t ∈ ℝ}` on `hyperbolicParaboloid`. -/
def lambdaRuling (α : ℝ) : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  AffineLine.mkLine (WithLp.toLp 2 ![α, 0, 0]) (WithLp.toLp 2 ![0, 1, α])
    (fun h ↦ by have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; simp at h1)

/-- Definitional formula for `lambdaRuling`. -/
theorem lambdaRuling_def (α : ℝ) :
    lambdaRuling α = AffineLine.mkLine (WithLp.toLp 2 ![α, 0, 0]) (WithLp.toLp 2 ![0, 1, α])
      (fun h ↦ by have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h; simp at h1) :=
  rfl

/-- Membership in `lambdaRuling α` expressed by coordinates. -/
@[simp, grind =] theorem mem_lambdaRuling_iff (p : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    p ∈ lambdaRuling α ↔ p 0 = α ∧ p 2 = α * p 1 := by
  rw [lambdaRuling_def, AffineLine.mem_mkLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp [mul_comm], fun ⟨h0, h2⟩ ↦ ⟨p 1, ?_⟩⟩
  exact fin3_ext (by simp [h0]) (by simp) (by simp [h2, mul_comm])

/-- Parametric membership characterization for `lambdaRuling α`. -/
theorem mem_lambdaRuling_iff_exists (p : EuclideanSpace ℝ (Fin 3)) (α : ℝ) :
    p ∈ lambdaRuling α ↔ ∃ t : ℝ, p = WithLp.toLp 2 ![α, t, α * t] := by
  rw [mem_lambdaRuling_iff]
  refine ⟨fun ⟨h0, h2⟩ ↦ ⟨p 1, fin3_ext (by simp [h0]) rfl (by simp [h2])⟩, ?_⟩
  rintro ⟨t, rfl⟩; simp

/-- Every `lambdaRuling α` lies on `hyperbolicParaboloid`. -/
theorem lambdaRuling_subset_hyperbolicParaboloid (α : ℝ) :
    (lambdaRuling α : Set (EuclideanSpace ℝ (Fin 3))) ⊆ hyperbolicParaboloid := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_lambdaRuling_iff] at hp; rw [mem_hyperbolicParaboloid_iff, hp.1, hp.2]

/-- Distinct `lambdaRuling` lines are disjoint. -/
theorem disjoint_lambdaRuling_of_ne {α₁ α₂ : ℝ} (h : α₁ ≠ α₂) :
    Disjoint (lambdaRuling α₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (lambdaRuling α₂ : Set (EuclideanSpace ℝ (Fin 3))) :=
  Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    rw [SetLike.mem_coe, mem_lambdaRuling_iff] at hp₁ hp₂; exact h (hp₁.1.symm.trans hp₂.1)

/-- `lambdaRuling` is injective. -/
theorem lambdaRuling_injective : Function.Injective lambdaRuling := fun α₁ α₂ h ↦ by
  by_contra hne
  have hp : WithLp.toLp 2 ![α₁, 0, 0] ∈ (lambdaRuling α₁ : Set (EuclideanSpace ℝ (Fin 3))) := by
    simp
  exact Set.disjoint_left.mp (disjoint_lambdaRuling_of_ne hne) hp (h ▸ hp)

/-- The second-family ruling `ℓ_β = {(t, β, β * t) | t ∈ ℝ}` on `hyperbolicParaboloid`. -/
def ellRuling (β : ℝ) : AffineLine (EuclideanSpace ℝ (Fin 3)) :=
  AffineLine.mkLine (WithLp.toLp 2 ![0, β, 0]) (WithLp.toLp 2 ![1, 0, β])
    (fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp at h0)

/-- Definitional formula for `ellRuling`. -/
theorem ellRuling_def (β : ℝ) :
    ellRuling β = AffineLine.mkLine (WithLp.toLp 2 ![0, β, 0]) (WithLp.toLp 2 ![1, 0, β])
      (fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp at h0) :=
  rfl

/-- Membership in `ellRuling β` expressed by coordinates. -/
@[simp, grind =] theorem mem_ellRuling_iff (p : EuclideanSpace ℝ (Fin 3)) (β : ℝ) :
    p ∈ ellRuling β ↔ p 1 = β ∧ p 2 = β * p 0 := by
  rw [ellRuling_def, AffineLine.mem_mkLine_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp [mul_comm], fun ⟨h1, h2⟩ ↦ ⟨p 0, ?_⟩⟩
  exact fin3_ext (by simp) (by simp [h1]) (by simp [h2, mul_comm])

/-- Parametric membership characterization for `ellRuling β`. -/
theorem mem_ellRuling_iff_exists (p : EuclideanSpace ℝ (Fin 3)) (β : ℝ) :
    p ∈ ellRuling β ↔ ∃ t : ℝ, p = WithLp.toLp 2 ![t, β, β * t] := by
  rw [mem_ellRuling_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨p 0, fin3_ext rfl (by simp [h1]) (by simp [h2])⟩, ?_⟩
  rintro ⟨t, rfl⟩; simp

/-- Every `ellRuling β` lies on `hyperbolicParaboloid`. -/
theorem ellRuling_subset_hyperbolicParaboloid (β : ℝ) :
    (ellRuling β : Set (EuclideanSpace ℝ (Fin 3))) ⊆ hyperbolicParaboloid := fun p hp ↦ by
  rw [SetLike.mem_coe, mem_ellRuling_iff] at hp
  rw [mem_hyperbolicParaboloid_iff, hp.1, hp.2, mul_comm]

/-- Distinct `ellRuling` lines are disjoint. -/
theorem disjoint_ellRuling_of_ne {β₁ β₂ : ℝ} (h : β₁ ≠ β₂) :
    Disjoint (ellRuling β₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (ellRuling β₂ : Set (EuclideanSpace ℝ (Fin 3))) :=
  Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    rw [SetLike.mem_coe, mem_ellRuling_iff] at hp₁ hp₂; exact h (hp₁.1.symm.trans hp₂.1)

/-- `ellRuling` is injective. -/
theorem ellRuling_injective : Function.Injective ellRuling := fun β₁ β₂ h ↦ by
  by_contra hne
  have hp : WithLp.toLp 2 ![0, β₁, 0] ∈ (ellRuling β₁ : Set (EuclideanSpace ℝ (Fin 3))) := by
    simp
  exact Set.disjoint_left.mp (disjoint_ellRuling_of_ne hne) hp (h ▸ hp)

/-- The rulings `lambdaRuling α` and `ellRuling β` meet at the single point `(α, β, α * β)`. -/
theorem lambdaRuling_inter_ellRuling (α β : ℝ) :
    (lambdaRuling α : Set (EuclideanSpace ℝ (Fin 3))) ∩
      (ellRuling β : Set (EuclideanSpace ℝ (Fin 3))) = {WithLp.toLp 2 ![α, β, α * β]} := by
  ext p
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_lambdaRuling_iff, mem_ellRuling_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨h0, h2⟩, ⟨h1, _⟩⟩ ↦ fin3_ext (by simp [h0]) (by simp [h1]) (by simp [h1, h2]), ?_⟩
  rintro rfl; simp [mul_comm α β]

/-- No `lambdaRuling` equals an `ellRuling`. -/
theorem lambdaRuling_ne_ellRuling (α β : ℝ) : lambdaRuling α ≠ ellRuling β := fun h ↦ by
  have hp0 : WithLp.toLp 2 ![α, 0, 0] ∈ lambdaRuling α := by simp
  have hp1 : WithLp.toLp 2 ![α, 1, α] ∈ lambdaRuling α := by simp
  rw [h, mem_ellRuling_iff] at hp0 hp1
  have h01 : (0 : ℝ) = 1 := by simpa using hp0.1.trans hp1.1.symm
  exact zero_ne_one h01

end Rulings

section LineIntersection

private lemma quad_three_roots {a b c t₁ t₂ t₃ : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h1 : a * t₁ ^ 2 + b * t₁ + c = 0) (h2 : a * t₂ ^ 2 + b * t₂ + c = 0)
    (h3 : a * t₃ ^ 2 + b * t₃ + c = 0) : t₁ = t₂ ∨ t₁ = t₃ ∨ t₂ = t₃ := by
  by_contra hne; push Not at hne; rcases hne with ⟨h12, h13, h23⟩
  by_cases ha : a = 0
  · rw [ha, zero_mul, zero_add] at h1 h2 h3
    have hb : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, zero_mul, zero_add] at h1
      exact ((h.resolve_left (not_not.mpr ha)).resolve_left (not_not.mpr hb0)) h1
    have hsub : b * (t₁ - t₂) = 0 := by linear_combination h1 - h2
    exact h12 (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hb))
  · have hsub12 : (t₁ - t₂) * (a * (t₁ + t₂) + b) = 0 := by linear_combination h1 - h2
    have hsub13 : (t₁ - t₃) * (a * (t₁ + t₃) + b) = 0 := by linear_combination h1 - h3
    have heq12 : a * (t₁ + t₂) + b = 0 :=
      (mul_eq_zero.mp hsub12).resolve_left (sub_ne_zero.mpr h12)
    have heq13 : a * (t₁ + t₃) + b = 0 :=
      (mul_eq_zero.mp hsub13).resolve_left (sub_ne_zero.mpr h13)
    have h23' : a * (t₂ - t₃) = 0 := by linear_combination heq12 - heq13
    exact h23 (sub_eq_zero.mp ((mul_eq_zero.mp h23').resolve_left ha))

private lemma exists_pair_subset_quad_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ t₁ t₂ : ℝ, ∀ t : ℝ, a * t ^ 2 + b * t + c = 0 → t = t₁ ∨ t = t₂ := by
  by_cases h1 : ∃ t₁ : ℝ, a * t₁ ^ 2 + b * t₁ + c = 0
  · obtain ⟨t₁, ht₁⟩ := h1
    by_cases h2 : ∃ t₂ : ℝ, a * t₂ ^ 2 + b * t₂ + c = 0 ∧ t₂ ≠ t₁
    · obtain ⟨t₂, ht₂, _⟩ := h2
      refine ⟨t₁, t₂, fun t ht ↦ ?_⟩
      rcases quad_three_roots h ht₁ ht₂ ht with rfl | rfl | rfl <;> tauto
    · push Not at h2; exact ⟨t₁, t₁, fun t ht ↦ Or.inl (h2 t ht)⟩
  · push Not at h1; exact ⟨0, 0, fun t ht ↦ absurd ht (h1 t)⟩

private lemma finite_ncard_le_two_of_subset_pair {α : Type*} {S : Set α} {a b : α}
    (hS : S ⊆ {a, b}) : S.Finite ∧ S.ncard ≤ 2 := by
  classical
  have hfin : ({a, b} : Set α).Finite := (Set.finite_singleton b).insert a
  exact ⟨hfin.subset hS,
    (Set.ncard_le_ncard hS hfin).trans ((Set.ncard_insert_le a {b}).trans (by simp))⟩

/-- Every affine line in `ℝ³` is either a `lambdaRuling`, an `ellRuling`, or meets
`hyperbolicParaboloid` in at most `2` points. -/
theorem inter_hyperbolicParaboloid_trichotomy (ℓ : AffineLine (EuclideanSpace ℝ (Fin 3))) :
    (∃ α : ℝ, ℓ = lambdaRuling α) ∨
      (∃ β : ℝ, ℓ = ellRuling β) ∨
      (((ℓ : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).Finite ∧
        ((ℓ : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).ncard ≤ 2) := by
  obtain ⟨p₀, hp₀⟩ := ℓ.nonempty
  obtain ⟨u, hu_norm, hu_dir⟩ := ℓ.exists_unit_dir
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hℓ_eq : ℓ = AffineLine.mkLine p₀ u hu :=
    AffineLine.eq_mkLine_of_mem_of_direction_eq hp₀ hu hu_dir
  let a : ℝ := u 0 * u 1
  let b : ℝ := p₀ 0 * u 1 + p₀ 1 * u 0 - u 2
  let c : ℝ := p₀ 0 * p₀ 1 - p₀ 2
  by_cases hzero : a = 0 ∧ b = 0 ∧ c = 0
  · obtain ⟨ha, hb, hc⟩ := hzero
    rcases mul_eq_zero.mp ha with hu0 | hu1
    · have hu2 : u 2 = p₀ 0 * u 1 := by
        dsimp [b] at hb; rw [hu0, mul_zero, add_zero] at hb; linarith
      have hp02 : p₀ 2 = p₀ 0 * p₀ 1 := by dsimp [c] at hc; linarith
      have hu1_ne : u 1 ≠ 0 := fun hu1 ↦ hu <| fin3_ext hu0 hu1 (by rw [hu2, hu1, mul_zero]; rfl)
      left; refine ⟨p₀ 0, AffineLine.ext_set ?_⟩; ext p
      rw [SetLike.mem_coe, SetLike.mem_coe, hℓ_eq, AffineLine.mem_mkLine_iff, mem_lambdaRuling_iff]
      refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp [hu0, hu2, hp02]; ring,
        fun ⟨hp0, hp2⟩ ↦ ⟨(p 1 - p₀ 1) / u 1, ?_⟩⟩
      refine fin3_ext (by simp [hu0, hp0]) (by simp [div_mul_cancel₀ _ hu1_ne]) ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu2, hp02, hp2]
      field_simp [hu1_ne]; ring
    · have hu2 : u 2 = p₀ 1 * u 0 := by
        dsimp [b] at hb; rw [hu1, mul_zero, zero_add] at hb; linarith
      have hp02 : p₀ 2 = p₀ 0 * p₀ 1 := by dsimp [c] at hc; linarith
      have hu0_ne : u 0 ≠ 0 := fun hu0 ↦ hu <| fin3_ext hu0 hu1 (by rw [hu2, hu0, mul_zero]; rfl)
      right; left; refine ⟨p₀ 1, AffineLine.ext_set ?_⟩; ext p
      rw [SetLike.mem_coe, SetLike.mem_coe, hℓ_eq, AffineLine.mem_mkLine_iff, mem_ellRuling_iff]
      refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp [hu1, hu2, hp02]; ring,
        fun ⟨hp1, hp2⟩ ↦ ⟨(p 0 - p₀ 0) / u 0, ?_⟩⟩
      refine fin3_ext (by simp [div_mul_cancel₀ _ hu0_ne]) (by simp [hu1, hp1]) ?_
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu2, hp02, hp2]
      field_simp [hu0_ne]; ring
  · obtain ⟨t₁, t₂, ht⟩ := exists_pair_subset_quad_zero (show a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 by tauto)
    right; right
    refine finite_ncard_le_two_of_subset_pair (a := p₀ + t₁ • u) (b := p₀ + t₂ • u) ?_
    rintro p ⟨hpℓ, hpPar⟩
    rw [SetLike.mem_coe, hℓ_eq, AffineLine.mem_mkLine_iff] at hpℓ
    obtain ⟨t, rfl⟩ := hpℓ
    rw [mem_hyperbolicParaboloid_iff] at hpPar
    have hquad : a * t ^ 2 + b * t + c = 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hpPar
      dsimp only [a, b, c]; linear_combination -hpPar
    rcases ht t hquad with rfl | rfl <;> simp

/-- An affine line not of the form `lambdaRuling α` is either `ellRuling β` or intersects
`hyperbolicParaboloid` in a finite set of cardinality at most `2`. -/
theorem eq_ellRuling_or_inter_hyperbolicParaboloid_ncard_le_two
    {ℓ : AffineLine (EuclideanSpace ℝ (Fin 3))} (hnot : ∀ α : ℝ, ℓ ≠ lambdaRuling α) :
    (∃ β : ℝ, ℓ = ellRuling β) ∨
      (((ℓ : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).Finite ∧
        ((ℓ : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).ncard ≤ 2) :=
  (inter_hyperbolicParaboloid_trichotomy ℓ).resolve_left fun ⟨α, hα⟩ ↦ hnot α hα

/-- For any affine line `ℓ` not of the form `lambdaRuling α`, the set of `y`-coordinates of points
in `ℓ ∩ hyperbolicParaboloid` is finite of cardinality at most `2`. -/
theorem finite_y_coords_inter_hyperbolicParaboloid
    {ℓ : AffineLine (EuclideanSpace ℝ (Fin 3))} (hnot : ∀ α : ℝ, ℓ ≠ lambdaRuling α) :
    ((fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) ''
      ((ℓ : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid)).Finite ∧
    ((fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) ''
      ((ℓ : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid)).ncard ≤ 2 := by
  rcases eq_ellRuling_or_inter_hyperbolicParaboloid_ncard_le_two hnot with
    ⟨β, rfl⟩ | ⟨hfin, hcard⟩
  · refine finite_ncard_le_two_of_subset_pair (a := β) (b := β) ?_
    rintro _ ⟨p, ⟨hpℓ, _⟩, rfl⟩
    rw [SetLike.mem_coe, mem_ellRuling_iff] at hpℓ; simp [hpℓ.1]
  · exact ⟨hfin.image _, (Set.ncard_image_le hfin).trans hcard⟩

end LineIntersection

section StabConfig

/-- The point `(α, β + s / α, β * α + s) ∈ ℝ³` lying on `lambdaRuling α ∩ {z = β * x + s}`
for `α ≠ 0`. -/
noncomputable def hyperbolaPt (α β s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![α, β + s / α, β * α + s]

/-- Definitional formula for `hyperbolaPt`. -/
theorem hyperbolaPt_def (α β s : ℝ) :
    hyperbolaPt α β s = WithLp.toLp 2 ![α, β + s / α, β * α + s] := rfl

/-- First coordinate of `hyperbolaPt α β s`. -/
@[simp, grind =] theorem hyperbolaPt_apply_zero (α β s : ℝ) : hyperbolaPt α β s 0 = α := rfl

/-- Second coordinate of `hyperbolaPt α β s`. -/
@[simp, grind =] theorem hyperbolaPt_apply_one (α β s : ℝ) :
    hyperbolaPt α β s 1 = β + s / α := rfl

/-- Third coordinate of `hyperbolaPt α β s`. -/
@[simp, grind =] theorem hyperbolaPt_apply_two (α β s : ℝ) :
    hyperbolaPt α β s 2 = β * α + s := rfl

/-- For `α ≠ 0`, `hyperbolaPt α β s` lies on `lambdaRuling α`. -/
theorem hyperbolaPt_mem_lambdaRuling (α β s : ℝ) (hα : α ≠ 0) :
    hyperbolaPt α β s ∈ lambdaRuling α := by
  rw [mem_lambdaRuling_iff]; refine ⟨rfl, ?_⟩
  simp only [hyperbolaPt_apply_two, hyperbolaPt_apply_one]; field_simp [hα]

/-- `α ↦ hyperbolaPt α β s` is injective for every `β` and `s`. -/
theorem hyperbolaPt_injective (β s : ℝ) : Function.Injective (fun α ↦ hyperbolaPt α β s) :=
  fun _ _ h ↦ by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) h

/-- The `n`-line stability configuration `{lambdaRuling (i + 1) | i : Fin n}` in `ℝ³`. -/
noncomputable def stabConfig (n : ℕ) : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))) := by
  classical
  exact Finset.univ.image (fun i : Fin n ↦ lambdaRuling ((i : ℝ) + 1))

/-- Definitional formula for `stabConfig`. -/
theorem stabConfig_def (n : ℕ) :
    stabConfig n =
      by
        classical
        exact Finset.univ.image (fun i : Fin n ↦ lambdaRuling ((i : ℝ) + 1)) := rfl

/-- Membership characterization for `stabConfig n`. -/
@[simp, grind =] theorem mem_stabConfig_iff {n : ℕ}
    {ℓ : AffineLine (EuclideanSpace ℝ (Fin 3))} :
    ℓ ∈ stabConfig n ↔ ∃ i : Fin n, lambdaRuling ((i : ℝ) + 1) = ℓ := by
  classical
  rw [stabConfig_def, Finset.mem_image]
  simp

/-- The configuration `stabConfig n` has exact cardinality `n`. -/
theorem stabConfig_card (n : ℕ) : (stabConfig n).card = n := by
  classical
  rw [stabConfig_def, Finset.card_image_of_injective Finset.univ ?_, Finset.card_fin]
  intro i j hij; exact Fin.ext (by exact_mod_cast add_right_cancel (lambdaRuling_injective hij))

/-- Explicit rational-parameter polytope spanned by
`{hyperbolaPt (i + 1) β (1 / (k + 1)) | i ∈ I}`. -/
noncomputable def stabPolytope {n : ℕ} (I : Finset (Fin n)) (β k : ℕ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ ((fun i : Fin n ↦
    hyperbolaPt ((i : ℝ) + 1) (β : ℝ) (1 / ((k : ℝ) + 1))) '' (I : Set (Fin n)))

/-- Definitional formula for `stabPolytope`. -/
theorem stabPolytope_def {n : ℕ} (I : Finset (Fin n)) (β k : ℕ) :
    stabPolytope I β k = convexHull ℝ ((fun i : Fin n ↦
      hyperbolaPt ((i : ℝ) + 1) (β : ℝ) (1 / ((k : ℝ) + 1))) '' (I : Set (Fin n))) := rfl

/-- Every `stabPolytope I β k` is compact. -/
theorem isCompact_stabPolytope {n : ℕ} (I : Finset (Fin n)) (β k : ℕ) :
    IsCompact (stabPolytope I β k) := by
  rw [stabPolytope_def]; exact ((I.finite_toSet).image _).isCompact_convexHull ℝ

/-- Every `stabPolytope I β k` is convex. -/
theorem convex_stabPolytope {n : ℕ} (I : Finset (Fin n)) (β k : ℕ) :
    Convex ℝ (stabPolytope I β k) :=
  convex_convexHull ℝ _

/-- `stabPolytope I β k` is nonempty whenever `I` is nonempty. -/
theorem stabPolytope_nonempty {n : ℕ} {I : Finset (Fin n)} (hI : I.Nonempty) (β k : ℕ) :
    (stabPolytope I β k).Nonempty := by
  rw [stabPolytope_def, convexHull_nonempty_iff]; exact (Finset.coe_nonempty.mpr hI).image _

/-- Every vertex `i ∈ I` yields a point of `stabPolytope I β k`. -/
theorem mem_stabPolytope_of_mem {n : ℕ} {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) (β k : ℕ) :
    hyperbolaPt ((i : ℝ) + 1) (β : ℝ) (1 / ((k : ℝ) + 1)) ∈ stabPolytope I β k :=
  subset_convexHull ℝ _ (Set.mem_image_of_mem _ hi)

private lemma convex_combo_prod_inv_eq_one {A : Finset ℝ} {w : ℝ → ℝ}
    (hA : ∀ α ∈ A, 0 < α) (hw0 : ∀ α ∈ A, 0 ≤ w α) (hw1 : ∑ α ∈ A, w α = 1)
    (heq : (∑ α ∈ A, w α * α) * (∑ α ∈ A, w α / α) = 1) :
    ∃ α₀ ∈ A, w α₀ = 1 ∧ ∀ α ∈ A, α ≠ α₀ → w α = 0 := by
  have hsum_zero : ∑ α ∈ A, ∑ γ ∈ A, w α * w γ * ((α - γ) ^ 2 / (α * γ)) = 0 := by
    have hid : ∀ α ∈ A, ∀ γ ∈ A, w α * w γ * ((α - γ) ^ 2 / (α * γ)) =
        (w α * α) * (w γ / γ) + (w α / α) * (w γ * γ) - 2 * (w α * w γ) := fun α hα γ hγ ↦ by
      field_simp [(hA α hα).ne', (hA γ hγ).ne']; ring
    calc
      ∑ α ∈ A, ∑ γ ∈ A, w α * w γ * ((α - γ) ^ 2 / (α * γ))
          = ∑ α ∈ A, ∑ γ ∈ A,
              ((w α * α) * (w γ / γ) + (w α / α) * (w γ * γ) - 2 * (w α * w γ)) :=
            Finset.sum_congr rfl fun α hα ↦ Finset.sum_congr rfl fun γ hγ ↦ hid α hα γ hγ
      _ = (∑ α ∈ A, w α * α) * (∑ γ ∈ A, w γ / γ) +
            (∑ α ∈ A, w α / α) * (∑ γ ∈ A, w γ * γ) -
            2 * ((∑ α ∈ A, w α) * (∑ γ ∈ A, w γ)) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul]
      _ = 0 := by rw [heq, mul_comm (∑ α ∈ A, w α / α), heq, hw1]; ring
  have hnonneg : ∀ α ∈ A, 0 ≤ ∑ γ ∈ A, w α * w γ * ((α - γ) ^ 2 / (α * γ)) := fun α hα ↦
    Finset.sum_nonneg fun γ hγ ↦ mul_nonneg (mul_nonneg (hw0 α hα) (hw0 γ hγ))
      (div_nonneg (sq_nonneg _) (mul_nonneg (hA α hα).le (hA γ hγ).le))
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hsum_zero
  obtain ⟨α₀, hα₀, hwα₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw1]; exact one_ne_zero)
  have hrow : ∀ γ ∈ A, w α₀ * w γ * ((α₀ - γ) ^ 2 / (α₀ * γ)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun γ hγ ↦ mul_nonneg (mul_nonneg (hw0 α₀ hα₀) (hw0 γ hγ))
      (div_nonneg (sq_nonneg _) (mul_nonneg (hA α₀ hα₀).le (hA γ hγ).le))).mp (hsum_zero α₀ hα₀)
  have hvanish : ∀ γ ∈ A, γ ≠ α₀ → w γ = 0 := fun γ hγ hne ↦ by
    have hden : (α₀ - γ) ^ 2 / (α₀ * γ) ≠ 0 := div_ne_zero
      (pow_ne_zero 2 (sub_ne_zero.mpr hne.symm)) (mul_ne_zero (hA α₀ hα₀).ne' (hA γ hγ).ne')
    exact (mul_eq_zero.mp ((mul_eq_zero.mp (hrow γ hγ)).resolve_right hden)).resolve_left hwα₀
  exact ⟨α₀, hα₀, (Finset.sum_eq_single_of_mem α₀ hα₀ hvanish).symm.trans hw1, hvanish⟩

private lemma mem_convexHull_hyperbolaPt_iff {A : Finset ℝ} {β s : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ convexHull ℝ ((fun α ↦ hyperbolaPt α β s) '' (A : Set ℝ)) ↔
      ∃ w : ℝ → ℝ, (∀ α ∈ A, 0 ≤ w α) ∧ ∑ α ∈ A, w α = 1 ∧
        ∑ α ∈ A, w α • hyperbolaPt α β s = p := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin 3)) := A.image (fun α ↦ hyperbolaPt α β s)
  have hS : (S : Set (EuclideanSpace ℝ (Fin 3))) =
      (fun α ↦ hyperbolaPt α β s) '' (A : Set ℝ) := by ext x; simp [S]
  rw [← hS, Finset.mem_convexHull']
  refine ⟨?_, ?_⟩
  · rintro ⟨w₀, hw₀, hw1, hsum⟩
    have himg₁ := Finset.sum_image (f := w₀) (s := A) (g := fun α ↦ hyperbolaPt α β s)
      (fun x _ y _ h ↦ hyperbolaPt_injective β s h)
    have himg₂ := Finset.sum_image (f := fun y ↦ w₀ y • y) (s := A)
      (g := fun α ↦ hyperbolaPt α β s) (fun x _ y _ h ↦ hyperbolaPt_injective β s h)
    exact ⟨fun α ↦ w₀ (hyperbolaPt α β s), fun α hα ↦ hw₀ _ (Finset.mem_image_of_mem _ hα),
      himg₁.symm.trans hw1, himg₂.symm.trans hsum⟩
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨fun y ↦ w (y 0), ?_, ?_, ?_⟩
    · intro y hy; obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hy; simpa using hw0 α hα
    · simp [S, Finset.sum_image (fun x _ y _ h ↦ hyperbolaPt_injective β s h), hw1]
    · simp [S, Finset.sum_image (fun x _ y _ h ↦ hyperbolaPt_injective β s h)]

private lemma convexHull_hyperbolaPt_inter_hyperbolicParaboloid {A : Finset ℝ}
    (hA : ∀ α ∈ A, 0 < α) {β s : ℝ} (hs : 0 < s) :
    convexHull ℝ ((fun α ↦ hyperbolaPt α β s) '' (A : Set ℝ)) ∩ hyperbolicParaboloid ⊆
      (fun α ↦ hyperbolaPt α β s) '' (A : Set ℝ) := by
  rintro p ⟨hpK, hpPar⟩
  obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_hyperbolaPt_iff.mp hpK
  have hcoord (i : Fin 3) :
      (∑ α ∈ A, w α • hyperbolaPt α β s) i = ∑ α ∈ A, w α * hyperbolaPt α β s i := by
    simp [smul_eq_mul]
  have h0 : (∑ α ∈ A, w α • hyperbolaPt α β s) 0 = ∑ α ∈ A, w α * α := by simp [hcoord 0]
  have h1 : (∑ α ∈ A, w α • hyperbolaPt α β s) 1 = β + s * ∑ α ∈ A, w α / α := by
    rw [hcoord 1]
    simp only [hyperbolaPt_apply_one, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1,
      one_mul]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have h2 : (∑ α ∈ A, w α • hyperbolaPt α β s) 2 = β * (∑ α ∈ A, w α * α) + s := by
    rw [hcoord 2]
    simp only [hyperbolaPt_apply_two, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1,
      one_mul]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [mem_hyperbolicParaboloid_iff, h0, h1, h2] at hpPar
  have heq : (∑ α ∈ A, w α * α) * (∑ α ∈ A, w α / α) = 1 := by
    have hmul : s * ((∑ α ∈ A, w α * α) * (∑ α ∈ A, w α / α) - 1) = 0 := by
      linear_combination -hpPar
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hs.ne')
  obtain ⟨α₀, hα₀, hwα₀, hvanish⟩ := convex_combo_prod_inv_eq_one hA hw0 hw1 heq
  exact ⟨α₀, hα₀, by
    rw [Finset.sum_eq_single_of_mem α₀ hα₀ fun α hα hne ↦ by simp [hvanish α hα hne], hwα₀,
      one_smul]⟩

private lemma exists_mem_ellRuling_dist_le_of_mem_convexHull_hyperbolaPt {A : Finset ℝ} {c : ℝ}
    (hc : 0 < c) (hAc : ∀ α ∈ A, c ≤ α) {β s : ℝ} (hs : 0 ≤ s)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ convexHull ℝ ((fun α ↦ hyperbolaPt α β s) '' (A : Set ℝ))) :
    ∃ q ∈ (ellRuling β : Set (EuclideanSpace ℝ (Fin 3))), dist p q ≤ s * (1 + 1 / c) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := mem_convexHull_hyperbolaPt_iff.mp hp
  let qPt : ℝ → EuclideanSpace ℝ (Fin 3) := fun α ↦ WithLp.toLp 2 ![α, β, β * α]
  have hq0 (α : ℝ) : qPt α 0 = α := rfl
  have hq1 (α : ℝ) : qPt α 1 = β := rfl
  have hq2 (α : ℝ) : qPt α 2 = β * α := rfl
  let q : EuclideanSpace ℝ (Fin 3) := ∑ α ∈ A, w α • qPt α
  have hqcoord (i : Fin 3) : q i = ∑ α ∈ A, w α * qPt α i := by simp [q, smul_eq_mul]
  have hq_mem : q ∈ (ellRuling β : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [SetLike.mem_coe, mem_ellRuling_iff]
    refine ⟨by rw [hqcoord 1]; simp [hq1, ← Finset.sum_mul, hw1], ?_⟩
    rw [hqcoord 2, hqcoord 0]; simp only [hq2, hq0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hpt_dist : ∀ α ∈ A, ‖hyperbolaPt α β s - qPt α‖ ≤ s * (1 + 1 / c) := by
    intro α hα
    have hα_pos : 0 < α := lt_of_lt_of_le hc (hAc α hα)
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hs (by positivity), ?_⟩
    rw [Fin.sum_univ_three]
    simp only [PiLp.sub_apply, hyperbolaPt_apply_zero, hyperbolaPt_apply_one,
      hyperbolaPt_apply_two, hq0, hq1, hq2, sub_self, add_sub_cancel_left, Real.norm_eq_abs,
      sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hsc : s / α ≤ s / c := div_le_div_of_nonneg_left hs hc (hAc α hα)
    have hsq : (s / α) ^ 2 ≤ (s / c) ^ 2 :=
      sq_le_sq' (by linarith [div_nonneg hs hα_pos.le, div_nonneg hs hc.le]) hsc
    have hcross : 0 ≤ 2 * (s * (s / c)) := by positivity
    nlinarith [show (s * (1 + 1 / c)) ^ 2 = (s / c) ^ 2 + 2 * (s * (s / c)) + s ^ 2 by ring]
  refine ⟨q, hq_mem, ?_⟩
  rw [dist_eq_norm, show (∑ α ∈ A, w α • hyperbolaPt α β s) - q =
      ∑ α ∈ A, w α • (hyperbolaPt α β s - qPt α) by simp only [q, smul_sub, Finset.sum_sub_distrib]]
  calc
    ‖∑ α ∈ A, w α • (hyperbolaPt α β s - qPt α)‖
        ≤ ∑ α ∈ A, ‖w α • (hyperbolaPt α β s - qPt α)‖ := norm_sum_le _ _
    _ = ∑ α ∈ A, w α * ‖hyperbolaPt α β s - qPt α‖ :=
        Finset.sum_congr rfl fun α hα ↦ by rw [norm_smul, Real.norm_of_nonneg (hw0 α hα)]
    _ ≤ ∑ α ∈ A, w α * (s * (1 + 1 / c)) :=
        Finset.sum_le_sum fun α hα ↦ mul_le_mul_of_nonneg_left (hpt_dist α hα) (hw0 α hα)
    _ = s * (1 + 1 / c) := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma exists_nat_disjoint_ellRuling
    (R_rem : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))))
    (hR_rem : ∀ r ∈ R_rem, ∀ α : ℝ, r ≠ lambdaRuling α) :
    ∃ β : ℕ, ∀ r ∈ R_rem,
      Disjoint (ellRuling (β : ℝ) : Set (EuclideanSpace ℝ (Fin 3)))
        (r : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  let badY : Finset ℝ := R_rem.attach.biUnion fun r ↦
    (finite_y_coords_inter_hyperbolicParaboloid (hR_rem r.1 r.2)).1.toFinset
  have hbad_lt : badY.card < ((Finset.range (badY.card + 1)).image (Nat.cast : ℕ → ℝ)).card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  obtain ⟨y₀, hy₀_mem, hy₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hy₀_mem
  refine ⟨β, fun r hr ↦ Set.disjoint_left.mpr fun p hp_ell hp_r ↦ ?_⟩
  have hp_parab : p ∈ hyperbolicParaboloid := ellRuling_subset_hyperbolicParaboloid (β : ℝ) hp_ell
  have hp_y : p 1 = (β : ℝ) := by
    rw [SetLike.mem_coe, mem_ellRuling_iff] at hp_ell; exact hp_ell.1
  refine hy₀_not (Finset.mem_biUnion.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ ⟨r, hr⟩, ?_⟩)
  rw [Set.Finite.mem_toFinset]
  exact ⟨p, ⟨hp_r, hp_parab⟩, hp_y⟩

private lemma exists_pos_dist_ellRuling_of_forall_disjoint {β : ℝ}
    (R_rem : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))))
    (hdisj : ∀ r ∈ R_rem,
      Disjoint (ellRuling β : Set (EuclideanSpace ℝ (Fin 3)))
        (r : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∃ δ > 0, ∀ r ∈ R_rem, ∀ q ∈ (ellRuling β : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ z ∈ (r : Set (EuclideanSpace ℝ (Fin 3))), δ ≤ dist q z := by
  by_cases hRne : R_rem.Nonempty
  · have hsep : ∀ r : R_rem, ∃ δ > 0, ∀ q ∈ (ellRuling β : Set (EuclideanSpace ℝ (Fin 3))),
        ∀ z ∈ (r.1 : Set (EuclideanSpace ℝ (Fin 3))), δ ≤ dist q z :=
      fun r ↦ exists_pos_dist_of_disjoint (ellRuling β) r.1 (hdisj r.1 r.2)
    choose δf hδf_pos hδf_le using hsep
    let S : Finset ℝ := R_rem.attach.image δf
    have hSne : S.Nonempty := hRne.attach.image δf
    refine ⟨S.min' hSne, (Finset.lt_min'_iff S hSne).mpr fun d hd ↦ ?_, fun r hr q hq z hz ↦ ?_⟩
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hd; exact hδf_pos r
    · exact (Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨r, hr⟩))).trans
        (hδf_le ⟨r, hr⟩ q hq z hz)
  · rw [Finset.not_nonempty_iff_eq_empty] at hRne
    exact ⟨1, zero_lt_one, fun r hr ↦ by simp [hRne] at hr⟩

private lemma exists_nat_notMem_biUnion_affineLine
    (R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))) :
    ∃ m : ℕ, ∀ r ∈ R, WithLp.toLp 2 ![(m : ℝ), (m : ℝ) ^ 2, 0] ∉ r := by
  classical
  let curve : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ WithLp.toLp 2 ![t, t ^ 2, 0]
  have hline_two : ∀ r : AffineLine (EuclideanSpace ℝ (Fin 3)),
      ∃ t₁ t₂ : ℝ, ∀ t : ℝ, curve t ∈ r → t = t₁ ∨ t = t₂ := by
    intro r
    obtain ⟨p₀, hp₀⟩ := r.nonempty
    obtain ⟨u, hu_norm, hu_dir⟩ := r.exists_unit_dir
    have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have hr_eq : r = AffineLine.mkLine p₀ u hu :=
      AffineLine.eq_mkLine_of_mem_of_direction_eq hp₀ hu hu_dir
    by_cases hu0 : u 0 = 0
    · refine ⟨p₀ 0, p₀ 0, fun t ht ↦ ?_⟩
      rw [hr_eq, AffineLine.mem_mkLine_iff] at ht; obtain ⟨s, hs⟩ := ht
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
      simp only [curve, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu0,
        mul_zero, add_zero] at h0
      exact Or.inl h0
    · obtain ⟨t₁, t₂, ht⟩ :=
        exists_pair_subset_quad_zero (a := u 0) (b := -u 1) (c := u 1 * p₀ 0 - u 0 * p₀ 1)
          (Or.inl hu0)
      refine ⟨t₁, t₂, fun t htr ↦ ht t ?_⟩
      rw [hr_eq, AffineLine.mem_mkLine_iff] at htr; obtain ⟨s, hs⟩ := htr
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hs
      simp only [curve, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at h0 h1
      linear_combination u 0 * h1 - u 1 * h0
  let U : Finset ℕ := Finset.range (2 * R.card + 1)
  have hbad_le : ∀ r ∈ R, (U.filter fun m : ℕ ↦ curve (m : ℝ) ∈ r).card ≤ 2 := by
    intro r _
    obtain ⟨t₁, t₂, ht⟩ := hline_two r
    have hsub : ((U.filter fun m : ℕ ↦ curve (m : ℝ) ∈ r).image (Nat.cast : ℕ → ℝ)) ⊆
        ({t₁, t₂} : Finset ℝ) := fun x hx ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      rcases ht m (Finset.mem_filter.mp hm).2 with hmt | hmt <;> simp [hmt]
    rw [← Finset.card_image_of_injective (U.filter fun m : ℕ ↦ curve (m : ℝ) ∈ r)
      (Nat.cast_injective (R := ℝ))]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hbad_card : (R.biUnion fun r ↦ U.filter fun m : ℕ ↦ curve (m : ℝ) ∈ r).card < U.card := by
    calc
      (R.biUnion fun r ↦ U.filter fun m : ℕ ↦ curve (m : ℝ) ∈ r).card
          ≤ ∑ r ∈ R, (U.filter fun m : ℕ ↦ curve (m : ℝ) ∈ r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ R, 2 := Finset.sum_le_sum hbad_le
      _ = 2 * R.card := by simp [mul_comm]
      _ < 2 * R.card + 1 := Nat.lt_succ_self _
      _ = U.card := (Finset.card_range _).symm
  obtain ⟨m, hmU, hm_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
  exact ⟨m, fun r hr hmem ↦
    hm_not (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hmU, hmem⟩⟩)⟩

/-- Effective countable-parameter realization of the stability lemma for any nonempty
`B ⊆ stabConfig n`: there exist `I : Finset (Fin n)` indexing `B` and natural numbers `β, k : ℕ`
(with `s = 1 / (k + 1)`) such that `stabPolytope I β k` meets every line in `B` and avoids
every line in `R`. -/
theorem stabConfig_effective {n : ℕ}
    {B : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))}
    (hB : B ⊆ stabConfig n) (hBne : B.Nonempty)
    (R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))) (hBR : Disjoint B R) :
    ∃ (I : Finset (Fin n)) (β k : ℕ),
      I.Nonempty ∧ I.card = B.card ∧
      (∀ b, b ∈ B ↔ ∃ i ∈ I, lambdaRuling ((i : ℝ) + 1) = b) ∧
      IsCompact (stabPolytope I β k) ∧ Convex ℝ (stabPolytope I β k) ∧
      (stabPolytope I β k).Nonempty ∧
      (∀ b ∈ B, (stabPolytope I β k ∩ (b : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) ∧
      (∀ r ∈ R, Disjoint (stabPolytope I β k) (r : Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ lambdaRuling ((i : ℝ) + 1) ∈ B
  have hIB_iff : ∀ b, b ∈ B ↔ ∃ i ∈ I, lambdaRuling ((i : ℝ) + 1) = b := fun b ↦ by
    refine ⟨fun hbB ↦ ?_, fun ⟨i, hiI, h⟩ ↦ h ▸ (Finset.mem_filter.mp hiI).2⟩
    obtain ⟨i, hi⟩ := mem_stabConfig_iff.mp (hB hbB)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ hbB⟩, hi⟩
  have hI_ne : I.Nonempty := by
    obtain ⟨b, hbB⟩ := hBne; obtain ⟨i, hiI, _⟩ := (hIB_iff b).mp hbB; exact ⟨i, hiI⟩
  have hI_card : I.card = B.card := by
    have hB_eq : B = I.image (fun i : Fin n ↦ lambdaRuling ((i : ℝ) + 1)) := by
      ext b; rw [Finset.mem_image]; exact hIB_iff b
    rw [hB_eq, Finset.card_image_of_injective I fun i j hij ↦
      Fin.ext (by exact_mod_cast add_right_cancel (lambdaRuling_injective hij))]
  let R_rem := R.filter fun r ↦ ¬ ∃ α : ℝ, r = lambdaRuling α
  have hR_rem_not : ∀ r ∈ R_rem, ∀ α : ℝ, r ≠ lambdaRuling α := fun r hr α hα ↦
    (Finset.mem_filter.mp hr).2 ⟨α, hα⟩
  obtain ⟨β, hdisj_ell⟩ := exists_nat_disjoint_ellRuling R_rem hR_rem_not
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_dist_ellRuling_of_forall_disjoint R_rem hdisj_ell
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < δ / 2)
  let s : ℝ := 1 / ((k : ℝ) + 1)
  have hs_pos : 0 < s := by positivity
  have hs_lt : 2 * s < δ := by
    have hk' : s < δ / 2 := by simpa [s, Nat.cast_add, Nat.cast_one] using hk
    linarith
  let A : Finset ℝ := I.image (fun i : Fin n ↦ (i : ℝ) + 1)
  have hA_one : ∀ α ∈ A, (1 : ℝ) ≤ α := fun α hα ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hα; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hA_pos : ∀ α ∈ A, (0 : ℝ) < α := fun α hα ↦ lt_of_lt_of_le zero_lt_one (hA_one α hα)
  have hK_eq : stabPolytope I β k =
      convexHull ℝ ((fun α ↦ hyperbolaPt α (β : ℝ) s) '' (A : Set ℝ)) := by
    rw [stabPolytope_def]; congr 1; ext p
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, A, s]
    exact ⟨fun ⟨i, hi, hp⟩ ↦ ⟨(i : ℝ) + 1, ⟨i, hi, rfl⟩, hp⟩,
      fun ⟨α, ⟨i, hi, ha⟩, hp⟩ ↦ ⟨i, hi, ha ▸ hp⟩⟩
  refine ⟨I, β, k, hI_ne, hI_card, hIB_iff, isCompact_stabPolytope I β k,
    convex_stabPolytope I β k, stabPolytope_nonempty hI_ne β k, ?_, ?_⟩
  · intro b hbB; obtain ⟨i, hiI, rfl⟩ := (hIB_iff b).mp hbB
    exact ⟨hyperbolaPt ((i : ℝ) + 1) (β : ℝ) s, mem_stabPolytope_of_mem hiI β k,
      hyperbolaPt_mem_lambdaRuling ((i : ℝ) + 1) (β : ℝ) s (by positivity)⟩
  · intro r hrR; rw [Set.disjoint_left]; intro p hpK hpr
    by_cases hlam : ∃ α' : ℝ, r = lambdaRuling α'
    · obtain ⟨α', rfl⟩ := hlam
      have hp_parab : p ∈ hyperbolicParaboloid := lambdaRuling_subset_hyperbolicParaboloid α' hpr
      rw [hK_eq] at hpK
      obtain ⟨α, hαA, rfl⟩ :=
        convexHull_hyperbolaPt_inter_hyperbolicParaboloid hA_pos hs_pos ⟨hpK, hp_parab⟩
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hαA
      rw [SetLike.mem_coe, mem_lambdaRuling_iff, hyperbolaPt_apply_zero] at hpr
      exact Finset.disjoint_left.mp hBR (hpr.1 ▸ (Finset.mem_filter.mp hiI).2) hrR
    · have hr_rem : r ∈ R_rem := Finset.mem_filter.mpr ⟨hrR, hlam⟩
      rw [hK_eq] at hpK
      obtain ⟨q, hq_ell, hdist⟩ :=
        exists_mem_ellRuling_dist_le_of_mem_convexHull_hyperbolaPt zero_lt_one hA_one hs_pos.le hpK
      have hδ_bound := hδ_le r hr_rem q hq_ell p hpr
      linarith [dist_comm p q, show s * (1 + 1 / (1 : ℝ)) = 2 * s by ring]

/-- For each `n : ℕ`, a single countable family `F` of nonempty compact convex sets suffices to
witness the separation property for every `B ⊆ stabConfig n` and every finite disjoint `R`. -/
theorem exists_countable_stabFamily (n : ℕ) :
    ∃ F : Set (Set (EuclideanSpace ℝ (Fin 3))),
      F.Countable ∧
      (∀ K ∈ F, IsCompact K ∧ Convex ℝ K ∧ K.Nonempty) ∧
      (∀ B ⊆ stabConfig n, ∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))),
        Disjoint B R →
          ∃ K ∈ F,
            (∀ b ∈ B, (K ∩ (b : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) ∧
            (∀ r ∈ R, Disjoint K (r : Set (EuclideanSpace ℝ (Fin 3))))) := by
  let F₁ : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
    Set.range (fun p : {I : Finset (Fin n) // I.Nonempty} × ℕ × ℕ ↦
      stabPolytope p.1.1 p.2.1 p.2.2)
  let F₂ : Set (Set (EuclideanSpace ℝ (Fin 3))) :=
    Set.range (fun m : ℕ ↦ ({WithLp.toLp 2 ![(m : ℝ), (m : ℝ) ^ 2, 0]} :
      Set (EuclideanSpace ℝ (Fin 3))))
  refine ⟨F₁ ∪ F₂, (Set.countable_range _).union (Set.countable_range _), ?_, ?_⟩
  · rintro K (⟨⟨⟨I, hI⟩, β, k⟩, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨isCompact_stabPolytope I β k, convex_stabPolytope I β k, stabPolytope_nonempty hI β k⟩
    · exact ⟨isCompact_singleton, convex_singleton _, Set.singleton_nonempty _⟩
  · intro B hB R hBR
    by_cases hBne : B.Nonempty
    · obtain ⟨I, β, k, hIne, _, _, _, _, _, hhit, hmiss⟩ :=
        stabConfig_effective hB hBne R hBR
      exact ⟨stabPolytope I β k, Or.inl ⟨⟨⟨I, hIne⟩, β, k⟩, rfl⟩, hhit, hmiss⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne; subst hBne
      obtain ⟨m, hm⟩ := exists_nat_notMem_biUnion_affineLine R
      exact ⟨{WithLp.toLp 2 ![(m : ℝ), (m : ℝ) ^ 2, 0]}, Or.inr ⟨m, rfl⟩,
        fun b hb ↦ by simp at hb, fun r hr ↦ Set.disjoint_singleton_left.mpr (hm r hr)⟩

/-- Every subset `B ⊆ stabConfig n` and finite disjoint family `R` admits a nonempty compact
convex set intersecting every line of `B` and disjoint from every line of `R`. -/
theorem stabConfig_spec {n : ℕ}
    {B : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))} (hB : B ⊆ stabConfig n)
    (R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3)))) (hBR : Disjoint B R) :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧
      (∀ b ∈ B, (K ∩ (b : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) ∧
      (∀ r ∈ R, Disjoint K (r : Set (EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨_, _, hF_prop, hF_spec⟩ := exists_countable_stabFamily n
  obtain ⟨K, hKF, hhit, hmiss⟩ := hF_spec B hB R hBR
  exact ⟨K, (hF_prop K hKF).1, (hF_prop K hKF).2.1, (hF_prop K hKF).2.2, hhit, hmiss⟩

/-- For every `n : ℕ`, there exists an `n`-line family `L` in `ℝ³` such that any partition
`B ⊆ L` and finite disjoint line family `R` are separated by a nonempty compact convex set. -/
theorem stab_lemma (n : ℕ) :
    ∃ L : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))), L.card = n ∧
      ∀ B ⊆ L, ∀ R : Finset (AffineLine (EuclideanSpace ℝ (Fin 3))), Disjoint B R →
        ∃ K : Set (EuclideanSpace ℝ (Fin 3)),
          IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧
          (∀ b ∈ B, (K ∩ (b : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty) ∧
          (∀ r ∈ R, Disjoint K (r : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨stabConfig n, stabConfig_card n, fun _ hB R hBR ↦ stabConfig_spec hB R hBR⟩

end StabConfig

end Papers.arxiv_2202_02719
