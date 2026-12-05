module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pachl, "An embedding theorem for
   uniform measures on topological groups", arXiv:2207.01956 (v2),
   https://arxiv.org/abs/2207.01956. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Basic

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.UniformSpace.Separation

/-!
# Pseudometrics, Projective Preuniformities, and Group/Quotient Uniformities

Formalization of Section 2.1 and Section 2.2 of Jan Pachl, *"An embedding theorem for uniform
measures on topological groups"* (`arXiv:2207.01956v2`, lines 277–425).

## Main declarations

- `IsPseudometric`, `IsBoundedPseudometric`, `supPseudometric`, `finsetSupPseudometric`,
  `minPseudometricOne`: pseudometrics on `S` and their induced uniformities (`UniformSpace.ofDist`).
- `uniformPseudometrics` ($\mathsf{UP}(X)$), `inducedUniformSpace`, and
  `exists_bounded_uniformPseudometric_of_mem_uniformity`: projective generation of
  preuniformities, `T0Space` point separation, lattice correspondence (`u₁ ⊓ u₂` for $X \vee Y$,
  `u₁ ⊔ u₂` for $X \wedge Y$), and entourage separation by `1`-bounded pseudometrics.
- `spikeFun` ($z^\bullet \Delta$), `setPseudometricDist`, `pointSetPseudometricDist`, and
  `hausdorffPseudometric` ($\widetilde{\Delta}$): spike functions and Hausdorff pseudometrics.
- `leftUniformity`, `rightUniformity`, `upperUniformity`, `lowerUniformity`: topological group
  uniformities and Birkhoff–Kakutani generation.
- `IsNeutralSubgroup`, `quotientLeftUniformity`, `quotientRightUniformity`,
  `quotientSupUniformity`, `quotientInfUniformity`: neutral subgroups and Roelcke–Dierolf
  pseudometric characterizations of quotient preuniformities on `G ⧸ H`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Pointwise Uniformity SetRel NNReal

namespace Papers.arxiv_2207_01956

private lemma uniformContinuous_real_iff {X : Type*} {u : UniformSpace X} {f : X → ℝ} :
    @UniformContinuous X ℝ u inferInstance f ↔
      ∀ ε > 0, {p : X × X | |f p.1 - f p.2| < ε} ∈ 𝓤[u] := by
  have hbasis : 𝓤[(inferInstance : UniformSpace ℝ)].HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {p : ℝ × ℝ | |p.1 - p.2| < ε}) := by
    simpa only [Real.dist_eq] using (Metric.uniformity_basis_dist (α := ℝ))
  rw [UniformContinuous, hbasis.tendsto_right_iff]; rfl

/-! ### Section 2.1: Pseudometrics and Uniformly Continuous Pseudometrics -/

section Pseudometrics

/-- A real-valued **pseudometric** `Δ : S → S → ℝ` on a type `S`. -/
structure IsPseudometric {S : Type*} (Δ : S → S → ℝ) : Prop where
  /-- Zero distance on the diagonal. -/
  self : ∀ x, Δ x x = 0
  /-- Symmetry of distance. -/
  comm : ∀ x y, Δ x y = Δ y x
  /-- Triangle inequality. -/
  triangle : ∀ x y z, Δ x z ≤ Δ x y + Δ y z

/-- Unfolding characterization of `IsPseudometric`. -/
@[simp, grind =]
theorem isPseudometric_iff {S : Type*} {Δ : S → S → ℝ} :
    IsPseudometric Δ ↔
      (∀ x, Δ x x = 0) ∧ (∀ x y, Δ x y = Δ y x) ∧ (∀ x y z, Δ x z ≤ Δ x y + Δ y z) :=
  ⟨fun h ↦ ⟨h.self, h.comm, h.triangle⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every pseudometric takes nonnegative values. -/
theorem IsPseudometric.nonneg {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ) (x y : S) :
    0 ≤ Δ x y := by
  have h : 0 ≤ 2 * Δ x y := by
    calc 0 = Δ x x := (hΔ.self x).symm
      _ ≤ Δ x y + Δ y x := hΔ.triangle x y x
      _ = 2 * Δ x y := by rw [two_mul, hΔ.comm y x]
  linarith

/-- Reverse triangle inequality in the first argument of a pseudometric. -/
theorem IsPseudometric.abs_sub_le {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    (x y z : S) : |Δ x z - Δ y z| ≤ Δ x y :=
  abs_sub_le_iff.mpr ⟨by linarith [hΔ.triangle x y z],
    by have := hΔ.comm y x; linarith [hΔ.triangle y x z]⟩

/-- Reverse triangle inequality in the second argument of a pseudometric. -/
theorem IsPseudometric.abs_sub_le_right {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    (x y z : S) : |Δ z x - Δ z y| ≤ Δ x y := by
  rw [hΔ.comm z x, hΔ.comm z y]; exact hΔ.abs_sub_le x y z

/-- The preuniformity on `S` induced by a single pseudometric `Δ`. -/
@[instance_reducible]
def IsPseudometric.toUniformSpace {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ) :
    UniformSpace S :=
  UniformSpace.ofDist Δ hΔ.self hΔ.comm hΔ.triangle

/-- Open `Δ`-balls form a filter basis of the uniformity `hΔ.toUniformSpace`. -/
theorem IsPseudometric.hasBasis_uniformity_toUniformSpace {S : Type*} {Δ : S → S → ℝ}
    (hΔ : IsPseudometric Δ) :
    𝓤[hΔ.toUniformSpace].HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {p : S × S | Δ p.1 p.2 < ε}) :=
  UniformSpace.hasBasis_ofFun (exists_gt (0 : ℝ)) Δ hΔ.self hΔ.comm hΔ.triangle
    UniformSpace.ofDist_aux

/-- Membership criterion for `𝓤[hΔ.toUniformSpace]`. -/
theorem IsPseudometric.mem_uniformity_toUniformSpace_iff {S : Type*} {Δ : S → S → ℝ}
    (hΔ : IsPseudometric Δ) {E : Set (S × S)} :
    E ∈ 𝓤[hΔ.toUniformSpace] ↔ ∃ ε > 0, {p : S × S | Δ p.1 p.2 < ε} ⊆ E :=
  hΔ.hasBasis_uniformity_toUniformSpace.mem_iff

/-- Pointwise maximum of two pseudometrics. -/
def supPseudometric {S : Type*} (Δ₁ Δ₂ : S → S → ℝ) (x y : S) : ℝ := max (Δ₁ x y) (Δ₂ x y)

/-- Pointwise maximum of two pseudometrics is a pseudometric. -/
theorem IsPseudometric.sup {S : Type*} {Δ₁ Δ₂ : S → S → ℝ}
    (h₁ : IsPseudometric Δ₁) (h₂ : IsPseudometric Δ₂) :
    IsPseudometric (supPseudometric Δ₁ Δ₂) where
  self x := by simp [supPseudometric, h₁.self x, h₂.self x]
  comm x y := by simp [supPseudometric, h₁.comm x y, h₂.comm x y]
  triangle x y z := max_le
    ((h₁.triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((h₂.triangle x y z).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Pointwise finite maximum of a `Finset` of pseudometrics (clamped below at `0`). -/
def finsetSupPseudometric {S : Type*} (F : Finset (S → S → ℝ)) (x y : S) : ℝ :=
  ((F.sup (fun Δ ↦ Real.toNNReal (Δ x y)) : ℝ≥0) : ℝ)

theorem finsetSupPseudometric_def {S : Type*} (F : Finset (S → S → ℝ)) (x y : S) :
    finsetSupPseudometric F x y = ((F.sup (fun Δ ↦ Real.toNNReal (Δ x y)) : ℝ≥0) : ℝ) := rfl

/-- Every member of `F` is bounded above by `finsetSupPseudometric F`. -/
theorem le_finsetSupPseudometric {S : Type*} {F : Finset (S → S → ℝ)} {Δ : S → S → ℝ}
    (hΔF : Δ ∈ F) (x y : S) : Δ x y ≤ finsetSupPseudometric F x y :=
  (Real.le_coe_toNNReal (Δ x y)).trans
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun d ↦ Real.toNNReal (d x y)) hΔF))

/-- Finite pointwise supremum of a `Finset` of pseudometrics is a pseudometric. -/
theorem IsPseudometric.finsetSup {S : Type*} {F : Finset (S → S → ℝ)}
    (hF : ∀ Δ ∈ F, IsPseudometric Δ) : IsPseudometric (finsetSupPseudometric F) where
  self x := by
    have h0 : F.sup (fun Δ ↦ Real.toNNReal (Δ x x)) = 0 := by
      rw [← bot_eq_zero, Finset.sup_eq_bot_iff]; exact fun Δ hΔ ↦ by simp [(hF Δ hΔ).self x]
    simp [finsetSupPseudometric, h0]
  comm x y := by
    simp only [finsetSupPseudometric]
    congr 1; exact Finset.sup_congr rfl fun Δ hΔ ↦ by rw [(hF Δ hΔ).comm x y]
  triangle x y z := by
    simp only [finsetSupPseudometric, ← NNReal.coe_add, NNReal.coe_le_coe, Finset.sup_le_iff]
    refine fun Δ hΔ ↦ (Real.toNNReal_mono ((hF Δ hΔ).triangle x y z)).trans
      (Real.toNNReal_add_le.trans (add_le_add
        (Finset.le_sup (f := fun d ↦ Real.toNNReal (d x y)) hΔ)
        (Finset.le_sup (f := fun d ↦ Real.toNNReal (d y z)) hΔ)))

/-- A pseudometric `Δ` is **bounded** if `Δ x y ≤ C` for some global constant `C`. -/
def IsBoundedPseudometric {S : Type*} (Δ : S → S → ℝ) : Prop :=
  IsPseudometric Δ ∧ ∃ C, ∀ x y, Δ x y ≤ C

/-- Unfolding characterization of `IsBoundedPseudometric`. -/
@[simp, grind =]
theorem isBoundedPseudometric_iff {S : Type*} {Δ : S → S → ℝ} :
    IsBoundedPseudometric Δ ↔ IsPseudometric Δ ∧ ∃ C, ∀ x y, Δ x y ≤ C := Iff.rfl

/-- A bounded pseudometric admits a nonnegative upper bound `C ≥ 0`. -/
theorem IsBoundedPseudometric.exists_nonneg_bound {S : Type*} {Δ : S → S → ℝ}
    (hΔ : IsBoundedPseudometric Δ) : ∃ C ≥ 0, ∀ x y, Δ x y ≤ C := by
  rcases hΔ.2 with ⟨C, hC⟩
  exact ⟨max C 0, le_max_right _ _, fun x y ↦ (hC x y).trans (le_max_left _ _)⟩

/-- Truncation `min 1 (Δ x y)` of a pseudometric at `1`. -/
def minPseudometricOne {S : Type*} (Δ : S → S → ℝ) (x y : S) : ℝ := min 1 (Δ x y)

/-- Truncation at `1` preserves pseudometrics and produces a bounded pseudometric. -/
theorem isBoundedPseudometric_minPseudometricOne {S : Type*} {Δ : S → S → ℝ}
    (hΔ : IsPseudometric Δ) : IsBoundedPseudometric (minPseudometricOne Δ) := by
  refine ⟨⟨fun x ↦ by simp [minPseudometricOne, hΔ.self x],
    fun x y ↦ by simp [minPseudometricOne, hΔ.comm x y], fun x y z ↦ ?_⟩,
    1, fun _ _ ↦ min_le_left _ _⟩
  simp only [minPseudometricOne]
  by_cases hxy : 1 ≤ Δ x y
  · have h1 := min_eq_left hxy; have h2 : 0 ≤ min 1 (Δ y z) := le_min zero_le_one (hΔ.nonneg y z)
    linarith [min_le_left (1 : ℝ) (Δ x z)]
  · push Not at hxy
    by_cases hyz : 1 ≤ Δ y z
    · have h1 := min_eq_left hyz; have h2 : 0 ≤ min 1 (Δ x y) := le_min zero_le_one (hΔ.nonneg x y)
      linarith [min_le_left (1 : ℝ) (Δ x z)]
    · push Not at hyz; rw [min_eq_right hxy.le, min_eq_right hyz.le]
      exact (min_le_right 1 (Δ x z)).trans (hΔ.triangle x y z)

/-- Truncating a pseudometric at `1` induces the same uniformity. -/
theorem toUniformSpace_minPseudometricOne {S : Type*} {Δ : S → S → ℝ}
    (hΔ : IsPseudometric Δ) :
    (isBoundedPseudometric_minPseudometricOne hΔ).1.toUniformSpace = hΔ.toUniformSpace := by
  apply UniformSpace.ext
  refine (isBoundedPseudometric_minPseudometricOne hΔ).1.hasBasis_uniformity_toUniformSpace.ext
    hΔ.hasBasis_uniformity_toUniformSpace
    (fun ε hε ↦ ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun p hp ↦ ?_⟩)
    (fun ε hε ↦ ⟨min (1 / 2) ε, lt_min (by norm_num) hε, fun p hp ↦ ?_⟩)
  · simp only [Set.mem_ofPred_eq, minPseudometricOne] at hp ⊢
    exact lt_of_le_of_lt (min_le_right 1 _) (lt_of_lt_of_le hp (min_le_right _ _))
  · simp only [Set.mem_ofPred_eq, minPseudometricOne] at hp ⊢
    have hlt1 : Δ p.1 p.2 < 1 := by
      by_contra hge; push Not at hge
      rw [min_eq_left hge] at hp
      linarith [min_le_left (1 / 2 : ℝ) ε]
    rw [min_eq_right hlt1.le] at hp; exact lt_of_lt_of_le hp (min_le_right _ _)

/-- The set $\mathsf{UP}(X)$ of all uniformly continuous pseudometrics on a uniform space `u`. -/
def uniformPseudometrics {S : Type*} (u : UniformSpace S) : Set (S → S → ℝ) :=
  {Δ | IsPseudometric Δ ∧ ∀ ε > 0, {p : S × S | Δ p.1 p.2 < ε} ∈ 𝓤[u]}

/-- `Δ ∈ uniformPseudometrics u` iff `u` refines `hΔ.toUniformSpace`. -/
theorem mem_uniformPseudometrics_iff_le {S : Type*} {u : UniformSpace S} {Δ : S → S → ℝ}
    (hΔ : IsPseudometric Δ) :
    Δ ∈ uniformPseudometrics u ↔ u ≤ hΔ.toUniformSpace := by
  simp only [uniformPseudometrics, Set.mem_ofPred_eq, hΔ, true_and]
  rw [UniformSpace.le_def, hΔ.hasBasis_uniformity_toUniformSpace.ge_iff]

/-- Equivalence between `Δ ∈ uniformPseudometrics u` and uniform continuity of `uncurry Δ`
on `S × S` equipped with the product uniformity `u ×ˢ u`. -/
theorem mem_uniformPseudometrics_iff {S : Type*} {u : UniformSpace S} {Δ : S → S → ℝ} :
    Δ ∈ uniformPseudometrics u ↔
      IsPseudometric Δ ∧
        @UniformContinuous (S × S) ℝ (@instUniformSpaceProd S S u u) inferInstance
          (Function.uncurry Δ) := by
  refine ⟨fun ⟨hΔ, hunif⟩ ↦ ⟨hΔ, ?_⟩, fun ⟨hΔ, huc⟩ ↦ ⟨hΔ, ?_⟩⟩
  · rw [uniformContinuous_real_iff]; intro ε hε; rw [uniformity_prod_eq_comap_prod]
    refine Filter.mem_of_superset (Filter.preimage_mem_comap
      (Filter.prod_mem_prod (hunif (ε / 2) (half_pos hε)) (hunif (ε / 2) (half_pos hε)))) ?_
    rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ⟨hx, hy⟩
    simp only [Set.mem_ofPred_eq, Function.uncurry_apply_pair] at hx hy ⊢
    have htri : |Δ x₁ y₁ - Δ x₂ y₂| ≤ |Δ x₁ y₁ - Δ x₂ y₁| + |Δ x₂ y₁ - Δ x₂ y₂| := by
      simpa using abs_add_le (Δ x₁ y₁ - Δ x₂ y₁) (Δ x₂ y₁ - Δ x₂ y₂)
    linarith [hΔ.abs_sub_le x₁ x₂ y₁, hΔ.abs_sub_le_right y₁ y₂ x₂]
  · intro ε hε
    have hV := uniformContinuous_real_iff.mp huc ε hε
    rw [uniformity_prod_eq_comap_prod, Filter.mem_comap] at hV
    rcases hV with ⟨W, hW, hWV⟩
    rcases Filter.mem_prod_iff.mp hW with ⟨W₁, hW₁, W₂, hW₂, hWsub⟩
    refine Filter.mem_of_superset (Filter.inter_mem hW₁ hW₂) fun p hp ↦ ?_
    have hdist := hWV (show ((p.1, p.1), (p.1, p.2)) ∈
      (fun q : (S × S) × (S × S) ↦ ((q.1.1, q.2.1), q.1.2, q.2.2)) ⁻¹' W from
        hWsub ⟨refl_mem_uniformity hW₁, hp.2⟩)
    simp only [Set.mem_ofPred_eq, Function.uncurry_apply_pair, hΔ.self p.1,
      zero_sub, abs_neg] at hdist
    rwa [abs_of_nonneg (hΔ.nonneg p.1 p.2)] at hdist

end Pseudometrics

/-! ### Section 2.1: Projective Preuniformities, Lattice Operations, and Spike Functions -/

section ProjectiveUniformities

/-- The preuniformity projectively induced on `S` by a set `P` of pseudometrics. -/
@[instance_reducible]
def inducedUniformSpace {S : Type*} (P : Set (S → S → ℝ))
    (hP : ∀ Δ ∈ P, IsPseudometric Δ) : UniformSpace S :=
  ⨅ Δ : P, (hP Δ.1 Δ.2).toUniformSpace

/-- `u` is finer than `inducedUniformSpace P hP` iff every `Δ ∈ P` lies in
`uniformPseudometrics u`. -/
theorem le_inducedUniformSpace_iff {S : Type*} {u : UniformSpace S} {P : Set (S → S → ℝ)}
    {hP : ∀ Δ ∈ P, IsPseudometric Δ} :
    u ≤ inducedUniformSpace P hP ↔ P ⊆ uniformPseudometrics u := by
  simp only [inducedUniformSpace, le_iInf_iff, SetCoe.forall]
  exact ⟨fun h Δ hΔP ↦ (mem_uniformPseudometrics_iff_le (hP Δ hΔP)).mpr (h Δ hΔP),
    fun h Δ hΔP ↦ (mem_uniformPseudometrics_iff_le (hP Δ hΔP)).mp (h hΔP)⟩

/-- Every pseudometric in `P` is uniformly continuous for `inducedUniformSpace P hP`. -/
theorem subset_uniformPseudometrics_inducedUniformSpace {S : Type*} {P : Set (S → S → ℝ)}
    {hP : ∀ Δ ∈ P, IsPseudometric Δ} :
    P ⊆ uniformPseudometrics (inducedUniformSpace P hP) :=
  le_inducedUniformSpace_iff.mp le_rfl

/-- Entourage characterization of a nonempty family `P` of pseudometrics via finite suprema. -/
theorem mem_uniformity_inducedUniformSpace {S : Type*} {P : Set (S → S → ℝ)}
    {hP : ∀ Δ ∈ P, IsPseudometric Δ} (hPne : P.Nonempty) {E : Set (S × S)}
    (hE : E ∈ 𝓤[inducedUniformSpace P hP]) :
    ∃ (F : Finset (S → S → ℝ)), (↑F : Set (S → S → ℝ)) ⊆ P ∧ F.Nonempty ∧
      ∃ ε > 0, {p : S × S | finsetSupPseudometric F p.1 p.2 < ε} ⊆ E := by
  classical
  have hunif : 𝓤[inducedUniformSpace P hP] = ⨅ Δ : P, 𝓤[(hP Δ.1 Δ.2).toUniformSpace] :=
    iInf_uniformity
  rw [hunif, Filter.mem_iInf] at hE
  rcases hE with ⟨I, hIfin, U, hU, hsub⟩
  choose δ hδpos hδU using fun i : I ↦
    (hP i.1.1 i.1.2).mem_uniformity_toUniformSpace_iff.mp (hU i)
  rcases hPne with ⟨Δ₀, hΔ₀⟩
  let Ifin : Finset P := hIfin.toFinset
  let F : Finset (S → S → ℝ) := insert Δ₀ (Ifin.image fun d : P ↦ d.1)
  have hFP : (↑F : Set (S → S → ℝ)) ⊆ P := by
    intro Δ hΔ
    simp only [F, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hΔ
    rcases hΔ with rfl | ⟨d, _, rfl⟩; exacts [hΔ₀, d.2]
  have hFne : F.Nonempty := ⟨Δ₀, Finset.mem_insert_self _ _⟩
  by_cases hI : Ifin.Nonempty
  · let ε : ℝ := Ifin.attach.inf' (Finset.attach_nonempty_iff.mpr hI) fun d ↦
      δ ⟨d.1, hIfin.mem_toFinset.mp d.2⟩
    refine ⟨F, hFP, hFne, ε, (Finset.lt_inf'_iff _).mpr fun d _ ↦ hδpos _, fun p hp ↦ ?_⟩
    rw [hsub]; simp only [Set.mem_iInter]; intro i; apply hδU i
    have hiFin : i.1 ∈ Ifin := hIfin.mem_toFinset.mpr i.2
    have hΔF : i.1.1 ∈ F := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.1, hiFin, rfl⟩)
    exact lt_of_le_of_lt (le_finsetSupPseudometric hΔF p.1 p.2)
      (lt_of_lt_of_le hp (Finset.inf'_le
        (fun d : {d : P // d ∈ Ifin} ↦ δ ⟨d.1, hIfin.mem_toFinset.mp d.2⟩)
        (Finset.mem_attach Ifin ⟨i.1, hiFin⟩)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    rw [hsub]; refine ⟨F, hFP, hFne, 1, zero_lt_one, fun p _ ↦ Set.mem_iInter.mpr fun i ↦ ?_⟩
    have : i.1 ∈ Ifin := hIfin.mem_toFinset.mpr i.2
    rw [hI] at this; exact absurd this (Finset.notMem_empty _)

/-- The induced preuniformity is `T0Space` (equivalently Hausdorff) iff `P` separates points. -/
theorem t0Space_inducedUniformSpace_iff {S : Type*} {P : Set (S → S → ℝ)}
    {hP : ∀ Δ ∈ P, IsPseudometric Δ} :
    @T0Space S (inducedUniformSpace P hP).toTopologicalSpace ↔
      ∀ x y, x ≠ y → ∃ Δ ∈ P, Δ x y ≠ 0 := by
  let u := inducedUniformSpace P hP
  have hunif : 𝓤[u] = ⨅ Δ : P, 𝓤[(hP Δ.1 Δ.2).toUniformSpace] := iInf_uniformity
  have h_insep : ∀ x y : S, @Inseparable S u.toTopologicalSpace x y ↔ ∀ Δ ∈ P, Δ x y = 0 := by
    intro x y
    change @nhds S u.toTopologicalSpace x = @nhds S u.toTopologicalSpace y ↔ _
    refine ⟨fun hnhds Δ hΔP ↦ ?_, fun h ↦ ?_⟩
    · apply le_antisymm _ ((hP Δ hΔP).nonneg x y)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hnhd : Prod.mk x ⁻¹' {p : S × S | Δ p.1 p.2 < ε} ∈ @nhds S u.toTopologicalSpace x := by
        rw [@nhds_eq_comap_uniformity S u]
        exact Filter.preimage_mem_comap
          (subset_uniformPseudometrics_inducedUniformSpace hΔP |>.2 ε hε)
      rw [hnhds] at hnhd; linarith [show Δ x y < ε from mem_of_mem_nhds hnhd]
    · have hpure_xy : ∀ E ∈ 𝓤[u], (x, y) ∈ E := by
        intro E hE; rw [hunif, Filter.mem_iInf] at hE
        rcases hE with ⟨I, _, U, hU, hsub⟩; rw [hsub]; refine Set.mem_iInter.mpr fun i ↦ ?_
        rcases (hP i.1.1 i.1.2).mem_uniformity_toUniformSpace_iff.mp (hU i) with ⟨ε, hε, hεV⟩
        exact hεV (by simp [h i.1.1 i.1.2, hε])
      have hpure_yx : ∀ E ∈ 𝓤[u], (y, x) ∈ E :=
        fun E hE ↦ hpure_xy (Prod.swap ⁻¹' E) (symm_le_uniformity hE)
      have hstep : ∀ a b : S, (∀ E ∈ 𝓤[u], (b, a) ∈ E) →
          @nhds S u.toTopologicalSpace a ≤ @nhds S u.toTopologicalSpace b := by
        intro a b hab; rw [@nhds_eq_comap_uniformity S u, @nhds_eq_comap_uniformity S u]
        intro E hE; rw [Filter.mem_comap] at hE ⊢; rcases hE with ⟨V, hV, hVE⟩
        rcases @comp_mem_uniformity_sets S u V hV with ⟨W, hW, hcomp⟩
        refine ⟨W, hW, fun z hz ↦ hVE (hcomp ⟨a, hab W hW, hz⟩)⟩
      exact le_antisymm (hstep x y hpure_yx) (hstep y x hpure_xy)
  rw [@t0Space_iff_inseparable S u.toTopologicalSpace]
  refine ⟨fun ht0 x y hxy ↦ ?_, fun hsep x y hinsep ↦ ?_⟩
  · contrapose! hxy; exact ht0 x y ((h_insep x y).mpr fun Δ hΔP ↦ hxy Δ hΔP)
  · by_contra hne; rcases hsep x y hne with ⟨Δ, hΔP, hΔne⟩
    exact hΔne ((h_insep x y).mp hinsep Δ hΔP)

/-- The supremum $X \vee Y$ (`u₁ ⊓ u₂`) of two preuniformities induced by `P₀` and `P₁`
is induced by `P₀ ∪ P₁`. -/
theorem inducedUniformSpace_union {S : Type*} {P₀ P₁ : Set (S → S → ℝ)}
    {hP : ∀ Δ ∈ P₀ ∪ P₁, IsPseudometric Δ} :
    inducedUniformSpace (P₀ ∪ P₁) hP =
      inducedUniformSpace P₀ (fun Δ h ↦ hP Δ (.inl h)) ⊓
        inducedUniformSpace P₁ (fun Δ h ↦ hP Δ (.inr h)) := by
  refine le_antisymm
    (le_inf
      (le_iInf fun Δ ↦ iInf_le (fun d : (P₀ ∪ P₁ : Set _) ↦ (hP d.1 d.2).toUniformSpace)
        ⟨Δ.1, .inl Δ.2⟩)
      (le_iInf fun Δ ↦ iInf_le (fun d : (P₀ ∪ P₁ : Set _) ↦ (hP d.1 d.2).toUniformSpace)
        ⟨Δ.1, .inr Δ.2⟩))
    (le_iInf fun Δ ↦ ?_)
  rcases Δ.2 with h0 | h1
  · exact inf_le_of_left_le (iInf_le (fun d : P₀ ↦ (hP d.1 (.inl d.2)).toUniformSpace) ⟨Δ.1, h0⟩)
  · exact inf_le_of_right_le (iInf_le (fun d : P₁ ↦ (hP d.1 (.inr d.2)).toUniformSpace) ⟨Δ.1, h1⟩)

/-- A map into $X \vee Y$ (`u₁ ⊓ u₂`) is uniformly continuous iff it is uniformly continuous
into both `u₁` and `u₂`. -/
theorem uniformContinuous_inf_rng {α S : Type*} {uα : UniformSpace α}
    {u₁ u₂ : UniformSpace S} {f : α → S} :
    @UniformContinuous α S uα (u₁ ⊓ u₂) f ↔
      @UniformContinuous α S uα u₁ f ∧ @UniformContinuous α S uα u₂ f := by
  change Filter.Tendsto (fun x : α × α ↦ (f x.1, f x.2)) 𝓤[uα] 𝓤[u₁ ⊓ u₂] ↔ _
  rw [@inf_uniformity S u₁ u₂, Filter.tendsto_inf]; rfl

/-- The uniformly continuous pseudometrics of $X \wedge Y$ (`u₁ ⊔ u₂`) are the intersection
$\mathsf{UP}(X) \cap \mathsf{UP}(Y)$. -/
theorem uniformPseudometrics_sup {S : Type*} (u₁ u₂ : UniformSpace S) :
    uniformPseudometrics (u₁ ⊔ u₂) = uniformPseudometrics u₁ ∩ uniformPseudometrics u₂ := by
  ext Δ; simp only [uniformPseudometrics, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hΔ, h⟩ ↦ ⟨⟨hΔ, ?_⟩, ⟨hΔ, ?_⟩⟩, fun ⟨⟨hΔ, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hΔ, ?_⟩⟩
  · exact ((mem_uniformPseudometrics_iff_le hΔ).mpr
      (le_sup_left.trans ((mem_uniformPseudometrics_iff_le hΔ).mp ⟨hΔ, h⟩))).2
  · exact ((mem_uniformPseudometrics_iff_le hΔ).mpr
      (le_sup_right.trans ((mem_uniformPseudometrics_iff_le hΔ).mp ⟨hΔ, h⟩))).2
  · exact ((mem_uniformPseudometrics_iff_le hΔ).mpr (sup_le
      ((mem_uniformPseudometrics_iff_le hΔ).mp ⟨hΔ, h1⟩)
      ((mem_uniformPseudometrics_iff_le hΔ).mp ⟨hΔ, h2⟩))).2

/-- A map out of $X \wedge Y$ (`u₁ ⊔ u₂`) is uniformly continuous iff it is uniformly continuous
out of both `u₁` and `u₂`. -/
theorem uniformContinuous_sup_dom {S β : Type*} {u₁ u₂ : UniformSpace S}
    {uβ : UniformSpace β} {f : S → β} :
    @UniformContinuous S β (u₁ ⊔ u₂) uβ f ↔
      @UniformContinuous S β u₁ uβ f ∧ @UniformContinuous S β u₂ uβ f := by
  rw [uniformContinuous_iff_map_le, UniformSpace.map_sup, sup_le_iff,
    ← uniformContinuous_iff_map_le, ← uniformContinuous_iff_map_le]

/-- Every entourage `W ∈ 𝓤[u]` of a preuniform space `(S, u)` contains the `(1/2)`-entourage
of a bounded uniformly continuous pseudometric `Δ ≤ 1` in `uniformPseudometrics u`. -/
theorem exists_bounded_uniformPseudometric_of_mem_uniformity {S : Type*} (u : UniformSpace S)
    {W : Set (S × S)} (hW : W ∈ 𝓤[u]) :
    ∃ Δ : S → S → ℝ, Δ ∈ uniformPseudometrics u ∧ (∀ x y, Δ x y ≤ 1) ∧
      {p : S × S | Δ p.1 p.2 < 1 / 2} ⊆ W := by
  classical
  let Good := {E : Set (S × S) // E ∈ 𝓤[u] ∧ Prod.swap ⁻¹' E = E}
  have step : ∀ E : Good, ∃ E' : Good, SetRel.comp (SetRel.comp E'.1 E'.1) E'.1 ⊆ E.1 := by
    intro E; obtain ⟨E₁, hE₁, hcomp1⟩ := @comp_mem_uniformity_sets S u E.1 E.2.1
    obtain ⟨E₂, hE₂, hcomp2⟩ := @comp_mem_uniformity_sets S u E₁ hE₁
    refine ⟨⟨E₂ ∩ Prod.swap ⁻¹' E₂, Filter.inter_mem hE₂ (@symm_le_uniformity S u E₂ hE₂),
      by ext p; simp [and_comm]⟩,
      fun ⟨a, d⟩ ⟨c, ⟨b, hab, hbc⟩, hcd⟩ ↦ hcomp1 ⟨c, hcomp2 ⟨b, hab.1, hbc.1⟩,
        hcomp2 ⟨d, hcd.1, @refl_mem_uniformity S u d E₂ hE₂⟩⟩⟩
  choose next hnext using step
  let E₀ : Good := ⟨W ∩ Prod.swap ⁻¹' W, Filter.inter_mem hW (@symm_le_uniformity S u W hW),
    by ext p; simp [and_comm]⟩
  let seq : ℕ → Good := Nat.rec E₀ (fun _ prev ↦ next prev)
  let E : ℕ → Set (S × S) := fun n ↦ (seq n).1
  have hrefl : ∀ n (x : S), (x, x) ∈ E n := fun n x ↦
    @refl_mem_uniformity S u x (seq n).1 (seq n).2.1
  have hE_anti : Antitone E := antitone_nat_of_succ_le fun n p hp ↦
    hnext (seq n) ⟨p.2, ⟨p.2, hp, hrefl (n + 1) p.2⟩, hrefl (n + 1) p.2⟩
  let d : S → S → ℝ≥0 :=
    fun x y ↦ if h : ∃ n, (x, y) ∉ E n then (1 / 2 : ℝ≥0) ^ Nat.find h else 0
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by simp [d, hrefl]
  have hd_comm : ∀ x y, d x y = d y x := fun x y ↦ by
    have hiff : ∀ n, (x, y) ∈ E n ↔ (y, x) ∈ E n := fun n ↦ by
      have hsym := (seq n).2.2
      exact ⟨fun h ↦ by change (x, y) ∈ (seq n).1 at h; rw [← hsym] at h; exact h,
        fun h ↦ by change (x, y) ∈ (seq n).1; rw [← hsym]; exact h⟩
    simp only [d, hiff]
  have half_pow_le : ∀ {x y : S} {n : ℕ}, (1 / 2 : ℝ≥0) ^ n ≤ d x y ↔ (x, y) ∉ E n := by
    intro x y n; have hr₁ : (0 : ℝ≥0) < 1 / 2 := half_pos one_pos
    have hr₂ : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
    simp only [d]; split_ifs with h
    · rw [(pow_right_strictAnti₀ hr₁ hr₂).le_iff_ge, Nat.find_le_iff]
      exact ⟨fun ⟨m, hmn, hm⟩ hn ↦ hm (hE_anti hmn hn), fun hn ↦ ⟨n, le_rfl, hn⟩⟩
    · push Not at h; simp only [h n, not_true, (pow_pos hr₁ n).not_ge]
  have hd_four : ∀ x₁ x₂ x₃ x₄ : S, d x₁ x₄ ≤ 2 * max (d x₁ x₂) (max (d x₂ x₃) (d x₃ x₄)) := by
    intro x₁ x₂ x₃ x₄; by_cases Hfind : ∃ n, (x₁, x₄) ∉ E n
    · rw [show d x₁ x₄ = (1 / 2 : ℝ≥0) ^ Nat.find Hfind by simp only [d, Hfind, ↓reduceDIte],
        ← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ,
        le_max_iff, le_max_iff, half_pow_le, half_pow_le, half_pow_le]
      by_contra hnot; push Not at hnot; exact Nat.find_spec Hfind
        (hnext (seq (Nat.find Hfind)) ⟨x₃, ⟨x₂, hnot.1, hnot.2.1⟩, hnot.2.2⟩)
    · rw [show d x₁ x₄ = 0 by simp only [d, Hfind, ↓reduceDIte]]; exact zero_le
  let pm : PseudoMetricSpace S := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
  let Δ₀ : S → S → ℝ := fun x y ↦ @dist S pm.toDist x y; let Δ := minPseudometricOne Δ₀
  have hΔ_bd :=
    isBoundedPseudometric_minPseudometricOne ⟨pm.dist_self, pm.dist_comm, pm.dist_triangle⟩
  refine ⟨Δ, ⟨hΔ_bd.1, fun ε hε ↦ ?_⟩, fun _ _ ↦ min_le_left _ _, fun p hp ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine Filter.mem_of_superset (seq n).2.1 fun p hp ↦ ?_
    have hd_lt : (d p.1 p.2 : ℝ) < (1 / 2 : ℝ) ^ n := by
      have hnot : ¬ ((1 / 2 : ℝ≥0) ^ n ≤ d p.1 p.2) := by
        rw [half_pow_le, Classical.not_not]; exact hp
      rw [not_le] at hnot; exact_mod_cast hnot
    exact (min_le_right 1 _).trans_lt
      ((PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm p.1 p.2).trans_lt
        (lt_trans hd_lt hn))
  · change min 1 (Δ₀ p.1 p.2) < 1 / 2 at hp
    have hlt0 : Δ₀ p.1 p.2 < 1 / 2 := by
      by_contra hge; push Not at hge
      have hmin : (1 / 2 : ℝ) ≤ min 1 (Δ₀ p.1 p.2) := le_min (by norm_num) hge; linarith
    have hmemE₀ : p ∈ E 0 := by
      by_contra hnot; have hfind : ∃ k, p ∉ E k := ⟨0, hnot⟩; have hd_eq : d p.1 p.2 = 1 := by
        simp only [d, hfind, ↓reduceDIte, (Nat.find_eq_zero hfind).mpr hnot, pow_zero]
      have h2le : (1 : ℝ) ≤ 2 * Δ₀ p.1 p.2 := by
        have := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm hd_four p.1 p.2
        rw [hd_eq] at this; exact_mod_cast this
      linarith
    exact hmemE₀.1

/-- The spike function $z^\bullet \Delta(x) := \Delta(x, z)$ associated to a pseudometric `Δ`
and basepoint `z`. -/
def spikeFun {S : Type*} (Δ : S → S → ℝ) (z : S) : S → ℝ := fun x ↦ Δ x z

/-- Evaluation of `spikeFun`. -/
@[simp, grind =]
theorem spikeFun_apply {S : Type*} (Δ : S → S → ℝ) (z x : S) : spikeFun Δ z x = Δ x z := rfl

/-- If `Δ ∈ uniformPseudometrics u`, then `spikeFun Δ z` is uniformly continuous on `u`. -/
theorem uniformContinuous_spikeFun {S : Type*} {u : UniformSpace S} {Δ : S → S → ℝ}
    (hΔ : Δ ∈ uniformPseudometrics u) (z : S) :
    @UniformContinuous S ℝ u inferInstance (spikeFun Δ z) := by
  rw [uniformContinuous_real_iff]; intro ε hε
  refine Filter.mem_of_superset (hΔ.2 ε hε) fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, spikeFun_apply] at hp ⊢
  exact lt_of_le_of_lt (hΔ.1.abs_sub_le p.1 p.2 z) hp

end ProjectiveUniformities

/-! ### Section 2.1: Set Distance and Hausdorff Pseudometric -/

section HausdorffPseudometric

/-- Infimum distance $\Delta(A, B) := \inf\{\Delta(a, b) \mid a \in A, b \in B\}$. -/
def setPseudometricDist {S : Type*} (Δ : S → S → ℝ) (A B : Set S) : ℝ :=
  sInf {r : ℝ | ∃ a ∈ A, ∃ b ∈ B, Δ a b = r}

/-- Point-to-set distance $\Delta(x, A) := \Delta(\{x\}, A)$. -/
def pointSetPseudometricDist {S : Type*} (Δ : S → S → ℝ) (x : S) (A : Set S) : ℝ :=
  setPseudometricDist Δ {x} A

/-- Hausdorff pseudometric $\widetilde{\Delta}(A, B)$ on subsets of `S`. -/
def hausdorffPseudometric {S : Type*} (Δ : S → S → ℝ) (A B : Set S) : ℝ :=
  max (sSup {r : ℝ | ∃ a ∈ A, pointSetPseudometricDist Δ a B = r})
    (sSup {r : ℝ | ∃ b ∈ B, setPseudometricDist Δ A {b} = r})

/-- `setPseudometricDist` is nonnegative for any pseudometric. -/
theorem setPseudometricDist_nonneg {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    (A B : Set S) : 0 ≤ setPseudometricDist Δ A B :=
  Real.sInf_nonneg (by rintro r ⟨a, _, b, _, rfl⟩; exact hΔ.nonneg a b)

/-- `setPseudometricDist Δ A B ≤ Δ a b` for any `a ∈ A` and `b ∈ B`. -/
theorem setPseudometricDist_le {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    {A B : Set S} {a b : S} (ha : a ∈ A) (hb : b ∈ B) :
    setPseudometricDist Δ A B ≤ Δ a b :=
  csInf_le ⟨0, by rintro r ⟨a', _, b', _, rfl⟩; exact hΔ.nonneg a' b'⟩ ⟨a, ha, b, hb, rfl⟩

/-- Symmetry of `setPseudometricDist`. -/
theorem setPseudometricDist_comm {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    (A B : Set S) : setPseudometricDist Δ A B = setPseudometricDist Δ B A := by
  simp only [setPseudometricDist]; congr 1; ext r
  exact ⟨fun ⟨a, ha, b, hb, hr⟩ ↦ ⟨b, hb, a, ha, (hΔ.comm b a).trans hr⟩,
    fun ⟨b, hb, a, ha, hr⟩ ↦ ⟨a, ha, b, hb, (hΔ.comm a b).trans hr⟩⟩

/-- `setPseudometricDist Δ A A = 0` for nonempty `A`. -/
theorem setPseudometricDist_self {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    {A : Set S} (hA : A.Nonempty) : setPseudometricDist Δ A A = 0 := by
  rcases hA with ⟨a, ha⟩
  exact le_antisymm (by linarith [setPseudometricDist_le hΔ ha ha, hΔ.self a])
    (setPseudometricDist_nonneg hΔ A A)

/-- Global upper bound on `pointSetPseudometricDist` when `Δ ≤ M` and `A` is nonempty. -/
theorem pointSetPseudometricDist_le_of_bdd {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    {M : ℝ} (hM : ∀ x y, Δ x y ≤ M) (x : S) {A : Set S} (hA : A.Nonempty) :
    pointSetPseudometricDist Δ x A ≤ M := by
  rcases hA with ⟨a, ha⟩; exact (setPseudometricDist_le hΔ (Set.mem_singleton x) ha).trans (hM x a)

/-- Triangle inequality for `pointSetPseudometricDist`: `Δ(x, B) ≤ Δ(x, y) + Δ(y, B)`. -/
theorem pointSetPseudometricDist_triangle {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    (x y : S) {B : Set S} (hB : B.Nonempty) :
    pointSetPseudometricDist Δ x B ≤ Δ x y + pointSetPseudometricDist Δ y B := by
  rcases hB with ⟨b₀, hb₀⟩; rw [← sub_le_iff_le_add']
  refine le_csInf ⟨Δ y b₀, y, Set.mem_singleton y, b₀, hb₀, rfl⟩ ?_
  rintro r ⟨y', hy', b, hb, rfl⟩; rw [Set.mem_singleton_iff] at hy'; subst y'
  simp only [pointSetPseudometricDist]
  linarith [setPseudometricDist_le hΔ (Set.mem_singleton x) hb, hΔ.triangle x y b]

/-- `hausdorffPseudometric` is nonnegative on nonempty subsets when `Δ` is bounded. -/
theorem hausdorffPseudometric_nonneg {S : Type*} {Δ : S → S → ℝ}
    (hbd : IsBoundedPseudometric Δ) {A B : Set S} (hA : A.Nonempty) (hB : B.Nonempty) :
    0 ≤ hausdorffPseudometric Δ A B := by
  rcases hA with ⟨a, ha⟩; rcases hbd.exists_nonneg_bound with ⟨M, _, hM⟩
  have hbdd : BddAbove {r : ℝ | ∃ a' ∈ A, pointSetPseudometricDist Δ a' B = r} :=
    ⟨M, by rintro r ⟨a', _, rfl⟩; exact pointSetPseudometricDist_le_of_bdd hbd.1 hM a' hB⟩
  exact le_max_of_le_left
    ((setPseudometricDist_nonneg hbd.1 {a} B).trans (le_csSup hbdd ⟨a, ha, rfl⟩))

/-- `hausdorffPseudometric` is bounded by `M` when `Δ ≤ M` and `A, B` are nonempty. -/
theorem hausdorffPseudometric_le {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    {M : ℝ} (hM : ∀ x y, Δ x y ≤ M) {A B : Set S} (hA : A.Nonempty) (hB : B.Nonempty) :
    hausdorffPseudometric Δ A B ≤ M := by
  rcases hA with ⟨a₀, ha₀⟩; rcases hB with ⟨b₀, hb₀⟩
  refine max_le (csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_) (csSup_le ⟨_, b₀, hb₀, rfl⟩ ?_)
  · rintro r ⟨a, _, rfl⟩; exact pointSetPseudometricDist_le_of_bdd hΔ hM a ⟨b₀, hb₀⟩
  · rintro r ⟨b, _, rfl⟩; rw [setPseudometricDist_comm hΔ A {b}]
    exact pointSetPseudometricDist_le_of_bdd hΔ hM b ⟨a₀, ha₀⟩

/-- `hausdorffPseudometric Δ A A = 0` for nonempty `A`. -/
theorem hausdorffPseudometric_self {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    {A : Set S} (hA : A.Nonempty) : hausdorffPseudometric Δ A A = 0 := by
  rcases hA with ⟨a₀, ha₀⟩
  have hpt0 : ∀ a ∈ A, pointSetPseudometricDist Δ a A = 0 := fun a ha ↦
    le_antisymm (by simp only [pointSetPseudometricDist]
                    linarith [setPseudometricDist_le hΔ (Set.mem_singleton a) ha, hΔ.self a])
      (setPseudometricDist_nonneg hΔ {a} A)
  apply le_antisymm
  · refine max_le (csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_) (csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_)
    · rintro r ⟨a, ha, rfl⟩; exact (hpt0 a ha).le
    · rintro r ⟨b, hb, rfl⟩; rw [setPseudometricDist_comm hΔ A {b}]; exact (hpt0 b hb).le
  · have hbdd : BddAbove {r : ℝ | ∃ a' ∈ A, pointSetPseudometricDist Δ a' A = r} :=
      ⟨0, by rintro r ⟨a', ha', rfl⟩; exact (hpt0 a' ha').le⟩
    exact le_max_of_le_left ((hpt0 a₀ ha₀) ▸ le_csSup hbdd ⟨a₀, ha₀, rfl⟩)

/-- Symmetry of `hausdorffPseudometric`. -/
theorem hausdorffPseudometric_comm {S : Type*} {Δ : S → S → ℝ} (hΔ : IsPseudometric Δ)
    (A B : Set S) : hausdorffPseudometric Δ A B = hausdorffPseudometric Δ B A := by
  have h1 : {r : ℝ | ∃ a ∈ A, pointSetPseudometricDist Δ a B = r} =
      {r : ℝ | ∃ a ∈ A, setPseudometricDist Δ B {a} = r} := by
    ext r; simp only [pointSetPseudometricDist, setPseudometricDist_comm hΔ, Set.mem_ofPred_eq]
  have h2 : {r : ℝ | ∃ b ∈ B, setPseudometricDist Δ A {b} = r} =
      {r : ℝ | ∃ b ∈ B, pointSetPseudometricDist Δ b A = r} := by
    ext r; simp only [pointSetPseudometricDist, setPseudometricDist_comm hΔ, Set.mem_ofPred_eq]
  simp only [hausdorffPseudometric, h1, h2, max_comm]

private lemma sSup_pointSet_triangle {S : Type*} {Δ : S → S → ℝ}
    (hbd : IsBoundedPseudometric Δ) {A B C : Set S}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    sSup {r : ℝ | ∃ a ∈ A, pointSetPseudometricDist Δ a C = r} ≤
      hausdorffPseudometric Δ A B + hausdorffPseudometric Δ B C := by
  rcases hbd.exists_nonneg_bound with ⟨M, _, hM⟩
  rcases hA with ⟨a₀, ha₀⟩; rcases hB with ⟨b₀, hb₀⟩
  have hbddAB : BddAbove {r : ℝ | ∃ a ∈ A, pointSetPseudometricDist Δ a B = r} :=
    ⟨M, by rintro r ⟨a, _, rfl⟩; exact pointSetPseudometricDist_le_of_bdd hbd.1 hM a ⟨b₀, hb₀⟩⟩
  have hbddBC : BddAbove {r : ℝ | ∃ b ∈ B, pointSetPseudometricDist Δ b C = r} :=
    ⟨M, by rintro r ⟨b, _, rfl⟩; exact pointSetPseudometricDist_le_of_bdd hbd.1 hM b hC⟩
  refine csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_; rintro r ⟨a, ha, rfl⟩
  have hstep1 : pointSetPseudometricDist Δ a C - hausdorffPseudometric Δ B C ≤
      pointSetPseudometricDist Δ a B := by
    refine le_csInf ⟨Δ a b₀, a, Set.mem_singleton a, b₀, hb₀, rfl⟩ ?_
    rintro r' ⟨a', ha', b, hb, rfl⟩; rw [Set.mem_singleton_iff] at ha'; subst a'
    have hbBC : pointSetPseudometricDist Δ b C ≤ hausdorffPseudometric Δ B C :=
      le_max_of_le_left (le_csSup hbddBC ⟨b, hb, rfl⟩)
    linarith [pointSetPseudometricDist_triangle hbd.1 a b hC]
  have haAB : pointSetPseudometricDist Δ a B ≤ hausdorffPseudometric Δ A B :=
    le_max_of_le_left (le_csSup hbddAB ⟨a, ha, rfl⟩)
  linarith

/-- Triangle inequality for `hausdorffPseudometric` on nonempty subsets when `Δ` is bounded. -/
theorem hausdorffPseudometric_triangle {S : Type*} {Δ : S → S → ℝ}
    (hbd : IsBoundedPseudometric Δ) {A B C : Set S}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    hausdorffPseudometric Δ A C ≤ hausdorffPseudometric Δ A B + hausdorffPseudometric Δ B C := by
  refine max_le (sSup_pointSet_triangle hbd hA hB hC) ?_
  have heq : {r : ℝ | ∃ c ∈ C, setPseudometricDist Δ A {c} = r} =
      {r : ℝ | ∃ c ∈ C, pointSetPseudometricDist Δ c A = r} := by
    ext r; simp only [pointSetPseudometricDist, setPseudometricDist_comm hbd.1, Set.mem_ofPred_eq]
  rw [heq, hausdorffPseudometric_comm hbd.1 A B, hausdorffPseudometric_comm hbd.1 B C, add_comm]
  exact sSup_pointSet_triangle hbd hC hB hA

/-- `hausdorffPseudometric Δ` is a pseudometric on `{A : Set S // A.Nonempty}` whenever `Δ` is
a bounded pseudometric. -/
theorem isPseudometric_hausdorffPseudometric {S : Type*} {Δ : S → S → ℝ}
    (hbd : IsBoundedPseudometric Δ) :
    IsPseudometric (fun A B : {A : Set S // A.Nonempty} ↦ hausdorffPseudometric Δ A.1 B.1) where
  self A := hausdorffPseudometric_self hbd.1 A.2
  comm A B := hausdorffPseudometric_comm hbd.1 A.1 B.1
  triangle A B C := hausdorffPseudometric_triangle hbd A.2 B.2 C.2

end HausdorffPseudometric

/-! ### Section 2.2: Topological Group Uniformities and Birkhoff–Kakutani Generation -/

section GroupUniformities

/-- The left uniformity $\mathsf{u_L} G$ on a topological group `G`. -/
abbrev leftUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    UniformSpace G := IsTopologicalGroup.leftUniformSpace G

/-- The right uniformity $\mathsf{u_R} G$ on a topological group `G`. -/
abbrev rightUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    UniformSpace G := IsTopologicalGroup.rightUniformSpace G

/-- The upper uniformity $\mathsf{u_\vee} G := \mathsf{u_L} G \vee \mathsf{u_R} G$
(`leftUniformity G ⊓ rightUniformity G` in Mathlib's uniformity lattice). -/
@[instance_reducible]
def upperUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    UniformSpace G := leftUniformity G ⊓ rightUniformity G

/-- The lower (Roelcke) uniformity $\mathsf{u_\wedge} G := \mathsf{u_L} G \wedge \mathsf{u_R} G$
(`leftUniformity G ⊔ rightUniformity G` in Mathlib's uniformity lattice). -/
@[instance_reducible]
def lowerUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    UniformSpace G := leftUniformity G ⊔ rightUniformity G

/-- A pseudometric `Δ` on a group `G` is **left-invariant** if `Δ (g * x) (g * y) = Δ x y`. -/
def IsLeftInvariantPseudometric {G : Type*} [Group G] (Δ : G → G → ℝ) : Prop :=
  IsPseudometric Δ ∧ ∀ x y g : G, Δ (g * x) (g * y) = Δ x y

/-- A pseudometric `Δ` on a group `G` is **right-invariant** if `Δ (x * g) (y * g) = Δ x y`. -/
def IsRightInvariantPseudometric {G : Type*} [Group G] (Δ : G → G → ℝ) : Prop :=
  IsPseudometric Δ ∧ ∀ x y g : G, Δ (x * g) (y * g) = Δ x y

/-- Inversion pullback `(x, y) ↦ Δ x⁻¹ y⁻¹` swaps left-invariant and right-invariant
pseudometrics. -/
theorem isLeftInvariantPseudometric_inv_iff {G : Type*} [Group G] {Δ : G → G → ℝ} :
    IsLeftInvariantPseudometric (fun x y : G ↦ Δ x⁻¹ y⁻¹) ↔ IsRightInvariantPseudometric Δ := by
  refine ⟨fun ⟨hΔ, hinv⟩ ↦ ⟨⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩, fun x y g ↦ ?_⟩,
    fun ⟨hΔ, hinv⟩ ↦ ⟨⟨fun x ↦ hΔ.self x⁻¹, fun x y ↦ hΔ.comm x⁻¹ y⁻¹,
      fun x y z ↦ hΔ.triangle x⁻¹ y⁻¹ z⁻¹⟩, fun x y g ↦ ?_⟩⟩
  · simpa using hΔ.self x⁻¹
  · simpa using hΔ.comm x⁻¹ y⁻¹
  · simpa using hΔ.triangle x⁻¹ y⁻¹ z⁻¹
  · simpa [mul_inv_rev] using hinv x⁻¹ y⁻¹ g⁻¹
  · simpa [mul_inv_rev] using hinv x⁻¹ y⁻¹ g⁻¹

/-- Every continuous left-invariant pseudometric on `G` lies in
`uniformPseudometrics (leftUniformity G)`. -/
theorem IsLeftInvariantPseudometric.mem_uniformPseudometrics_left {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {Δ : G → G → ℝ}
    (hΔ : IsLeftInvariantPseudometric Δ) (hcont : Continuous (Function.uncurry Δ)) :
    Δ ∈ uniformPseudometrics (leftUniformity G) := by
  refine ⟨hΔ.1, fun ε hε ↦ ?_⟩
  have hU : {z : G | Δ 1 z < ε} ∈ 𝓝 (1 : G) :=
    (isOpen_lt (hcont.comp (continuous_const.prodMk continuous_id)) continuous_const).mem_nhds
      (by simp [hΔ.1.self, hε])
  rw [uniformity_eq_comap_nhds_one_left, Filter.mem_comap]
  refine ⟨{z : G | Δ 1 z < ε}, hU, fun p hp ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
  rwa [show Δ p.1 p.2 = Δ 1 (p.1⁻¹ * p.2) by simpa using (hΔ.2 p.1 p.2 p.1⁻¹).symm]

/-- Every continuous right-invariant pseudometric on `G` lies in
`uniformPseudometrics (rightUniformity G)`. -/
theorem IsRightInvariantPseudometric.mem_uniformPseudometrics_right {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {Δ : G → G → ℝ}
    (hΔ : IsRightInvariantPseudometric Δ) (hcont : Continuous (Function.uncurry Δ)) :
    Δ ∈ uniformPseudometrics (rightUniformity G) := by
  refine ⟨hΔ.1, fun ε hε ↦ ?_⟩
  have hU : {z : G | Δ 1 z < ε} ∈ 𝓝 (1 : G) :=
    (isOpen_lt (hcont.comp (continuous_const.prodMk continuous_id)) continuous_const).mem_nhds
      (by simp [hΔ.1.self, hε])
  rw [uniformity_eq_comap_nhds_one', Filter.mem_comap]
  refine ⟨{z : G | Δ 1 z < ε}, hU, fun p hp ↦ ?_⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
  rwa [show Δ p.1 p.2 = Δ 1 (p.2 * p.1⁻¹) by simpa using (hΔ.2 p.1 p.2 p.1⁻¹).symm]

private lemma exists_symm_cube_chain_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V : ℕ → Set G,
      V 0 ⊆ U ∧ (∀ n, V n ∈ 𝓝 (1 : G)) ∧ (∀ n, (V n)⁻¹ = V n) ∧
        (∀ n, V (n + 1) * V (n + 1) * V (n + 1) ⊆ V n) := by
  let Good := {W : Set G // W ∈ 𝓝 (1 : G) ∧ W⁻¹ = W}
  have step : ∀ W : Good, ∃ W' : Good, W'.1 * W'.1 * W'.1 ⊆ W.1 := by
    intro W
    rcases exists_nhds_one_split W.2.1 with ⟨A, hA, hAA⟩
    rcases exists_nhds_one_split hA with ⟨B, hB, hBB⟩
    refine ⟨⟨(A ∩ B) ∩ (A ∩ B)⁻¹,
      Filter.inter_mem (Filter.inter_mem hA hB) (inv_mem_nhds_one G (Filter.inter_mem hA hB)),
      by ext x; simp [and_comm]⟩, ?_⟩
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact hAA _ (hBB _ hx.1.2 _ hy.1.2) _ hz.1.1
  choose next hnext using step
  let seq : ℕ → Good := Nat.rec
    ⟨U ∩ U⁻¹, Filter.inter_mem hU (inv_mem_nhds_one G hU), by ext x; simp [and_comm]⟩
    (fun _ W ↦ next W)
  exact ⟨fun n ↦ (seq n).1, Set.inter_subset_left, fun n ↦ (seq n).2.1,
    fun n ↦ (seq n).2.2, fun n ↦ hnext (seq n)⟩

/-- Birkhoff–Kakutani neighborhood separation: for every `U ∈ 𝓝 (1 : G)`, there exists a
`1`-bounded, continuous, right-invariant pseudometric `Δ` on `G` with
`{p | Δ p.1 p.2 < 1 / 2} ⊆ {p | p.2 * p.1⁻¹ ∈ U}`. -/
theorem exists_bounded_rightInvariant_continuous_pseudometric_of_nhds_one {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ Δ : G → G → ℝ,
      IsBoundedPseudometric Δ ∧ IsRightInvariantPseudometric Δ ∧
        Continuous (Function.uncurry Δ) ∧ (∀ x y, Δ x y ≤ 1) ∧
        {p : G × G | Δ p.1 p.2 < 1 / 2} ⊆ {p : G × G | p.2 * p.1⁻¹ ∈ U} := by
  classical
  rcases exists_symm_cube_chain_nhds_one hU with ⟨V, hV0, hV_mem, hV_symm, hV_cube⟩
  let d := TopologicalGroup.birkhoffKakutaniPreNNDist V
  have hd_self := TopologicalGroup.birkhoffKakutaniPreNNDist_self fun n ↦ mem_of_mem_nhds (hV_mem n)
  have hd_comm := TopologicalGroup.birkhoffKakutaniPreNNDist_comm hV_symm
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun n x hx ↦ by
    have h1 : (1 : G) ∈ V (n + 1) := mem_of_mem_nhds (hV_mem (n + 1))
    simpa using hV_cube n (Set.mul_mem_mul (Set.mul_mem_mul h1 h1) hx)
  let m : PseudoMetricSpace G := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
  let Δ : G → G → ℝ := fun x y ↦ @dist G m.toDist x y
  have hΔ_ps : IsPseudometric Δ := ⟨m.dist_self, m.dist_comm, m.dist_triangle⟩
  have hΔ_rinv : IsRightInvariantPseudometric Δ :=
    ⟨hΔ_ps, TopologicalGroup.isRightInvariantDist_ofPreNNDist d hd_self hd_comm
      (TopologicalGroup.birkhoffKakutaniPreNNDist_mul_right V)⟩
  have hΔ_bdd : ∀ x y, Δ x y ≤ 1 := fun x y ↦ by
    refine (PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm x y).trans ?_
    change (TopologicalGroup.birkhoffKakutaniPreNNDist V x y : ℝ) ≤ 1
    rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]
    split_ifs
    · exact_mod_cast pow_le_one₀ (by positivity) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    · norm_num
  have hΔ_unif : Δ ∈ uniformPseudometrics (rightUniformity G) := by
    refine ⟨hΔ_ps, fun ε hε ↦ ?_⟩
    rcases exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1) with ⟨n, hn⟩
    rw [uniformity_eq_comap_nhds_one', Filter.mem_comap]
    refine ⟨V n, hV_mem n, fun p hp ↦ ?_⟩
    simp only [Set.mem_preimage] at hp
    have hd_lt : (d p.1 p.2 : ℝ) < (1 / 2 : ℝ) ^ n := by
      have hnot : ¬ ((1 / 2 : ℝ≥0) ^ n ≤ d p.1 p.2) := by
        change ¬ ((1 / 2 : ℝ≥0) ^ n ≤ TopologicalGroup.birkhoffKakutaniPreNNDist V p.1 p.2)
        rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]
        split_ifs with hex
        · rw [not_le]
          have hgt : n < Nat.find hex := by
            by_contra hle; push Not at hle; exact Nat.find_spec hex (hV_anti hle hp)
          exact (pow_right_strictAnti₀ (half_pos one_pos)
            (NNReal.half_lt_self one_ne_zero)).lt_iff_gt.mpr hgt
        · exact not_le_of_gt (pow_pos (by positivity) n)
      rw [not_le] at hnot; exact_mod_cast hnot
    exact lt_of_le_of_lt (PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm p.1 p.2)
      (lt_trans hd_lt hn)
  have hΔ_cont : Continuous (Function.uncurry Δ) :=
    @UniformContinuous.continuous (G × G) ℝ
      (@instUniformSpaceProd G G (rightUniformity G) (rightUniformity G)) inferInstance _
      (mem_uniformPseudometrics_iff.mp hΔ_unif).2
  refine ⟨Δ, ⟨hΔ_ps, 1, hΔ_bdd⟩, hΔ_rinv, hΔ_cont, hΔ_bdd, fun p hp ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hp ⊢
  apply hV0; by_contra hnot
  have hfind : ∃ k, p.2 * p.1⁻¹ ∉ V k := ⟨0, hnot⟩
  have hzero : Nat.find hfind = 0 := (Nat.find_eq_zero hfind).mpr hnot
  have hd_eq : d p.1 p.2 = 1 := by
    change TopologicalGroup.birkhoffKakutaniPreNNDist V p.1 p.2 = 1
    rw [TopologicalGroup.birkhoffKakutaniPreNNDist_def]
    simp only [hfind, ↓reduceDIte, hzero, pow_zero]
  have h2le : (1 : ℝ) ≤ 2 * Δ p.1 p.2 := by
    have := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm
      (TopologicalGroup.birkhoffKakutaniPreNNDist_four_point_le hV_anti hV_cube) p.1 p.2
    rw [hd_eq] at this; exact_mod_cast this
  linarith

/-- Left-invariant Birkhoff–Kakutani neighborhood separation. -/
theorem exists_bounded_leftInvariant_continuous_pseudometric_of_nhds_one {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ Δ : G → G → ℝ,
      IsBoundedPseudometric Δ ∧ IsLeftInvariantPseudometric Δ ∧
        Continuous (Function.uncurry Δ) ∧ (∀ x y, Δ x y ≤ 1) ∧
        {p : G × G | Δ p.1 p.2 < 1 / 2} ⊆ {p : G × G | p.1⁻¹ * p.2 ∈ U} := by
  rcases exists_bounded_rightInvariant_continuous_pseudometric_of_nhds_one
    (inv_mem_nhds_one G hU) with ⟨Δ₀, _, hrinv₀, hcont₀, hle1, hsub⟩
  let Δ : G → G → ℝ := fun x y ↦ Δ₀ x⁻¹ y⁻¹
  have hlinv : IsLeftInvariantPseudometric Δ := isLeftInvariantPseudometric_inv_iff.mpr hrinv₀
  refine ⟨Δ, ⟨hlinv.1, 1, fun x y ↦ hle1 x⁻¹ y⁻¹⟩, hlinv,
    hcont₀.comp (continuous_inv.prodMap continuous_inv), fun x y ↦ hle1 x⁻¹ y⁻¹, fun p hp ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Δ] at hp ⊢
  have hmem : (p.1⁻¹, p.2⁻¹) ∈ {q : G × G | q.2 * q.1⁻¹ ∈ U⁻¹} := hsub hp
  simp only [Set.mem_ofPred_eq, Set.mem_inv, mul_inv_rev, inv_inv] at hmem; exact hmem

private lemma rightUniformity_eq_induced_of {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Set (G → G → ℝ))
    (hP_rinv : ∀ Δ ∈ P, IsRightInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ))
    (hP_ex : ∀ {U : Set G}, U ∈ 𝓝 (1 : G) →
      ∃ Δ ∈ P, {p : G × G | Δ p.1 p.2 < 1 / 2} ⊆ {p : G × G | p.2 * p.1⁻¹ ∈ U}) :
    rightUniformity G = inducedUniformSpace P (fun Δ h ↦ (hP_rinv Δ h).1.1) := by
  refine le_antisymm (le_inducedUniformSpace_iff.mpr fun Δ h ↦
    (hP_rinv Δ h).1.mem_uniformPseudometrics_right (hP_rinv Δ h).2)
    (UniformSpace.le_def.mpr fun E hE ↦ ?_)
  rw [uniformity_eq_comap_nhds_one', Filter.mem_comap] at hE
  rcases hE with ⟨U, hU, hUE⟩; rcases hP_ex hU with ⟨Δ, hΔP, hsub⟩
  exact Filter.mem_of_superset
    (subset_uniformPseudometrics_inducedUniformSpace hΔP |>.2 (1 / 2) (by norm_num))
    (fun p hp ↦ hUE (hsub hp))

private lemma leftUniformity_eq_induced_of {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Set (G → G → ℝ))
    (hP_linv : ∀ Δ ∈ P, IsLeftInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ))
    (hP_ex : ∀ {U : Set G}, U ∈ 𝓝 (1 : G) →
      ∃ Δ ∈ P, {p : G × G | Δ p.1 p.2 < 1 / 2} ⊆ {p : G × G | p.1⁻¹ * p.2 ∈ U}) :
    leftUniformity G = inducedUniformSpace P (fun Δ h ↦ (hP_linv Δ h).1.1) := by
  refine le_antisymm (le_inducedUniformSpace_iff.mpr fun Δ h ↦
    (hP_linv Δ h).1.mem_uniformPseudometrics_left (hP_linv Δ h).2)
    (UniformSpace.le_def.mpr fun E hE ↦ ?_)
  rw [uniformity_eq_comap_nhds_one_left, Filter.mem_comap] at hE
  rcases hE with ⟨U, hU, hUE⟩; rcases hP_ex hU with ⟨Δ, hΔP, hsub⟩
  exact Filter.mem_of_superset
    (subset_uniformPseudometrics_inducedUniformSpace hΔP |>.2 (1 / 2) (by norm_num))
    (fun p hp ↦ hUE (hsub hp))

/-- `rightUniformity G` is induced by all continuous right-invariant pseudometrics on `G`. -/
theorem rightUniformity_eq_induced_rightInvariant (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    rightUniformity G =
      inducedUniformSpace
        {Δ : G → G → ℝ | IsRightInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ)}
        (fun _ h ↦ h.1.1) :=
  rightUniformity_eq_induced_of
    {Δ : G → G → ℝ | IsRightInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ)}
    (fun _ h ↦ h) fun hU ↦ by
      rcases exists_bounded_rightInvariant_continuous_pseudometric_of_nhds_one hU with
        ⟨Δ, _, hr, hc, _, hs⟩
      exact ⟨Δ, ⟨hr, hc⟩, hs⟩

/-- `rightUniformity G` is induced by all bounded continuous right-invariant pseudometrics. -/
theorem rightUniformity_eq_induced_bounded_rightInvariant (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    rightUniformity G =
      inducedUniformSpace
        {Δ : G → G → ℝ |
          IsBoundedPseudometric Δ ∧ IsRightInvariantPseudometric Δ ∧
            Continuous (Function.uncurry Δ)}
        (fun _ h ↦ h.1.1) :=
  rightUniformity_eq_induced_of
    {Δ : G → G → ℝ | IsBoundedPseudometric Δ ∧ IsRightInvariantPseudometric Δ ∧
      Continuous (Function.uncurry Δ)}
    (fun _ h ↦ ⟨h.2.1, h.2.2⟩) fun hU ↦ by
      rcases exists_bounded_rightInvariant_continuous_pseudometric_of_nhds_one hU with
        ⟨Δ, hb, hr, hc, _, hs⟩
      exact ⟨Δ, ⟨hb, hr, hc⟩, hs⟩

/-- `leftUniformity G` is induced by all continuous left-invariant pseudometrics on `G`. -/
theorem leftUniformity_eq_induced_leftInvariant (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    leftUniformity G =
      inducedUniformSpace
        {Δ : G → G → ℝ | IsLeftInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ)}
        (fun _ h ↦ h.1.1) :=
  leftUniformity_eq_induced_of
    {Δ : G → G → ℝ | IsLeftInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ)}
    (fun _ h ↦ h) fun hU ↦ by
      rcases exists_bounded_leftInvariant_continuous_pseudometric_of_nhds_one hU with
        ⟨Δ, _, hl, hc, _, hs⟩
      exact ⟨Δ, ⟨hl, hc⟩, hs⟩

/-- `leftUniformity G` is induced by all bounded continuous left-invariant pseudometrics. -/
theorem leftUniformity_eq_induced_bounded_leftInvariant (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    leftUniformity G =
      inducedUniformSpace
        {Δ : G → G → ℝ |
          IsBoundedPseudometric Δ ∧ IsLeftInvariantPseudometric Δ ∧
            Continuous (Function.uncurry Δ)}
        (fun _ h ↦ h.1.1) :=
  leftUniformity_eq_induced_of
    {Δ : G → G → ℝ | IsBoundedPseudometric Δ ∧ IsLeftInvariantPseudometric Δ ∧
      Continuous (Function.uncurry Δ)}
    (fun _ h ↦ ⟨h.2.1, h.2.2⟩) fun hU ↦ by
      rcases exists_bounded_leftInvariant_continuous_pseudometric_of_nhds_one hU with
        ⟨Δ, hb, hl, hc, _, hs⟩
      exact ⟨Δ, ⟨hb, hl, hc⟩, hs⟩

/-- When `G` is Hausdorff (`[T2Space G]`), continuous left-invariant pseudometrics separate
points of `G`. -/
theorem pointSeparating_leftInvariant_continuous_pseudometrics (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {x y : G} (hxy : x ≠ y) :
    ∃ Δ : G → G → ℝ,
      IsLeftInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ) ∧ Δ x y ≠ 0 := by
  have ht0 : @T0Space G (leftUniformity G).toTopologicalSpace := inferInstance
  rw [leftUniformity_eq_induced_leftInvariant G, t0Space_inducedUniformSpace_iff] at ht0
  rcases ht0 x y hxy with ⟨Δ, ⟨hlinv, hcont⟩, hne⟩; exact ⟨Δ, hlinv, hcont, hne⟩

/-- When `G` is Hausdorff (`[T2Space G]`), continuous right-invariant pseudometrics separate
points of `G`. -/
theorem pointSeparating_rightInvariant_continuous_pseudometrics (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {x y : G} (hxy : x ≠ y) :
    ∃ Δ : G → G → ℝ,
      IsRightInvariantPseudometric Δ ∧ Continuous (Function.uncurry Δ) ∧ Δ x y ≠ 0 := by
  have ht0 : @T0Space G (rightUniformity G).toTopologicalSpace := inferInstance
  rw [rightUniformity_eq_induced_rightInvariant G, t0Space_inducedUniformSpace_iff] at ht0
  rcases ht0 x y hxy with ⟨Δ, ⟨hrinv, hcont⟩, hne⟩; exact ⟨Δ, hrinv, hcont, hne⟩

end GroupUniformities

/-! ### Section 2.2: Neutral Subgroups and Quotient Preuniformities -/

section QuotientUniformities

/-- A subgroup `H` of a topological group `G` is **neutral** if for every `U ∈ 𝓝 1`,
there exists `V ∈ 𝓝 1` with `H * V ⊆ U * H`. -/
def IsNeutralSubgroup (G : Type*) [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  ∀ U ∈ nhds (1 : G), ∃ V ∈ nhds (1 : G), (H : Set G) * V ⊆ U * (H : Set G)

/-- Quotient left preuniformity $\mathsf{u_L} G / H$ on `G ⧸ H`. -/
@[instance_reducible]
def quotientLeftUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : UniformSpace (G ⧸ H) :=
  UniformSpace.map (QuotientGroup.mk : G → G ⧸ H) (leftUniformity G)

/-- Quotient right preuniformity $\mathsf{u_R} G / H$ on `G ⧸ H`. -/
@[instance_reducible]
def quotientRightUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : UniformSpace (G ⧸ H) :=
  UniformSpace.map (QuotientGroup.mk : G → G ⧸ H) (rightUniformity G)

/-- Supremum quotient preuniformity $(\mathsf{u_L} G / H) \vee (\mathsf{u_R} G / H)$. -/
@[instance_reducible]
def quotientSupUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : UniformSpace (G ⧸ H) :=
  quotientLeftUniformity G H ⊓ quotientRightUniformity G H

/-- Infimum quotient preuniformity $(\mathsf{u_L} G / H) \wedge (\mathsf{u_R} G / H)$. -/
@[instance_reducible]
def quotientInfUniformity (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : UniformSpace (G ⧸ H) :=
  quotientLeftUniformity G H ⊔ quotientRightUniformity G H

/-- Roelcke–Dierolf [5.28] (forward direction): when `H` is a neutral subgroup of `G`, the
topology of `quotientLeftUniformity G H` coincides with the quotient topology on `G ⧸ H`. -/
theorem quotientLeftUniformity_toTopologicalSpace_eq (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hneut : IsNeutralSubgroup G H) :
    (quotientLeftUniformity G H).toTopologicalSpace = instTopologicalSpaceQuotient := by
  let _ : UniformSpace G := leftUniformity G
  let q : G → G ⧸ H := QuotientGroup.mk
  have hq_cont : @Continuous G (G ⧸ H) _ (quotientLeftUniformity G H).toTopologicalSpace q :=
    @UniformContinuous.continuous G (G ⧸ H) (leftUniformity G) (quotientLeftUniformity G H) q
      uniformContinuous_map
  refine le_antisymm ?_ (continuous_iff_coinduced_le.mp hq_cont)
  rw [TopologicalSpace.le_def]; intro O hO; rw [isOpen_coinduced] at hO
  rw [@isOpen_iff_mem_nhds (G ⧸ H) (quotientLeftUniformity G H).toTopologicalSpace]
  intro A hAO; rcases QuotientGroup.mk_surjective A with ⟨x, rfl⟩
  let U : Set G := {z : G | x * z ∈ q ⁻¹' O}
  have hU_nhds : U ∈ 𝓝 (1 : G) :=
    ((continuous_const.mul continuous_id).isOpen_preimage _ hO).mem_nhds
      (by change q (x * 1) ∈ O; simpa [q] using hAO)
  have hUH : U * (H : Set G) = U := by
    ext z; refine ⟨?_, fun hz ↦ ⟨z, hz, 1, H.one_mem, mul_one z⟩⟩
    rintro ⟨u, hu, h, hh, rfl⟩
    simp only [U, Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
    rwa [show q (x * (u * h)) = q (x * u) by
      rw [← mul_assoc]; exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem hh)]
  rcases hneut U hU_nhds with ⟨V, hV_nhds, hHV⟩; rw [hUH] at hHV
  let mkEnt : Set G → Set ((G ⧸ H) × (G ⧸ H)) :=
    fun W₀ ↦ {p | ∃ u v, u⁻¹ * v ∈ W₀ ∧ (q u, q v) = p}
  let uCore : UniformSpace (G ⧸ H) := UniformSpace.ofCore
    { uniformity := Filter.lift' (𝓝 (1 : G)) mkEnt
      refl := Filter.le_lift'.mpr fun W₀ hW₀ ↦ by
        rintro ⟨A', B'⟩ rfl; rcases QuotientGroup.mk_surjective A' with ⟨u, rfl⟩
        exact ⟨u, u, by simpa using mem_of_mem_nhds hW₀, rfl⟩
      symm := Filter.le_lift'.mpr fun W₀ hW₀ ↦
        Filter.mem_map.mpr (Filter.mem_of_superset (Filter.mem_lift' (inv_mem_nhds_one G hW₀)) (by
          rintro _ ⟨u, v, huv, rfl⟩; exact ⟨v, u, by simpa using Set.mem_inv.mp huv, rfl⟩))
      comp := Filter.le_lift'.mpr fun W₀ hW₀ ↦ by
        rcases exists_nhds_one_split hW₀ with ⟨W₁, hW₁, hW₁_mul⟩
        rcases hneut W₁ hW₁ with ⟨W₂, hW₂, hHW₂⟩
        refine Filter.mem_of_superset
          (Filter.mem_lift' (Filter.mem_lift' (Filter.inter_mem hW₁ hW₂))) ?_
        rintro ⟨A', C'⟩ ⟨B', ⟨u, v₁, huv₁, hEq1⟩, ⟨v₂, w, hv₂w, hEq2⟩⟩
        rcases Prod.mk.inj hEq1 with ⟨rfl, hB1⟩; rcases Prod.mk.inj hEq2 with ⟨hB2, rfl⟩
        have hh : v₁⁻¹ * v₂ ∈ H := QuotientGroup.eq.mp (hB1.trans hB2.symm)
        have hprod : u⁻¹ * w = (u⁻¹ * v₁) * ((v₁⁻¹ * v₂) * (v₂⁻¹ * w)) := by simp [mul_assoc]
        rcases hHW₂ (Set.mul_mem_mul hh hv₂w.2) with ⟨w₁, hw₁, h', hh', hwh⟩
        dsimp only at hwh
        rcases (show u⁻¹ * w ∈ W₀ * (H : Set G) by
          rw [hprod, ← hwh, ← mul_assoc]; exact Set.mul_mem_mul (hW₁_mul _ huv₁.1 _ hw₁) hh') with
          ⟨w₀, hw₀, h'', hh'', huw_eq⟩
        dsimp only at huw_eq
        refine ⟨u, w * h''⁻¹, ?_, ?_⟩
        · have : u⁻¹ * (w * h''⁻¹) = w₀ := by rw [← mul_assoc, ← huw_eq, mul_inv_cancel_right]
          rwa [this]
        · congr 1; exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hh'') }
  have hgen : quotientLeftUniformity G H ≤ uCore := by
    rw [quotientLeftUniformity,
      ← @uniformContinuous_iff_map_le G (G ⧸ H) (leftUniformity G) uCore q, UniformContinuous]
    refine Filter.le_lift'.mpr fun W₀ hW₀ ↦ ?_
    rw [uniformity_eq_comap_nhds_one_left, Filter.mem_map, Filter.mem_comap]
    exact ⟨W₀, hW₀, fun p hp ↦ ⟨p.1, p.2, hp, rfl⟩⟩
  have hmkV : mkEnt V ∈ 𝓤[quotientLeftUniformity G H] := hgen (Filter.mem_lift' hV_nhds)
  rw [@nhds_eq_comap_uniformity (G ⧸ H) (quotientLeftUniformity G H), Filter.mem_comap]
  refine ⟨mkEnt V, hmkV, fun B ⟨u, v, huv, hEq⟩ ↦ ?_⟩
  rcases Prod.mk.inj hEq with ⟨hqu, rfl⟩
  have hh : x⁻¹ * u ∈ H := QuotientGroup.eq.mp hqu.symm
  have hmemU : x⁻¹ * v ∈ U := hHV (by
    rw [show x⁻¹ * v = (x⁻¹ * u) * (u⁻¹ * v) by simp [mul_assoc]]
    exact Set.mul_mem_mul hh huv)
  simpa [U, q, mul_inv_cancel_left] using hmemU

/-- Roelcke–Dierolf [7.7]: `quotientLeftUniformity G H` is projectively induced by the set of
all left-invariant continuous pseudometrics on `G ⧸ H`. -/
theorem quotientLeftUniformity_eq_induced (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    quotientLeftUniformity G H =
      inducedUniformSpace
        {Δ : (G ⧸ H) → (G ⧸ H) → ℝ |
          IsPseudometric Δ ∧
            (∀ (g : G) (A B : G ⧸ H), Δ (g • A) (g • B) = Δ A B) ∧
            Continuous (Function.uncurry Δ)}
        (fun _ h ↦ h.1) := by
  classical
  let _ : UniformSpace G := leftUniformity G
  let q : G → G ⧸ H := QuotientGroup.mk
  refine le_antisymm ?_ ?_
  · rw [le_inducedUniformSpace_iff]; rintro Δ ⟨hΔ, hlinv, hcont⟩
    rw [mem_uniformPseudometrics_iff_le hΔ, quotientLeftUniformity]
    refine (@uniformContinuous_iff_map_le G (G ⧸ H) (leftUniformity G) hΔ.toUniformSpace q).mp ?_
    change @Filter.Tendsto (G × G) ((G ⧸ H) × (G ⧸ H)) (Prod.map q q)
      𝓤[leftUniformity G] 𝓤[hΔ.toUniformSpace]
    rw [hΔ.hasBasis_uniformity_toUniformSpace.tendsto_right_iff]; intro ε hε
    have hU : {z : G | Δ (q 1) (q z) < ε} ∈ 𝓝 (1 : G) :=
      (isOpen_lt (hcont.comp (continuous_const.prodMk QuotientGroup.continuous_mk))
        continuous_const).mem_nhds (by change Δ (q 1) (q 1) < ε; simp [hΔ.self, hε])
    rw [Filter.eventually_iff, uniformity_eq_comap_nhds_one_left, Filter.mem_comap]
    refine ⟨{z : G | Δ (q 1) (q z) < ε}, hU, fun p hp ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hp ⊢
    change Δ (q p.1) (q p.2) < ε
    have hsmul1 : p.1⁻¹ • q p.1 = q 1 := by change q (p.1⁻¹ * p.1) = q 1; simp
    have hsmul2 : p.1⁻¹ • q p.2 = q (p.1⁻¹ * p.2) := rfl
    rw [← hlinv p.1⁻¹ (q p.1) (q p.2), hsmul1, hsmul2]; exact hp
  · rw [UniformSpace.le_def]; intro E₀ hE₀
    let GoodEnt := {E : Set ((G ⧸ H) × (G ⧸ H)) //
      E ∈ 𝓤[quotientLeftUniformity G H] ∧ (∀ p ∈ E, Prod.swap p ∈ E) ∧
        ∀ (g : G) (A B : G ⧸ H), (A, B) ∈ E → (g • A, g • B) ∈ E}
    have leftCore : ∀ E ∈ 𝓤[quotientLeftUniformity G H], ∃ E' : GoodEnt, E'.1 ⊆ E := by
      intro E hE
      have hsym : E ∩ Prod.swap ⁻¹' E ∈ 𝓤[quotientLeftUniformity G H] :=
        Filter.inter_mem hE (@symm_le_uniformity (G ⧸ H) (quotientLeftUniformity G H) E hE)
      let E' : Set ((G ⧸ H) × (G ⧸ H)) :=
        {p | ∀ g : G, (g • p.1, g • p.2) ∈ E ∩ Prod.swap ⁻¹' E}
      have hE'_mem : E' ∈ 𝓤[quotientLeftUniformity G H] := by
        obtain ⟨seq₀, hseq₀_0, hseq₀⟩ := UniformSpace.mem_uniformity_generateFilter.mp hsym
        let seq : ℕ → Set ((G ⧸ H) × (G ⧸ H)) :=
          fun n ↦ {p | ∀ g : G, (g • p.1, g • p.2) ∈ seq₀ n}
        refine UniformSpace.mem_uniformity_generateFilter.mpr ⟨seq, ?_, fun n ↦ ⟨?_, ?_⟩⟩
        · dsimp only [seq]; rw [hseq₀_0]
        · have lift_inv : ∀ S : Set ((G ⧸ H) × (G ⧸ H)),
              Prod.map q q ⁻¹' S ∈ 𝓤[leftUniformity G] →
                {p | ∀ g : G, (g • p.1, g • p.2) ∈ S} ∈
                  Filter.map (Prod.map q q) 𝓤[leftUniformity G] := by
            intro S hS
            rw [uniformity_eq_comap_nhds_one_left, Filter.mem_comap] at hS
            rcases hS with ⟨Uₙ, hUₙ, hUₙsub⟩
            rw [Filter.mem_map, uniformity_eq_comap_nhds_one_left, Filter.mem_comap]
            refine ⟨Uₙ, hUₙ, fun p hp g ↦ ?_⟩
            simp only [Set.mem_preimage] at hp
            exact hUₙsub (show (g * p.1, g * p.2) ∈ (fun r : G × G ↦ r.1⁻¹ * r.2) ⁻¹' Uₙ by
              simpa [mul_assoc] using hp)
          have hmem_sup := Filter.mem_sup.mp (Filter.mem_sup.mp (hseq₀ n).1).1
          refine Filter.mem_sup.mpr ⟨Filter.mem_sup.mpr ⟨lift_inv _ hmem_sup.1, ?_⟩, ?_⟩
          · exact lift_inv (Prod.swap ⁻¹' seq₀ n) hmem_sup.2
          · rw [Filter.mem_principal]; rintro ⟨A, B⟩ rfl g; exact (hseq₀ n).1.2 rfl
        · rintro ⟨A, C⟩ ⟨B, hAB, hBC⟩ g; exact (hseq₀ n).2 ⟨g • B, hAB g, hBC g⟩
      refine ⟨⟨E', hE'_mem, fun p hp g ↦ ?_,
        fun g A B hAB g' ↦ by simpa [mul_smul] using hAB (g' * g)⟩,
        fun p hp ↦ by simpa using (hp 1).1⟩
      have h1 := (hp g).2; simp only [Set.mem_preimage, Prod.swap_prod_mk] at h1
      exact ⟨h1, (hp g).1⟩
    have step : ∀ E : GoodEnt, ∃ E' : GoodEnt,
        SetRel.comp (SetRel.comp E'.1 E'.1) E'.1 ⊆ E.1 := by
      intro E
      rcases @comp_mem_uniformity_sets (G ⧸ H) (quotientLeftUniformity G H) E.1 E.2.1 with
        ⟨E₁, hE₁, hcomp1⟩
      rcases @comp_mem_uniformity_sets (G ⧸ H) (quotientLeftUniformity G H) E₁ hE₁ with
        ⟨E₂, hE₂, hcomp2⟩
      rcases leftCore (E₁ ∩ E₂) (Filter.inter_mem hE₁ hE₂) with ⟨E', hE'_sub⟩
      exact ⟨E', fun ⟨A, D⟩ ⟨C, ⟨B, hAB, hBC⟩, hCD⟩ ↦
        hcomp1 ⟨C, hcomp2 ⟨B, (hE'_sub hAB).2, (hE'_sub hBC).2⟩, (hE'_sub hCD).1⟩⟩
    choose next hnext using step
    rcases leftCore E₀ hE₀ with ⟨F₀, hF₀_sub⟩
    let seq : ℕ → GoodEnt := Nat.rec F₀ (fun _ prev ↦ next prev)
    let E : ℕ → Set ((G ⧸ H) × (G ⧸ H)) := fun n ↦ (seq n).1
    have hrefl : ∀ n (A : G ⧸ H), (A, A) ∈ E n := fun n A ↦
      @refl_mem_uniformity (G ⧸ H) (quotientLeftUniformity G H) A (seq n).1 (seq n).2.1
    have hE_anti : Antitone E := antitone_nat_of_succ_le fun n p hp ↦
      hnext (seq n) ⟨p.2, ⟨p.2, hp, hrefl (n + 1) p.2⟩, hrefl (n + 1) p.2⟩
    let d : (G ⧸ H) → (G ⧸ H) → ℝ≥0 := fun A B ↦
      if h : ∃ n, (A, B) ∉ E n then (1 / 2 : ℝ≥0) ^ Nat.find h else 0
    have hd_self : ∀ A, d A A = 0 := fun A ↦ by simp [d, hrefl]
    have hd_comm : ∀ A B, d A B = d B A := fun A B ↦ by
      have hiff : ∀ n, (A, B) ∈ E n ↔ (B, A) ∈ E n := fun n ↦
        ⟨fun h ↦ (seq n).2.2.1 (A, B) h, fun h ↦ (seq n).2.2.1 (B, A) h⟩
      simp only [d, hiff]
    have hd_linv : ∀ (g : G) (A B : G ⧸ H), d (g • A) (g • B) = d A B := fun g A B ↦ by
      have hiff : ∀ n, (g • A, g • B) ∈ E n ↔ (A, B) ∈ E n := fun n ↦
        ⟨fun h ↦ by simpa [inv_smul_smul] using (seq n).2.2.2 g⁻¹ (g • A) (g • B) h,
          fun h ↦ (seq n).2.2.2 g A B h⟩
      simp only [d, hiff]
    have half_pow_le : ∀ {A B : G ⧸ H} {n : ℕ}, (1 / 2 : ℝ≥0) ^ n ≤ d A B ↔ (A, B) ∉ E n := by
      intro A B n
      have hr₁ : (0 : ℝ≥0) < 1 / 2 := half_pos one_pos
      have hr₂ : (1 / 2 : ℝ≥0) < 1 := NNReal.half_lt_self one_ne_zero
      simp only [d]; split_ifs with h
      · rw [(pow_right_strictAnti₀ hr₁ hr₂).le_iff_ge, Nat.find_le_iff]
        exact ⟨fun ⟨m, hmn, hm⟩ hn ↦ hm (hE_anti hmn hn), fun hn ↦ ⟨n, le_rfl, hn⟩⟩
      · push Not at h; simp only [h n, not_true, (pow_pos hr₁ n).not_ge]
    have hd_four : ∀ A₁ A₂ A₃ A₄ : G ⧸ H,
        d A₁ A₄ ≤ 2 * max (d A₁ A₂) (max (d A₂ A₃) (d A₃ A₄)) := by
      intro A₁ A₂ A₃ A₄
      by_cases Hfind : ∃ n, (A₁, A₄) ∉ E n
      · rw [show d A₁ A₄ = (1 / 2 : ℝ≥0) ^ Nat.find Hfind by simp only [d, Hfind, ↓reduceDIte],
          ← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ,
          le_max_iff, le_max_iff, half_pow_le, half_pow_le, half_pow_le]
        by_contra hnot; push Not at hnot
        exact Nat.find_spec Hfind
          (hnext (seq (Nat.find Hfind)) ⟨A₃, ⟨A₂, hnot.1, hnot.2.1⟩, hnot.2.2⟩)
      · rw [show d A₁ A₄ = 0 by simp only [d, Hfind, ↓reduceDIte]]; exact zero_le
    let m : PseudoMetricSpace (G ⧸ H) := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
    let Δ : (G ⧸ H) → (G ⧸ H) → ℝ := fun A B ↦ @dist (G ⧸ H) m.toDist A B
    have hΔ_ps : IsPseudometric Δ := ⟨m.dist_self, m.dist_comm, m.dist_triangle⟩
    have hΔ_linv : ∀ (g : G) (A B : G ⧸ H), Δ (g • A) (g • B) = Δ A B := fun g A B ↦ by
      simp only [Δ, PseudoMetricSpace.dist_ofPreNNDist, NNReal.coe_inj]
      have hsurj : Function.Surjective (List.map (g • ·) : List (G ⧸ H) → List (G ⧸ H)) :=
        fun l ↦ ⟨l.map (g⁻¹ • ·), by simp [List.map_map, Function.comp_def]⟩
      refine (hsurj.iInf_congr _ fun l ↦ ?_).symm
      rw [show g • A :: l.map (g • ·) = (A :: l).map (g • ·) from rfl,
        show l.map (g • ·) ++ [g • B] = (l ++ [B]).map (g • ·) by simp, List.zipWith_map]
      simp only [hd_linv]
    have hΔ_unif : quotientLeftUniformity G H ≤ hΔ_ps.toUniformSpace := by
      rw [UniformSpace.le_def, hΔ_ps.hasBasis_uniformity_toUniformSpace.ge_iff]
      intro ε hε
      rcases exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1) with ⟨n, hn⟩
      refine Filter.mem_of_superset (seq n).2.1 fun p hp ↦ ?_
      simp only [Set.mem_ofPred_eq]
      have hd_lt : (d p.1 p.2 : ℝ) < (1 / 2 : ℝ) ^ n := by
        have hnot : ¬ ((1 / 2 : ℝ≥0) ^ n ≤ d p.1 p.2) := by
          rw [half_pow_le, Classical.not_not]; exact hp
        rw [not_le] at hnot; exact_mod_cast hnot
      exact lt_of_le_of_lt (PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm p.1 p.2)
        (lt_trans hd_lt hn)
    have hΔ_cont : Continuous (Function.uncurry Δ) := by
      rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap
        QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
      let ΔG : G → G → ℝ := fun x y ↦ Δ (q x) (q y)
      have hΔG_ps : IsPseudometric ΔG :=
        ⟨fun x ↦ hΔ_ps.self _, fun x y ↦ hΔ_ps.comm _ _, fun x y z ↦ hΔ_ps.triangle _ _ _⟩
      have hΔG_unif : ΔG ∈ uniformPseudometrics (leftUniformity G) := ⟨hΔG_ps, fun ε hε ↦
        uniformContinuous_map
          (hΔ_unif (((mem_uniformPseudometrics_iff_le hΔ_ps).mpr le_rfl).2 ε hε))⟩
      exact (@UniformContinuous.continuous (G × G) ℝ
        (@instUniformSpaceProd G G (leftUniformity G) (leftUniformity G)) inferInstance _
        (mem_uniformPseudometrics_iff.mp hΔG_unif).2)
    have hP : Δ ∈ {Δ : (G ⧸ H) → (G ⧸ H) → ℝ | IsPseudometric Δ ∧
        (∀ (g : G) (A B : G ⧸ H), Δ (g • A) (g • B) = Δ A B) ∧
        Continuous (Function.uncurry Δ)} := ⟨hΔ_ps, hΔ_linv, hΔ_cont⟩
    refine Filter.mem_of_superset
      (subset_uniformPseudometrics_inducedUniformSpace hP |>.2 (1 / 2) (by norm_num))
      fun p hp ↦ hF₀_sub ?_
    simp only [Set.mem_ofPred_eq] at hp; by_contra hnot
    have hfind : ∃ k, p ∉ E k := ⟨0, hnot⟩
    have hzero : Nat.find hfind = 0 := (Nat.find_eq_zero hfind).mpr hnot
    have hd_eq : d p.1 p.2 = 1 := by simp only [d, hfind, ↓reduceDIte, hzero, pow_zero]
    have h2le : (1 : ℝ) ≤ 2 * Δ p.1 p.2 := by
      have := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm hd_four p.1 p.2
      rw [hd_eq] at this; exact_mod_cast this
    linarith

/-- When `H` is a closed neutral subgroup of `G`, left-invariant continuous pseudometrics on
`G ⧸ H` separate points of `G ⧸ H`. -/
theorem pointSeparating_quotientLeftInvariant_continuous_pseudometrics (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [IsClosed (H : Set G)]
    (hneut : IsNeutralSubgroup G H) {A B : G ⧸ H} (hAB : A ≠ B) :
    ∃ Δ : (G ⧸ H) → (G ⧸ H) → ℝ,
      IsPseudometric Δ ∧
        (∀ (g : G) (X Y : G ⧸ H), Δ (g • X) (g • Y) = Δ X Y) ∧
        Continuous (Function.uncurry Δ) ∧ Δ A B ≠ 0 := by
  have ht0 : @T0Space (G ⧸ H) (quotientLeftUniformity G H).toTopologicalSpace := by
    rw [quotientLeftUniformity_toTopologicalSpace_eq G H hneut]; infer_instance
  rw [quotientLeftUniformity_eq_induced G H, t0Space_inducedUniformSpace_iff] at ht0
  rcases ht0 A B hAB with ⟨Δ, ⟨hΔ, hlinv, hcont⟩, hne⟩; exact ⟨Δ, hΔ, hlinv, hcont, hne⟩

/-- The fiber subset `{x : G | (x : G ⧸ H) = A}` of a left coset `A : G ⧸ H`. -/
def cosetSet {G : Type*} [Group G] {H : Subgroup G} (A : G ⧸ H) : Set G :=
  {x : G | (x : G ⧸ H) = A}

/-- Every left coset fiber `cosetSet A` is nonempty. -/
theorem cosetSet_nonempty {G : Type*} [Group G] {H : Subgroup G} (A : G ⧸ H) :
    (cosetSet A).Nonempty := ⟨A.out, QuotientGroup.out_eq' A⟩

/-- For a bounded pseudometric `Δ` on `G`, `hausdorffPseudometric Δ` restricts to a pseudometric
on `G ⧸ H` via `cosetSet`. -/
theorem isPseudometric_hausdorffPseudometric_coset {G : Type*} [Group G] (H : Subgroup G)
    {Δ : G → G → ℝ} (hbd : IsBoundedPseudometric Δ) :
    IsPseudometric (fun A B : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet A) (cosetSet B)) where
  self A := hausdorffPseudometric_self hbd.1 (cosetSet_nonempty A)
  comm A B := hausdorffPseudometric_comm hbd.1 (cosetSet A) (cosetSet B)
  triangle A B C := hausdorffPseudometric_triangle hbd
    (cosetSet_nonempty A) (cosetSet_nonempty B) (cosetSet_nonempty C)

private lemma pointSet_coset_eq_setDist {G : Type*} [Group G] {H : Subgroup G}
    {Δ : G → G → ℝ} (hrinv : IsRightInvariantPseudometric Δ) {A B : G ⧸ H}
    {a : G} (ha : a ∈ cosetSet A) :
    pointSetPseudometricDist Δ a (cosetSet B) =
      setPseudometricDist Δ (cosetSet A) (cosetSet B) := by
  have haA : (a : G ⧸ H) = A := ha
  have hset : {r : ℝ | ∃ x ∈ ({a} : Set G), ∃ b ∈ cosetSet B, Δ x b = r} =
      {r : ℝ | ∃ a' ∈ cosetSet A, ∃ b ∈ cosetSet B, Δ a' b = r} := by
    ext r; refine ⟨fun ⟨x, hx, b, hb, hr⟩ ↦ ?_, fun ⟨a', ha', b, hb, hr⟩ ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at hx; subst x; exact ⟨a, ha, b, hb, hr⟩
    · have hh : a⁻¹ * a' ∈ H := QuotientGroup.eq.mp (haA.trans ha'.symm)
      have hbh : b * (a⁻¹ * a')⁻¹ ∈ cosetSet B := by
        change ((b * (a⁻¹ * a')⁻¹ : G) : G ⧸ H) = B
        exact (QuotientGroup.eq.mpr (by simpa using hh)).trans hb
      refine ⟨a, Set.mem_singleton a, b * (a⁻¹ * a')⁻¹, hbh, ?_⟩
      rw [← hr, show a' = a * (a⁻¹ * a') from (mul_inv_cancel_left a a').symm]
      simpa [mul_assoc] using hrinv.2 (a * (a⁻¹ * a')) b (a⁻¹ * a')⁻¹
  simp only [pointSetPseudometricDist, setPseudometricDist, hset]

/-- For a right-invariant pseudometric `Δ` on `G` and left cosets `A, B : G ⧸ H`, the Hausdorff
pseudometric `hausdorffPseudometric Δ (cosetSet A) (cosetSet B)` coincides with the infimum
distance `setPseudometricDist Δ (cosetSet A) (cosetSet B)`. -/
theorem hausdorffPseudometric_coset_eq_setDist {G : Type*} [Group G] {H : Subgroup G}
    {Δ : G → G → ℝ} (hrinv : IsRightInvariantPseudometric Δ) (A B : G ⧸ H) :
    hausdorffPseudometric Δ (cosetSet A) (cosetSet B) =
      setPseudometricDist Δ (cosetSet A) (cosetSet B) := by
  have hsup1 : sSup {r : ℝ | ∃ a ∈ cosetSet A, pointSetPseudometricDist Δ a (cosetSet B) = r} =
      setPseudometricDist Δ (cosetSet A) (cosetSet B) := by
    have hset : {r : ℝ | ∃ a ∈ cosetSet A, pointSetPseudometricDist Δ a (cosetSet B) = r} =
        {setPseudometricDist Δ (cosetSet A) (cosetSet B)} := by
      ext r; refine ⟨fun ⟨a, ha, hr⟩ ↦ by rw [← hr, pointSet_coset_eq_setDist hrinv ha]; rfl,
        fun hr ↦ ?_⟩
      rcases cosetSet_nonempty A with ⟨a, ha⟩
      exact ⟨a, ha, (pointSet_coset_eq_setDist hrinv ha).trans hr.symm⟩
    rw [hset, csSup_singleton]
  have hsup2 : sSup {r : ℝ | ∃ b ∈ cosetSet B, setPseudometricDist Δ (cosetSet A) {b} = r} =
      setPseudometricDist Δ (cosetSet A) (cosetSet B) := by
    have hset : {r : ℝ | ∃ b ∈ cosetSet B, setPseudometricDist Δ (cosetSet A) {b} = r} =
        {setPseudometricDist Δ (cosetSet A) (cosetSet B)} := by
      ext r; simp only [setPseudometricDist_comm hrinv.1 (cosetSet A)]
      refine ⟨fun ⟨b, hb, hr⟩ ↦ ?_, fun hr ↦ ?_⟩
      · have hpt : pointSetPseudometricDist Δ b (cosetSet A) = r := hr
        rw [← hpt, pointSet_coset_eq_setDist hrinv hb]; rfl
      · rcases cosetSet_nonempty B with ⟨b, hb⟩
        exact ⟨b, hb, (pointSet_coset_eq_setDist hrinv hb).trans hr.symm⟩
    rw [hset, csSup_singleton]
  simp only [hausdorffPseudometric, hsup1, hsup2, max_self]

/-- For a bounded continuous right-invariant pseudometric `Δ` on `G`, the restricted Hausdorff
pseudometric on `G ⧸ H` is continuous in the quotient topology. -/
theorem continuous_hausdorffPseudometric_coset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) {Δ : G → G → ℝ}
    (hbd : IsBoundedPseudometric Δ) (hrinv : IsRightInvariantPseudometric Δ)
    (hcont : Continuous (Function.uncurry Δ)) :
    Continuous (fun p : (G ⧸ H) × (G ⧸ H) ↦
      hausdorffPseudometric Δ (cosetSet p.1) (cosetSet p.2)) := by
  rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap
    QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
  let ΔH := fun A B : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet A) (cosetSet B)
  have hΔH_ps := isPseudometric_hausdorffPseudometric_coset H hbd
  let ΔG : G → G → ℝ := fun x y ↦ ΔH (QuotientGroup.mk x) (QuotientGroup.mk y)
  have hΔG_ps : IsPseudometric ΔG :=
    ⟨fun x ↦ hΔH_ps.self _, fun x y ↦ hΔH_ps.comm _ _, fun x y z ↦ hΔH_ps.triangle _ _ _⟩
  have hΔG_unif : ΔG ∈ uniformPseudometrics (rightUniformity G) := ⟨hΔG_ps, fun ε hε ↦
    Filter.mem_of_superset ((hrinv.mem_uniformPseudometrics_right hcont).2 ε hε) fun p hp ↦ by
      simp only [Set.mem_ofPred_eq, ΔG, ΔH, hausdorffPseudometric_coset_eq_setDist hrinv] at hp ⊢
      exact lt_of_le_of_lt (setPseudometricDist_le hbd.1 rfl rfl) hp⟩
  exact (@UniformContinuous.continuous (G × G) ℝ
    (@instUniformSpaceProd G G (rightUniformity G) (rightUniformity G)) inferInstance _
    (mem_uniformPseudometrics_iff.mp hΔG_unif).2)

/-- Roelcke–Dierolf [7.6]: `quotientRightUniformity G H` is projectively induced by the
restrictions of `hausdorffPseudometric Δ` to `G ⧸ H`, as `Δ` ranges over bounded
right-invariant continuous pseudometrics on `G`. -/
theorem quotientRightUniformity_eq_induced (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    quotientRightUniformity G H =
      inducedUniformSpace
        {ΔH : (G ⧸ H) → (G ⧸ H) → ℝ |
          ∃ Δ : G → G → ℝ,
            IsBoundedPseudometric Δ ∧ IsRightInvariantPseudometric Δ ∧
              Continuous (Function.uncurry Δ) ∧
              ΔH = fun A B : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet A) (cosetSet B)}
        (fun _ ⟨_, hbd, _, _, hEq⟩ ↦ hEq ▸ isPseudometric_hausdorffPseudometric_coset H hbd) := by
  let _ : UniformSpace G := rightUniformity G
  let q : G → G ⧸ H := QuotientGroup.mk
  refine le_antisymm ?_ ?_
  · rw [le_inducedUniformSpace_iff]; rintro ΔH ⟨Δ, hbd, hrinv, hcont, rfl⟩
    have hΔH_ps := isPseudometric_hausdorffPseudometric_coset H hbd
    rw [mem_uniformPseudometrics_iff_le hΔH_ps, quotientRightUniformity]
    refine (@uniformContinuous_iff_map_le G (G ⧸ H) (rightUniformity G)
      hΔH_ps.toUniformSpace q).mp ?_
    change @Filter.Tendsto (G × G) ((G ⧸ H) × (G ⧸ H)) (Prod.map q q)
      𝓤[rightUniformity G] 𝓤[hΔH_ps.toUniformSpace]
    rw [hΔH_ps.hasBasis_uniformity_toUniformSpace.tendsto_right_iff]; intro ε hε
    rw [Filter.eventually_iff]
    refine Filter.mem_of_superset ((hrinv.mem_uniformPseudometrics_right hcont).2 ε hε)
      fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, hausdorffPseudometric_coset_eq_setDist hrinv] at hp ⊢
    exact lt_of_le_of_lt (setPseudometricDist_le hbd.1 rfl rfl) hp
  · rw [UniformSpace.le_def]; intro E hE
    have hcomap : Prod.map q q ⁻¹' E ∈ 𝓤[rightUniformity G] := uniformContinuous_map hE
    rw [uniformity_eq_comap_nhds_one', Filter.mem_comap] at hcomap
    rcases hcomap with ⟨U, hU, hUsub⟩
    rcases exists_bounded_rightInvariant_continuous_pseudometric_of_nhds_one hU with
      ⟨Δ, hbd, hrinv, hcont, _, hsub⟩
    let ΔH : (G ⧸ H) → (G ⧸ H) → ℝ := fun A B ↦
      hausdorffPseudometric Δ (cosetSet A) (cosetSet B)
    have hP : ΔH ∈ {ΔH : (G ⧸ H) → (G ⧸ H) → ℝ | ∃ Δ : G → G → ℝ,
        IsBoundedPseudometric Δ ∧ IsRightInvariantPseudometric Δ ∧
          Continuous (Function.uncurry Δ) ∧
          ΔH = fun A B : G ⧸ H ↦ hausdorffPseudometric Δ (cosetSet A) (cosetSet B)} :=
      ⟨Δ, hbd, hrinv, hcont, rfl⟩
    refine Filter.mem_of_superset
      (subset_uniformPseudometrics_inducedUniformSpace hP |>.2 (1 / 2) (by norm_num))
      fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, ΔH, hausdorffPseudometric_coset_eq_setDist hrinv] at hp
    rcases cosetSet_nonempty p.1 with ⟨a₀, ha₀⟩
    rcases cosetSet_nonempty p.2 with ⟨b₀, hb₀⟩
    have hbdd_below : BddBelow {r : ℝ | ∃ a ∈ cosetSet p.1, ∃ b ∈ cosetSet p.2, Δ a b = r} :=
      ⟨0, by rintro r ⟨a, _, b, _, rfl⟩; exact hbd.1.nonneg a b⟩
    rcases (csInf_lt_iff hbdd_below ⟨Δ a₀ b₀, a₀, ha₀, b₀, hb₀, rfl⟩).mp hp with
      ⟨r, ⟨a, ha, b, hb, rfl⟩, hlt⟩
    have hqeq : (q a, q b) = p := Prod.ext ha hb
    rw [← hqeq]
    exact hUsub (hsub (show (a, b) ∈ {p : G × G | Δ p.1 p.2 < 1 / 2} from hlt))

/-- When `H` is closed in `G`, the restricted Hausdorff pseudometrics of bounded right-invariant
continuous pseudometrics on `G` separate points of `G ⧸ H`. -/
theorem pointSeparating_quotientRightHausdorff_pseudometrics (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    [hH : IsClosed (H : Set G)] {A B : G ⧸ H} (hAB : A ≠ B) :
    ∃ Δ : G → G → ℝ,
      IsBoundedPseudometric Δ ∧ IsRightInvariantPseudometric Δ ∧
        Continuous (Function.uncurry Δ) ∧
        hausdorffPseudometric Δ (cosetSet A) (cosetSet B) ≠ 0 := by
  rcases cosetSet_nonempty A with ⟨a, ha⟩; rcases cosetSet_nonempty B with ⟨b, hb⟩
  have haB : a ∉ cosetSet B := fun hmem ↦ hAB (ha.symm.trans hmem)
  have hcoset_eq : cosetSet B = (fun y : G ↦ b * y) '' (H : Set G) := by
    ext y; refine ⟨fun hy ↦ ⟨b⁻¹ * y, QuotientGroup.eq.mp (hb.trans hy.symm),
      mul_inv_cancel_left b y⟩, fun ⟨h, hh, hEq⟩ ↦ ?_⟩
    rw [← hEq]; change ((b * h : G) : G ⧸ H) = B
    exact (QuotientGroup.eq.mpr (by simpa using hh)).trans hb
  have hclosed_B : IsClosed (cosetSet B) := by
    rw [hcoset_eq]; exact (Homeomorph.mulLeft b).isClosed_image.mpr hH
  let U : Set G := {z : G | z * a ∉ cosetSet B}
  have hU_nhds : U ∈ 𝓝 (1 : G) :=
    ((continuous_id.mul continuous_const).isOpen_preimage _ hclosed_B.isOpen_compl).mem_nhds
      (by simpa [U] using haB)
  rcases exists_bounded_rightInvariant_continuous_pseudometric_of_nhds_one hU_nhds with
    ⟨Δ, hbd, hrinv, hcont, _, hsub⟩
  refine ⟨Δ, hbd, hrinv, hcont, ?_⟩
  rw [hausdorffPseudometric_coset_eq_setDist hrinv]
  have hge : (1 / 2 : ℝ) ≤ setPseudometricDist Δ (cosetSet A) (cosetSet B) := by
    refine le_csInf ⟨Δ a b, a, ha, b, hb, rfl⟩ ?_
    rintro r ⟨x, hx, y, hy, rfl⟩
    by_contra hlt; push Not at hlt
    have hmem : (x, y) ∈ {p : G × G | p.2 * p.1⁻¹ ∈ U} :=
      hsub (show (x, y) ∈ {p : G × G | Δ p.1 p.2 < 1 / 2} from hlt)
    simp only [U, Set.mem_ofPred_eq] at hmem
    have hxa : a⁻¹ * x ∈ H := QuotientGroup.eq.mp (ha.trans hx.symm)
    have hy_eq : ((y * x⁻¹ * a : G) : G ⧸ H) = B := by
      rw [show y * x⁻¹ * a = y * (a⁻¹ * x)⁻¹ by simp [mul_inv_rev, mul_assoc]]
      exact (QuotientGroup.eq.mpr (by simpa using hxa)).trans hy
    exact hmem hy_eq
  linarith

end QuotientUniformities

end Papers.arxiv_2207_01956
