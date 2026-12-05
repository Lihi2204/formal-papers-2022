module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.Defs

/-!
# Concrete $AG_2$ Root Configuration, Symmetry Orbits, and $(A, B)$ Coordinates

This module constructs, under standard Lean axioms, the concrete two-dimensional configuration
$AG_2$ in `Fin 2 → ℂ` as a `RootConfig 2`, proves its inner-product table, linear relations,
cardinalities, lattice containment, non-crystallographic property, $G_2$ reflection orbits and
invariance, the quasi-invariant ring $\mathcal{R}^a_{AG_2}$, coupling constants, and the $(A, B)$
coordinate change.

## Main declarations

* `sqrt3C`, `ag2Alpha`, `ag2Beta`: basis vectors $\alpha_1, \alpha_2, \alpha_3$ and
  $\beta_1, \beta_2, \beta_3$ in `ℂ²` scaled by `ω : ℂ`.
* `g2LongPosRoots`, `g2ShortPosRoots`, `g2PosRoots`, `a2PosRoots`, `ag2PosRoots`, `g2LongRoots`,
  `g2ShortRoots`, `g2Roots`, `ag2Roots`, `twoG2Shifts`, `twoAG2Shifts`: root and shift finsets.
* `mem_lattice_of_mem_ag2Roots`, `noncrystallographic_ag2Beta_pair`:
  containment in $\mathbb{Z}\beta_1 \oplus \mathbb{Z}\alpha_2$ and non-crystallographic pairing.
* `exists_foldr_orthoReflect_ag2Alpha_zero`, `exists_foldr_orthoReflect_ag2Beta_zero`:
  $G_2$ orbit generation from $\alpha_1, \beta_1$ by reflections in $\{\alpha_2, \beta_1\}$.
* `ag2Mult`, `ag2Config`, `ag2QuasiInvariantSubring`, `ag2QuasiInvariantSubring_eq`:
  concrete `RootConfig 2` for $AG_2$, degree sum `12 * m + 3`, axiom shifts, coupling constants,
  and quasi-invariant ring coincidence.
* `abCoordAlgEquiv`: `ℂ`-algebra automorphism of `MvPolynomial (Fin 2) ℂ` sending
  `X 0 ↦ ⟨α₁, z⟩` and `X 1 ↦ ⟨β₁, z⟩`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):

* Section 1, lines 134–164: `sqrt3C`, `ag2Alpha`, `ag2Beta`, root sets,
  inner products, linear relations, cardinalities, `mem_lattice_of_mem_ag2Roots`,
  `noncrystallographic_ag2Beta_pair`.
* Section 2, line 202: `ag2Mult`, `ag2Config`.
* Section 4, lines 779–812:
  `ag2QuasiInvariantSubring`, `ag2QuasiInvariantSubring_eq`, and `(A, B)` coordinate expansions.
* Section 6, lines 1057–1062: `ag2Config_couplingConst_two_smul_ag2Beta`,
  `ag2Config_couplingConst_ag2Beta`, `ag2Config_couplingConst_ag2Alpha`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_03677

/-! ### 1. Concrete $AG_2$ Vectors and Root Finsets -/

section ConcreteVectors

/-- Complex square root of `3`, `((Real.sqrt 3 : ℝ) : ℂ)`. -/
noncomputable def sqrt3C : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)

/-- Definitional expansion of `sqrt3C`. -/
theorem sqrt3C_def : sqrt3C = ((Real.sqrt 3 : ℝ) : ℂ) := rfl

@[simp] theorem sq_sqrt3C : sqrt3C ^ 2 = 3 := by
  rw [sqrt3C_def, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

@[simp] theorem mul_self_sqrt3C : sqrt3C * sqrt3C = 3 := by simpa [sq] using sq_sqrt3C

/-- `sqrt3C` is non-zero in `ℂ`. -/
theorem sqrt3C_ne_zero : sqrt3C ≠ 0 := by
  intro h; have hsq := congrArg (· ^ 2) h; rw [sq_sqrt3C] at hsq; norm_num at hsq

/-- Long positive $G_2$ roots $\alpha_1, \alpha_2, \alpha_3$ (`i = 0, 1, 2`) scaled by `ω : ℂ`. -/
noncomputable def ag2Alpha (ω : ℂ) (i : Fin 3) : Fin 2 → ℂ :=
  match i with
  | 0 => ![0, ω * sqrt3C]
  | 1 => ![-(3 / 2 : ℂ) * ω, (sqrt3C / 2) * ω]
  | 2 => ![(3 / 2 : ℂ) * ω, (sqrt3C / 2) * ω]

theorem ag2Alpha_def (ω : ℂ) (i : Fin 3) :
    ag2Alpha ω i = match i with
      | 0 => ![0, ω * sqrt3C]
      | 1 => ![-(3 / 2 : ℂ) * ω, (sqrt3C / 2) * ω]
      | 2 => ![(3 / 2 : ℂ) * ω, (sqrt3C / 2) * ω] := rfl

@[simp] theorem ag2Alpha_zero_zero (ω : ℂ) : ag2Alpha ω 0 0 = 0 := rfl
@[simp] theorem ag2Alpha_zero_one (ω : ℂ) : ag2Alpha ω 0 1 = ω * sqrt3C := rfl
@[simp] theorem ag2Alpha_one_zero (ω : ℂ) : ag2Alpha ω 1 0 = -(3 / 2 : ℂ) * ω := rfl
@[simp] theorem ag2Alpha_one_one (ω : ℂ) : ag2Alpha ω 1 1 = (sqrt3C / 2) * ω := rfl
@[simp] theorem ag2Alpha_two_zero (ω : ℂ) : ag2Alpha ω 2 0 = (3 / 2 : ℂ) * ω := rfl
@[simp] theorem ag2Alpha_two_one (ω : ℂ) : ag2Alpha ω 2 1 = (sqrt3C / 2) * ω := rfl

/-- Scaling homogeneity of `ag2Alpha`. -/
theorem ag2Alpha_smul (c ω : ℂ) (i : Fin 3) : ag2Alpha (c * ω) i = c • ag2Alpha ω i := by
  ext k; fin_cases i <;> fin_cases k <;> simp <;> ring

/-- Short positive $G_2$ roots $\beta_1, \beta_2, \beta_3$ (`i = 0, 1, 2`) scaled by `ω : ℂ`. -/
noncomputable def ag2Beta (ω : ℂ) (i : Fin 3) : Fin 2 → ℂ :=
  match i with
  | 0 => ![ω, 0]
  | 1 => ![(1 / 2 : ℂ) * ω, (sqrt3C / 2) * ω]
  | 2 => ![-(1 / 2 : ℂ) * ω, (sqrt3C / 2) * ω]

theorem ag2Beta_def (ω : ℂ) (i : Fin 3) :
    ag2Beta ω i = match i with
      | 0 => ![ω, 0]
      | 1 => ![(1 / 2 : ℂ) * ω, (sqrt3C / 2) * ω]
      | 2 => ![-(1 / 2 : ℂ) * ω, (sqrt3C / 2) * ω] := rfl

@[simp] theorem ag2Beta_zero_zero (ω : ℂ) : ag2Beta ω 0 0 = ω := rfl
@[simp] theorem ag2Beta_zero_one (ω : ℂ) : ag2Beta ω 0 1 = 0 := rfl
@[simp] theorem ag2Beta_one_zero (ω : ℂ) : ag2Beta ω 1 0 = (1 / 2 : ℂ) * ω := rfl
@[simp] theorem ag2Beta_one_one (ω : ℂ) : ag2Beta ω 1 1 = (sqrt3C / 2) * ω := rfl
@[simp] theorem ag2Beta_two_zero (ω : ℂ) : ag2Beta ω 2 0 = -(1 / 2 : ℂ) * ω := rfl
@[simp] theorem ag2Beta_two_one (ω : ℂ) : ag2Beta ω 2 1 = (sqrt3C / 2) * ω := rfl

/-- Scaling homogeneity of `ag2Beta`. -/
theorem ag2Beta_smul (c ω : ℂ) (i : Fin 3) : ag2Beta (c * ω) i = c • ag2Beta ω i := by
  ext k; fin_cases i <;> fin_cases k <;> simp <;> ring

/-- Long positive roots $\{\alpha_1, \alpha_2, \alpha_3\}$ of $G_2$. -/
noncomputable def g2LongPosRoots (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact Finset.univ.image (ag2Alpha ω)
/-- Short positive roots $\{\beta_1, \beta_2, \beta_3\}$ of $G_2$. -/
noncomputable def g2ShortPosRoots (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact Finset.univ.image (ag2Beta ω)
/-- Positive roots $G_{2,+} = \{\alpha_i, \beta_i : i = 1, 2, 3\}$. -/
noncomputable def g2PosRoots (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact g2LongPosRoots ω ∪ g2ShortPosRoots ω
/-- Positive roots $A_{2,+} = \{2\beta_1, 2\beta_2, 2\beta_3\}$. -/
noncomputable def a2PosRoots (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact Finset.univ.image fun i ↦ (2 : ℂ) • ag2Beta ω i
/-- Positive half $AG_{2,+} = G_{2,+} \cup A_{2,+}$. -/
noncomputable def ag2PosRoots (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact g2PosRoots ω ∪ a2PosRoots ω
/-- Full long root orbit $W\alpha_1 = \{\pm\alpha_1, \pm\alpha_2, \pm\alpha_3\}$. -/
noncomputable def g2LongRoots (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact g2LongPosRoots ω ∪ (g2LongPosRoots ω).image Neg.neg
/-- Full short root orbit $W\beta_1 = \{\pm\beta_1, \pm\beta_2, \pm\beta_3\}$. -/
noncomputable def g2ShortRoots (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact g2ShortPosRoots ω ∪ (g2ShortPosRoots ω).image Neg.neg
/-- Full root system $G_2 = W\alpha_1 \cup W\beta_1$. -/
noncomputable def g2Roots (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact g2LongRoots ω ∪ g2ShortRoots ω
/-- Full vector configuration $AG_2 = AG_{2,+} \cup (-AG_{2,+})$. -/
noncomputable def ag2Roots (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact ag2PosRoots ω ∪ (ag2PosRoots ω).image Neg.neg
/-- Difference operator shift set $2G_2 = \{2v : v \in G_2\}$. -/
noncomputable def twoG2Shifts (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact (g2Roots ω).image fun v ↦ (2 : ℂ) • v
/-- Difference operator shift set $2AG_2 = \{2v : v \in AG_2\}$. -/
noncomputable def twoAG2Shifts (ω : ℂ) : Finset (Fin 2 → ℂ) := by
  classical exact (ag2Roots ω).image fun v ↦ (2 : ℂ) • v

theorem g2LongPosRoots_def (ω : ℂ) :
    g2LongPosRoots ω = by classical exact Finset.univ.image (ag2Alpha ω) := rfl
theorem g2ShortPosRoots_def (ω : ℂ) :
    g2ShortPosRoots ω = by classical exact Finset.univ.image (ag2Beta ω) := rfl
theorem g2PosRoots_def (ω : ℂ) :
    g2PosRoots ω = by classical exact g2LongPosRoots ω ∪ g2ShortPosRoots ω := rfl
theorem a2PosRoots_def (ω : ℂ) :
    a2PosRoots ω = by classical exact Finset.univ.image fun i ↦ (2 : ℂ) • ag2Beta ω i := rfl
theorem ag2PosRoots_def (ω : ℂ) :
    ag2PosRoots ω = by classical exact g2PosRoots ω ∪ a2PosRoots ω := rfl
theorem g2LongRoots_def (ω : ℂ) :
    g2LongRoots ω = by classical exact g2LongPosRoots ω ∪ (g2LongPosRoots ω).image Neg.neg := rfl
theorem g2ShortRoots_def (ω : ℂ) :
    g2ShortRoots ω = by
      classical exact g2ShortPosRoots ω ∪ (g2ShortPosRoots ω).image Neg.neg := rfl
theorem g2Roots_def (ω : ℂ) :
    g2Roots ω = by classical exact g2LongRoots ω ∪ g2ShortRoots ω := rfl
theorem ag2Roots_def (ω : ℂ) :
    ag2Roots ω = by classical exact ag2PosRoots ω ∪ (ag2PosRoots ω).image Neg.neg := rfl
theorem twoG2Shifts_def (ω : ℂ) :
    twoG2Shifts ω = by classical exact (g2Roots ω).image fun v ↦ (2 : ℂ) • v := rfl
theorem twoAG2Shifts_def (ω : ℂ) :
    twoAG2Shifts ω = by classical exact (ag2Roots ω).image fun v ↦ (2 : ℂ) • v := rfl

@[simp] theorem mem_g2LongPosRoots {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ g2LongPosRoots ω ↔ ∃ i : Fin 3, ag2Alpha ω i = v := by
  classical change v ∈ Finset.univ.image (ag2Alpha ω) ↔ _; simp
@[simp] theorem mem_g2ShortPosRoots {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ g2ShortPosRoots ω ↔ ∃ i : Fin 3, ag2Beta ω i = v := by
  classical change v ∈ Finset.univ.image (ag2Beta ω) ↔ _; simp
@[simp] theorem mem_g2PosRoots {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ g2PosRoots ω ↔ v ∈ g2LongPosRoots ω ∨ v ∈ g2ShortPosRoots ω := by
  classical rw [g2PosRoots, Finset.mem_union]
@[simp] theorem mem_a2PosRoots {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ a2PosRoots ω ↔ ∃ i : Fin 3, (2 : ℂ) • ag2Beta ω i = v := by
  classical change v ∈ Finset.univ.image (fun i ↦ (2 : ℂ) • ag2Beta ω i) ↔ _; simp
@[simp] theorem mem_ag2PosRoots {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ ag2PosRoots ω ↔ v ∈ g2PosRoots ω ∨ v ∈ a2PosRoots ω := by
  classical rw [ag2PosRoots, Finset.mem_union]
@[simp] theorem mem_g2LongRoots {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ g2LongRoots ω ↔ ∃ i : Fin 3, v = ag2Alpha ω i ∨ v = -ag2Alpha ω i := by
  classical
  rw [g2LongRoots, Finset.mem_union, Finset.mem_image]; simp only [mem_g2LongPosRoots]
  refine ⟨by rintro (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩) <;> exact ⟨i, by tauto⟩, ?_⟩
  rintro ⟨i, rfl | rfl⟩; · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨ag2Alpha ω i, ⟨i, rfl⟩, rfl⟩
@[simp] theorem mem_g2ShortRoots {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ g2ShortRoots ω ↔ ∃ i : Fin 3, v = ag2Beta ω i ∨ v = -ag2Beta ω i := by
  classical
  rw [g2ShortRoots, Finset.mem_union, Finset.mem_image]; simp only [mem_g2ShortPosRoots]
  refine ⟨by rintro (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩) <;> exact ⟨i, by tauto⟩, ?_⟩
  rintro ⟨i, rfl | rfl⟩; · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨ag2Beta ω i, ⟨i, rfl⟩, rfl⟩
@[simp] theorem mem_g2Roots {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ g2Roots ω ↔ v ∈ g2LongRoots ω ∨ v ∈ g2ShortRoots ω := by
  classical rw [g2Roots, Finset.mem_union]
@[simp] theorem mem_ag2Roots {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ ag2Roots ω ↔ v ∈ ag2PosRoots ω ∨ ∃ u ∈ ag2PosRoots ω, -u = v := by
  classical rw [ag2Roots, Finset.mem_union, Finset.mem_image]
@[simp] theorem mem_twoG2Shifts {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ twoG2Shifts ω ↔ ∃ u ∈ g2Roots ω, (2 : ℂ) • u = v := by
  classical rw [twoG2Shifts, Finset.mem_image]
@[simp] theorem mem_twoAG2Shifts {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ twoAG2Shifts ω ↔ ∃ u ∈ ag2Roots ω, (2 : ℂ) • u = v := by
  classical rw [twoAG2Shifts, Finset.mem_image]

end ConcreteVectors

/-! ### 2. Inner Products, Linear Relations, Cardinalities, and Lattice Containment -/

section InnerProductsAndRelations

private lemma bilinPair_finTwo (u v : Fin 2 → ℂ) : bilinPair u v = u 0 * v 0 + u 1 * v 1 := by
  rw [bilinPair_def, Fin.sum_univ_two]

@[simp] theorem bilinPair_ag2Alpha_self (ω : ℂ) (i : Fin 3) :
    bilinPair (ag2Alpha ω i) (ag2Alpha ω i) = 3 * ω ^ 2 := by
  rw [bilinPair_finTwo]; fin_cases i <;> simp <;> ring_nf <;> simp <;> ring

@[simp] theorem bilinPair_ag2Beta_self (ω : ℂ) (i : Fin 3) :
    bilinPair (ag2Beta ω i) (ag2Beta ω i) = ω ^ 2 := by
  rw [bilinPair_finTwo]; fin_cases i
  · simp; ring
  · simp; ring_nf; simp; ring
  · simp; ring_nf; simp; ring

@[simp] theorem bilinPair_ag2Alpha_ag2Beta_same (ω : ℂ) (i : Fin 3) :
    bilinPair (ag2Alpha ω i) (ag2Beta ω i) = 0 := by
  rw [bilinPair_finTwo]; fin_cases i
  · simp
  · simp; ring_nf; simp; ring
  · simp; ring_nf; simp; ring

@[simp] theorem bilinPair_ag2Beta_ag2Alpha_same (ω : ℂ) (i : Fin 3) :
    bilinPair (ag2Beta ω i) (ag2Alpha ω i) = 0 := by
  rw [bilinPair_comm, bilinPair_ag2Alpha_ag2Beta_same]

/-- Non-isotropy of $\alpha_i$ when `ω ≠ 0`. -/
theorem bilinPair_ag2Alpha_self_ne_zero {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) :
    bilinPair (ag2Alpha ω i) (ag2Alpha ω i) ≠ 0 := by
  rw [bilinPair_ag2Alpha_self]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)

/-- Non-isotropy of $\beta_i$ when `ω ≠ 0`. -/
theorem bilinPair_ag2Beta_self_ne_zero {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) :
    bilinPair (ag2Beta ω i) (ag2Beta ω i) ≠ 0 := by
  rw [bilinPair_ag2Beta_self]; exact pow_ne_zero 2 hω

/-- Squared length ratio
$\langle \alpha_i, \alpha_i \rangle / \langle \beta_i, \beta_i \rangle = 3$. -/
theorem bilinPair_ag2Alpha_div_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (i : Fin 3) :
    bilinPair (ag2Alpha ω i) (ag2Alpha ω i) / bilinPair (ag2Beta ω i) (ag2Beta ω i) = 3 := by
  rw [bilinPair_ag2Alpha_self, bilinPair_ag2Beta_self, mul_div_cancel_right₀ _ (pow_ne_zero 2 hω)]

theorem bilinPair_ag2Alpha_zero_one (ω : ℂ) :
    bilinPair (ag2Alpha ω 0) (ag2Alpha ω 1) = (3 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring_nf; simp; ring
theorem bilinPair_ag2Alpha_zero_two (ω : ℂ) :
    bilinPair (ag2Alpha ω 0) (ag2Alpha ω 2) = (3 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring_nf; simp; ring
theorem bilinPair_ag2Alpha_one_two (ω : ℂ) :
    bilinPair (ag2Alpha ω 1) (ag2Alpha ω 2) = -(3 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring_nf; simp; ring
theorem bilinPair_ag2Beta_zero_one (ω : ℂ) :
    bilinPair (ag2Beta ω 0) (ag2Beta ω 1) = (1 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring
theorem bilinPair_ag2Beta_zero_two (ω : ℂ) :
    bilinPair (ag2Beta ω 0) (ag2Beta ω 2) = -(1 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring
theorem bilinPair_ag2Beta_one_two (ω : ℂ) :
    bilinPair (ag2Beta ω 1) (ag2Beta ω 2) = (1 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring_nf; simp; ring
theorem bilinPair_ag2Alpha_zero_ag2Beta_one (ω : ℂ) :
    bilinPair (ag2Alpha ω 0) (ag2Beta ω 1) = (3 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring_nf; simp; ring
theorem bilinPair_ag2Alpha_zero_ag2Beta_two (ω : ℂ) :
    bilinPair (ag2Alpha ω 0) (ag2Beta ω 2) = (3 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring_nf; simp; ring
theorem bilinPair_ag2Alpha_one_ag2Beta_zero (ω : ℂ) :
    bilinPair (ag2Alpha ω 1) (ag2Beta ω 0) = -(3 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring
theorem bilinPair_ag2Alpha_one_ag2Beta_two (ω : ℂ) :
    bilinPair (ag2Alpha ω 1) (ag2Beta ω 2) = (3 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring_nf; simp; ring
theorem bilinPair_ag2Alpha_two_ag2Beta_zero (ω : ℂ) :
    bilinPair (ag2Alpha ω 2) (ag2Beta ω 0) = (3 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring
theorem bilinPair_ag2Alpha_two_ag2Beta_one (ω : ℂ) :
    bilinPair (ag2Alpha ω 2) (ag2Beta ω 1) = (3 / 2 : ℂ) * ω ^ 2 := by
  rw [bilinPair_finTwo]; simp; ring_nf; simp; ring

theorem ag2Beta_zero_add_two (ω : ℂ) : ag2Beta ω 0 + ag2Beta ω 2 = ag2Beta ω 1 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Alpha_one_add_two (ω : ℂ) : ag2Alpha ω 1 + ag2Alpha ω 2 = ag2Alpha ω 0 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Beta_zero_eq_two_smul_one_sub (ω : ℂ) :
    ag2Beta ω 0 = (2 : ℂ) • ag2Beta ω 1 - ag2Alpha ω 0 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Beta_zero_eq_sub_two_smul_two (ω : ℂ) :
    ag2Beta ω 0 = ag2Alpha ω 0 - (2 : ℂ) • ag2Beta ω 2 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Beta_zero_eq_alpha_two_sub_beta_one (ω : ℂ) :
    ag2Beta ω 0 = ag2Alpha ω 2 - ag2Beta ω 1 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Beta_zero_eq_beta_two_sub_alpha_one (ω : ℂ) :
    ag2Beta ω 0 = ag2Beta ω 2 - ag2Alpha ω 1 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Alpha_zero_eq_three_halves_one (ω : ℂ) :
    ag2Alpha ω 0 = (3 / 2 : ℂ) • ag2Beta ω 1 + (1 / 2 : ℂ) • ag2Alpha ω 1 := by
  ext k; fin_cases k <;> simp <;> ring
theorem ag2Alpha_zero_eq_three_halves_two (ω : ℂ) :
    ag2Alpha ω 0 = (3 / 2 : ℂ) • ag2Beta ω 2 + (1 / 2 : ℂ) • ag2Alpha ω 2 := by
  ext k; fin_cases k <;> simp <;> ring
theorem ag2Beta_zero_eq_half_one (ω : ℂ) :
    ag2Beta ω 0 = (1 / 2 : ℂ) • ag2Beta ω 1 - (1 / 2 : ℂ) • ag2Alpha ω 1 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Beta_zero_eq_neg_half_two (ω : ℂ) :
    ag2Beta ω 0 = -(1 / 2 : ℂ) • ag2Beta ω 2 + (1 / 2 : ℂ) • ag2Alpha ω 2 := by
  ext k; fin_cases k <;> simp; ring

private noncomputable def sepVec : Fin 2 → ℂ := ![1, 2 * sqrt3C]

private lemma bilinPair_ag2PosRoots_sepVec {ω : ℂ} {v : Fin 2 → ℂ} (hv : v ∈ ag2PosRoots ω) :
    ∃ q : ℚ, 0 < q ∧ bilinPair v sepVec = (q : ℂ) * ω := by
  simp only [mem_ag2PosRoots, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots,
    mem_a2PosRoots] at hv
  rcases hv with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> fin_cases i
  · exact ⟨6, by norm_num, by rw [bilinPair_finTwo]; simp [sepVec]; ring_nf; simp; ring⟩
  · exact ⟨3 / 2, by norm_num, by rw [bilinPair_finTwo]; simp [sepVec]; ring_nf; simp; ring⟩
  · exact ⟨9 / 2, by norm_num, by rw [bilinPair_finTwo]; simp [sepVec]; ring_nf; simp; ring⟩
  · exact ⟨1, by norm_num, by rw [bilinPair_finTwo]; simp [sepVec]⟩
  · exact ⟨7 / 2, by norm_num, by rw [bilinPair_finTwo]; simp [sepVec]; ring_nf; simp; ring⟩
  · exact ⟨5 / 2, by norm_num, by rw [bilinPair_finTwo]; simp [sepVec]; ring_nf; simp; ring⟩
  · exact ⟨2, by norm_num, by rw [bilinPair_finTwo]; simp [sepVec]⟩
  · exact ⟨7, by norm_num, by rw [bilinPair_finTwo]; simp [sepVec]; ring_nf; simp; ring⟩
  · exact ⟨5, by norm_num, by rw [bilinPair_finTwo]; simp [sepVec]; ring_nf; simp; ring⟩

/-- Disjointness of `ag2PosRoots ω` and its negation when `ω ≠ 0`. -/
theorem disjoint_ag2PosRoots_neg {ω : ℂ} (hω : ω ≠ 0) :
    Disjoint (ag2PosRoots ω) ((ag2PosRoots ω).image Neg.neg) := by
  classical
  rw [Finset.disjoint_left]; intro v hv hneg
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hneg
  obtain ⟨q₁, hq₁, h₁⟩ := bilinPair_ag2PosRoots_sepVec hv
  obtain ⟨q₂, hq₂, h₂⟩ := bilinPair_ag2PosRoots_sepVec hu
  have hsum : ((q₁ + q₂ : ℚ) : ℂ) * ω = 0 := by
    push_cast; rw [add_mul, ← h₁, ← h₂, bilinPair_neg_left, neg_add_cancel]
  rcases mul_eq_zero.mp hsum with hq | h0
  · have hq0 : q₁ + q₂ = 0 := Rat.cast_injective (α := ℂ) (by simpa using hq); linarith
  · exact hω h0

/-- Injectivity of `ag2Alpha ω` for `ω ≠ 0`. -/
theorem ag2Alpha_injective {ω : ℂ} (hω : ω ≠ 0) : Function.Injective (ag2Alpha ω) := by
  intro i j hij; have h0 := congrFun hij 0
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ag2Alpha_zero_zero, ag2Alpha_one_zero, ag2Alpha_two_zero] at h0 <;>
    first | rfl | exact absurd (by first
      | linear_combination (2 / 3 : ℂ) * h0 | linear_combination -(2 / 3 : ℂ) * h0
      | linear_combination h0 / 3 | linear_combination -h0 / 3) hω

/-- Injectivity of `ag2Beta ω` for `ω ≠ 0`. -/
theorem ag2Beta_injective {ω : ℂ} (hω : ω ≠ 0) : Function.Injective (ag2Beta ω) := by
  intro i j hij; have h0 := congrFun hij 0
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ag2Beta_zero_zero, ag2Beta_one_zero, ag2Beta_two_zero] at h0 <;>
    first | rfl | exact absurd (by first
      | linear_combination 2 * h0 | linear_combination -2 * h0
      | linear_combination (2 / 3 : ℂ) * h0 | linear_combination -(2 / 3 : ℂ) * h0
      | linear_combination h0 | linear_combination -h0) hω

theorem bilinPair_self_of_mem_g2LongRoots {ω : ℂ} {v : Fin 2 → ℂ} (hv : v ∈ g2LongRoots ω) :
    bilinPair v v = 3 * ω ^ 2 := by
  rw [mem_g2LongRoots] at hv; rcases hv with ⟨i, rfl | rfl⟩ <;> simp
theorem bilinPair_self_of_mem_g2ShortRoots {ω : ℂ} {v : Fin 2 → ℂ} (hv : v ∈ g2ShortRoots ω) :
    bilinPair v v = ω ^ 2 := by
  rw [mem_g2ShortRoots] at hv; rcases hv with ⟨i, rfl | rfl⟩ <;> simp
theorem bilinPair_self_of_mem_a2Roots {ω : ℂ} {v : Fin 2 → ℂ}
    (hv : v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg) :
    bilinPair v v = 4 * ω ^ 2 := by
  classical rw [Finset.mem_union, Finset.mem_image] at hv
  rcases hv with h | ⟨_, hu, rfl⟩
  · obtain ⟨i, rfl⟩ := mem_a2PosRoots.mp h
    simp only [bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Beta_self]; ring
  · obtain ⟨i, rfl⟩ := mem_a2PosRoots.mp hu
    simp only [bilinPair_neg_left, bilinPair_neg_right, bilinPair_smul_left, bilinPair_smul_right,
      bilinPair_ag2Beta_self]; ring

theorem disjoint_g2LongRoots_g2ShortRoots {ω : ℂ} (hω : ω ≠ 0) :
    Disjoint (g2LongRoots ω) (g2ShortRoots ω) := by
  rw [Finset.disjoint_left]; intro v hvL hvS
  exact pow_ne_zero 2 hω (by
    linear_combination (bilinPair_self_of_mem_g2ShortRoots hvS -
      bilinPair_self_of_mem_g2LongRoots hvL) / 2)

theorem disjoint_g2Roots_a2Roots {ω : ℂ} (hω : ω ≠ 0) :
    Disjoint (g2Roots ω) (a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg) := by
  rw [Finset.disjoint_left]; intro v hvG hvA
  have hA := bilinPair_self_of_mem_a2Roots hvA
  rcases mem_g2Roots.mp hvG with hvL | hvS
  · exact pow_ne_zero 2 hω (by linear_combination bilinPair_self_of_mem_g2LongRoots hvL - hA)
  · exact pow_ne_zero 2 hω (by
      linear_combination (bilinPair_self_of_mem_g2ShortRoots hvS - hA) / 3)

theorem card_g2LongPosRoots {ω : ℂ} (hω : ω ≠ 0) : (g2LongPosRoots ω).card = 3 := by
  classical rw [g2LongPosRoots_def, Finset.card_image_of_injective _ (ag2Alpha_injective hω),
    Finset.card_fin]
theorem card_g2ShortPosRoots {ω : ℂ} (hω : ω ≠ 0) : (g2ShortPosRoots ω).card = 3 := by
  classical rw [g2ShortPosRoots_def, Finset.card_image_of_injective _ (ag2Beta_injective hω),
    Finset.card_fin]
theorem card_a2PosRoots {ω : ℂ} (hω : ω ≠ 0) : (a2PosRoots ω).card = 3 := by
  classical rw [a2PosRoots_def, Finset.card_image_of_injective]; · simp
  · exact fun _ _ hij ↦
      ag2Beta_injective hω (smul_right_injective (Fin 2 → ℂ) (by norm_num : (2 : ℂ) ≠ 0) hij)
theorem card_g2PosRoots {ω : ℂ} (hω : ω ≠ 0) : (g2PosRoots ω).card = 6 := by
  classical rw [g2PosRoots_def, Finset.card_union_of_disjoint
      ((disjoint_g2LongRoots_g2ShortRoots hω).mono
        (by rw [g2LongRoots_def]; exact Finset.subset_union_left)
        (by rw [g2ShortRoots_def]; exact Finset.subset_union_left)),
    card_g2LongPosRoots hω, card_g2ShortPosRoots hω]
theorem card_ag2PosRoots {ω : ℂ} (hω : ω ≠ 0) : (ag2PosRoots ω).card = 9 := by
  classical
  have hsub : g2PosRoots ω ⊆ g2Roots ω := by
    rw [g2Roots_def]
    exact Finset.union_subset_union (by rw [g2LongRoots_def]; exact Finset.subset_union_left)
      (by rw [g2ShortRoots_def]; exact Finset.subset_union_left)
  rw [ag2PosRoots_def, Finset.card_union_of_disjoint
      ((disjoint_g2Roots_a2Roots hω).mono hsub Finset.subset_union_left),
    card_g2PosRoots hω, card_a2PosRoots hω]
theorem card_g2LongRoots {ω : ℂ} (hω : ω ≠ 0) : (g2LongRoots ω).card = 6 := by
  classical
  have hsub : g2LongPosRoots ω ⊆ ag2PosRoots ω := by
    rw [ag2PosRoots_def, g2PosRoots_def]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  rw [g2LongRoots_def, Finset.card_union_of_disjoint
      ((disjoint_ag2PosRoots_neg hω).mono hsub (Finset.image_subset_image hsub)),
    Finset.card_image_of_injective _ neg_injective, card_g2LongPosRoots hω]
theorem card_g2ShortRoots {ω : ℂ} (hω : ω ≠ 0) : (g2ShortRoots ω).card = 6 := by
  classical
  have hsub : g2ShortPosRoots ω ⊆ ag2PosRoots ω := by
    rw [ag2PosRoots_def, g2PosRoots_def]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  rw [g2ShortRoots_def, Finset.card_union_of_disjoint
      ((disjoint_ag2PosRoots_neg hω).mono hsub (Finset.image_subset_image hsub)),
    Finset.card_image_of_injective _ neg_injective, card_g2ShortPosRoots hω]
theorem card_g2Roots {ω : ℂ} (hω : ω ≠ 0) : (g2Roots ω).card = 12 := by
  classical rw [g2Roots_def, Finset.card_union_of_disjoint (disjoint_g2LongRoots_g2ShortRoots hω),
    card_g2LongRoots hω, card_g2ShortRoots hω]
theorem card_ag2Roots {ω : ℂ} (hω : ω ≠ 0) : (ag2Roots ω).card = 18 := by
  classical rw [ag2Roots_def, Finset.card_union_of_disjoint (disjoint_ag2PosRoots_neg hω),
    Finset.card_image_of_injective _ neg_injective, card_ag2PosRoots hω]
theorem card_twoG2Shifts {ω : ℂ} (hω : ω ≠ 0) : (twoG2Shifts ω).card = 12 := by
  classical rw [twoG2Shifts_def,
    Finset.card_image_of_injective _ (smul_right_injective (Fin 2 → ℂ) (by norm_num : (2 : ℂ) ≠ 0)),
    card_g2Roots hω]
theorem card_twoAG2Shifts {ω : ℂ} (hω : ω ≠ 0) : (twoAG2Shifts ω).card = 18 := by
  classical rw [twoAG2Shifts_def,
    Finset.card_image_of_injective _ (smul_right_injective (Fin 2 → ℂ) (by norm_num : (2 : ℂ) ≠ 0)),
    card_ag2Roots hω]

/-- Every vector in $AG_2$ lies in the lattice $\mathbb{Z}\beta_1 \oplus \mathbb{Z}\alpha_2$. -/
theorem mem_lattice_of_mem_ag2Roots {ω : ℂ} {v : Fin 2 → ℂ} (hv : v ∈ ag2Roots ω) :
    ∃ a b : ℤ, v = (a : ℂ) • ag2Beta ω 0 + (b : ℂ) • ag2Alpha ω 1 := by
  have hpos : ∀ u ∈ ag2PosRoots ω,
      ∃ a b : ℤ, u = (a : ℂ) • ag2Beta ω 0 + (b : ℂ) • ag2Alpha ω 1 := by
    intro u hu
    simp only [mem_ag2PosRoots, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots,
      mem_a2PosRoots] at hu
    rcases hu with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;> fin_cases i
    · exact ⟨3, 2, by ext k; fin_cases k <;> simp <;> ring⟩
    · exact ⟨0, 1, by ext k; fin_cases k <;> simp⟩
    · exact ⟨3, 1, by ext k; fin_cases k <;> simp; ring⟩
    · exact ⟨1, 0, by ext k; fin_cases k <;> simp⟩
    · exact ⟨2, 1, by ext k; fin_cases k <;> simp; ring⟩
    · exact ⟨1, 1, by ext k; fin_cases k <;> simp; ring⟩
    · exact ⟨2, 0, by ext k; fin_cases k <;> simp⟩
    · exact ⟨4, 2, by ext k; fin_cases k <;> simp; ring⟩
    · exact ⟨2, 2, by ext k; fin_cases k <;> simp; ring⟩
  rcases mem_ag2Roots.mp hv with hp | ⟨u, hu, rfl⟩
  · exact hpos v hp
  · obtain ⟨a, b, rfl⟩ := hpos u hu
    exact ⟨-a, -b, by push_cast; ext k; fin_cases k <;> simp; ring⟩

/-- Non-crystallographic ratio
$2\langle \beta_1, 2\beta_2 \rangle / \langle 2\beta_2, 2\beta_2 \rangle = 1/2$. -/
theorem bilinPair_ag2Beta_zero_two_smul_one_ratio {ω : ℂ} (hω : ω ≠ 0) :
    2 * bilinPair (ag2Beta ω 0) ((2 : ℂ) • ag2Beta ω 1) /
      bilinPair ((2 : ℂ) • ag2Beta ω 1) ((2 : ℂ) • ag2Beta ω 1) = (1 / 2 : ℂ) := by
  simp only [bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Beta_zero_one,
    bilinPair_ag2Beta_self]
  field_simp [pow_ne_zero 2 hω]

/-- Non-crystallographic witness for $AG_2$:
$2\langle \beta_1, 2\beta_2 \rangle / \langle 2\beta_2, 2\beta_2 \rangle \notin \mathbb{Z}$. -/
theorem noncrystallographic_ag2Beta_pair {ω : ℂ} (hω : ω ≠ 0) :
    ¬ ∃ k : ℤ, (k : ℂ) =
      2 * bilinPair (ag2Beta ω 0) ((2 : ℂ) • ag2Beta ω 1) /
        bilinPair ((2 : ℂ) • ag2Beta ω 1) ((2 : ℂ) • ag2Beta ω 1) := by
  rw [bilinPair_ag2Beta_zero_two_smul_one_ratio hω]
  rintro ⟨k, hk⟩
  have hk2 : (2 * k : ℤ) = 1 :=
    Int.cast_injective (α := ℂ) (by push_cast; linear_combination 2 * hk)
  omega

end InnerProductsAndRelations

/-! ### 3. Orthogonal Reflections and $G_2$ Weyl Orbits -/

section ReflectionsAndOrbits

theorem orthoReflect_smul_left {n : ℕ} {c : ℂ} (hc : c ≠ 0) (u z : Fin n → ℂ) :
    orthoReflect (c • u) z = orthoReflect u z := by
  rw [orthoReflect_apply_eq, orthoReflect_apply_eq, bilinPair_smul_left, bilinPair_smul_left,
    bilinPair_smul_right, smul_smul]
  congr 1; congr 1
  by_cases hu : bilinPair u u = 0
  · simp [hu]
  · field_simp [hc, hu]

private lemma orthoReflect_eq_of_coord {α u v : Fin 2 → ℂ} (c : ℂ) (hα : bilinPair α α ≠ 0)
    (hc : 2 * (α 0 * u 0 + α 1 * u 1) = c * (α 0 * α 0 + α 1 * α 1))
    (h0 : u 0 - c * α 0 = v 0) (h1 : u 1 - c * α 1 = v 1) : orthoReflect α u = v := by
  rw [orthoReflect_apply_eq,
    show 2 * bilinPair α u / bilinPair α α = c from
      (div_eq_iff hα).mpr (by simpa [bilinPair_finTwo] using hc)]
  ext k; fin_cases k
  · exact h0
  · exact h1

theorem orthoReflect_ag2Alpha_zero_self {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 0) (ag2Alpha ω 0) = -ag2Alpha ω 0 :=
  orthoReflect_self (bilinPair_ag2Alpha_self_ne_zero hω 0)
@[simp] theorem orthoReflect_ag2Alpha_zero_ag2Beta_zero (ω : ℂ) :
    orthoReflect (ag2Alpha ω 0) (ag2Beta ω 0) = ag2Beta ω 0 :=
  orthoReflect_of_bilinPair_eq_zero (bilinPair_ag2Alpha_ag2Beta_same ω 0)
theorem orthoReflect_ag2Beta_zero_self {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Beta ω 0) (ag2Beta ω 0) = -ag2Beta ω 0 :=
  orthoReflect_self (bilinPair_ag2Beta_self_ne_zero hω 0)
@[simp] theorem orthoReflect_ag2Beta_zero_ag2Alpha_zero (ω : ℂ) :
    orthoReflect (ag2Beta ω 0) (ag2Alpha ω 0) = ag2Alpha ω 0 :=
  orthoReflect_of_bilinPair_eq_zero (bilinPair_ag2Beta_ag2Alpha_same ω 0)

theorem orthoReflect_ag2Alpha_zero_ag2Alpha_one {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 0) (ag2Alpha ω 1) = -ag2Alpha ω 2 :=
  orthoReflect_eq_of_coord 1 (bilinPair_ag2Alpha_self_ne_zero hω 0)
    (by simp; ring_nf) (by simp) (by simp; ring)
theorem orthoReflect_ag2Alpha_zero_ag2Alpha_two {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 0) (ag2Alpha ω 2) = -ag2Alpha ω 1 :=
  orthoReflect_eq_of_coord 1 (bilinPair_ag2Alpha_self_ne_zero hω 0)
    (by simp; ring_nf) (by simp) (by simp; ring)
theorem orthoReflect_ag2Alpha_zero_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 0) (ag2Beta ω 1) = -ag2Beta ω 2 :=
  orthoReflect_eq_of_coord 1 (bilinPair_ag2Alpha_self_ne_zero hω 0)
    (by simp; ring_nf) (by simp) (by simp; ring)
theorem orthoReflect_ag2Alpha_zero_ag2Beta_two {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 0) (ag2Beta ω 2) = -ag2Beta ω 1 :=
  orthoReflect_eq_of_coord 1 (bilinPair_ag2Alpha_self_ne_zero hω 0)
    (by simp; ring_nf) (by simp) (by simp; ring)
theorem orthoReflect_ag2Beta_zero_ag2Beta_one {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Beta ω 0) (ag2Beta ω 1) = ag2Beta ω 2 :=
  orthoReflect_eq_of_coord 1 (bilinPair_ag2Beta_self_ne_zero hω 0)
    (by simp; ring) (by simp; ring) (by simp)
theorem orthoReflect_ag2Beta_zero_ag2Beta_two {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Beta ω 0) (ag2Beta ω 2) = ag2Beta ω 1 :=
  orthoReflect_eq_of_coord (-1) (bilinPair_ag2Beta_self_ne_zero hω 0)
    (by simp; ring) (by simp; ring) (by simp)
theorem orthoReflect_ag2Beta_zero_ag2Alpha_one {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Beta ω 0) (ag2Alpha ω 1) = ag2Alpha ω 2 :=
  orthoReflect_eq_of_coord (-3) (bilinPair_ag2Beta_self_ne_zero hω 0)
    (by simp; ring) (by simp; ring) (by simp)
theorem orthoReflect_ag2Beta_zero_ag2Alpha_two {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Beta ω 0) (ag2Alpha ω 2) = ag2Alpha ω 1 :=
  orthoReflect_eq_of_coord 3 (bilinPair_ag2Beta_self_ne_zero hω 0)
    (by simp; ring) (by simp; ring) (by simp)
theorem orthoReflect_ag2Alpha_one_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 1) (ag2Alpha ω 0) = ag2Alpha ω 2 :=
  orthoReflect_eq_of_coord 1 (bilinPair_ag2Alpha_self_ne_zero hω 1)
    (by simp; ring_nf; simp; ring) (by simp) (by simp; ring)
theorem orthoReflect_ag2Alpha_one_ag2Alpha_two {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 1) (ag2Alpha ω 2) = ag2Alpha ω 0 :=
  orthoReflect_eq_of_coord (-1) (bilinPair_ag2Alpha_self_ne_zero hω 1)
    (by simp; ring_nf; simp; ring) (by simp) (by simp; ring)
theorem orthoReflect_ag2Alpha_one_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 1) (ag2Beta ω 0) = ag2Beta ω 2 :=
  orthoReflect_eq_of_coord (-1) (bilinPair_ag2Alpha_self_ne_zero hω 1)
    (by simp; ring_nf; simp; ring) (by simp; ring) (by simp)
theorem orthoReflect_ag2Alpha_one_ag2Beta_one (ω : ℂ) :
    orthoReflect (ag2Alpha ω 1) (ag2Beta ω 1) = ag2Beta ω 1 :=
  orthoReflect_of_bilinPair_eq_zero (bilinPair_ag2Alpha_ag2Beta_same ω 1)
theorem orthoReflect_ag2Alpha_one_ag2Beta_two {ω : ℂ} (hω : ω ≠ 0) :
    orthoReflect (ag2Alpha ω 1) (ag2Beta ω 2) = ag2Beta ω 0 :=
  orthoReflect_eq_of_coord 1 (bilinPair_ag2Alpha_self_ne_zero hω 1)
    (by simp; ring_nf; simp; ring) (by simp; ring) (by simp)

/-- Every vector in `g2LongRoots ω` is obtained from `ag2Alpha ω 0` by iterating orthogonal
reflections in the simple roots `{ag2Alpha ω 1, ag2Beta ω 0}`. -/
theorem exists_foldr_orthoReflect_ag2Alpha_zero {ω : ℂ} (hω : ω ≠ 0) {v : Fin 2 → ℂ}
    (hv : v ∈ g2LongRoots ω) :
    ∃ gs : List (Fin 2 → ℂ), (∀ g ∈ gs, g = ag2Alpha ω 1 ∨ g = ag2Beta ω 0) ∧
      gs.foldr orthoReflect (ag2Alpha ω 0) = v := by
  have h02 := orthoReflect_ag2Alpha_one_ag2Alpha_zero hω
  have h21 := orthoReflect_ag2Beta_zero_ag2Alpha_two hω
  have h11 := orthoReflect_self (bilinPair_ag2Alpha_self_ne_zero hω 1)
  have h12 : orthoReflect (ag2Beta ω 0) (-ag2Alpha ω 1) = -ag2Alpha ω 2 := by
    rw [orthoReflect_neg, orthoReflect_ag2Beta_zero_ag2Alpha_one hω]
  have h20 : orthoReflect (ag2Alpha ω 1) (-ag2Alpha ω 2) = -ag2Alpha ω 0 := by
    rw [orthoReflect_neg, orthoReflect_ag2Alpha_one_ag2Alpha_two hω]
  rcases mem_g2LongRoots.mp hv with ⟨i, rfl | rfl⟩ <;> fin_cases i
  · exact ⟨[], by simp, rfl⟩
  · exact ⟨[ag2Beta ω 0, ag2Alpha ω 1], by simp, by simp [h02, h21]⟩
  · exact ⟨[ag2Alpha ω 1], by simp, by simp [h02]⟩
  · exact ⟨[ag2Alpha ω 1, ag2Beta ω 0, ag2Alpha ω 1, ag2Beta ω 0, ag2Alpha ω 1], by simp,
      by simp [h02, h21, h11, h12, h20]⟩
  · exact ⟨[ag2Alpha ω 1, ag2Beta ω 0, ag2Alpha ω 1], by simp, by simp [h02, h21, h11]⟩
  · exact ⟨[ag2Beta ω 0, ag2Alpha ω 1, ag2Beta ω 0, ag2Alpha ω 1], by simp,
      by simp [h02, h21, h11, h12]⟩

/-- Every vector in `g2ShortRoots ω` is obtained from `ag2Beta ω 0` by iterating orthogonal
reflections in the simple roots `{ag2Alpha ω 1, ag2Beta ω 0}`. -/
theorem exists_foldr_orthoReflect_ag2Beta_zero {ω : ℂ} (hω : ω ≠ 0) {v : Fin 2 → ℂ}
    (hv : v ∈ g2ShortRoots ω) :
    ∃ gs : List (Fin 2 → ℂ), (∀ g ∈ gs, g = ag2Alpha ω 1 ∨ g = ag2Beta ω 0) ∧
      gs.foldr orthoReflect (ag2Beta ω 0) = v := by
  have h02 := orthoReflect_ag2Alpha_one_ag2Beta_zero hω
  have h21 := orthoReflect_ag2Beta_zero_ag2Beta_two hω
  have h00 := orthoReflect_ag2Beta_zero_self hω
  have h0n2 : orthoReflect (ag2Alpha ω 1) (-ag2Beta ω 0) = -ag2Beta ω 2 := by
    rw [orthoReflect_neg, h02]
  have h2n1 : orthoReflect (ag2Beta ω 0) (-ag2Beta ω 2) = -ag2Beta ω 1 := by
    rw [orthoReflect_neg, h21]
  rcases mem_g2ShortRoots.mp hv with ⟨i, rfl | rfl⟩ <;> fin_cases i
  · exact ⟨[], by simp, rfl⟩
  · exact ⟨[ag2Beta ω 0, ag2Alpha ω 1], by simp, by simp [h02, h21]⟩
  · exact ⟨[ag2Alpha ω 1], by simp, by simp [h02]⟩
  · exact ⟨[ag2Beta ω 0], by simp, by simp [h00]⟩
  · exact ⟨[ag2Beta ω 0, ag2Alpha ω 1, ag2Beta ω 0], by simp, by simp [h00, h0n2, h2n1]⟩
  · exact ⟨[ag2Alpha ω 1, ag2Beta ω 0], by simp, by simp [h00, h0n2]⟩

private lemma orthoReflect_ag2Alpha_ag2Alpha_mem {ω : ℂ} (hω : ω ≠ 0) (i j : Fin 3) :
    orthoReflect (ag2Alpha ω i) (ag2Alpha ω j) ∈ g2LongRoots ω := by
  rw [mem_g2LongRoots]; fin_cases i <;> fin_cases j <;> dsimp
  · exact ⟨0, Or.inr (orthoReflect_ag2Alpha_zero_self hω)⟩
  · exact ⟨2, Or.inr (orthoReflect_ag2Alpha_zero_ag2Alpha_one hω)⟩
  · exact ⟨1, Or.inr (orthoReflect_ag2Alpha_zero_ag2Alpha_two hω)⟩
  · exact ⟨2, Or.inl (orthoReflect_ag2Alpha_one_ag2Alpha_zero hω)⟩
  · exact ⟨1, Or.inr (orthoReflect_self (bilinPair_ag2Alpha_self_ne_zero hω 1))⟩
  · exact ⟨0, Or.inl (orthoReflect_ag2Alpha_one_ag2Alpha_two hω)⟩
  · exact ⟨1, Or.inl (orthoReflect_eq_of_coord 1 (bilinPair_ag2Alpha_self_ne_zero hω 2)
      (by simp; ring_nf; simp; ring) (by simp) (by simp; ring))⟩
  · exact ⟨0, Or.inl (orthoReflect_eq_of_coord (-1) (bilinPair_ag2Alpha_self_ne_zero hω 2)
      (by simp; ring_nf; simp; ring) (by simp) (by simp; ring))⟩
  · exact ⟨2, Or.inr (orthoReflect_self (bilinPair_ag2Alpha_self_ne_zero hω 2))⟩

private lemma orthoReflect_ag2Alpha_ag2Beta_mem {ω : ℂ} (hω : ω ≠ 0) (i j : Fin 3) :
    orthoReflect (ag2Alpha ω i) (ag2Beta ω j) ∈ g2ShortRoots ω := by
  rw [mem_g2ShortRoots]; fin_cases i <;> fin_cases j <;> dsimp
  · exact ⟨0, Or.inl (orthoReflect_ag2Alpha_zero_ag2Beta_zero ω)⟩
  · exact ⟨2, Or.inr (orthoReflect_ag2Alpha_zero_ag2Beta_one hω)⟩
  · exact ⟨1, Or.inr (orthoReflect_ag2Alpha_zero_ag2Beta_two hω)⟩
  · exact ⟨2, Or.inl (orthoReflect_ag2Alpha_one_ag2Beta_zero hω)⟩
  · exact ⟨1, Or.inl (orthoReflect_ag2Alpha_one_ag2Beta_one ω)⟩
  · exact ⟨0, Or.inl (orthoReflect_ag2Alpha_one_ag2Beta_two hω)⟩
  · exact ⟨1, Or.inr (orthoReflect_eq_of_coord 1 (bilinPair_ag2Alpha_self_ne_zero hω 2)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp))⟩
  · exact ⟨0, Or.inr (orthoReflect_eq_of_coord 1 (bilinPair_ag2Alpha_self_ne_zero hω 2)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp))⟩
  · exact ⟨2, Or.inl (orthoReflect_of_bilinPair_eq_zero (bilinPair_ag2Alpha_ag2Beta_same ω 2))⟩

private lemma orthoReflect_ag2Beta_ag2Alpha_mem {ω : ℂ} (hω : ω ≠ 0) (i j : Fin 3) :
    orthoReflect (ag2Beta ω i) (ag2Alpha ω j) ∈ g2LongRoots ω := by
  rw [mem_g2LongRoots]; fin_cases i <;> fin_cases j <;> dsimp
  · exact ⟨0, Or.inl (orthoReflect_ag2Beta_zero_ag2Alpha_zero ω)⟩
  · exact ⟨2, Or.inl (orthoReflect_ag2Beta_zero_ag2Alpha_one hω)⟩
  · exact ⟨1, Or.inl (orthoReflect_ag2Beta_zero_ag2Alpha_two hω)⟩
  · exact ⟨2, Or.inr (orthoReflect_eq_of_coord 3 (bilinPair_ag2Beta_self_ne_zero hω 1)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp; ring))⟩
  · exact ⟨1, Or.inl (orthoReflect_of_bilinPair_eq_zero (bilinPair_ag2Beta_ag2Alpha_same ω 1))⟩
  · exact ⟨0, Or.inr (orthoReflect_eq_of_coord 3 (bilinPair_ag2Beta_self_ne_zero hω 1)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp; ring))⟩
  · exact ⟨1, Or.inr (orthoReflect_eq_of_coord 3 (bilinPair_ag2Beta_self_ne_zero hω 2)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp; ring))⟩
  · exact ⟨0, Or.inr (orthoReflect_eq_of_coord 3 (bilinPair_ag2Beta_self_ne_zero hω 2)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp; ring))⟩
  · exact ⟨2, Or.inl (orthoReflect_of_bilinPair_eq_zero (bilinPair_ag2Beta_ag2Alpha_same ω 2))⟩

private lemma orthoReflect_ag2Beta_ag2Beta_mem {ω : ℂ} (hω : ω ≠ 0) (i j : Fin 3) :
    orthoReflect (ag2Beta ω i) (ag2Beta ω j) ∈ g2ShortRoots ω := by
  rw [mem_g2ShortRoots]; fin_cases i <;> fin_cases j <;> dsimp
  · exact ⟨0, Or.inr (orthoReflect_ag2Beta_zero_self hω)⟩
  · exact ⟨2, Or.inl (orthoReflect_ag2Beta_zero_ag2Beta_one hω)⟩
  · exact ⟨1, Or.inl (orthoReflect_ag2Beta_zero_ag2Beta_two hω)⟩
  · exact ⟨2, Or.inr (orthoReflect_eq_of_coord 1 (bilinPair_ag2Beta_self_ne_zero hω 1)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp))⟩
  · exact ⟨1, Or.inr (orthoReflect_self (bilinPair_ag2Beta_self_ne_zero hω 1))⟩
  · exact ⟨0, Or.inr (orthoReflect_eq_of_coord 1 (bilinPair_ag2Beta_self_ne_zero hω 1)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp))⟩
  · exact ⟨1, Or.inl (orthoReflect_eq_of_coord (-1) (bilinPair_ag2Beta_self_ne_zero hω 2)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp))⟩
  · exact ⟨0, Or.inl (orthoReflect_eq_of_coord 1 (bilinPair_ag2Beta_self_ne_zero hω 2)
      (by simp; ring_nf; simp; ring) (by simp; ring) (by simp))⟩
  · exact ⟨2, Or.inr (orthoReflect_self (bilinPair_ag2Beta_self_ne_zero hω 2))⟩

private lemma mem_g2Roots_of_mem_ag2Roots {ω : ℂ} {γ : Fin 2 → ℂ} (hγ : γ ∈ ag2Roots ω) :
    ∃ γ₀ ∈ g2Roots ω, γ = γ₀ ∨ γ = (2 : ℂ) • γ₀ := by
  rcases mem_ag2Roots.mp hγ with hp | ⟨_, hu, rfl⟩
  · simp only [mem_ag2PosRoots, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots,
      mem_a2PosRoots] at hp
    rcases hp with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨_, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨i, Or.inl rfl⟩)), Or.inl rfl⟩
    · exact ⟨_, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨i, Or.inl rfl⟩)), Or.inl rfl⟩
    · exact ⟨_, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨i, Or.inl rfl⟩)), Or.inr rfl⟩
  · simp only [mem_ag2PosRoots, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots,
      mem_a2PosRoots] at hu
    rcases hu with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨_, mem_g2Roots.mpr (Or.inl (mem_g2LongRoots.mpr ⟨i, Or.inr rfl⟩)), Or.inl rfl⟩
    · exact ⟨_, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨i, Or.inr rfl⟩)), Or.inl rfl⟩
    · exact ⟨_, mem_g2Roots.mpr (Or.inr (mem_g2ShortRoots.mpr ⟨i, Or.inr rfl⟩)),
        Or.inr (by rw [smul_neg])⟩

private lemma mem_a2Roots_iff {ω : ℂ} {v : Fin 2 → ℂ} :
    v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg ↔
      ∃ u ∈ g2ShortRoots ω, (2 : ℂ) • u = v := by
  classical rw [Finset.mem_union, Finset.mem_image]; simp only [mem_a2PosRoots, mem_g2ShortRoots]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨ag2Beta ω i, ⟨i, Or.inl rfl⟩, rfl⟩
    · exact ⟨-ag2Beta ω i, ⟨i, Or.inr rfl⟩, by rw [smul_neg]⟩
  · rcases h with ⟨_, ⟨i, rfl | rfl⟩, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(2 : ℂ) • ag2Beta ω i, ⟨i, rfl⟩, by rw [smul_neg]⟩

private lemma mem_ag2Roots_iff_g2_or_a2 {ω : ℂ} {w : Fin 2 → ℂ} :
    w ∈ ag2Roots ω ↔ w ∈ g2Roots ω ∨ w ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg := by
  classical rw [mem_ag2Roots, mem_g2Roots, Finset.mem_union, Finset.mem_image]
  simp only [mem_ag2PosRoots, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots,
    mem_a2PosRoots, mem_g2LongRoots, mem_g2ShortRoots]
  constructor
  · rintro (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨_, (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, Or.inl rfl⟩)
    · exact Or.inl (Or.inr ⟨i, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, Or.inr rfl⟩)
    · exact Or.inl (Or.inr ⟨i, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨(2 : ℂ) • ag2Beta ω i, ⟨i, rfl⟩, rfl⟩)
  · rintro ((⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩) | (⟨i, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
    · exact Or.inr ⟨ag2Alpha ω i, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
    · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Or.inr ⟨ag2Beta ω i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨(2 : ℂ) • ag2Beta ω i, Or.inr ⟨i, rfl⟩, rfl⟩

/-- Orthogonal reflection across any vector `γ ∈ ag2Roots ω` preserves `g2LongRoots ω`. -/
theorem orthoReflect_mem_g2LongRoots {ω : ℂ} (hω : ω ≠ 0) {γ v : Fin 2 → ℂ}
    (hγ : γ ∈ ag2Roots ω) (hv : v ∈ g2LongRoots ω) : orthoReflect γ v ∈ g2LongRoots ω := by
  obtain ⟨γ₀, hγ₀, hγ_eq⟩ := mem_g2Roots_of_mem_ag2Roots hγ
  have hred : orthoReflect γ v = orthoReflect γ₀ v := by
    rcases hγ_eq with rfl | rfl; · rfl
    · exact orthoReflect_smul_left (by norm_num) _ _
  rw [hred]
  have hpos : ∀ j : Fin 3, orthoReflect γ₀ (ag2Alpha ω j) ∈ g2LongRoots ω := fun j ↦ by
    rcases mem_g2Roots.mp hγ₀ with hL | hS
    · rcases mem_g2LongRoots.mp hL with ⟨i, rfl | rfl⟩
      · exact orthoReflect_ag2Alpha_ag2Alpha_mem hω i j
      · rw [orthoReflect_neg_left]; exact orthoReflect_ag2Alpha_ag2Alpha_mem hω i j
    · rcases mem_g2ShortRoots.mp hS with ⟨i, rfl | rfl⟩
      · exact orthoReflect_ag2Beta_ag2Alpha_mem hω i j
      · rw [orthoReflect_neg_left]; exact orthoReflect_ag2Beta_ag2Alpha_mem hω i j
  rcases mem_g2LongRoots.mp hv with ⟨j, rfl | rfl⟩; · exact hpos j
  · rw [orthoReflect_neg]; rcases mem_g2LongRoots.mp (hpos j) with ⟨k, hk | hk⟩ <;> rw [hk]
    · exact mem_g2LongRoots.mpr ⟨k, Or.inr rfl⟩
    · exact mem_g2LongRoots.mpr ⟨k, Or.inl (neg_neg _)⟩

/-- Orthogonal reflection across any vector `γ ∈ ag2Roots ω` preserves `g2ShortRoots ω`. -/
theorem orthoReflect_mem_g2ShortRoots {ω : ℂ} (hω : ω ≠ 0) {γ v : Fin 2 → ℂ}
    (hγ : γ ∈ ag2Roots ω) (hv : v ∈ g2ShortRoots ω) : orthoReflect γ v ∈ g2ShortRoots ω := by
  obtain ⟨γ₀, hγ₀, hγ_eq⟩ := mem_g2Roots_of_mem_ag2Roots hγ
  have hred : orthoReflect γ v = orthoReflect γ₀ v := by
    rcases hγ_eq with rfl | rfl; · rfl
    · exact orthoReflect_smul_left (by norm_num) _ _
  rw [hred]
  have hpos : ∀ j : Fin 3, orthoReflect γ₀ (ag2Beta ω j) ∈ g2ShortRoots ω := fun j ↦ by
    rcases mem_g2Roots.mp hγ₀ with hL | hS
    · rcases mem_g2LongRoots.mp hL with ⟨i, rfl | rfl⟩
      · exact orthoReflect_ag2Alpha_ag2Beta_mem hω i j
      · rw [orthoReflect_neg_left]; exact orthoReflect_ag2Alpha_ag2Beta_mem hω i j
    · rcases mem_g2ShortRoots.mp hS with ⟨i, rfl | rfl⟩
      · exact orthoReflect_ag2Beta_ag2Beta_mem hω i j
      · rw [orthoReflect_neg_left]; exact orthoReflect_ag2Beta_ag2Beta_mem hω i j
  rcases mem_g2ShortRoots.mp hv with ⟨j, rfl | rfl⟩; · exact hpos j
  · rw [orthoReflect_neg]; rcases mem_g2ShortRoots.mp (hpos j) with ⟨k, hk | hk⟩ <;> rw [hk]
    · exact mem_g2ShortRoots.mpr ⟨k, Or.inr rfl⟩
    · exact mem_g2ShortRoots.mpr ⟨k, Or.inl (neg_neg _)⟩

/-- Orthogonal reflection across any vector `γ ∈ ag2Roots ω` preserves `g2Roots ω`. -/
theorem orthoReflect_mem_g2Roots {ω : ℂ} (hω : ω ≠ 0) {γ v : Fin 2 → ℂ}
    (hγ : γ ∈ ag2Roots ω) (hv : v ∈ g2Roots ω) : orthoReflect γ v ∈ g2Roots ω := by
  rcases mem_g2Roots.mp hv with hL | hS
  · exact mem_g2Roots.mpr (Or.inl (orthoReflect_mem_g2LongRoots hω hγ hL))
  · exact mem_g2Roots.mpr (Or.inr (orthoReflect_mem_g2ShortRoots hω hγ hS))

/-- Orthogonal reflection across any vector `γ ∈ ag2Roots ω` preserves `ag2Roots ω`. -/
theorem orthoReflect_mem_ag2Roots {ω : ℂ} (hω : ω ≠ 0) {γ v : Fin 2 → ℂ}
    (hγ : γ ∈ ag2Roots ω) (hv : v ∈ ag2Roots ω) : orthoReflect γ v ∈ ag2Roots ω := by
  rw [mem_ag2Roots_iff_g2_or_a2] at hv ⊢
  rcases hv with hg | ha
  · exact Or.inl (orthoReflect_mem_g2Roots hω hγ hg)
  · obtain ⟨u, hu, rfl⟩ := mem_a2Roots_iff.mp ha
    exact Or.inr (mem_a2Roots_iff.mpr ⟨orthoReflect γ u,
      orthoReflect_mem_g2ShortRoots hω hγ hu, (orthoReflect_smul _ _ _).symm⟩)

end ReflectionsAndOrbits

/-! ### 4. Concrete `RootConfig 2` and Quasi-Invariant Ring $\mathcal{R}^a_{AG_2}$ -/

section ConfigAndQuasiInvariant

/-- Multiplicity map on `Fin 2 → ℂ` for $AG_2$: `m` on $W\alpha_1$, `3 * m` on $W\beta_1$,
`1` on $\pm A_{2,+}$, and `0` elsewhere. -/
noncomputable def ag2Mult (ω : ℂ) (m : ℕ) (v : Fin 2 → ℂ) : ℕ := by
  classical
  exact if v ∈ g2LongRoots ω then m
    else if v ∈ g2ShortRoots ω then 3 * m
    else if v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg then 1
    else 0

theorem ag2Mult_of_mem_g2LongRoots {ω : ℂ} {m : ℕ} {v : Fin 2 → ℂ} (hv : v ∈ g2LongRoots ω) :
    ag2Mult ω m v = m := by
  classical change (if v ∈ g2LongRoots ω then m else _) = m; simp [hv]

theorem ag2Mult_of_mem_g2ShortRoots {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} {v : Fin 2 → ℂ}
    (hv : v ∈ g2ShortRoots ω) : ag2Mult ω m v = 3 * m := by
  classical
  have hnot : v ∉ g2LongRoots ω :=
    Finset.disjoint_right.mp (disjoint_g2LongRoots_g2ShortRoots hω) hv
  change (if v ∈ g2LongRoots ω then m else if v ∈ g2ShortRoots ω then 3 * m else _) = 3 * m
  simp [hnot, hv]

theorem ag2Mult_of_mem_a2Roots {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} {v : Fin 2 → ℂ}
    (hv : v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg) : ag2Mult ω m v = 1 := by
  classical
  have hnotG : v ∉ g2Roots ω := Finset.disjoint_right.mp (disjoint_g2Roots_a2Roots hω) hv
  rw [mem_g2Roots] at hnotG; push Not at hnotG
  change (if v ∈ g2LongRoots ω then m else if v ∈ g2ShortRoots ω then 3 * m
    else if v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg then 1 else 0) = 1
  simp [hnotG.1, hnotG.2, hv]

theorem ag2Mult_of_notMem {ω : ℂ} {m : ℕ} {v : Fin 2 → ℂ} (hv : v ∉ ag2Roots ω) :
    ag2Mult ω m v = 0 := by
  classical
  have hnot : ¬ (v ∈ g2Roots ω ∨ v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg) :=
    mt mem_ag2Roots_iff_g2_or_a2.mpr hv
  push Not at hnot; rw [mem_g2Roots] at hnot; push Not at hnot
  change (if v ∈ g2LongRoots ω then m else if v ∈ g2ShortRoots ω then 3 * m
    else if v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg then 1 else 0) = 0
  simp [hnot.1.1, hnot.1.2, hnot.2]

@[simp] theorem ag2Mult_ag2Alpha (ω : ℂ) (m : ℕ) (i : Fin 3) : ag2Mult ω m (ag2Alpha ω i) = m :=
  ag2Mult_of_mem_g2LongRoots (mem_g2LongRoots.mpr ⟨i, Or.inl rfl⟩)
@[simp] theorem ag2Mult_neg_ag2Alpha (ω : ℂ) (m : ℕ) (i : Fin 3) :
    ag2Mult ω m (-ag2Alpha ω i) = m :=
  ag2Mult_of_mem_g2LongRoots (mem_g2LongRoots.mpr ⟨i, Or.inr rfl⟩)
@[simp] theorem ag2Mult_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (i : Fin 3) :
    ag2Mult ω m (ag2Beta ω i) = 3 * m :=
  ag2Mult_of_mem_g2ShortRoots hω (mem_g2ShortRoots.mpr ⟨i, Or.inl rfl⟩)
@[simp] theorem ag2Mult_neg_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (i : Fin 3) :
    ag2Mult ω m (-ag2Beta ω i) = 3 * m :=
  ag2Mult_of_mem_g2ShortRoots hω (mem_g2ShortRoots.mpr ⟨i, Or.inr rfl⟩)
@[simp] theorem ag2Mult_two_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (i : Fin 3) :
    ag2Mult ω m ((2 : ℂ) • ag2Beta ω i) = 1 :=
  ag2Mult_of_mem_a2Roots hω (Finset.mem_union_left _ (mem_a2PosRoots.mpr ⟨i, rfl⟩))
@[simp] theorem ag2Mult_neg_two_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (i : Fin 3) :
    ag2Mult ω m (-((2 : ℂ) • ag2Beta ω i)) = 1 := by
  classical
  exact ag2Mult_of_mem_a2Roots hω
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_a2PosRoots.mpr ⟨i, rfl⟩)))

private lemma bilinPair_self_mem_ag2Roots {ω : ℂ} {v : Fin 2 → ℂ} (hv : v ∈ ag2Roots ω) :
    bilinPair v v = 3 * ω ^ 2 ∨ bilinPair v v = ω ^ 2 ∨ bilinPair v v = 4 * ω ^ 2 := by
  rw [mem_ag2Roots_iff_g2_or_a2] at hv
  rcases hv with hG | hA
  · rcases mem_g2Roots.mp hG with hL | hS
    · exact Or.inl (bilinPair_self_of_mem_g2LongRoots hL)
    · exact Or.inr (Or.inl (bilinPair_self_of_mem_g2ShortRoots hS))
  · exact Or.inr (Or.inr (bilinPair_self_of_mem_a2Roots hA))

private lemma notMem_ag2Roots_of_scale {ω : ℂ} (hω : ω ≠ 0) {v : Fin 2 → ℂ} (c : ℂ)
    (hvv : bilinPair v v = c * ω ^ 2) (hc3 : c ≠ 3) (hc1 : c ≠ 1) (hc4 : c ≠ 4) :
    v ∉ ag2Roots ω := by
  intro hv
  rcases bilinPair_self_mem_ag2Roots hv with h | h | h <;> rw [hvv] at h
  · exact hc3 (mul_right_cancel₀ (pow_ne_zero 2 hω) h)
  · exact hc1 (mul_right_cancel₀ (pow_ne_zero 2 hω) (by linear_combination h))
  · exact hc4 (mul_right_cancel₀ (pow_ne_zero 2 hω) h)

@[simp] theorem ag2Mult_two_smul_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (i : Fin 3) :
    ag2Mult ω m ((2 : ℂ) • ag2Alpha ω i) = 0 := by
  apply ag2Mult_of_notMem
  refine notMem_ag2Roots_of_scale hω 12 ?_ (by norm_num) (by norm_num) (by norm_num)
  rw [bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Alpha_self]; ring

@[simp] theorem ag2Mult_four_smul_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) (i : Fin 3) :
    ag2Mult ω m ((2 : ℂ) • ((2 : ℂ) • ag2Beta ω i)) = 0 := by
  apply ag2Mult_of_notMem
  refine notMem_ag2Roots_of_scale hω 16 ?_ (by norm_num) (by norm_num) (by norm_num)
  rw [bilinPair_smul_left, bilinPair_smul_right, bilinPair_smul_left, bilinPair_smul_right,
    bilinPair_ag2Beta_self]; ring

/-- `ag2Mult ω m` is invariant under negation on all of `ℂ²`. -/
theorem ag2Mult_neg (ω : ℂ) (m : ℕ) (v : Fin 2 → ℂ) :
    ag2Mult ω m (-v) = ag2Mult ω m v := by
  have hneg_L : ∀ w, w ∈ g2LongRoots ω → -w ∈ g2LongRoots ω := fun w hw ↦ by
    rcases mem_g2LongRoots.mp hw with ⟨i, rfl | rfl⟩
    · exact mem_g2LongRoots.mpr ⟨i, Or.inr rfl⟩
    · exact mem_g2LongRoots.mpr ⟨i, Or.inl (neg_neg _)⟩
  have hneg_S : ∀ w, w ∈ g2ShortRoots ω → -w ∈ g2ShortRoots ω := fun w hw ↦ by
    rcases mem_g2ShortRoots.mp hw with ⟨i, rfl | rfl⟩
    · exact mem_g2ShortRoots.mpr ⟨i, Or.inr rfl⟩
    · exact mem_g2ShortRoots.mpr ⟨i, Or.inl (neg_neg _)⟩
  have hL : -v ∈ g2LongRoots ω ↔ v ∈ g2LongRoots ω :=
    ⟨fun h ↦ neg_neg v ▸ hneg_L _ h, hneg_L _⟩
  have hS : -v ∈ g2ShortRoots ω ↔ v ∈ g2ShortRoots ω :=
    ⟨fun h ↦ neg_neg v ▸ hneg_S _ h, hneg_S _⟩
  have hA : -v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg ↔
      v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg := by
    have hmap : ∀ w, w ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg →
        -w ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg := fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := mem_a2Roots_iff.mp hw
      exact mem_a2Roots_iff.mpr ⟨-u, hneg_S _ hu, smul_neg _ _⟩
    exact ⟨fun h ↦ neg_neg v ▸ hmap _ h, hmap v⟩
  classical
  change (if -v ∈ g2LongRoots ω then m else if -v ∈ g2ShortRoots ω then 3 * m
    else if -v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg then 1 else 0) =
    if v ∈ g2LongRoots ω then m else if v ∈ g2ShortRoots ω then 3 * m
    else if v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg then 1 else 0
  simp only [hL, hS, hA]

/-- `ag2Mult ω m` is invariant under orthogonal reflections across vectors in `ag2Roots ω`. -/
theorem ag2Mult_orthoReflect {ω : ℂ} (hω : ω ≠ 0) {γ : Fin 2 → ℂ} (hγ : γ ∈ ag2Roots ω)
    (m : ℕ) (v : Fin 2 → ℂ) : ag2Mult ω m (orthoReflect γ v) = ag2Mult ω m v := by
  have hγ_ne : bilinPair γ γ ≠ 0 := by
    rcases bilinPair_self_mem_ag2Roots hγ with h | h | h <;> rw [h]
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)
    · exact pow_ne_zero 2 hω
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)
  have hL : orthoReflect γ v ∈ g2LongRoots ω ↔ v ∈ g2LongRoots ω :=
    ⟨fun h ↦ orthoReflect_orthoReflect hγ_ne v ▸ orthoReflect_mem_g2LongRoots hω hγ h,
      orthoReflect_mem_g2LongRoots hω hγ⟩
  have hS : orthoReflect γ v ∈ g2ShortRoots ω ↔ v ∈ g2ShortRoots ω :=
    ⟨fun h ↦ orthoReflect_orthoReflect hγ_ne v ▸ orthoReflect_mem_g2ShortRoots hω hγ h,
      orthoReflect_mem_g2ShortRoots hω hγ⟩
  have hA : orthoReflect γ v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg ↔
      v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg := by
    have hmap : ∀ w, w ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg →
        orthoReflect γ w ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg := fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := mem_a2Roots_iff.mp hw
      exact mem_a2Roots_iff.mpr ⟨orthoReflect γ u, orthoReflect_mem_g2ShortRoots hω hγ hu,
        (orthoReflect_smul _ _ _).symm⟩
    exact ⟨fun h ↦ orthoReflect_orthoReflect hγ_ne v ▸ hmap _ h, hmap v⟩
  classical
  change (if orthoReflect γ v ∈ g2LongRoots ω then m
    else if orthoReflect γ v ∈ g2ShortRoots ω then 3 * m
    else if orthoReflect γ v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg then 1 else 0) =
    if v ∈ g2LongRoots ω then m else if v ∈ g2ShortRoots ω then 3 * m
    else if v ∈ a2PosRoots ω ∪ (a2PosRoots ω).image Neg.neg then 1 else 0
  simp only [hL, hS, hA]

private lemma det_eq_zero_of_collinear {u v : Fin 2 → ℂ} (h : ∃ c : ℂ, v = c • u) :
    u 0 * v 1 - u 1 * v 0 = 0 := by
  rcases h with ⟨c, rfl⟩; simp; ring

private lemma sqrt3C_mul_sq_ne_zero {ω : ℂ} (hω : ω ≠ 0) : sqrt3C * ω ^ 2 ≠ 0 :=
  mul_ne_zero sqrt3C_ne_zero (pow_ne_zero 2 hω)

private lemma not_collinear_ag2Alpha_ag2Alpha {ω : ℂ} (hω : ω ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    ¬ ∃ c : ℂ, ag2Alpha ω j = c • ag2Alpha ω i := fun hc ↦ by
  have h := det_eq_zero_of_collinear hc; apply sqrt3C_mul_sq_ne_zero hω
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ag2Alpha_zero_zero, ag2Alpha_zero_one, ag2Alpha_one_zero, ag2Alpha_one_one,
      ag2Alpha_two_zero, ag2Alpha_two_one] at hij h
  · exact absurd rfl hij
  · linear_combination (2 / 3 : ℂ) * h
  · linear_combination -(2 / 3 : ℂ) * h
  · linear_combination -(2 / 3 : ℂ) * h
  · exact absurd rfl hij
  · linear_combination -(2 / 3 : ℂ) * h
  · linear_combination (2 / 3 : ℂ) * h
  · linear_combination (2 / 3 : ℂ) * h
  · exact absurd rfl hij

private lemma not_collinear_ag2Beta_ag2Beta {ω : ℂ} (hω : ω ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    ¬ ∃ c : ℂ, ag2Beta ω j = c • ag2Beta ω i := fun hc ↦ by
  have h := det_eq_zero_of_collinear hc; apply sqrt3C_mul_sq_ne_zero hω
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ag2Beta_zero_zero, ag2Beta_zero_one, ag2Beta_one_zero, ag2Beta_one_one,
      ag2Beta_two_zero, ag2Beta_two_one] at hij h
  · exact absurd rfl hij
  · linear_combination 2 * h
  · linear_combination 2 * h
  · linear_combination -2 * h
  · exact absurd rfl hij
  · linear_combination 2 * h
  · linear_combination -2 * h
  · linear_combination -2 * h
  · exact absurd rfl hij

private lemma not_collinear_ag2Alpha_ag2Beta {ω : ℂ} (hω : ω ≠ 0) (i j : Fin 3) :
    ¬ ∃ c : ℂ, ag2Beta ω j = c • ag2Alpha ω i := fun hc ↦ by
  have h := det_eq_zero_of_collinear hc; apply sqrt3C_mul_sq_ne_zero hω
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ag2Alpha_zero_zero, ag2Alpha_zero_one, ag2Alpha_one_zero, ag2Alpha_one_one,
      ag2Alpha_two_zero, ag2Alpha_two_one, ag2Beta_zero_zero, ag2Beta_zero_one, ag2Beta_one_zero,
      ag2Beta_one_one, ag2Beta_two_zero, ag2Beta_two_one] at h
  · linear_combination -h
  · linear_combination -2 * h
  · linear_combination 2 * h
  · linear_combination -2 * h
  · linear_combination -h
  · linear_combination -2 * h
  · linear_combination -2 * h
  · linear_combination 2 * h
  · linear_combination h

private lemma eq_div_two_smul {u v : Fin 2 → ℂ} {c : ℂ} (h : (2 : ℂ) • v = c • u) :
    v = (c / 2) • u :=
  smul_right_injective (Fin 2 → ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by
    dsimp only; rw [h, smul_smul]; congr 1; ring)

private lemma eq_two_mul_smul {u v : Fin 2 → ℂ} {c : ℂ} (h : v = c • ((2 : ℂ) • u)) :
    v = (2 * c) • u := by rw [h, smul_smul]; congr 1; ring

private lemma ag2PosRoots_collinear {ω : ℂ} (hω : ω ≠ 0) :
    ∀ α ∈ ag2PosRoots ω, ∀ β ∈ ag2PosRoots ω, α ≠ β →
      (∃ c : ℂ, β = c • α) → β = (2 : ℂ) • α ∨ α = (2 : ℂ) • β := by
  have hba : ∀ i j, ¬ ∃ c : ℂ, ag2Alpha ω j = c • ag2Beta ω i := fun i j ⟨c, hc⟩ ↦
    not_collinear_ag2Alpha_ag2Beta hω j i ⟨c⁻¹, by
      have hc0 : c ≠ 0 := by
        rintro rfl; apply bilinPair_ag2Alpha_self_ne_zero hω j; rw [hc]; simp
      rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩
  intro α hα β hβ hne ⟨c, hc⟩
  simp only [mem_ag2PosRoots, mem_g2PosRoots, mem_g2LongPosRoots, mem_g2ShortPosRoots,
    mem_a2PosRoots] at hα hβ
  rcases hα with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩ <;>
    rcases hβ with (⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩
  · exact absurd ⟨c, hc⟩ (not_collinear_ag2Alpha_ag2Alpha hω (fun hij ↦ hne (hij ▸ rfl)))
  · exact absurd ⟨c, hc⟩ (not_collinear_ag2Alpha_ag2Beta hω i j)
  · exact absurd ⟨c / 2, eq_div_two_smul hc⟩ (not_collinear_ag2Alpha_ag2Beta hω i j)
  · exact absurd ⟨c, hc⟩ (hba i j)
  · exact absurd ⟨c, hc⟩ (not_collinear_ag2Beta_ag2Beta hω (fun hij ↦ hne (hij ▸ rfl)))
  · by_cases hij : i = j
    · subst hij; exact Or.inl rfl
    · exact absurd ⟨c / 2, eq_div_two_smul hc⟩ (not_collinear_ag2Beta_ag2Beta hω hij)
  · exact absurd ⟨2 * c, eq_two_mul_smul hc⟩ (hba i j)
  · by_cases hij : i = j
    · subst hij; exact Or.inr rfl
    · exact absurd ⟨2 * c, eq_two_mul_smul hc⟩ (not_collinear_ag2Beta_ag2Beta hω hij)
  · exact absurd ⟨c, smul_right_injective (Fin 2 → ℂ) (by norm_num : (2 : ℂ) ≠ 0)
      (by dsimp only; rw [hc, smul_comm])⟩ (not_collinear_ag2Beta_ag2Beta hω fun hij ↦
        hne (congrArg (fun k ↦ (2 : ℂ) • ag2Beta ω k) hij))

/-- Concrete non-isotropic `RootConfig 2` instance for the configuration $AG_2$ with scaling
`ω ≠ 0` and integer parameter `m ≥ 1`. -/
noncomputable def ag2Config (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) : RootConfig 2 where
  roots := ag2Roots ω
  posRoots := ag2PosRoots ω
  mult := ag2Mult ω m
  nonisotropic α hα := by
    rcases bilinPair_self_mem_ag2Roots hα with h | h | h <;> rw [h]
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)
    · exact pow_ne_zero 2 hω
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hω)
  roots_eq_union := ag2Roots_def ω
  disjoint_pos_neg := disjoint_ag2PosRoots_neg hω
  collinear_pos := by exact ag2PosRoots_collinear hω
  mult_eq_zero_of_notMem _ hv := ag2Mult_of_notMem hv
  one_le_mult_reduced α hα hhalf := by
    rw [mem_ag2Roots_iff_g2_or_a2] at hα
    rcases hα with hG | hA
    · rcases mem_g2Roots.mp hG with hL | hS
      · rw [ag2Mult_of_mem_g2LongRoots hL]; exact hm
      · rw [ag2Mult_of_mem_g2ShortRoots hω hS]; omega
    · exfalso; obtain ⟨u, hu, rfl⟩ := mem_a2Roots_iff.mp hA; apply hhalf
      rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
      exact mem_ag2Roots_iff_g2_or_a2.mpr (Or.inl (mem_g2Roots.mpr (Or.inr hu)))

@[simp] theorem ag2Config_roots (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (ag2Config ω hω m hm).roots = ag2Roots ω := rfl
@[simp] theorem ag2Config_posRoots (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (ag2Config ω hω m hm).posRoots = ag2PosRoots ω := rfl
@[simp] theorem ag2Config_mult (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (ag2Config ω hω m hm).mult = ag2Mult ω m := rfl

/-- The reduced positive root subset of `ag2Config ω hω m hm` is `g2PosRoots ω`. -/
theorem ag2Config_reducedPosRoots (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (ag2Config ω hω m hm).reducedPosRoots = g2PosRoots ω := by
  ext α; rw [RootConfig.mem_reducedPosRoots_iff_posRoots, ag2Config_posRoots]
  constructor
  · rintro ⟨hα, hhalf⟩; rcases mem_ag2PosRoots.mp hα with hG | hA; · exact hG
    · exfalso; obtain ⟨i, rfl⟩ := mem_a2PosRoots.mp hA; apply hhalf
      rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
      exact mem_ag2PosRoots.mpr (Or.inl (mem_g2PosRoots.mpr
        (Or.inr (mem_g2ShortPosRoots.mpr ⟨i, rfl⟩))))
  · intro hα; refine ⟨mem_ag2PosRoots.mpr (Or.inl hα), fun hhalf ↦ ?_⟩
    have hmem : (1 / 2 : ℂ) • α ∈ ag2Roots ω := mem_ag2Roots.mpr (Or.inl hhalf)
    rcases mem_g2PosRoots.mp hα with hL | hS
    · obtain ⟨i, rfl⟩ := mem_g2LongPosRoots.mp hL
      refine notMem_ag2Roots_of_scale hω (3 / 4) ?_ (by norm_num) (by norm_num) (by norm_num) hmem
      rw [bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Alpha_self]; ring
    · obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hS
      refine notMem_ag2Roots_of_scale hω (1 / 4) ?_ (by norm_num) (by norm_num) (by norm_num) hmem
      rw [bilinPair_smul_left, bilinPair_smul_right, bilinPair_ag2Beta_self]; ring

/-- Total multiplicity degree sum of `ag2Config ω hω m hm` equals `12 * m + 3`. -/
theorem ag2Config_degSum (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    (ag2Config ω hω m hm).degSum = 12 * m + 3 := by
  classical
  rw [RootConfig.degSum_eq_sum_reducedPosRoots, ag2Config_reducedPosRoots, g2PosRoots_def]
  have hdisj : Disjoint (g2LongPosRoots ω) (g2ShortPosRoots ω) :=
    (disjoint_g2LongRoots_g2ShortRoots hω).mono
      (by rw [g2LongRoots_def]; exact Finset.subset_union_left)
      (by rw [g2ShortRoots_def]; exact Finset.subset_union_left)
  rw [Finset.sum_union hdisj, g2LongPosRoots_def, g2ShortPosRoots_def,
    Finset.sum_image (fun i _ j _ hij ↦ ag2Alpha_injective hω hij),
    Finset.sum_image (fun i _ j _ hij ↦ ag2Beta_injective hω hij)]
  simp only [ag2Config_mult, ag2Mult_ag2Alpha, ag2Mult_two_smul_ag2Alpha hω,
    ag2Mult_ag2Beta hω, ag2Mult_two_smul_ag2Beta hω, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]
  omega

/-- Quasi-invariance shift set for a long root `ag2Alpha ω i` is `Finset.Icc 1 m`. -/
theorem ag2Config_axiomShifts_ag2Alpha (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) (i : Fin 3) :
    (ag2Config ω hω m hm).axiomShifts (ag2Alpha ω i) = Finset.Icc 1 m := by
  ext s; rw [RootConfig.mem_axiomShifts]
  simp only [ag2Config_mult, ag2Mult_ag2Alpha, ag2Mult_two_smul_ag2Alpha hω, Finset.mem_Icc]
  refine ⟨?_, Or.inl⟩; rintro (h | ⟨t, ht1, ht0, _⟩); · exact h
  · omega

/-- Quasi-invariance shift set for a short root `ag2Beta ω i` is
`Finset.Icc 1 (3 * m) ∪ {3 * m + 2}`. -/
theorem ag2Config_axiomShifts_ag2Beta (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) (i : Fin 3) :
    (ag2Config ω hω m hm).axiomShifts (ag2Beta ω i) = Finset.Icc 1 (3 * m) ∪ {3 * m + 2} := by
  ext s; rw [RootConfig.mem_axiomShifts]
  simp only [ag2Config_mult, ag2Mult_ag2Beta hω, ag2Mult_two_smul_ag2Beta hω,
    Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨t, ht1, ht2, rfl⟩)
    · exact Or.inl h
    · obtain rfl : t = 1 := by omega
      exact Or.inr rfl
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨1, le_rfl, le_rfl, rfl⟩

/-- Coupling constant for `2 • β_i` in `ag2Config`: `g_{2β_i} = 8 * ω ^ 2`. -/
theorem ag2Config_couplingConst_two_smul_ag2Beta (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (i : Fin 3) : (ag2Config ω hω m hm).couplingConst ((2 : ℂ) • ag2Beta ω i) = 8 * ω ^ 2 := by
  rw [RootConfig.couplingConst_def, ag2Config_mult, ag2Mult_two_smul_ag2Beta hω,
    ag2Mult_four_smul_ag2Beta hω, bilinPair_smul_left, bilinPair_smul_right,
    bilinPair_ag2Beta_self]
  norm_num; ring

/-- Coupling constant for `β_i` in `ag2Config`: `g_{β_i} = 9 * m * (m + 1) * ω ^ 2`. -/
theorem ag2Config_couplingConst_ag2Beta (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (i : Fin 3) :
    (ag2Config ω hω m hm).couplingConst (ag2Beta ω i) = 9 * (m : ℂ) * (m + 1 : ℂ) * ω ^ 2 := by
  rw [RootConfig.couplingConst_def, ag2Config_mult, ag2Mult_ag2Beta hω,
    ag2Mult_two_smul_ag2Beta hω, bilinPair_ag2Beta_self]
  push_cast; ring

/-- Coupling constant for `α_i` in `ag2Config`: `g_{α_i} = m * (m + 1) * (3 * ω ^ 2)`. -/
theorem ag2Config_couplingConst_ag2Alpha (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (i : Fin 3) :
    (ag2Config ω hω m hm).couplingConst (ag2Alpha ω i) =
      (m : ℂ) * (m + 1 : ℂ) * (3 * ω ^ 2) := by
  rw [RootConfig.couplingConst_def, ag2Config_mult, ag2Mult_ag2Alpha,
    ag2Mult_two_smul_ag2Alpha hω, bilinPair_ag2Alpha_self]
  push_cast; ring

/-- The subring $\mathcal{R}^a_{AG_2}$ of entire analytic functions on `ℂ²` satisfying the
$AG_2$ quasi-invariance conditions along $\langle \alpha_j, z \rangle = 0$ and
$\langle \beta_j, z \rangle = 0$. -/
def ag2QuasiInvariantSubring (ω : ℂ) (m : ℕ) : Subring ((Fin 2 → ℂ) → ℂ) where
  carrier :=
    {p | AnalyticOnNhd ℂ p Set.univ ∧
      (∀ j : Fin 3, ∀ s ∈ Finset.Icc 1 m, ∀ z : Fin 2 → ℂ,
        bilinPair (ag2Alpha ω j) z = 0 →
          p (z + (s : ℂ) • ag2Alpha ω j) = p (z - (s : ℂ) • ag2Alpha ω j)) ∧
      (∀ j : Fin 3, ∀ s ∈ Finset.Icc 1 (3 * m) ∪ {3 * m + 2}, ∀ z : Fin 2 → ℂ,
        bilinPair (ag2Beta ω j) z = 0 →
          p (z + (s : ℂ) • ag2Beta ω j) = p (z - (s : ℂ) • ag2Beta ω j))}
  mul_mem' {p q} hp hq := ⟨hp.1.mul hq.1,
    fun j s hs z hz ↦ by simp only [Pi.mul_apply]; rw [hp.2.1 j s hs z hz, hq.2.1 j s hs z hz],
    fun j s hs z hz ↦ by simp only [Pi.mul_apply]; rw [hp.2.2 j s hs z hz, hq.2.2 j s hs z hz]⟩
  one_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  add_mem' {p q} hp hq := ⟨hp.1.add hq.1,
    fun j s hs z hz ↦ by simp only [Pi.add_apply]; rw [hp.2.1 j s hs z hz, hq.2.1 j s hs z hz],
    fun j s hs z hz ↦ by simp only [Pi.add_apply]; rw [hp.2.2 j s hs z hz, hq.2.2 j s hs z hz]⟩
  zero_mem' := ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  neg_mem' {p} hp := ⟨hp.1.neg,
    fun j s hs z hz ↦ by simp only [Pi.neg_apply]; rw [hp.2.1 j s hs z hz],
    fun j s hs z hz ↦ by simp only [Pi.neg_apply]; rw [hp.2.2 j s hs z hz]⟩

@[simp]
theorem mem_ag2QuasiInvariantSubring {ω : ℂ} {m : ℕ} {p : (Fin 2 → ℂ) → ℂ} :
    p ∈ ag2QuasiInvariantSubring ω m ↔
      AnalyticOnNhd ℂ p Set.univ ∧
      (∀ j : Fin 3, ∀ s ∈ Finset.Icc 1 m, ∀ z : Fin 2 → ℂ,
        bilinPair (ag2Alpha ω j) z = 0 →
          p (z + (s : ℂ) • ag2Alpha ω j) = p (z - (s : ℂ) • ag2Alpha ω j)) ∧
      (∀ j : Fin 3, ∀ s ∈ Finset.Icc 1 (3 * m) ∪ {3 * m + 2}, ∀ z : Fin 2 → ℂ,
        bilinPair (ag2Beta ω j) z = 0 →
          p (z + (s : ℂ) • ag2Beta ω j) = p (z - (s : ℂ) • ag2Beta ω j)) :=
  Iff.rfl

/-- `ag2QuasiInvariantSubring ω m` coincides with `quasiInvariantAnalyticSubring` of
`ag2Config ω hω m hm`. -/
theorem ag2QuasiInvariantSubring_eq (ω : ℂ) (hω : ω ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    ag2QuasiInvariantSubring ω m =
      quasiInvariantAnalyticSubring (ag2Config ω hω m hm).reducedPosRoots
        (ag2Config ω hω m hm).axiomShifts := by
  ext p
  rw [mem_ag2QuasiInvariantSubring, mem_quasiInvariantAnalyticSubring, isQuasiInvariant_iff,
    ag2Config_reducedPosRoots]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hα, hβ⟩ γ hγ s hs z hz
    rcases mem_g2PosRoots.mp hγ with hL | hS
    · obtain ⟨j, rfl⟩ := mem_g2LongPosRoots.mp hL
      rw [ag2Config_axiomShifts_ag2Alpha] at hs; exact hα j s hs z hz
    · obtain ⟨j, rfl⟩ := mem_g2ShortPosRoots.mp hS
      rw [ag2Config_axiomShifts_ag2Beta] at hs; exact hβ j s hs z hz
  · intro h
    refine ⟨fun j s hs z hz ↦ ?_, fun j s hs z hz ↦ ?_⟩
    · exact h (ag2Alpha ω j) (mem_g2PosRoots.mpr (Or.inl (mem_g2LongPosRoots.mpr ⟨j, rfl⟩))) s
        (by rwa [ag2Config_axiomShifts_ag2Alpha]) z hz
    · exact h (ag2Beta ω j) (mem_g2PosRoots.mpr (Or.inr (mem_g2ShortPosRoots.mpr ⟨j, rfl⟩))) s
        (by rwa [ag2Config_axiomShifts_ag2Beta]) z hz

end ConfigAndQuasiInvariant

/-! ### 5. $(A, B)$ Coordinates and Coordinate Change Equivalence -/

section ABCoordinates

theorem ag2Beta_one_eq_half_AB (ω : ℂ) :
    ag2Beta ω 1 = (1 / 2 : ℂ) • ag2Alpha ω 0 + (1 / 2 : ℂ) • ag2Beta ω 0 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Beta_two_eq_half_AB (ω : ℂ) :
    ag2Beta ω 2 = (1 / 2 : ℂ) • ag2Alpha ω 0 - (1 / 2 : ℂ) • ag2Beta ω 0 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Alpha_one_eq_half_AB (ω : ℂ) :
    ag2Alpha ω 1 = (1 / 2 : ℂ) • ag2Alpha ω 0 - (3 / 2 : ℂ) • ag2Beta ω 0 := by
  ext k; fin_cases k <;> simp; ring
theorem ag2Alpha_two_eq_half_AB (ω : ℂ) :
    ag2Alpha ω 2 = (1 / 2 : ℂ) • ag2Alpha ω 0 + (3 / 2 : ℂ) • ag2Beta ω 0 := by
  ext k; fin_cases k <;> simp; ring

theorem bilinPair_ag2Beta_one_eq_AB (ω : ℂ) (z : Fin 2 → ℂ) :
    bilinPair (ag2Beta ω 1) z =
      (1 / 2 : ℂ) * bilinPair (ag2Alpha ω 0) z + (1 / 2 : ℂ) * bilinPair (ag2Beta ω 0) z := by
  rw [ag2Beta_one_eq_half_AB, bilinPair_add_left, bilinPair_smul_left, bilinPair_smul_left]
theorem bilinPair_ag2Beta_two_eq_AB (ω : ℂ) (z : Fin 2 → ℂ) :
    bilinPair (ag2Beta ω 2) z =
      (1 / 2 : ℂ) * bilinPair (ag2Alpha ω 0) z - (1 / 2 : ℂ) * bilinPair (ag2Beta ω 0) z := by
  rw [ag2Beta_two_eq_half_AB, bilinPair_sub_left, bilinPair_smul_left, bilinPair_smul_left]
theorem bilinPair_ag2Alpha_one_eq_AB (ω : ℂ) (z : Fin 2 → ℂ) :
    bilinPair (ag2Alpha ω 1) z =
      (1 / 2 : ℂ) * bilinPair (ag2Alpha ω 0) z - (3 / 2 : ℂ) * bilinPair (ag2Beta ω 0) z := by
  rw [ag2Alpha_one_eq_half_AB, bilinPair_sub_left, bilinPair_smul_left, bilinPair_smul_left]
theorem bilinPair_ag2Alpha_two_eq_AB (ω : ℂ) (z : Fin 2 → ℂ) :
    bilinPair (ag2Alpha ω 2) z =
      (1 / 2 : ℂ) * bilinPair (ag2Alpha ω 0) z + (3 / 2 : ℂ) * bilinPair (ag2Beta ω 0) z := by
  rw [ag2Alpha_two_eq_half_AB, bilinPair_add_left, bilinPair_smul_left, bilinPair_smul_left]

theorem dotLinearForm_ag2Beta_one_eq_AB (ω : ℂ) :
    MvPolynomial.dotLinearForm (ag2Beta ω 1) =
      (1 / 2 : ℂ) • MvPolynomial.dotLinearForm (ag2Alpha ω 0) +
        (1 / 2 : ℂ) • MvPolynomial.dotLinearForm (ag2Beta ω 0) := by
  rw [ag2Beta_one_eq_half_AB, MvPolynomial.dotLinearForm_add, MvPolynomial.dotLinearForm_smul,
    MvPolynomial.dotLinearForm_smul]
theorem dotLinearForm_ag2Beta_two_eq_AB (ω : ℂ) :
    MvPolynomial.dotLinearForm (ag2Beta ω 2) =
      (1 / 2 : ℂ) • MvPolynomial.dotLinearForm (ag2Alpha ω 0) -
        (1 / 2 : ℂ) • MvPolynomial.dotLinearForm (ag2Beta ω 0) := by
  rw [ag2Beta_two_eq_half_AB, sub_eq_add_neg, MvPolynomial.dotLinearForm_add,
    ← neg_one_smul ℂ, MvPolynomial.dotLinearForm_smul, MvPolynomial.dotLinearForm_smul,
    MvPolynomial.dotLinearForm_smul, neg_one_smul, sub_eq_add_neg]
theorem dotLinearForm_ag2Alpha_one_eq_AB (ω : ℂ) :
    MvPolynomial.dotLinearForm (ag2Alpha ω 1) =
      (1 / 2 : ℂ) • MvPolynomial.dotLinearForm (ag2Alpha ω 0) -
        (3 / 2 : ℂ) • MvPolynomial.dotLinearForm (ag2Beta ω 0) := by
  rw [ag2Alpha_one_eq_half_AB, sub_eq_add_neg, MvPolynomial.dotLinearForm_add,
    ← neg_one_smul ℂ, MvPolynomial.dotLinearForm_smul, MvPolynomial.dotLinearForm_smul,
    MvPolynomial.dotLinearForm_smul, neg_one_smul, sub_eq_add_neg]
theorem dotLinearForm_ag2Alpha_two_eq_AB (ω : ℂ) :
    MvPolynomial.dotLinearForm (ag2Alpha ω 2) =
      (1 / 2 : ℂ) • MvPolynomial.dotLinearForm (ag2Alpha ω 0) +
        (3 / 2 : ℂ) • MvPolynomial.dotLinearForm (ag2Beta ω 0) := by
  rw [ag2Alpha_two_eq_half_AB, MvPolynomial.dotLinearForm_add, MvPolynomial.dotLinearForm_smul,
    MvPolynomial.dotLinearForm_smul]

/-- The `ℂ`-algebra automorphism of `MvPolynomial (Fin 2) ℂ` implementing the $(A, B)$
coordinate change `X 0 ↦ ⟨α₁, z⟩`, `X 1 ↦ ⟨β₁, z⟩` for `ω ≠ 0`. -/
noncomputable def abCoordAlgEquiv (ω : ℂ) (hω : ω ≠ 0) :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.dotLinearForm (ag2Alpha ω 0), MvPolynomial.dotLinearForm (ag2Beta ω 0)]
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.C ω⁻¹ * MvPolynomial.X 1,
        MvPolynomial.C (ω * sqrt3C)⁻¹ * MvPolynomial.X 0]
  have hA : MvPolynomial.dotLinearForm (ag2Alpha ω 0) =
      MvPolynomial.C (ω * sqrt3C) * MvPolynomial.X 1 := by
    rw [MvPolynomial.dotLinearForm_def, Fin.sum_univ_two]; simp
  have hB : MvPolynomial.dotLinearForm (ag2Beta ω 0) = MvPolynomial.C ω * MvPolynomial.X 0 := by
    rw [MvPolynomial.dotLinearForm_def, Fin.sum_univ_two]; simp
  have hws : ω * sqrt3C ≠ 0 := mul_ne_zero hω sqrt3C_ne_zero
  have hφψ : φ.comp ψ = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i ↦ by
    fin_cases i
    · change φ (ψ (MvPolynomial.X 0)) = MvPolynomial.X 0
      dsimp [ψ]; rw [MvPolynomial.aeval_X]; dsimp
      rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C ω⁻¹ * φ (MvPolynomial.X 1) = MvPolynomial.X 0
      dsimp [φ]; rw [MvPolynomial.aeval_X]; dsimp
      rw [hB, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hω, map_one, one_mul]
    · change φ (ψ (MvPolynomial.X 1)) = MvPolynomial.X 1
      dsimp [ψ]; rw [MvPolynomial.aeval_X]; dsimp
      rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (ω * sqrt3C)⁻¹ * φ (MvPolynomial.X 0) = MvPolynomial.X 1
      dsimp [φ]; rw [MvPolynomial.aeval_X]; dsimp
      rw [hA, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hws, map_one, one_mul]
  have hψφ : ψ.comp φ = AlgHom.id ℂ _ := MvPolynomial.algHom_ext fun i ↦ by
    fin_cases i
    · change ψ (φ (MvPolynomial.X 0)) = MvPolynomial.X 0
      dsimp [φ]; rw [MvPolynomial.aeval_X]; dsimp
      rw [hA, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C (ω * sqrt3C) * ψ (MvPolynomial.X 1) = MvPolynomial.X 0
      dsimp [ψ]; rw [MvPolynomial.aeval_X]; dsimp
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hws, map_one, one_mul]
    · change ψ (φ (MvPolynomial.X 1)) = MvPolynomial.X 1
      dsimp [φ]; rw [MvPolynomial.aeval_X]; dsimp
      rw [hB, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      change MvPolynomial.C ω * ψ (MvPolynomial.X 0) = MvPolynomial.X 1
      dsimp [ψ]; rw [MvPolynomial.aeval_X]; dsimp
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hω, map_one, one_mul]
  AlgEquiv.ofAlgHom φ ψ hφψ hψφ

@[simp] theorem abCoordAlgEquiv_X_zero (ω : ℂ) (hω : ω ≠ 0) :
    abCoordAlgEquiv ω hω (MvPolynomial.X 0) = MvPolynomial.dotLinearForm (ag2Alpha ω 0) := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp
@[simp] theorem abCoordAlgEquiv_X_one (ω : ℂ) (hω : ω ≠ 0) :
    abCoordAlgEquiv ω hω (MvPolynomial.X 1) = MvPolynomial.dotLinearForm (ag2Beta ω 0) := by
  change MvPolynomial.aeval _ (MvPolynomial.X 1) = _; simp
@[simp] theorem abCoordAlgEquiv_symm_X_zero (ω : ℂ) (hω : ω ≠ 0) :
    (abCoordAlgEquiv ω hω).symm (MvPolynomial.X 0) = MvPolynomial.C ω⁻¹ * MvPolynomial.X 1 := by
  change MvPolynomial.aeval _ (MvPolynomial.X 0) = _; simp
@[simp] theorem abCoordAlgEquiv_symm_X_one (ω : ℂ) (hω : ω ≠ 0) :
    (abCoordAlgEquiv ω hω).symm (MvPolynomial.X 1) =
      MvPolynomial.C (ω * sqrt3C)⁻¹ * MvPolynomial.X 0 := by
  change MvPolynomial.aeval _ (MvPolynomial.X 1) = _; simp

/-- Evaluation of `abCoordAlgEquiv ω hω p` at `z` equals evaluation of `p` at
`(⟨α₁, z⟩, ⟨β₁, z⟩)`. -/
theorem eval_abCoordAlgEquiv (ω : ℂ) (hω : ω ≠ 0) (p : MvPolynomial (Fin 2) ℂ)
    (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (abCoordAlgEquiv ω hω p) =
      MvPolynomial.eval ![bilinPair (ag2Alpha ω 0) z, bilinPair (ag2Beta ω 0) z] p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.eval_C, MvPolynomial.eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]; congr 1
    fin_cases i <;> dsimp
    · rw [abCoordAlgEquiv_X_zero, eval_dotLinearForm_eq_bilinPair, MvPolynomial.eval_X]; rfl
    · rw [abCoordAlgEquiv_X_one, eval_dotLinearForm_eq_bilinPair, MvPolynomial.eval_X]; rfl

end ABCoordinates

end Papers.arxiv_2204_03677
