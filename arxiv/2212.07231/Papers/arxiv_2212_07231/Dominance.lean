module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Turner, Timo Berthold, Mathieu
   Besançon, Thorsten Koch, "Cutting Plane Selection with Analytic Centers and Multiregression",
   arXiv:2212.07231, https://arxiv.org/abs/2212.07231. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07231.Measures

/-!
# Cut Dominance, Feasible Rays, and Dominance Consistency

Formalization of Section 3.3 of Turner, Berthold, Besançon, and
Koch (`arXiv:2212.07231`): cut separation, polyhedral cut dominance, feasible rays, dominance
consistency of cut selection distance measures, and the dominance consistency propositions for
Euclidean hyperplane distances, efficacy, average efficacy, minimum efficacy, and directed
cutoff distance.

## Main declarations

- `CutsOff`, `CutDominates`, `IsFeasibleRay`, `IsDominanceConsistent`: cut separation
  $\beta < \alpha^\top x$, polyhedral cut dominance on `P`, feasible rays of `P`, and Definition 1
  (dominance consistency with respect to a candidate set of cuts).
- `dominanceConsistent_eucDist_hyperplane`, `dominanceConsistent_eff`,
  `dominanceConsistent_avgEff`: Proposition 1 establishing
  dominance consistency for Euclidean distance to the cut hyperplane, efficacy, and average
  efficacy when the orthogonal projection onto the lower-scoring cut lies in `P`.
- `dominanceConsistent_minEff`: Proposition 2 establishing dominance
  consistency for minimum efficacy over `S` when an active LP solution for the lower-scoring cut
  is separated and projects into `P`.
- `dominanceConsistent_directed`: Proposition 3 establishing
  dominance consistency for directed cutoff distance `dcd` toward a feasible point `xHat ∈ P`
  when `P` is convex and all candidate cuts separate `x` and are satisfied by `xHat`.

## Source correspondence

Corresponds to `main.tex`, Section 3.3 (`\label{subsec:properties}`,
lines 556–628):

- Lines 556–567 (Definition 1): `CutsOff`, `CutDominates`, `cutDominates_irrefl`,
  `cutDominates_asymm`, `not_cutDominates_of_exists_cutsOff_not_cutsOff`, `IsFeasibleRay`,
  `exists_isFeasibleRay_of_convex`, `IsDominanceConsistent`.
- Proposition 1 (`\label{prop:conseuclid}`, lines 578–598):
  `sub_le_eff_orthProj_of_eucDist_lt`, `cutsOff_orthProj_of_eucDist_lt`,
  `dominanceConsistent_eucDist_hyperplane`, `dominanceConsistent_eff`,
  `dominanceConsistent_avgEff`.
- Proposition 2 (`\label{prop:consmineff}`, lines 605–617): `dominanceConsistent_minEff`.
- Proposition 3 (`\label{prop:consdirected}`, lines 619–628):
  `dotProduct_dirProj_sub_eq_dcd_sub_mul`, `cutsOff_dirProj_of_dcd_lt`,
  `dominanceConsistent_directed`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter
open scoped Matrix BigOperators

namespace Papers.arxiv_2212_07231

/-! ### Cut separation, polyhedral dominance, feasible rays, and dominance consistency -/

section DominanceDefinitions

variable {n : Type*} [Fintype n]

/-- A cut `αᵀ z ≤ β` cuts off (separates) a point `x` when `β < α ⬝ᵥ x`. -/
def CutsOff (α : n → ℝ) (β : ℝ) (x : n → ℝ) : Prop :=
  β < α ⬝ᵥ x

/-- Definitional equality for `CutsOff`. -/
lemma cutsOff_def (α : n → ℝ) (β : ℝ) (x : n → ℝ) :
    CutsOff α β x = (β < α ⬝ᵥ x) :=
  rfl

/-- Unfolding equivalence for `CutsOff`. -/
@[simp, grind =]
lemma cutsOff_iff {α : n → ℝ} {β : ℝ} {x : n → ℝ} :
    CutsOff α β x ↔ β < α ⬝ᵥ x :=
  Iff.rfl

/-- Negation of `CutsOff α β x` is `α ⬝ᵥ x ≤ β`. -/
lemma not_cutsOff_iff {α : n → ℝ} {β : ℝ} {x : n → ℝ} :
    ¬ CutsOff α β x ↔ α ⬝ᵥ x ≤ β :=
  not_lt

/-- For `α ≠ 0`, a cut `(α, β)` does not cut off the orthogonal projection `orthProj α β x`. -/
theorem not_cutsOff_orthProj {α : n → ℝ} (hα : α ≠ 0) (β : ℝ) (x : n → ℝ) :
    ¬ CutsOff α β (orthProj α β x) := by
  rw [not_cutsOff_iff]
  exact (dotProduct_orthProj_eq hα β x).le

/-- Whenever `α ⬝ᵥ xHat < α ⬝ᵥ xLP`, a cut `(α, β)` does not cut off its directed projection
`dirProj α β xLP xHat`. -/
theorem not_cutsOff_dirProj {α : n → ℝ} {β : ℝ} {xLP xHat : n → ℝ}
    (hlt : α ⬝ᵥ xHat < α ⬝ᵥ xLP) :
    ¬ CutsOff α β (dirProj α β xLP xHat) := by
  rw [not_cutsOff_iff]
  exact (dotProduct_dirProj_eq hlt).le

/-- Cut `(αA, βA)` dominates cut `(αB, βB)` on `P` if every point of `P` cut off by `(αB, βB)`
is also cut off by `(αA, βA)`, and there exists at least one point of `P` cut off by `(αA, βA)`
but not by `(αB, βB)`. -/
def CutDominates (P : Set (n → ℝ)) (αA : n → ℝ) (βA : ℝ) (αB : n → ℝ) (βB : ℝ) : Prop :=
  (∀ z ∈ P, CutsOff αB βB z → CutsOff αA βA z) ∧
    (∃ z ∈ P, CutsOff αA βA z ∧ ¬ CutsOff αB βB z)

/-- Definitional equality for `CutDominates`. -/
lemma cutDominates_def (P : Set (n → ℝ)) (αA : n → ℝ) (βA : ℝ) (αB : n → ℝ) (βB : ℝ) :
    CutDominates P αA βA αB βB =
      ((∀ z ∈ P, CutsOff αB βB z → CutsOff αA βA z) ∧
        (∃ z ∈ P, CutsOff αA βA z ∧ ¬ CutsOff αB βB z)) :=
  rfl

/-- Unfolding equivalence for `CutDominates`. -/
@[simp, grind =]
lemma cutDominates_iff {P : Set (n → ℝ)} {αA : n → ℝ} {βA : ℝ} {αB : n → ℝ} {βB : ℝ} :
    CutDominates P αA βA αB βB ↔
      (∀ z ∈ P, CutsOff αB βB z → CutsOff αA βA z) ∧
        (∃ z ∈ P, CutsOff αA βA z ∧ ¬ CutsOff αB βB z) :=
  Iff.rfl

/-- If there exists `z ∈ P` cut off by `(αB, βB)` and not cut off by `(αA, βA)`, then
`(αA, βA)` cannot dominate `(αB, βB)` on `P`. -/
theorem not_cutDominates_of_exists_cutsOff_not_cutsOff {P : Set (n → ℝ)}
    {αA : n → ℝ} {βA : ℝ} {αB : n → ℝ} {βB : ℝ}
    (hex : ∃ z ∈ P, CutsOff αB βB z ∧ ¬ CutsOff αA βA z) :
    ¬ CutDominates P αA βA αB βB := by
  rintro ⟨hsub, _⟩
  obtain ⟨z, hzP, hzB, hzA⟩ := hex
  exact hzA (hsub z hzP hzB)

/-- Polyhedral cut dominance is irreflexive. -/
theorem cutDominates_irrefl (P : Set (n → ℝ)) (α : n → ℝ) (β : ℝ) :
    ¬ CutDominates P α β α β := by
  rintro ⟨_, z, _, hz1, hz2⟩
  exact hz2 hz1

/-- Polyhedral cut dominance is asymmetric. -/
theorem cutDominates_asymm {P : Set (n → ℝ)} {αA : n → ℝ} {βA : ℝ} {αB : n → ℝ} {βB : ℝ}
    (h : CutDominates P αA βA αB βB) :
    ¬ CutDominates P αB βB αA βA := by
  obtain ⟨_, z, hzP, hzA, hzB⟩ := h
  exact not_cutDominates_of_exists_cutsOff_not_cutsOff ⟨z, hzP, hzA, hzB⟩

/-- Polyhedral cut dominance is transitive. -/
theorem cutDominates_trans {P : Set (n → ℝ)} {αA : n → ℝ} {βA : ℝ} {αB : n → ℝ} {βB : ℝ}
    {αC : n → ℝ} {βC : ℝ}
    (hAB : CutDominates P αA βA αB βB) (hBC : CutDominates P αB βB αC βC) :
    CutDominates P αA βA αC βC := by
  refine ⟨fun z hzP hzC ↦ hAB.1 z hzP (hBC.1 z hzP hzC), ?_⟩
  obtain ⟨z, hzP, hzB, hzC⟩ := hBC.2
  exact ⟨z, hzP, hAB.1 z hzP hzB, hzC⟩

/-- Dominance consistency (Definition 1): a cut score `d` at `x` is dominance-consistent with
respect to `C` on `P` if whenever `d cB x < d cA x` for `cA, cB ∈ C`, cut `cB` does not
dominate cut `cA` on `P`. -/
def IsDominanceConsistent (P : Set (n → ℝ)) (d : (n → ℝ) × ℝ → (n → ℝ) → ℝ)
    (x : n → ℝ) (C : Set ((n → ℝ) × ℝ)) : Prop :=
  ∀ cA ∈ C, ∀ cB ∈ C, d cB x < d cA x → ¬ CutDominates P cB.1 cB.2 cA.1 cA.2

/-- Definitional equality for `IsDominanceConsistent`. -/
lemma isDominanceConsistent_def (P : Set (n → ℝ)) (d : (n → ℝ) × ℝ → (n → ℝ) → ℝ)
    (x : n → ℝ) (C : Set ((n → ℝ) × ℝ)) :
    IsDominanceConsistent P d x C =
      (∀ cA ∈ C, ∀ cB ∈ C, d cB x < d cA x → ¬ CutDominates P cB.1 cB.2 cA.1 cA.2) :=
  rfl

/-- Unfolding equivalence for `IsDominanceConsistent`. -/
@[simp, grind =]
lemma isDominanceConsistent_iff {P : Set (n → ℝ)} {d : (n → ℝ) × ℝ → (n → ℝ) → ℝ}
    {x : n → ℝ} {C : Set ((n → ℝ) × ℝ)} :
    IsDominanceConsistent P d x C ↔
      ∀ cA ∈ C, ∀ cB ∈ C, d cB x < d cA x → ¬ CutDominates P cB.1 cB.2 cA.1 cA.2 :=
  Iff.rfl

/-- Dominance consistency is downward-closed with respect to subsets of candidate cuts. -/
theorem isDominanceConsistent_mono_cuts {P : Set (n → ℝ)} {d : (n → ℝ) × ℝ → (n → ℝ) → ℝ}
    {x : n → ℝ} {C₁ C₂ : Set ((n → ℝ) × ℝ)} (hsub : C₁ ⊆ C₂)
    (h : IsDominanceConsistent P d x C₂) :
    IsDominanceConsistent P d x C₁ :=
  fun cA hcA cB hcB hlt ↦ h cA (hsub hcA) cB (hsub hcB) hlt

end DominanceDefinitions

section FeasibleRay

variable {n : Type*}

/-- A vector `r` is a feasible ray of `P` starting at `x` if `x ∈ P` and `x + lam • r ∈ P` for
some `lam > 0`. -/
def IsFeasibleRay (P : Set (n → ℝ)) (x r : n → ℝ) : Prop :=
  x ∈ P ∧ ∃ lam : ℝ, 0 < lam ∧ x + lam • r ∈ P

/-- Definitional equality for `IsFeasibleRay`. -/
lemma isFeasibleRay_def (P : Set (n → ℝ)) (x r : n → ℝ) :
    IsFeasibleRay P x r = (x ∈ P ∧ ∃ lam : ℝ, 0 < lam ∧ x + lam • r ∈ P) :=
  rfl

/-- Unfolding equivalence for `IsFeasibleRay`. -/
@[simp, grind =]
lemma isFeasibleRay_iff {P : Set (n → ℝ)} {x r : n → ℝ} :
    IsFeasibleRay P x r ↔ x ∈ P ∧ ∃ lam : ℝ, 0 < lam ∧ x + lam • r ∈ P :=
  Iff.rfl

/-- In a convex set `P` with more than one point, every point `x ∈ P` admits a nonzero feasible
ray. -/
theorem exists_isFeasibleRay_of_convex {P : Set (n → ℝ)} (hP : Convex ℝ P)
    (hnt : P.Nontrivial) {x : n → ℝ} (hx : x ∈ P) :
    ∃ r : n → ℝ, r ≠ 0 ∧ IsFeasibleRay P x r := by
  obtain ⟨y, hyP, hyx⟩ := hnt.exists_ne x
  refine ⟨y - x, sub_ne_zero.mpr hyx, hx, 1 / 2, by norm_num, ?_⟩
  have hcomb : x + (1 / 2 : ℝ) • (y - x) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hcomb]
  exact hP hx hyP (by norm_num) (by norm_num) (by norm_num)

end FeasibleRay

/-! ### Proposition 1: Dominance consistency of Euclidean distance and efficacy -/

section Proposition1

variable {n : Type*} [Fintype n]

/-- Quantitative separation bound from the proof of Proposition 1: when `αA ≠ 0` and
`βA ≤ αA ⬝ᵥ x`, the efficacy of `(αA, βA)` at `orthProj αB βB x` is at least the difference
between the Euclidean projection distances from `x` onto `(αA, βA)` and `(αB, βB)`. -/
theorem sub_le_eff_orthProj_of_eucDist_lt {αA : n → ℝ} (hαA : αA ≠ 0) {βA : ℝ}
    (αB : n → ℝ) (βB : ℝ) {x : n → ℝ} (hviolA : βA ≤ αA ⬝ᵥ x) :
    eucDist x (orthProj αA βA x) - eucDist x (orthProj αB βB x) ≤
      eff αA βA (orthProj αB βB x) := by
  have hposA : 0 < eucNorm αA := eucNorm_pos_iff.mpr hαA
  have heffA : eff αA βA x = eucDist x (orthProj αA βA x) :=
    eff_eq_eucDist_orthProj hαA hviolA
  have hdotA : αA ⬝ᵥ x - βA = eucDist x (orthProj αA βA x) * eucNorm αA :=
    (div_eq_iff hposA.ne').mp (eff_def αA βA x ▸ heffA)
  have hcs : αA ⬝ᵥ (x - orthProj αB βB x) ≤ eucNorm αA * eucDist x (orthProj αB βB x) :=
    dotProduct_le_eucNorm_mul αA (x - orthProj αB βB x)
  have hdiff : αA ⬝ᵥ orthProj αB βB x - βA =
      (αA ⬝ᵥ x - βA) - αA ⬝ᵥ (x - orthProj αB βB x) := by
    rw [dotProduct_sub]
    ring
  rw [eff_def, le_div_iff₀ hposA]
  linarith [mul_comm (eucNorm αA) (eucDist x (orthProj αB βB x))]

/-- If `(αA, βA)` cuts off `x` and `orthProj αB βB x` is strictly closer to `x` than
`orthProj αA βA x`, then `(αA, βA)` cuts off `orthProj αB βB x`. -/
theorem cutsOff_orthProj_of_eucDist_lt {αA : n → ℝ} (hαA : αA ≠ 0) {βA : ℝ}
    (αB : n → ℝ) (βB : ℝ) {x : n → ℝ} (hcutA : CutsOff αA βA x)
    (hdist : eucDist x (orthProj αB βB x) < eucDist x (orthProj αA βA x)) :
    CutsOff αA βA (orthProj αB βB x) := by
  have hsub := sub_le_eff_orthProj_of_eucDist_lt hαA αB βB hcutA.le
  have heff_pos : 0 < eff αA βA (orthProj αB βB x) := by linarith
  exact (eff_pos_iff hαA).mp heff_pos

/-- Pointwise efficacy comparison: if `αA ≠ 0`, `αB ≠ 0`, `CutsOff αB βB x`, and
`eff αB βB x < eff αA βA x`, then `(αA, βA)` cuts off `orthProj αB βB x`. -/
theorem cutsOff_orthProj_of_eff_lt {αA : n → ℝ} (hαA : αA ≠ 0) {βA : ℝ}
    {αB : n → ℝ} (hαB : αB ≠ 0) {βB : ℝ} {x : n → ℝ}
    (hcutB : CutsOff αB βB x) (heff : eff αB βB x < eff αA βA x) :
    CutsOff αA βA (orthProj αB βB x) := by
  have heffB_pos : 0 < eff αB βB x := (eff_pos_iff hαB).mpr hcutB
  have hcutA : CutsOff αA βA x := (eff_pos_iff hαA).mp (heffB_pos.trans heff)
  have hdist : eucDist x (orthProj αB βB x) < eucDist x (orthProj αA βA x) := by
    rw [← eff_eq_eucDist_orthProj hαB hcutB.le, ← eff_eq_eucDist_orthProj hαA hcutA.le]
    exact heff
  exact cutsOff_orthProj_of_eucDist_lt hαA αB βB hcutA hdist

/-- Proposition 1, Euclidean hyperplane distance form:
if every cut in `C` has nonzero normal and separates `x`, and for any `cA, cB ∈ C` with
`eucDist x (orthProj cB.1 cB.2 x) < eucDist x (orthProj cA.1 cA.2 x)` the projection
`orthProj cB.1 cB.2 x` lies in `P`, then the hyperplane Euclidean distance measure is
dominance-consistent with respect to `C` on `P`. -/
theorem dominanceConsistent_eucDist_hyperplane (P : Set (n → ℝ)) (x : n → ℝ)
    (C : Set ((n → ℝ) × ℝ))
    (hC : ∀ c ∈ C, c.1 ≠ 0 ∧ CutsOff c.1 c.2 x)
    (hproj : ∀ cA ∈ C, ∀ cB ∈ C,
      eucDist x (orthProj cB.1 cB.2 x) < eucDist x (orthProj cA.1 cA.2 x) →
        orthProj cB.1 cB.2 x ∈ P) :
    IsDominanceConsistent P (fun c z ↦ eucDist z (orthProj c.1 c.2 z)) x C := by
  intro cA hcA cB hcB hdist
  obtain ⟨hαA, hcutA⟩ := hC cA hcA
  obtain ⟨hαB, _⟩ := hC cB hcB
  refine not_cutDominates_of_exists_cutsOff_not_cutsOff
    ⟨orthProj cB.1 cB.2 x, hproj cA hcA cB hcB hdist, ?_, not_cutsOff_orthProj hαB cB.2 x⟩
  exact cutsOff_orthProj_of_eucDist_lt hαA cB.1 cB.2 hcutA hdist

/-- Proposition 1, efficacy form:
if every cut in `C` has nonzero normal, and whenever `eff cB.1 cB.2 x < eff cA.1 cA.2 x` the
smaller-efficacy cut `cB` separates `x` and `orthProj cB.1 cB.2 x ∈ P`, then `eff` is
dominance-consistent with respect to `C` on `P`. -/
theorem dominanceConsistent_eff (P : Set (n → ℝ)) (x : n → ℝ)
    (C : Set ((n → ℝ) × ℝ))
    (hα : ∀ c ∈ C, c.1 ≠ 0)
    (hproj : ∀ cA ∈ C, ∀ cB ∈ C,
      eff cB.1 cB.2 x < eff cA.1 cA.2 x →
        CutsOff cB.1 cB.2 x ∧ orthProj cB.1 cB.2 x ∈ P) :
    IsDominanceConsistent P (fun c z ↦ eff c.1 c.2 z) x C := by
  intro cA hcA cB hcB heff
  obtain ⟨hcutB, hpB⟩ := hproj cA hcA cB hcB heff
  refine not_cutDominates_of_exists_cutsOff_not_cutsOff
    ⟨orthProj cB.1 cB.2 x, hpB, ?_, not_cutsOff_orthProj (hα cB hcB) cB.2 x⟩
  exact cutsOff_orthProj_of_eff_lt (hα cA hcA) (hα cB hcB) hcutB heff

/-- Proposition 1, average efficacy form:
by linearity of efficacy (`avgEff_eq_eff_centroid`), `avgEff · · S` on a nonempty finite set `S`
is dominance-consistent with respect to `C` on `P` whenever the centroid `lpCentroid S` is
separated by the lower-scoring cut and its orthogonal projection onto that cut lies in `P`. -/
theorem dominanceConsistent_avgEff (P : Set (n → ℝ)) (S : Finset (n → ℝ))
    (hS : S.Nonempty) (x : n → ℝ) (C : Set ((n → ℝ) × ℝ))
    (hα : ∀ c ∈ C, c.1 ≠ 0)
    (hproj : ∀ cA ∈ C, ∀ cB ∈ C,
      avgEff cB.1 cB.2 S < avgEff cA.1 cA.2 S →
        CutsOff cB.1 cB.2 (lpCentroid S) ∧ orthProj cB.1 cB.2 (lpCentroid S) ∈ P) :
    IsDominanceConsistent P (fun c _ ↦ avgEff c.1 c.2 S) x C := by
  have heff := dominanceConsistent_eff P (lpCentroid S) C hα fun cA hcA cB hcB hlt ↦ by
    rw [← avgEff_eq_eff_centroid cB.1 cB.2 hS, ← avgEff_eq_eff_centroid cA.1 cA.2 hS] at hlt
    exact hproj cA hcA cB hcB hlt
  intro cA hcA cB hcB hlt
  dsimp only at hlt
  rw [avgEff_eq_eff_centroid cB.1 cB.2 hS, avgEff_eq_eff_centroid cA.1 cA.2 hS] at hlt
  exact heff cA hcA cB hcB hlt

end Proposition1

/-! ### Proposition 2: Dominance consistency of minimum efficacy -/

section Proposition2

variable {n : Type*} [Fintype n]

/-- Proposition 2:
minimum efficacy `minEff · · S hS` is dominance-consistent with respect to `C` on `P` if for
every `cA, cB ∈ C` with `minEff cB.1 cB.2 S hS < minEff cA.1 cA.2 S hS`, there exists an active
LP solution `x₀ ∈ activeLPPoints cB.1 cB.2 S hS` separated by `cB` whose orthogonal projection
`orthProj cB.1 cB.2 x₀` lies in `P`. -/
theorem dominanceConsistent_minEff (P : Set (n → ℝ)) (S : Finset (n → ℝ))
    (hS : S.Nonempty) (x : n → ℝ) (C : Set ((n → ℝ) × ℝ))
    (hα : ∀ c ∈ C, c.1 ≠ 0)
    (hproj : ∀ cA ∈ C, ∀ cB ∈ C,
      minEff cB.1 cB.2 S hS < minEff cA.1 cA.2 S hS →
        ∃ x₀ ∈ activeLPPoints cB.1 cB.2 S hS,
          CutsOff cB.1 cB.2 x₀ ∧ orthProj cB.1 cB.2 x₀ ∈ P) :
    IsDominanceConsistent P (fun c _ ↦ minEff c.1 c.2 S hS) x C := by
  intro cA hcA cB hcB hlt
  obtain ⟨x₀, hx₀_act, hx₀_cut, hx₀_proj⟩ := hproj cA hcA cB hcB hlt
  obtain ⟨hx₀S, heffB⟩ := mem_activeLPPoints_iff.mp hx₀_act
  have hleA : minEff cA.1 cA.2 S hS ≤ eff cA.1 cA.2 x₀ :=
    minEff_le cA.1 cA.2 hS hx₀S
  have heff_lt : eff cB.1 cB.2 x₀ < eff cA.1 cA.2 x₀ :=
    heffB.symm ▸ hlt.trans_le hleA
  refine not_cutDominates_of_exists_cutsOff_not_cutsOff
    ⟨orthProj cB.1 cB.2 x₀, hx₀_proj, ?_, not_cutsOff_orthProj (hα cB hcB) cB.2 x₀⟩
  exact cutsOff_orthProj_of_eff_lt (hα cA hcA) (hα cB hcB) hx₀_cut heff_lt

end Proposition2

/-! ### Proposition 3: Dominance consistency of directed cutoff distance -/

section Proposition3

variable {n : Type*} [Fintype n]

/-- Exact violation identity on the directed projection `dirProj αB βB x xHat`:
whenever `αA ⬝ᵥ xHat < αA ⬝ᵥ x`, the violation `αA ⬝ᵥ dirProj αB βB x xHat - βA` equals
`(dcd αA βA x xHat - dcd αB βB x xHat) * |αA ⬝ᵥ dirUnit x xHat|`. -/
theorem dotProduct_dirProj_sub_eq_dcd_sub_mul (αA : n → ℝ) (βA : ℝ) (αB : n → ℝ) (βB : ℝ)
    {x xHat : n → ℝ} (hltA : αA ⬝ᵥ xHat < αA ⬝ᵥ x) :
    αA ⬝ᵥ dirProj αB βB x xHat - βA =
      (dcd αA βA x xHat - dcd αB βB x xHat) * |αA ⬝ᵥ dirUnit x xHat| := by
  have hne : xHat ≠ x := fun h ↦ by subst h; exact lt_irrefl _ hltA
  have hnorm_pos : 0 < eucNorm (xHat - x) := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdot_neg : αA ⬝ᵥ dirUnit x xHat < 0 := by
    rw [dirUnit_def, dotProduct_smul, smul_eq_mul, dotProduct_sub]
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hnorm_pos) (sub_neg.mpr hltA)
  have habs_pos : 0 < |αA ⬝ᵥ dirUnit x xHat| := abs_pos.mpr hdot_neg.ne
  have hdot_eq : αA ⬝ᵥ dirUnit x xHat = -|αA ⬝ᵥ dirUnit x xHat| := by
    rw [abs_of_neg hdot_neg, neg_neg]
  have hdcdA : αA ⬝ᵥ x - βA = dcd αA βA x xHat * |αA ⬝ᵥ dirUnit x xHat| :=
    (div_eq_iff habs_pos.ne').mp (dcd_def αA βA x xHat).symm
  rw [dirProj_def, dotProduct_add, dotProduct_smul, smul_eq_mul, hdot_eq, abs_neg, abs_abs]
  linarith

/-- Whenever `αA ⬝ᵥ xHat < αA ⬝ᵥ x` and `dcd αB βB x xHat < dcd αA βA x xHat`, cut `(αA, βA)`
cuts off the directed projection `dirProj αB βB x xHat`. -/
theorem cutsOff_dirProj_of_dcd_lt {αA : n → ℝ} {βA : ℝ} {αB : n → ℝ} {βB : ℝ}
    {x xHat : n → ℝ} (hltA : αA ⬝ᵥ xHat < αA ⬝ᵥ x)
    (hdcd : dcd αB βB x xHat < dcd αA βA x xHat) :
    CutsOff αA βA (dirProj αB βB x xHat) := by
  have hne : xHat ≠ x := fun h ↦ by subst h; exact lt_irrefl _ hltA
  have hnorm_pos : 0 < eucNorm (xHat - x) := eucNorm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdot_ne : αA ⬝ᵥ dirUnit x xHat ≠ 0 := by
    rw [dirUnit_def, dotProduct_smul, smul_eq_mul, dotProduct_sub]
    exact mul_ne_zero (one_div_pos.mpr hnorm_pos).ne' (sub_ne_zero.mpr hltA.ne)
  have habs_pos : 0 < |αA ⬝ᵥ dirUnit x xHat| := abs_pos.mpr hdot_ne
  rw [cutsOff_iff, ← sub_pos, dotProduct_dirProj_sub_eq_dcd_sub_mul αA βA αB βB hltA]
  exact mul_pos (sub_pos.mpr hdcd) habs_pos

/-- Proposition 3:
directed cutoff distance `dcd · · x xHat` toward a feasible point `xHat ∈ P` is
dominance-consistent with respect to any set `C` of cuts on a convex set `P` containing `x` and
`xHat`, provided every cut in `C` cuts off `x` and is satisfied by `xHat`. -/
theorem dominanceConsistent_directed {P : Set (n → ℝ)} (hP : Convex ℝ P)
    {x xHat : n → ℝ} (hx : x ∈ P) (hxHat : xHat ∈ P)
    (C : Set ((n → ℝ) × ℝ))
    (hC : ∀ c ∈ C, CutsOff c.1 c.2 x ∧ c.1 ⬝ᵥ xHat ≤ c.2) :
    IsDominanceConsistent P (fun c z ↦ dcd c.1 c.2 z xHat) x C := by
  intro cA hcA cB hcB hdcd
  obtain ⟨hcutA, hhatA⟩ := hC cA hcA
  obtain ⟨hcutB, hhatB⟩ := hC cB hcB
  have hltA : cA.1 ⬝ᵥ xHat < cA.1 ⬝ᵥ x := hhatA.trans_lt hcutA
  have hltB : cB.1 ⬝ᵥ xHat < cB.1 ⬝ᵥ x := hhatB.trans_lt hcutB
  refine not_cutDominates_of_exists_cutsOff_not_cutsOff
    ⟨dirProj cB.1 cB.2 x xHat, dirProj_mem_of_convex hP hx hxHat hhatB hcutB, ?_,
      not_cutsOff_dirProj hltB⟩
  exact cutsOff_dirProj_of_dcd_lt hltA hdcd

end Proposition3

end Papers.arxiv_2212_07231
