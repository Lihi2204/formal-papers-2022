module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tereso del Río, Matthew England, "New
   heuristic to choose a cylindrical algebraic decomposition variable ordering motivated by
   complexity analysis", arXiv:2206.13480, https://arxiv.org/abs/2206.13480, DOI:
   https://doi.org/10.1007/978-3-031-14788-3_17. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13480.Defs
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Geometry.RealAlgebraic.Projection.Delineability
import TauCeti.Geometry.RealAlgebraic.Stack.Semialgebraic

/-!
# CAD Cell-Count Complexity Bounds and Dominant Term Analysis (`arXiv:2206.13480`)

This module formalizes the mathematical complexity analysis motivating the `mods` and `gmods`
heuristics in Section 1.1 and Section 3.1 of del Río and England (`arXiv:2206.13480`):

* **Real-root bound (`main.tex:158`)**: for any finite set `S` of polynomials, the number of
  distinct real roots of the non-nullified members with respect to variable `x` is at most the
  degree sum `D_x(S)` (Eq. 1), and every `TauCeti.Delineation` over a nonempty base satisfies
  `D.count ≤ degreeSum 0 F`.
* **Stack and lifting cell counts (`main.tex:60, 63, 162`)**: a strictly ordered stack of `k`
  sections over a nonempty base has exactly `2 * k + 1` cells, and lifting a CAD `𝒟` by stacks
  with at most `B` sections produces at most `𝒟.ncard * (2 * B + 1)` cells.
* **Final CAD cell upper bound (Eq. 2, `eq:maxcellsinfinalCAD`, `main.tex:164-167`)**: for every
  finite family `F` of real polynomials in `n` variables and every variable ordering
  `π : Equiv.Perm (Fin n)`, there exists a sign-invariant CAD `𝒞` relative to `π` whose cell
  count satisfies `𝒞.ncard ≤ ∏ i, (2 * D_0(S_i) + 1)` along the Collins projection chain (and
  similarly along any delineable projection chain `IsDelineableChain S`).
* **Sharpness / tightness**: for every degree tuple `d : Fin n → ℕ`, there exists a polynomial
  family with degree sums `d` whose minimal sign-invariant CAD has cardinality exactly
  `∏ i, (2 * d i + 1)`.
* **Dominant term (`mods`, Eq. 3, `eq:mods`, `main.tex:171-175`)**: exact powerset expansion of
  Eq. 2, bilateral comparison `2^n * mods < maxCellsBound ≤ 3^n * mods` for positive degree sums,
  asymptotic ratio `maxCellsBound / (2^n * mods) → 1`, and tie-breaking separation.

## Main results

* `Papers.arxiv_2206_13480.card_roots_eval_biUnion_le_degreeSum`
* `Papers.arxiv_2206_13480.delineation_count_le_degreeSum`
* `Papers.arxiv_2206_13480.ncard_stackCells_eq`, `ncard_biUnion_stackCells_eq_sum`,
  `ncard_biUnion_stackCells_le`
* `Papers.arxiv_2206_13480.exists_isCAD_one_signInvariant_ncard_le`
* `Papers.arxiv_2206_13480.exists_isCAD_signInvariant_ncard_le_collins`
* `Papers.arxiv_2206_13480.exists_isCAD_signInvariant_ncard_le_of_delineableChain`
* `Papers.arxiv_2206_13480.exists_sharp_cad_eq_maxCellsBound`
* `Papers.arxiv_2206_13480.maxCellsBoundOfDeg_eq_sum_powerset`,
  `two_pow_mul_mods_lt_maxCellsBound`, `maxCellsBound_le_three_pow_mul_mods`,
  `tendsto_maxCellsBound_div_mods`
-/

public section

open scoped BigOperators Polynomial
open Function MvPolynomial Set

namespace Papers.arxiv_2206_13480

/-! ### Real-Root Count Bounds (`main.tex:158`) -/

section RootBounds

/-- For any finite set `S` of univariate polynomials over an integral domain `R`, the number of
distinct roots of the nonzero polynomials in `S` is at most `∑ p ∈ S, p.natDegree`
(`main.tex:158`). -/
theorem card_roots_biUnion_le_sum_natDegree {R : Type*} [CommRing R] [IsDomain R]
    [DecidableEq R] (S : Finset R[X]) :
    (S.biUnion fun p ↦ p.roots.toFinset).card ≤ ∑ p ∈ S, p.natDegree := by
  calc
    (S.biUnion fun p ↦ p.roots.toFinset).card
        ≤ ∑ p ∈ S, p.roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ S, p.roots.card := Finset.sum_le_sum fun p _ ↦ Multiset.toFinset_card_le _
    _ ≤ ∑ p ∈ S, p.natDegree := Finset.sum_le_sum fun p _ ↦ Polynomial.card_roots' p

/-- Specializing a finite set `F` of multivariate polynomials in `n + 1` variables at any base
point `a ∈ ℝ ^ n`, the number of distinct real roots of all non-nullified fibers in variable `X 0`
is at most `degreeSum 0 F` (`main.tex:158`). -/
theorem card_roots_eval_biUnion_le_degreeSum {n : ℕ}
    (F : Finset (MvPolynomial (Fin (n + 1)) ℝ)) (a : Fin n → ℝ) :
    let _ := Classical.decEq ℝ
    (F.biUnion fun f ↦
      ((MvPolynomial.finSuccEquiv ℝ n f).map (MvPolynomial.eval a)).roots.toFinset).card ≤
      degreeSum 0 F := by
  classical
  calc
    (F.biUnion fun f ↦
      ((MvPolynomial.finSuccEquiv ℝ n f).map (MvPolynomial.eval a)).roots.toFinset).card
        ≤ ∑ f ∈ F,
          ((MvPolynomial.finSuccEquiv ℝ n f).map (MvPolynomial.eval a)).roots.toFinset.card :=
        Finset.card_biUnion_le
    _ ≤ ∑ f ∈ F, ((MvPolynomial.finSuccEquiv ℝ n f).map (MvPolynomial.eval a)).roots.card :=
        Finset.sum_le_sum fun f _ ↦ Multiset.toFinset_card_le _
    _ ≤ ∑ f ∈ F, (MvPolynomial.finSuccEquiv ℝ n f).natDegree :=
        Finset.sum_le_sum fun f _ ↦ Polynomial.card_roots_map_le_natDegree _
    _ = ∑ f ∈ F, f.degreeOf 0 :=
        Finset.sum_congr rfl fun f _ ↦ MvPolynomial.natDegree_finSuccEquiv f
    _ = degreeSum 0 F := sum_degreeOf_eq_degreeSum 0 F

/-- Any `TauCeti.Delineation` of `F.image (finSuccEquiv ℝ n)` over a nonempty base `C ⊆ ℝ ^ n`
has at most `degreeSum 0 F` root sections (`main.tex:158, 162`). -/
theorem delineation_count_le_degreeSum {n : ℕ}
    (F : Finset (MvPolynomial (Fin (n + 1)) ℝ))
    {C : Set (Fin n → ℝ)} (hC : C.Nonempty)
    [DecidableEq (MvPolynomial (Fin n) ℝ)[X]]
    (D : TauCeti.Delineation fun (p : F.image (MvPolynomial.finSuccEquiv ℝ n)) (x : C) ↦
      p.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x.1)) :
    D.count ≤ degreeSum 0 F := by
  classical
  obtain ⟨x₀, hx₀⟩ := hC
  let x : C := ⟨x₀, hx₀⟩
  let R : Finset ℝ := F.biUnion fun f ↦
    ((MvPolynomial.finSuccEquiv ℝ n f).map (MvPolynomial.eval x₀)).roots.toFinset
  have hinj : Injective fun i : Fin D.count ↦ D.root i x :=
    (D.strictMono_root x).injective
  have hsub : Finset.univ.image (fun i : Fin D.count ↦ D.root i x) ⊆ R := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨p, hppos⟩ := D.exists_multiplicity_pos i
    have hmult : 0 < (p.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x₀)).rootMultiplicity
        (D.root i x) := by
      have hr := D.rootMultiplicity_root p i x
      exact hr.symm ▸ hppos
    have hmem : D.root i x ∈ (p.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x₀)).roots := by
      rw [← Multiset.count_pos, Polynomial.count_roots]
      exact hmult
    obtain ⟨f, hf, hfp⟩ := Finset.mem_image.mp p.2
    refine Finset.mem_biUnion.mpr ⟨f, hf, ?_⟩
    rw [Multiset.mem_toFinset]
    have hmap : p.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x₀) =
        (MvPolynomial.finSuccEquiv ℝ n f).map (MvPolynomial.eval x₀) := by
      rw [← hfp]
      congr 1
    rwa [← hmap]
  calc
    D.count = (Finset.univ : Finset (Fin D.count)).card := by simp
    _ = (Finset.univ.image fun i : Fin D.count ↦ D.root i x).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ R.card := Finset.card_le_card hsub
    _ ≤ degreeSum 0 F := card_roots_eval_biUnion_le_degreeSum F x₀

end RootBounds

/-! ### Stack and CAD Cell-Count Formulas (`main.tex:60, 63, 162`) -/

section StackCellCounts

/-- A stack of `k` sections over any base `C` has at most `2 * k + 1` cells. -/
theorem ncard_stackCells_le {n k : ℕ} {α : Type*} [LinearOrder α]
    (C : Set (Fin n → α)) (θ : Fin k → C → α) :
    (TauCeti.stackCells C θ).ncard ≤ 2 * k + 1 := by
  classical
  let s₁ : Finset (Set (Fin (n + 1) → α)) :=
    Finset.univ.image fun i : Fin k ↦ TauCeti.cylinder C '' TauCeti.sectionSet θ i
  let s₂ : Finset (Set (Fin (n + 1) → α)) :=
    Finset.univ.image fun j : Fin (k + 1) ↦ TauCeti.cylinder C '' TauCeti.sectorSet θ j
  have hEq : TauCeti.stackCells C θ = (↑(s₁ ∪ s₂) : Set (Set (Fin (n + 1) → α))) := by
    ext E
    simp only [TauCeti.mem_stackCells, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      Finset.mem_image, Finset.mem_univ, true_and, s₁, s₂]
  rw [hEq, Set.ncard_coe_finset]
  calc
    (s₁ ∪ s₂).card ≤ s₁.card + s₂.card := Finset.card_union_le s₁ s₂
    _ ≤ (Finset.univ : Finset (Fin k)).card + (Finset.univ : Finset (Fin (k + 1))).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * k + 1 := by
        simp only [Finset.card_univ, Fintype.card_fin]
        omega

/-- A strictly ordered real stack of `k` sections over a nonempty base `C ⊆ ℝ ^ n` has exact
cardinality `2 * k + 1` (`main.tex:60, 162`). -/
theorem ncard_stackCells_eq {n k : ℕ} {C : Set (Fin n → ℝ)} (hC : C.Nonempty)
    {θ : Fin k → C → ℝ} (hθ : ∀ x, StrictMono fun i ↦ θ i x) :
    (TauCeti.stackCells C θ).ncard = 2 * k + 1 := by
  classical
  have : Nonempty C := hC.to_subtype
  let f₁ : Fin k → Set (Fin (n + 1) → ℝ) :=
    fun i ↦ TauCeti.cylinder C '' TauCeti.sectionSet θ i
  let f₂ : Fin (k + 1) → Set (Fin (n + 1) → ℝ) :=
    fun j ↦ TauCeti.cylinder C '' TauCeti.sectorSet θ j
  let s₁ : Finset (Set (Fin (n + 1) → ℝ)) := Finset.univ.image f₁
  let s₂ : Finset (Set (Fin (n + 1) → ℝ)) := Finset.univ.image f₂
  have hf₁ : Injective f₁ := by
    intro i₁ i₂ h
    by_contra hne
    have hdisj : Disjoint (f₁ i₁) (f₁ i₂) := by
      rw [Set.disjoint_image_iff TauCeti.cylinder_injective]
      exact TauCeti.pairwise_disjoint_sectionSet (fun x ↦ (hθ x).injective) hne
    have hneE : (f₁ i₁).Nonempty := (TauCeti.sectionSet_nonempty θ i₁).image _
    rw [h] at hdisj
    exact hneE.ne_empty (disjoint_self.mp (h ▸ hdisj))
  have hf₂ : Injective f₂ := by
    intro j₁ j₂ h
    by_contra hne
    have hdisj : Disjoint (f₂ j₁) (f₂ j₂) := by
      rw [Set.disjoint_image_iff TauCeti.cylinder_injective]
      exact TauCeti.pairwise_disjoint_sectorSet θ hne
    have hneE : (f₂ j₁).Nonempty := (TauCeti.sectorSet_nonempty hθ j₁).image _
    rw [h] at hdisj
    exact hneE.ne_empty (disjoint_self.mp (h ▸ hdisj))
  have hdisj₁₂ : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro E hE₁ hE₂
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hE₁
    obtain ⟨j, -, hij⟩ := Finset.mem_image.mp hE₂
    have hdisj : Disjoint (f₁ i) (f₂ j) := by
      rw [Set.disjoint_image_iff TauCeti.cylinder_injective]
      exact TauCeti.disjoint_sectionSet_sectorSet θ i j
    have hneE : (f₁ i).Nonempty := (TauCeti.sectionSet_nonempty θ i).image _
    rw [hij] at hdisj
    exact hneE.ne_empty (disjoint_self.mp hdisj)
  have hEq : TauCeti.stackCells C θ = (↑(s₁ ∪ s₂) : Set (Set (Fin (n + 1) → ℝ))) := by
    ext E
    simp only [TauCeti.mem_stackCells, Finset.coe_union, Set.mem_union, Finset.mem_coe,
      Finset.mem_image, Finset.mem_univ, true_and, s₁, s₂, f₁, f₂]
  rw [hEq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj₁₂,
    Finset.card_image_of_injective _ hf₁, Finset.card_image_of_injective _ hf₂,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Lifting a CAD `𝒟` of `ℝ ^ n` by semialgebraic stacks `θ C` of heights `k C` yields a CAD whose
exact cell count is `∑ C ∈ 𝒟, (2 * k C + 1)` (`main.tex:63, 162`). -/
theorem ncard_biUnion_stackCells_eq_sum {n : ℕ} {𝒟 : Set (Set (Fin n → ℝ))}
    (h𝒟 : TauCeti.IsCAD n 𝒟)
    (k : Set (Fin n → ℝ) → ℕ)
    (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ)
    (hθ : ∀ C ∈ 𝒟, TauCeti.IsSemialgebraicStack C (θ C)) :
    (⋃ C ∈ 𝒟, TauCeti.stackCells C (θ C)).ncard =
      ∑ C ∈ h𝒟.finite.toFinset, (2 * k C + 1) := by
  classical
  let f : Set (Fin n → ℝ) → Finset (Set (Fin (n + 1) → ℝ)) :=
    fun C ↦ (TauCeti.finite_stackCells C (θ C)).toFinset
  have hEq : (⋃ C ∈ 𝒟, TauCeti.stackCells C (θ C)) =
      (↑(h𝒟.finite.toFinset.biUnion f) : Set (Set (Fin (n + 1) → ℝ))) := by
    ext E
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_coe, Finset.mem_biUnion,
      Set.Finite.mem_toFinset, f]
  have hdisj : Set.PairwiseDisjoint (h𝒟.finite.toFinset : Set (Set (Fin n → ℝ))) f := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro E hE₁ hE₂
    have hC₁' : C₁ ∈ 𝒟 := (Set.Finite.mem_toFinset _).mp hC₁
    have hC₂' : C₂ ∈ 𝒟 := (Set.Finite.mem_toFinset _).mp hC₂
    have hE₁' : E ∈ TauCeti.stackCells C₁ (θ C₁) := (Set.Finite.mem_toFinset _).mp hE₁
    have hE₂' : E ∈ TauCeti.stackCells C₂ (θ C₂) := (Set.Finite.mem_toFinset _).mp hE₂
    have ht₁ := TauCeti.image_tail_of_mem_stackCells (hθ C₁ hC₁').strictMono hE₁'
    have ht₂ := TauCeti.image_tail_of_mem_stackCells (hθ C₂ hC₂').strictMono hE₂'
    exact hne (ht₁.symm.trans ht₂)
  rw [hEq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hC' : C ∈ 𝒟 := (Set.Finite.mem_toFinset _).mp hC
  have hneC : C.Nonempty := (h𝒟.isConnected hC').nonempty
  have hcard : (f C).card = (TauCeti.stackCells C (θ C)).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [f]
  rw [hcard, ncard_stackCells_eq hneC (hθ C hC').strictMono]

/-- If every stack lifted over a CAD `𝒟` has at most `B` sections, the resulting CAD has at most
`𝒟.ncard * (2 * B + 1)` cells (`main.tex:162`). -/
theorem ncard_biUnion_stackCells_le {n : ℕ} {𝒟 : Set (Set (Fin n → ℝ))}
    (h𝒟 : TauCeti.IsCAD n 𝒟)
    (k : Set (Fin n → ℝ) → ℕ)
    (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ)
    (hθ : ∀ C ∈ 𝒟, TauCeti.IsSemialgebraicStack C (θ C))
    {B : ℕ} (hk : ∀ C ∈ 𝒟, k C ≤ B) :
    (⋃ C ∈ 𝒟, TauCeti.stackCells C (θ C)).ncard ≤ 𝒟.ncard * (2 * B + 1) := by
  rw [ncard_biUnion_stackCells_eq_sum h𝒟 k θ hθ]
  have h𝒟card : h𝒟.finite.toFinset.card = 𝒟.ncard := by
    rw [← Set.ncard_coe_finset]
    simp
  calc
    ∑ C ∈ h𝒟.finite.toFinset, (2 * k C + 1)
        ≤ ∑ _C ∈ h𝒟.finite.toFinset, (2 * B + 1) :=
        Finset.sum_le_sum fun C hC ↦ by
          have := hk C ((Set.Finite.mem_toFinset _).mp hC)
          omega
    _ = h𝒟.finite.toFinset.card * (2 * B + 1) := by simp
    _ = 𝒟.ncard * (2 * B + 1) := by rw [h𝒟card]

end StackCellCounts

/-! ### Equation (2): Final CAD Cell Upper Bound (`eq:maxcellsinfinalCAD`, `main.tex:160-167`) -/

section MainComplexityBound

/-- Helper: Collins projection chain of `F` in standard variable ordering satisfies the recursive
product factorization of `maxCellsBound`. -/
private lemma maxCellsBound_collinsProjChain_succ {n : ℕ}
    (F : Finset (MvPolynomial (Fin (n + 1)) ℝ)) :
    maxCellsBound (collinsProjChain F (Equiv.refl (Fin (n + 1)))) =
      maxCellsBound (collinsProjChain (collinsStep F) (Equiv.refl (Fin n))) *
        (2 * degreeSum 0 F + 1) := by
  classical
  have hren : ∀ {m : ℕ} (G : Finset (MvPolynomial (Fin m) ℝ)),
      G.image (MvPolynomial.rename (Equiv.refl (Fin m)).symm) = G := by
    intro m G
    ext p
    simp [MvPolynomial.rename_id]
  rw [maxCellsBound_succ]
  congr 1
  · rw [maxCellsBound_eq_ofDeg, maxCellsBound_eq_ofDeg, maxCellsBoundOfDeg_eq_prod,
      maxCellsBoundOfDeg_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [collinsProjChain_apply, hren, Fin.val_castSucc, collinsLevel_castSucc]
  · simp only [collinsProjChain_apply, hren, Fin.val_last, collinsLevel_top]

/-- **Equation (2) for Collins CAD in standard coordinate ordering**: every finite set `F` of real
polynomials in `n` variables admits a sign-invariant `TauCeti.IsCAD n 𝒞` whose cardinality is
bounded above by `∏ i, (2 * D_0(S_i) + 1)` along its Collins projection chain
(`eq:maxcellsinfinalCAD`, `main.tex:164-167`). -/
theorem exists_isCAD_signInvariant_ncard_le_collins_std {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞, TauCeti.IsCAD n 𝒞 ∧
      (∀ f ∈ F, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x f) E) ∧
      𝒞.ncard ≤ maxCellsBound (collinsProjChain F (Equiv.refl (Fin n))) := by
  induction n with
  | zero =>
    refine ⟨{univ}, .zero, fun f _ E hE ↦ ?_, ?_⟩
    · rw [Set.mem_singleton_iff.mp hE]
      exact subsingleton_of_subsingleton.signInvariant
    · simp
  | succ n ih =>
    classical
    let G := F.image (MvPolynomial.finSuccEquiv ℝ n)
    have hFG : ∀ {f}, f ∈ F → MvPolynomial.finSuccEquiv ℝ n f ∈ G :=
      fun hf ↦ Finset.mem_image_of_mem _ hf
    have hstep : collinsStep F = G.collinsProjection := collinsStep_eq F
    obtain ⟨𝒟, h𝒟, hproj, h𝒟card⟩ := ih (collinsStep F)
    have hstack (C : Set (Fin n → ℝ)) :
        ∃ k, ∃ θ : Fin k → C → ℝ, C ∈ 𝒟 →
          TauCeti.IsSemialgebraicStack C θ ∧
          k ≤ degreeSum 0 F ∧
          ∀ E ∈ TauCeti.stackCells C θ, ∀ f ∈ F,
            TauCeti.SignInvariant (fun y ↦ MvPolynomial.eval y f) E := by
      by_cases hC : C ∈ 𝒟
      · obtain ⟨D⟩ := TauCeti.nonempty_delineation_of_signInvariant_collinsProjection
          (φ := RingHom.id ℝ) (h𝒟.isConnected hC).isPreconnected fun q hq ↦ by
            simpa only [MvPolynomial.eval₂_id] using hproj q (hstep.symm ▸ hq) C hC
        refine ⟨D.count, D.root, fun _ ↦
          ⟨D.isSemialgebraicStack (h𝒟.isSemialgebraic hC),
            delineation_count_le_degreeSum F (h𝒟.isConnected hC).nonempty D,
            fun E hE f hf ↦ ?_⟩⟩
        simpa only [MvPolynomial.eval₂_id] using D.signInvariant_eval₂_of_mem_stackCells (hFG hf) hE
      · exact ⟨0, Fin.elim0, fun h ↦ (hC h).elim⟩
    choose k θ hθ using hstack
    refine ⟨⋃ C ∈ 𝒟, TauCeti.stackCells C (θ C),
      .succ k θ h𝒟 (fun C hC ↦ (hθ C hC).1), ?_, ?_⟩
    · intro f hf E hE
      obtain ⟨C, hC, hEC⟩ := Set.mem_iUnion₂.mp hE
      exact (hθ C hC).2.2 E hEC f hf
    · calc
        (⋃ C ∈ 𝒟, TauCeti.stackCells C (θ C)).ncard
            ≤ 𝒟.ncard * (2 * degreeSum 0 F + 1) :=
            ncard_biUnion_stackCells_le h𝒟 k θ (fun C hC ↦ (hθ C hC).1) (fun C hC ↦ (hθ C hC).2.1)
        _ ≤ maxCellsBound (collinsProjChain (collinsStep F) (Equiv.refl (Fin n))) *
              (2 * degreeSum 0 F + 1) :=
            Nat.mul_le_mul_right _ h𝒟card
        _ = maxCellsBound (collinsProjChain F (Equiv.refl (Fin (n + 1)))) :=
            (maxCellsBound_collinsProjChain_succ F).symm

/-- **First lifting step (`main.tex:60, 162`)**: any finite set `S₁` of real polynomials in one
variable admits a sign-invariant CAD of `ℝ ^ 1` with at most `2 * D_{x_1}(S₁) + 1` cells. -/
theorem exists_isCAD_one_signInvariant_ncard_le
    (S₁ : Finset (MvPolynomial (Fin 1) ℝ)) :
    ∃ 𝒞, TauCeti.IsCAD 1 𝒞 ∧
      (∀ f ∈ S₁, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x f) E) ∧
      𝒞.ncard ≤ 2 * degreeSum 0 S₁ + 1 := by
  obtain ⟨𝒞, h𝒞, hsign, hcard⟩ := exists_isCAD_signInvariant_ncard_le_collins_std S₁
  refine ⟨𝒞, h𝒞, hsign, ?_⟩
  rw [maxCellsBound_collinsProjChain_succ, maxCellsBound_zero, one_mul] at hcard
  exact hcard

/-- **Main Complexity Bound Theorem (Eq. 2, `eq:maxcellsinfinalCAD`, `main.tex:164-167`)**:
for any finite set `F` of real polynomials in `n` variables and any variable ordering
`π : Equiv.Perm (Fin n)`, there exists a sign-invariant CAD `𝒞` of `ℝ ^ n` relative to `π` whose
cardinality satisfies `𝒞.ncard ≤ ∏_{i=1}^n (2 * D_{x_i}(S_i) + 1)` along the Collins projection
chain for ordering `π`. -/
theorem exists_isCAD_signInvariant_ncard_le_collins {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℝ)) (π : Equiv.Perm (Fin n)) :
    ∃ 𝒞, IsCADForOrdering π 𝒞 ∧
      (∀ f ∈ F, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x f) E) ∧
      𝒞.ncard ≤ maxCellsBound (collinsProjChain F π) := by
  classical
  let Fπ := F.image (MvPolynomial.rename π.symm)
  obtain ⟨𝒟, h𝒟, hsign𝒟, hcard𝒟⟩ := exists_isCAD_signInvariant_ncard_le_collins_std Fπ
  have hchain : collinsProjChain Fπ (Equiv.refl (Fin n)) = collinsProjChain F π := by
    funext i
    simp [collinsProjChain_apply, Fπ, MvPolynomial.rename_id]
  obtain ⟨hCAD, hncard⟩ := isCADForOrdering_pullback (π := π) h𝒟
  refine ⟨(fun E' ↦ (fun x : Fin n → ℝ ↦ x ∘ π.symm) '' E') '' 𝒟, hCAD, ?_, ?_⟩
  · rintro f hf _ ⟨E', hE', rfl⟩
    exact signInvariant_pullback (hsign𝒟 _ (Finset.mem_image_of_mem _ hf) E' hE')
  · rw [hncard, ← hchain]
    exact hcard𝒟

/-- Every Collins projection chain is delineable (`IsDelineableChain`). -/
theorem isDelineableChain_collinsProjChain {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℝ)) (π : Equiv.Perm (Fin n)) :
    IsDelineableChain (collinsProjChain F π) := by
  classical
  rw [isDelineableChain_iff]
  intro k hk C hC hsign
  let Fπ := F.image (MvPolynomial.rename π.symm)
  have hstep : ∀ (m : ℕ) (H : Finset (MvPolynomial (Fin m) ℝ)) (j : ℕ) (hj : j + 1 < m),
      collinsLevel H j (Nat.lt_of_succ_lt hj) =
        collinsStep (collinsLevel H (j + 1) hj) := by
    intro m
    induction m with
    | zero => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | succ m ihm =>
      intro H j hj
      by_cases hjm : j + 1 = m
      · rcases hjm with rfl
        have hlt : j < j + 1 := Nat.lt_succ_self j
        have h1 : collinsLevel H j (Nat.lt_succ_of_lt hlt) =
            collinsLevel (collinsStep H) j hlt :=
          collinsLevel_castSucc H ⟨j, hlt⟩
        rw [h1, collinsLevel_top, collinsLevel_top]
      · have hlt1 : j + 1 < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm
        have hlt0 : j < m := Nat.lt_of_succ_lt hlt1
        have h1 : collinsLevel H j (Nat.lt_succ_of_lt hlt0) =
            collinsLevel (collinsStep H) j hlt0 :=
          collinsLevel_castSucc H ⟨j, hlt0⟩
        have h2 : collinsLevel H (j + 1) hj =
            collinsLevel (collinsStep H) (j + 1) hlt1 :=
          collinsLevel_castSucc H ⟨j + 1, hlt1⟩
        rw [h1, h2]
        exact ihm (collinsStep H) j hlt1
  have hS : collinsProjChain F π ⟨k, Nat.lt_of_succ_lt hk⟩ =
      collinsStep (collinsProjChain F π ⟨k + 1, hk⟩) := by
    rw [collinsProjChain_apply, collinsProjChain_apply]
    exact hstep n Fπ k hk
  refine TauCeti.nonempty_delineation_of_signInvariant_collinsProjection
    (φ := RingHom.id ℝ) hC fun q hq ↦ ?_
  have hq' : q ∈ collinsProjChain F π ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    rw [hS, collinsStep_eq]
    convert hq
  simpa only [MvPolynomial.eval₂_id] using hsign q hq'

/-- **General Delineable Projection Chain Bound (Eq. 2, `main.tex:160-167`)**:
for any delineable projection chain `S : ProjChain (n + 1) ℝ` (covering Collins, McCallum, or any
valid CAD projection operator), there exists a sign-invariant CAD `𝒞` of `ℝ ^ (n + 1)` for the
input set `S (Fin.last n)` with `𝒞.ncard ≤ maxCellsBound S`. -/
theorem exists_isCAD_signInvariant_ncard_le_of_delineableChain {n : ℕ}
    {S : ProjChain (n + 1) ℝ} (hS : IsDelineableChain S) :
    ∃ 𝒞, TauCeti.IsCAD (n + 1) 𝒞 ∧
      (∀ f ∈ S (Fin.last n), ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x f) E) ∧
      𝒞.ncard ≤ maxCellsBound S := by
  induction n with
  | zero =>
    obtain ⟨𝒞, h𝒞, hsign, hcard⟩ := exists_isCAD_one_signInvariant_ncard_le (S 0)
    refine ⟨𝒞, h𝒞, hsign, ?_⟩
    rw [maxCellsBound_eq_ofDeg, maxCellsBoundOfDeg_eq_prod]
    simpa using hcard
  | succ n ih =>
    classical
    let S' : ProjChain (n + 1) ℝ := fun i ↦ S i.castSucc
    have hS' : IsDelineableChain S' := by
      rw [isDelineableChain_iff]
      intro k hk C hC hsign
      exact (isDelineableChain_iff S).mp hS k (Nat.lt_succ_of_lt hk) C hC hsign
    obtain ⟨𝒟, h𝒟, hsign𝒟, hcard𝒟⟩ := ih hS'
    let F := S (Fin.last (n + 1))
    let _ := Classical.decEq (Polynomial (MvPolynomial (Fin (n + 1)) ℝ))
    let G := F.image (MvPolynomial.finSuccEquiv ℝ (n + 1))
    have hFG : ∀ {f}, f ∈ F → MvPolynomial.finSuccEquiv ℝ (n + 1) f ∈ G :=
      fun hf ↦ Finset.mem_image_of_mem _ hf
    have hstack (C : Set (Fin (n + 1) → ℝ)) :
        ∃ k, ∃ θ : Fin k → C → ℝ, C ∈ 𝒟 →
          TauCeti.IsSemialgebraicStack C θ ∧
          k ≤ degreeSum 0 F ∧
          ∀ E ∈ TauCeti.stackCells C θ, ∀ f ∈ F,
            TauCeti.SignInvariant (fun y ↦ MvPolynomial.eval y f) E := by
      by_cases hC : C ∈ 𝒟
      · obtain ⟨D⟩ := (isDelineableChain_iff S).mp hS n (Nat.lt_succ_self (n + 1)) C
          (h𝒟.isConnected hC).isPreconnected (fun q hq ↦ hsign𝒟 q hq C hC)
        refine ⟨D.count, D.root, fun _ ↦
          ⟨D.isSemialgebraicStack (h𝒟.isSemialgebraic hC),
            delineation_count_le_degreeSum F (h𝒟.isConnected hC).nonempty D,
            fun E hE f hf ↦ ?_⟩⟩
        simpa only [Fin.val_last, MvPolynomial.eval₂_id] using
          D.signInvariant_eval₂_of_mem_stackCells (F := G) (hFG hf) hE
      · exact ⟨0, Fin.elim0, fun h ↦ (hC h).elim⟩
    choose k θ hθ using hstack
    refine ⟨⋃ C ∈ 𝒟, TauCeti.stackCells C (θ C),
      .succ k θ h𝒟 (fun C hC ↦ (hθ C hC).1), ?_, ?_⟩
    · intro f hf E hE
      obtain ⟨C, hC, hEC⟩ := Set.mem_iUnion₂.mp hE
      exact (hθ C hC).2.2 E hEC f hf
    · rw [maxCellsBound_succ]
      calc
        (⋃ C ∈ 𝒟, TauCeti.stackCells C (θ C)).ncard
            ≤ 𝒟.ncard * (2 * degreeSum 0 F + 1) :=
            ncard_biUnion_stackCells_le h𝒟 k θ (fun C hC ↦ (hθ C hC).1) (fun C hC ↦ (hθ C hC).2.1)
        _ ≤ maxCellsBound S' * (2 * degreeSum 0 F + 1) :=
            Nat.mul_le_mul_right _ hcard𝒟

end MainComplexityBound

/-! ### Sharpness / Tightness of Equation (2) -/

section Sharpness

/-- Linear-factor coordinate grid family realizing arbitrary degree sums `d : Fin n → ℕ`:
for each variable `i : Fin n` and `j < d i`, include the linear polynomial `X i - j`. -/
noncomputable def gridFamily {n : ℕ} (d : Fin n → ℕ) : Finset (MvPolynomial (Fin n) ℝ) := by
  classical
  exact Finset.univ.biUnion fun i : Fin n ↦
    Finset.univ.image fun j : Fin (d i) ↦ (X i - C (j.val : ℝ) : MvPolynomial (Fin n) ℝ)

private lemma degreeOf_X_sub_C {n : ℕ} (i k : Fin n) (c : ℝ) :
    (X i - C c : MvPolynomial (Fin n) ℝ).degreeOf k = if k = i then 1 else 0 := by
  have hle : (X i - C c : MvPolynomial (Fin n) ℝ).degreeOf k ≤ if k = i then 1 else 0 := by
    refine le_trans (MvPolynomial.degreeOf_sub_le k (X i) (C c)) ?_
    simp [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C]
  split_ifs at hle ⊢ with hki
  · subst hki
    have hge : 1 ≤ (X k - C c : MvPolynomial (Fin n) ℝ).degreeOf k := by
      have hne0 : (0 : Fin n →₀ ℕ) ≠ Finsupp.single k 1 :=
        Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      have hcoeff : (X k - C c : MvPolynomial (Fin n) ℝ).coeff (Finsupp.single k 1) = 1 := by
        simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0]
      have hmem : Finsupp.single k 1 ∈ (X k - C c : MvPolynomial (Fin n) ℝ).support := by
        rw [MvPolynomial.mem_support_iff, hcoeff]
        exact one_ne_zero
      have hle' := MvPolynomial.le_degreeOf_of_mem_support k hmem
      simpa using hle'
    omega
  · exact Nat.eq_zero_of_le_zero hle

private lemma X_sub_C_injective {n : ℕ} {i₁ i₂ : Fin n} {c₁ c₂ : ℝ}
    (h : (X i₁ - C c₁ : MvPolynomial (Fin n) ℝ) = X i₂ - C c₂) :
    i₁ = i₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    have h0 := congrArg (MvPolynomial.eval (0 : Fin n → ℝ)) h
    simp only [map_sub, MvPolynomial.eval_X, Pi.zero_apply, MvPolynomial.eval_C, zero_sub,
      neg_inj] at h0
    exact h0
  subst hc
  have hX : (X i₁ : MvPolynomial (Fin n) ℝ) = X i₂ := sub_left_inj.mp h
  have hi : i₁ = i₂ := by
    by_contra hne
    have h1 := congrArg (MvPolynomial.eval (Pi.single i₁ (1 : ℝ))) hX
    simp [hne] at h1
  exact ⟨hi, rfl⟩

/-- The degree sum of variable `k` in `gridFamily d` equals `d k` exactly. -/
theorem degreeSum_gridFamily {n : ℕ} (d : Fin n → ℕ) (k : Fin n) :
    degreeSum k (gridFamily d) = d k := by
  classical
  rw [← sum_degreeOf_eq_degreeSum]
  unfold gridFamily
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin n)) : Set (Fin n))
      (fun i : Fin n ↦ Finset.univ.image fun j : Fin (d i) ↦
        (X i - C (j.val : ℝ) : MvPolynomial (Fin n) ℝ)) := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨j₂, -, heq⟩ := Finset.mem_image.mp hp₂
    exact hne (X_sub_C_injective heq.symm).1
  rw [Finset.sum_biUnion hdisj]
  have hterm : ∀ i : Fin n,
      ∑ p ∈ Finset.univ.image (fun j : Fin (d i) ↦
        (X i - C (j.val : ℝ) : MvPolynomial (Fin n) ℝ)), p.degreeOf k =
        if k = i then d i else 0 := by
    intro i
    rw [Finset.sum_image]
    · simp only [degreeOf_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      split_ifs <;> simp
    · intro j₁ _ j₂ _ heq
      have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := (X_sub_C_injective heq).2
      exact Fin.ext (Nat.cast_injective hval)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp

/-- Explicit grid CAD achieving exact cardinality `maxCellsBoundOfDeg d = ∏ i, (2 * d i + 1)`
and sign-invariance for `gridFamily d` (and every sign-invariant CAD for `gridFamily d` has at
least `maxCellsBoundOfDeg d` cells). -/
theorem exists_sharp_cad_eq_maxCellsBound {n : ℕ} (d : Fin n → ℕ) :
    (∃ 𝒞, TauCeti.IsCAD n 𝒞 ∧
      (∀ f ∈ gridFamily d, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x f) E) ∧
      𝒞.ncard = maxCellsBoundOfDeg d) ∧
    (∀ 𝒞, TauCeti.IsCAD n 𝒞 →
      (∀ f ∈ gridFamily d, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval x f) E) →
      maxCellsBoundOfDeg d ≤ 𝒞.ncard) := by
  constructor
  · -- Construct the explicit coordinate-grid CAD by induction on `n`.
    induction n with
    | zero =>
      refine ⟨{univ}, .zero, fun f _ E hE ↦ ?_, by simp [maxCellsBoundOfDeg_eq_prod]⟩
      rw [Set.mem_singleton_iff.mp hE]
      exact subsingleton_of_subsingleton.signInvariant
    | succ n ih =>
      obtain ⟨𝒟, h𝒟, hsign𝒟, hcard𝒟⟩ := ih (fun i : Fin n ↦ d i.succ)
      let θ : ∀ C : Set (Fin n → ℝ), Fin (d 0) → C → ℝ := fun _ j _ ↦ (j.val : ℝ)
      have hθ : ∀ C ∈ 𝒟, TauCeti.IsSemialgebraicStack C (θ C) := fun C hC ↦ by
        simpa [θ] using TauCeti.isSemialgebraicStack_eval (h𝒟.isSemialgebraic hC)
          (fun j : Fin (d 0) ↦ (MvPolynomial.C (j.val : ℝ) : MvPolynomial (Fin n) ℝ))
          (fun _ _ a b hab ↦ by simpa using (Nat.cast_lt (α := ℝ)).mpr hab)
      let 𝒞 := ⋃ C ∈ 𝒟, TauCeti.stackCells C (θ C)
      refine ⟨𝒞, .succ (fun _ ↦ d 0) θ h𝒟 hθ, ?_, ?_⟩
      · intro f hf E hE
        obtain ⟨C, hC, hEC⟩ := Set.mem_iUnion₂.mp hE
        classical
        unfold gridFamily at hf
        obtain ⟨i, -, hf'⟩ := Finset.mem_biUnion.mp hf
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hf'
        clear hf hf'
        revert j
        refine Fin.cases ?_ ?_ i
        · -- `i = 0`: `X 0 - j` is sign-invariant on every section/sector of `θ C`.
          intro j
          rcases TauCeti.mem_stackCells.mp hEC with ⟨r, rfl⟩ | ⟨s, rfl⟩
          · rw [TauCeti.signInvariant_def]
            rintro _ ⟨⟨y₁, hy₁⟩, h₁, rfl⟩ _ ⟨⟨y₂, hy₂⟩, h₂, rfl⟩
            rw [TauCeti.mem_sectionSet] at h₁ h₂
            dsimp only at h₁ h₂
            simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
              TauCeti.cylinder_apply_zero, ← h₁, ← h₂, θ]
          · apply (TauCeti.isConnected_of_mem_stackCells (h𝒟.isConnected hC)
              (hθ C hC).continuous (hθ C hC).strictMono
              (TauCeti.image_cylinder_sectorSet_mem_stackCells s)).isPreconnected.signInvariant
            · exact (MvPolynomial.continuous_eval _).continuousOn
            · rintro _ ⟨⟨y, hy⟩, hs, rfl⟩
              rw [TauCeti.mem_sectorSet] at hs
              simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
                TauCeti.cylinder_apply_zero, sub_ne_zero]
              rcases lt_or_ge j.castSucc s with hlt | hge
              · exact ne_of_gt (hs.1 j hlt)
              · exact ne_of_lt (hs.2 j hge)
        · -- `i = i'.succ`: depends only on `Fin.tail`, hence inherits sign-invariance from `C`.
          intro i' j
          have hmem : (X i' - MvPolynomial.C (j.val : ℝ) : MvPolynomial (Fin n) ℝ) ∈
              gridFamily (fun m : Fin n ↦ d m.succ) := by
            unfold gridFamily
            exact Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _,
              Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
          have hCsign := hsign𝒟 _ hmem C hC
          rw [TauCeti.signInvariant_def] at hCsign ⊢
          intro y₁ hy₁ y₂ hy₂
          have ht₁ : Fin.tail y₁ ∈ C := by
            have := TauCeti.image_tail_of_mem_stackCells (hθ C hC).strictMono hEC
            rw [← this]
            exact Set.mem_image_of_mem _ hy₁
          have ht₂ : Fin.tail y₂ ∈ C := by
            have := TauCeti.image_tail_of_mem_stackCells (hθ C hC).strictMono hEC
            rw [← this]
            exact Set.mem_image_of_mem _ hy₂
          simpa [Fin.tail] using hCsign (Fin.tail y₁) ht₁ (Fin.tail y₂) ht₂
      · rw [ncard_biUnion_stackCells_eq_sum h𝒟 _ θ hθ]
        have h𝒟card' : h𝒟.finite.toFinset.card = 𝒟.ncard := by
          rw [← Set.ncard_coe_finset]
          simp
        rw [Finset.sum_const, smul_eq_mul, h𝒟card', hcard𝒟, maxCellsBoundOfDeg_eq_prod,
          maxCellsBoundOfDeg_eq_prod, Fin.prod_univ_succ, mul_comm]
  · -- Lower bound: `∏ i, (2 * d i + 1)` sample points realize pairwise distinct sign vectors.
    intro 𝒞 h𝒞 hsign
    classical
    let sample : ((i : Fin n) → Fin (2 * d i + 1)) → (Fin n → ℝ) :=
      fun σ i ↦ ((σ i).val : ℝ) / 2 - 1 / 2
    have hcell : ∀ σ : (i : Fin n) → Fin (2 * d i + 1),
        ∃ E ∈ 𝒞, sample σ ∈ E := fun σ ↦ by
      obtain ⟨E, ⟨hE, hin⟩, -⟩ := h𝒞.isPartition.2 (sample σ)
      exact ⟨E, hE, hin⟩
    choose cell hcell_mem hcell_in using hcell
    have hinj : Injective cell := by
      intro σ₁ σ₂ hEq
      funext i
      by_contra hne
      wlog hlt : (σ₁ i).val < (σ₂ i).val generalizing σ₁ σ₂
      · exact this hEq.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
          (fun h ↦ hne (Fin.ext h.symm)))
      -- Find `j < d i` separating `sample σ₁ i` and `sample σ₂ i`: `j = (σ₁ i).val / 2`.
      have hjlt : (σ₁ i).val / 2 < d i := by omega
      let j : Fin (d i) := ⟨(σ₁ i).val / 2, hjlt⟩
      have hmemf : (X i - C (j.val : ℝ) : MvPolynomial (Fin n) ℝ) ∈ gridFamily d := by
        unfold gridFamily
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
      have hs := TauCeti.signInvariant_def.mp (hsign _ hmemf (cell σ₁) (hcell_mem σ₁))
        (sample σ₁) (hcell_in σ₁) (sample σ₂) (hEq ▸ hcell_in σ₂)
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sample, j] at hs
      have hcases : (σ₁ i).val = 2 * ((σ₁ i).val / 2) ∨
          (σ₁ i).val = 2 * ((σ₁ i).val / 2) + 1 := by omega
      rcases hcases with heven | hodd
      · -- `sample σ₁ i = j - 1/2 < j`, while `sample σ₂ i ≥ j`.
        have h1 : ((σ₁ i).val : ℝ) / 2 - 1 / 2 - ((σ₁ i).val / 2 : ℕ) < 0 := by
          have : ((σ₁ i).val : ℝ) = 2 * (((σ₁ i).val / 2 : ℕ) : ℝ) := by exact_mod_cast heven
          linarith
        have h2 : 0 ≤ ((σ₂ i).val : ℝ) / 2 - 1 / 2 - ((σ₁ i).val / 2 : ℕ) := by
          have hle : 2 * ((σ₁ i).val / 2) + 1 ≤ (σ₂ i).val := by omega
          have hleR : (2 * (((σ₁ i).val / 2 : ℕ) : ℝ) + 1) ≤ ((σ₂ i).val : ℝ) := by
            exact_mod_cast hle
          linarith
        rw [sign_neg h1] at hs
        rcases eq_or_lt_of_le h2 with h2e | h2p
        · rw [← h2e, sign_zero] at hs
          exact absurd hs (by decide)
        · rw [sign_pos h2p] at hs
          exact absurd hs (by decide)
      · -- `sample σ₁ i = j`, while `sample σ₂ i > j`.
        have h1 : ((σ₁ i).val : ℝ) / 2 - 1 / 2 - ((σ₁ i).val / 2 : ℕ) = 0 := by
          have : ((σ₁ i).val : ℝ) = 2 * (((σ₁ i).val / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hodd
          linarith
        have h2 : 0 < ((σ₂ i).val : ℝ) / 2 - 1 / 2 - ((σ₁ i).val / 2 : ℕ) := by
          have hle : 2 * ((σ₁ i).val / 2) + 2 ≤ (σ₂ i).val := by omega
          have hleR : (2 * (((σ₁ i).val / 2 : ℕ) : ℝ) + 2) ≤ ((σ₂ i).val : ℝ) := by
            exact_mod_cast hle
          linarith
        rw [h1, sign_zero, sign_pos h2] at hs
        exact absurd hs (by decide)
    have hsub : Finset.univ.image cell ⊆ h𝒞.finite.toFinset := by
      intro E hE
      obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hE
      exact (Set.Finite.mem_toFinset _).mpr (hcell_mem σ)
    have hcard : h𝒞.finite.toFinset.card = 𝒞.ncard := by
      rw [← Set.ncard_coe_finset]
      simp
    calc
      maxCellsBoundOfDeg d = ∏ i : Fin n, Fintype.card (Fin (2 * d i + 1)) := by
        simp [maxCellsBoundOfDeg_eq_prod]
      _ = Fintype.card ((i : Fin n) → Fin (2 * d i + 1)) := (Fintype.card_pi).symm
      _ = (Finset.univ.image cell).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ h𝒞.finite.toFinset.card := Finset.card_le_card hsub
      _ = 𝒞.ncard := hcard

end Sharpness

/-! ### Dominant Term Analysis: Eq. (2) vs. `mods` Eq. (3) (`main.tex:171-175`) -/

section DominantTerm

/-- Exact powerset expansion of Eq. (2) (`main.tex:171-175`):
`∏ i, (2 * d i + 1) = ∑ I ⊆ Fin n, 2 ^ |I| * ∏ i ∈ I, d i`, whose top term (`I = univ`) is
`2 ^ n * modsOfDeg d`. -/
theorem maxCellsBoundOfDeg_eq_sum_powerset {n : ℕ} (d : Fin n → ℕ) :
    maxCellsBoundOfDeg d = ∑ I : Finset (Fin n), 2 ^ I.card * ∏ i ∈ I, d i := by
  rw [maxCellsBoundOfDeg_eq_prod, Finset.prod_add]
  have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := Finset.powerset_univ
  rw [hpow]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]

/-- Lower bound comparing `maxCellsBoundOfDeg` to its dominant term `2^n * modsOfDeg`. -/
theorem two_pow_mul_mods_le_maxCellsBound {n : ℕ} (d : Fin n → ℕ) :
    2 ^ n * modsOfDeg d ≤ maxCellsBoundOfDeg d := by
  have h2 : 2 ^ n = ∏ _i : Fin n, (2 : ℕ) := by simp
  rw [maxCellsBoundOfDeg_eq_prod, modsOfDeg_eq_prod, h2, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ ↦ Nat.le_succ (2 * d i)

/-- Strict inequality `2^n * modsOfDeg d < maxCellsBoundOfDeg d` whenever `n ≥ 1`. -/
theorem two_pow_mul_mods_lt_maxCellsBound {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) :
    2 ^ n * modsOfDeg d < maxCellsBoundOfDeg d := by
  rw [maxCellsBoundOfDeg_eq_sum_powerset]
  have huniv : 2 ^ (Finset.univ : Finset (Fin n)).card * ∏ i ∈ Finset.univ, d i =
      2 ^ n * modsOfDeg d := by
    simp [modsOfDeg_eq_prod]
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have : (⟨0, hn⟩ : Fin n) ∈ (∅ : Finset (Fin n)) := h ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ this
  have hpos : 0 < 2 ^ (∅ : Finset (Fin n)).card * ∏ i ∈ (∅ : Finset (Fin n)), d i := by simp
  have hsum := Finset.add_le_sum (f := fun I : Finset (Fin n) ↦ 2 ^ I.card * ∏ i ∈ I, d i)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ Finset.univ) (Finset.mem_univ ∅) hne.symm
  rw [huniv] at hsum
  omega

/-- Upper bound `maxCellsBoundOfDeg d ≤ 3^n * modsOfDeg d` whenever all degree sums are `≥ 1`. -/
theorem maxCellsBound_le_three_pow_mul_mods {n : ℕ} {d : Fin n → ℕ} (hd : ∀ i, 1 ≤ d i) :
    maxCellsBoundOfDeg d ≤ 3 ^ n * modsOfDeg d := by
  have h3 : 3 ^ n = ∏ _i : Fin n, (3 : ℕ) := by simp
  rw [maxCellsBoundOfDeg_eq_prod, modsOfDeg_eq_prod, h3, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ ↦ by
    have hi := hd i
    omega

/-- Asymptotic dominance (`main.tex:171-175`): as every degree sum `d m i → ∞`, the ratio of
Eq. (2) to `2^n * mods` (Eq. 3) converges to `1`. -/
theorem tendsto_maxCellsBound_div_mods {n : ℕ} (d : ℕ → Fin n → ℕ)
    (hd : ∀ i : Fin n, Filter.Tendsto (fun m ↦ d m i) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun m ↦ (maxCellsBoundOfDeg (d m) : ℝ) / ((2 : ℝ) ^ n * (modsOfDeg (d m) : ℝ)))
      Filter.atTop (nhds 1) := by
  have hfactor : ∀ i : Fin n,
      Filter.Tendsto (fun m ↦ (2 * (d m i : ℝ) + 1) / (2 * (d m i : ℝ)))
        Filter.atTop (nhds 1) := by
    intro i
    have hnat : Filter.Tendsto (fun m ↦ (d m i : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp (hd i)
    have hmul : Filter.Tendsto (fun m ↦ 2 * (d m i : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) hnat
    have hinv : Filter.Tendsto (fun m ↦ (2 * (d m i : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hmul
    have hadd : Filter.Tendsto (fun m ↦ (1 : ℝ) + (2 * (d m i : ℝ))⁻¹)
        Filter.atTop (nhds (1 + 0)) := tendsto_const_nhds.add hinv
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [hnat.eventually_gt_atTop 0] with m hm
    have hne : (2 : ℝ) * (d m i : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hprod : Filter.Tendsto
      (fun m ↦ ∏ i : Fin n, ((2 * (d m i : ℝ) + 1) / (2 * (d m i : ℝ))))
      Filter.atTop (nhds (∏ _i : Fin n, (1 : ℝ))) :=
    tendsto_finsetProd Finset.univ fun i _ ↦ hfactor i
  rw [Finset.prod_const_one] at hprod
  refine hprod.congr fun m ↦ ?_
  rw [maxCellsBoundOfDeg_eq_prod, modsOfDeg_eq_prod]
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Eq. (2) strictly refines ties of Eq. (3) (`main.tex:171-175`): `(1, 6)` and `(2, 3)` have
identical `mods` value `6`, whereas
`maxCellsBoundOfDeg ![2, 3] = 35 < 39 = maxCellsBoundOfDeg ![1, 6]`. -/
theorem modsOfDeg_tie_broken_by_maxCellsBound :
    modsOfDeg ![1, 6] = modsOfDeg ![2, 3] ∧
      maxCellsBoundOfDeg ![2, 3] < maxCellsBoundOfDeg ![1, 6] := by
  simp only [modsOfDeg_eq_prod, maxCellsBoundOfDeg_eq_prod]
  decide

end DominantTerm

end Papers.arxiv_2206_13480
