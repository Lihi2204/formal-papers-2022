module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Muranov, A. Szczepkowska, V. Vershinin,
   "Homology of weighted path complexes and directed hypergraphs", arXiv:2204.07813,
   https://arxiv.org/abs/2204.07813. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2204_07813.PathComplex
public import Papers.arxiv_2204_07813.WeightedPathHomology
public import Papers.arxiv_2204_07813.WeightedHomotopy

/-!
# Examples of Weighted Path Homology and Homotopy Invariance (Example 2.4 and Theorem 2.6)

This module formalizes Example 2.4 (, parts (i) and (ii)) of Muranov, Szczepkowska,
and Vershinin (`arXiv:2204.07813`), together with a concrete non-vacuity witness for
`theorem_2_6`:

1. **Weighted digraph homology `H_*^{\mathbf{w}}(G^\delta)`**:
   `weightedDigraphHomology G n := weightedPathHomology G.toWeightedPathComplex n`.
2. **Example 2.4(i) ((i))**: the bipartite digraph on `V = {a, b, c, d}` (`Fin 4`)
   with edges `a → c, a → d, b → c, b → d`:
   - unweighted (`\delta \equiv 1` over `\mathbb{Z}`): `H_0 \cong \mathbb{Z}`,
     `H_1 \cong \mathbb{Z}`, and `H_i = 0` for `i \ge 2`;
   - weighted (`\delta = (1, 1, 0, 0)` over `\mathbb{Z}`): `H_0^{\mathbf{w}} \cong \mathbb{Z}^2`,
     `H_1^{\mathbf{w}} \cong \mathbb{Z}^2`, and `H_i^{\mathbf{w}} = 0` for `i \ge 2`.
3. **Example 2.4(ii) ((ii))**: the single-edge digraph `a \to b` on `Fin 2`:
   - unweighted (`\delta \equiv 1` over `\mathbb{Z}`): `H_0 \cong \mathbb{Z}` and `H_i = 0` for
     `i \ge 1`;
   - weighted (`\delta = (2, 4)` over `\mathbb{Z}`):
     `H_0^{\mathbf{w}} \cong \mathbb{Z} \oplus \mathbb{Z}_2` and `H_i^{\mathbf{w}} = 0` for
     `i \ge 1`.
4. **Non-vacuity witness for Theorem 2.6**: two distinct weighted homotopic
   morphisms between nontrivial weighted path complexes over `\mathbb{Q}` with invertible vertex
   weights inducing equal maps on weighted path homology in every degree.

## Main declarations

- `Papers.arxiv_2204_07813.weightedDigraphHomology`
- `Papers.arxiv_2204_07813.example24iDigraph`
- `Papers.arxiv_2204_07813.example24iUnweighted`, `Papers.arxiv_2204_07813.example24iWeighted`
- `Papers.arxiv_2204_07813.example24iUnweighted_homology_zero`,
  `Papers.arxiv_2204_07813.example24iUnweighted_homology_one`,
  `Papers.arxiv_2204_07813.example24iUnweighted_homology_ge_two`
- `Papers.arxiv_2204_07813.example24iWeighted_homology_zero`,
  `Papers.arxiv_2204_07813.example24iWeighted_homology_one`,
  `Papers.arxiv_2204_07813.example24iWeighted_homology_ge_two`
- `Papers.arxiv_2204_07813.example24iiDigraph`
- `Papers.arxiv_2204_07813.example24iiUnweighted`, `Papers.arxiv_2204_07813.example24iiWeighted`
- `Papers.arxiv_2204_07813.example24iiUnweighted_homology_zero`,
  `Papers.arxiv_2204_07813.example24iiUnweighted_homology_ge_one`
- `Papers.arxiv_2204_07813.example24iiWeighted_homology_zero`,
  `Papers.arxiv_2204_07813.example24iiWeighted_homology_ge_one`
- `Papers.arxiv_2204_07813.theorem_2_6_nonvacuity_witness`
-/

@[expose] public section

namespace Papers.arxiv_2204_07813

universe u v

open CategoryTheory

/-- Weighted path homology
`H_n^{\mathbf{w}}(G^\delta) := H_n^{\mathbf{w}}(\mathfrak{D}^w(G^\delta))`
of a loopless weighted digraph `G^\delta`. -/
noncomputable def weightedDigraphHomology {V : Type u} {R : Type v} [CommRing R]
    (G : WeightedDigraph V R) (n : ℕ) : ModuleCat.{max u v, v} R :=
  weightedPathHomology G.toWeightedPathComplex n

section HomologyHelpers

/-- Identification of `H_0^{\mathbf{w}}(\Pi^\delta)` with the quotient of `\Omega_0^w` by
the image of `\partial_1^w`. -/
noncomputable def homologyZeroEquiv {V R : Type} [CommRing R]
    (P : WeightedPathComplex V R) :
    weightedPathHomology P 0 ≃ₗ[R]
      (omegaWeightedSubmodule P 0 ⧸ LinearMap.range (omegaWeightedDifferential P 0)) := by
  let K := weightedPathChainComplex P
  let S := K.sc' 1 0 0
  let e1 : weightedPathHomology P 0 ≃ₗ[R]
      (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    ((K.homologyIsoSc' 1 0 0 (by simp) (by simp)) ≪≫ S.moduleCatHomologyIso).toLinearEquiv
  have hg : S.g.hom = 0 := by
    have hshape : (K.sc' 1 0 0).g = 0 := K.shape 0 0 (by simp)
    exact congrArg ModuleCat.Hom.hom hshape
  have hker : LinearMap.ker S.g.hom = ⊤ := LinearMap.ker_eq_top.mpr hg
  let eK : LinearMap.ker S.g.hom ≃ₗ[R] omegaWeightedSubmodule P 0 :=
    (LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv
  have hmap : (LinearMap.range S.moduleCatToCycles).map eK.toLinearMap =
      LinearMap.range (omegaWeightedDifferential P 0) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨S.moduleCatToCycles x, ⟨x, rfl⟩, rfl⟩
  exact e1.trans (Submodule.Quotient.equiv _ _ eK hmap)

/-- Identification of `H_0^{\mathbf{w}}(\Pi^\delta)` with `M` via a surjective linear map
`\varphi : \Omega_0^w \to M` whose kernel equals the image of `\partial_1^w`. -/
noncomputable def homologyZeroEquivOfSurjective {V R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (P : WeightedPathComplex V R)
    (φ : omegaWeightedSubmodule P 0 →ₗ[R] M)
    (hker : LinearMap.range (omegaWeightedDifferential P 0) = LinearMap.ker φ)
    (hsurj : Function.Surjective φ) :
    weightedPathHomology P 0 ≃ₗ[R] M :=
  (homologyZeroEquiv P).trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hsurj))

/-- When `P_m = \emptyset`, `\Omega_m^w(\Pi^\delta)` is subsingleton. -/
lemma subsingleton_omega_of_paths_eq_empty {V R : Type} [CommRing R]
    (P : WeightedPathComplex V R) (m : ℕ) (hempty : P.paths m = ∅) :
    Subsingleton (omegaWeightedSubmodule P m) := by
  refine ⟨fun x y ↦ Subtype.ext (Finsupp.ext fun p ↦ ?_)⟩
  have hx : p ∉ x.1.support := fun hp ↦ by
    have := ((mem_allowedRegularSubmodule_iff P m x.1).mp
      (omegaWeightedSubmodule_le_allowedRegular P m x.2) p hp).2
    rw [hempty] at this
    exact this
  have hy : p ∉ y.1.support := fun hp ↦ by
    have := ((mem_allowedRegularSubmodule_iff P m y.1).mp
      (omegaWeightedSubmodule_le_allowedRegular P m y.2) p hp).2
    rw [hempty] at this
    exact this
  rw [Finsupp.notMem_support_iff.mp hx, Finsupp.notMem_support_iff.mp hy]

private lemma subsingleton_homology_of_subsingleton {V R : Type} [CommRing R]
    (P : WeightedPathComplex V R) (m : ℕ)
    (hsub : Subsingleton (omegaWeightedSubmodule P m)) :
    Subsingleton (weightedPathHomology P m) := by
  let K := weightedPathChainComplex P
  let e : weightedPathHomology P m ≃ₗ[R]
      (LinearMap.ker ((K.sc m).g.hom) ⧸ LinearMap.range ((K.sc m).moduleCatToCycles)) :=
    (K.sc m).moduleCatHomologyIso.toLinearEquiv
  have hker : Subsingleton (LinearMap.ker ((K.sc m).g.hom)) :=
    ⟨fun a b ↦ Subtype.ext (@Subsingleton.elim _ hsub a.1 b.1)⟩
  exact e.toEquiv.subsingleton

/-- Identification of `H_1^{\mathbf{w}}(\Pi^\delta)` with `\ker \partial_1^w` when
`P_2 = \emptyset`. -/
noncomputable def homologyOneEquivOfPathsTwoEmpty {V R : Type} [CommRing R]
    (P : WeightedPathComplex V R) (h2 : P.paths 2 = ∅) :
    weightedPathHomology P 1 ≃ₗ[R] LinearMap.ker (omegaWeightedDifferential P 0) := by
  let K := weightedPathChainComplex P
  let S := K.sc' 2 1 0
  let e1 : weightedPathHomology P 1 ≃ₗ[R]
      (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    ((K.homologyIsoSc' 2 1 0 (by simp) (by simp)) ≪≫ S.moduleCatHomologyIso).toLinearEquiv
  have hsub2 : Subsingleton S.X₁ := subsingleton_omega_of_paths_eq_empty P 2 h2
  have hbot : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [@Subsingleton.elim _ hsub2 x 0, map_zero]
    exact Submodule.zero_mem _
  exact e1.trans (Submodule.quotEquivOfEqBot _ hbot)

/-- Regular weighted boundary of a basic `1`-path `p = (i_0, i_1)`:
`\partial_1^w(e_{i_0 i_1}) = \delta(i_0) e_{i_1} - \delta(i_1) e_{i_0}`. -/
lemma regBoundary_zero_basisPath {V R : Type*} [CommRing R] (δ : V → R)
    (p : ElemPath V 1) :
    regBoundary δ 0 (basisPath p) =
      δ (p 0) • basisPath (fun _ : Fin 1 ↦ p 1) - δ (p 1) • basisPath (fun _ : Fin 1 ↦ p 0) := by
  have h0 : regBoundary δ 0 (basisPath p) =
      regProj V R 0 (weightedBoundaryRaw δ 0 (basisPath p)) := rfl
  rw [h0, weightedBoundaryRaw_basisPath]
  simp only [Nat.reduceAdd, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    altSign_zero, altSign_succ, one_mul, neg_mul, map_add, map_smul,
    regProj_basisPath_of_regular (isRegularPath_zero _), sub_eq_add_neg]
  congr 1
  · congr 1; exact congrArg (basisPath (R := R)) (funext fun i : Fin 1 ↦ by fin_cases i; rfl)
  · rw [neg_smul]
    exact congrArg (fun q : ElemPath V 0 ↦ -(δ (p 1) • basisPath (R := R) q))
      (funext fun i : Fin 1 ↦ by fin_cases i; rfl)

end HomologyHelpers

section Example24i

/-- The underlying digraph of Example 2.4(i) ((i)) on `Fin 4` (`0=a, 1=b, 2=c, 3=d`)
with directed edges `0 → 2`, `0 → 3`, `1 → 2`, `1 → 3`. -/
def example24iDigraph : Digraph (Fin 4) where
  Adj u v := u.val < 2 ∧ 2 ≤ v.val

lemma example24iDigraph_loopless : example24iDigraph.IsLoopless :=
  fun _ h ↦ by dsimp [example24iDigraph] at h; omega

/-- The unweighted (constant weight `1`) bipartite digraph of Example 2.4(i). -/
def example24iUnweighted : WeightedDigraph (Fin 4) ℤ where
  digraph := example24iDigraph
  loopless := example24iDigraph_loopless
  weight := fun _ ↦ 1

/-- The weighted bipartite digraph of Example 2.4(i) with `\delta = (1, 1, 0, 0)`. -/
def example24iWeighted : WeightedDigraph (Fin 4) ℤ where
  digraph := example24iDigraph
  loopless := example24iDigraph_loopless
  weight := ![1, 1, 0, 0]

/-- The canonical `0`-path `(i)` on `Fin 4`. -/
def pt4 (i : Fin 4) : ElemPath (Fin 4) 0 := fun _ ↦ i

@[simp]
lemma basisPath_pt4_apply {R : Type*} [CommRing R] (i j : Fin 4) :
    basisPath (R := R) (pt4 i) (pt4 j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')), basisPath_apply_of_ne]
    intro hp; exact h (congrFun hp 0)

/-- Elementary `1`-path `(0, 2)` on `Fin 4`. -/
def path02 : ElemPath (Fin 4) 1 := ![0, 2]

/-- Elementary `1`-path `(0, 3)` on `Fin 4`. -/
def path03 : ElemPath (Fin 4) 1 := ![0, 3]

/-- Elementary `1`-path `(1, 2)` on `Fin 4`. -/
def path12 : ElemPath (Fin 4) 1 := ![1, 2]

/-- Elementary `1`-path `(1, 3)` on `Fin 4`. -/
def path13 : ElemPath (Fin 4) 1 := ![1, 3]

lemma path02_regular : IsRegularPath path02 := by
  intro k; fin_cases k; decide

lemma path03_regular : IsRegularPath path03 := by
  intro k; fin_cases k; decide

lemma path12_regular : IsRegularPath path12 := by
  intro k; fin_cases k; decide

lemma path13_regular : IsRegularPath path13 := by
  intro k; fin_cases k; decide

lemma example24i_paths_ge_two (G : WeightedDigraph (Fin 4) ℤ)
    (hG : G.digraph = example24iDigraph) (m : ℕ) :
    G.toWeightedPathComplex.paths (m + 2) = ∅ := by
  ext p
  simp only [WeightedDigraph.mem_toWeightedPathComplex_paths, Set.mem_empty_iff_false,
    iff_false, not_forall, hG]
  by_cases h0 : example24iDigraph.Adj (p (0 : Fin (m + 2)).castSucc) (p (0 : Fin (m + 2)).succ)
  · refine ⟨1, fun h1 ↦ ?_⟩
    dsimp [example24iDigraph] at h0 h1
    omega
  · exact ⟨0, h0⟩

lemma example24i_zero_decomp (y : RawPathModule (Fin 4) ℤ 0) :
    y = y (pt4 0) • basisPath (pt4 0) + y (pt4 1) • basisPath (pt4 1) +
        y (pt4 2) • basisPath (pt4 2) + y (pt4 3) • basisPath (pt4 3) := by
  ext q
  have hq : q = pt4 (q 0) := by ext i; fin_cases i; rfl
  rw [hq]
  obtain ⟨v, hv⟩ : ∃ v, q 0 = v := ⟨q 0, rfl⟩
  rw [hv]
  fin_cases v <;> simp

@[simp]
lemma basisPath_fin4_one_apply {R : Type*} [CommRing R] (a b c d : Fin 4) :
    basisPath (R := R) (![a, b] : ElemPath (Fin 4) 1) (![c, d] : ElemPath (Fin 4) 1) =
      if a = c ∧ b = d then 1 else 0 := by
  by_cases h : a = c ∧ b = d
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')), basisPath_apply_of_ne]
    intro hp
    exact h ⟨congrFun hp 0, congrFun hp 1⟩

lemma example24i_one_decomp (G : WeightedDigraph (Fin 4) ℤ)
    (hG : G.digraph = example24iDigraph)
    (x : omegaWeightedSubmodule G.toWeightedPathComplex 1) :
    x.1 = x.1 path02 • basisPath path02 + x.1 path03 • basisPath path03 +
          x.1 path12 • basisPath path12 + x.1 path13 • basisPath path13 := by
  ext q
  have hsupp : ∀ r ∈ x.1.support,
      r = path02 ∨ r = path03 ∨ r = path12 ∨ r = path13 := by
    intro r hr
    have hadj := ((mem_allowedRegularSubmodule_iff _ 1 x.1).mp x.2.1 r hr).2 0
    rw [hG] at hadj
    dsimp [example24iDigraph] at hadj
    have hr_eq : r = ![r 0, r 1] := by
      ext i; fin_cases i <;> rfl
    rw [hr_eq]
    obtain ⟨v0, hv0⟩ : ∃ v0, r 0 = v0 := ⟨r 0, rfl⟩
    obtain ⟨v1, hv1⟩ : ∃ v1, r 1 = v1 := ⟨r 1, rfl⟩
    rw [hv0, hv1] at hadj ⊢
    fin_cases v0 <;> fin_cases v1 <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | (exfalso; revert hadj; decide)
  by_cases h02 : q = path02
  · subst h02; simp [path02, path03, path12, path13]
  · by_cases h03 : q = path03
    · subst h03; simp [path02, path03, path12, path13]
    · by_cases h12 : q = path12
      · subst h12; simp [path02, path03, path12, path13]
      · by_cases h13 : q = path13
        · subst h13; simp [path02, path03, path12, path13]
        · have hnot : q ∉ x.1.support := fun hmem ↦ by
            rcases hsupp q hmem with rfl | rfl | rfl | rfl <;> contradiction
          simp [Finsupp.notMem_support_iff.mp hnot, basisPath_apply_of_ne,
            Ne.symm h02, Ne.symm h03, Ne.symm h12, Ne.symm h13]

lemma example24iUnweighted_diff_apply
    (x : omegaWeightedSubmodule example24iUnweighted.toWeightedPathComplex 1) :
    (omegaWeightedDifferential example24iUnweighted.toWeightedPathComplex 0 x).1 =
      (-(x.1 path02 + x.1 path03)) • basisPath (pt4 0) +
      (-(x.1 path12 + x.1 path13)) • basisPath (pt4 1) +
      (x.1 path02 + x.1 path12) • basisPath (pt4 2) +
      (x.1 path03 + x.1 path13) • basisPath (pt4 3) := by
  change regBoundary example24iUnweighted.weight 0 x.1 = _
  conv_lhs => rw [example24i_one_decomp example24iUnweighted rfl x]
  simp only [map_add, map_smul, regBoundary_zero_basisPath]
  have hp02 : (fun _ : Fin 1 ↦ path02 1) = pt4 2 := by ext i; fin_cases i; rfl
  have hp02' : (fun _ : Fin 1 ↦ path02 0) = pt4 0 := by ext i; fin_cases i; rfl
  have hp03 : (fun _ : Fin 1 ↦ path03 1) = pt4 3 := by ext i; fin_cases i; rfl
  have hp03' : (fun _ : Fin 1 ↦ path03 0) = pt4 0 := by ext i; fin_cases i; rfl
  have hp12 : (fun _ : Fin 1 ↦ path12 1) = pt4 2 := by ext i; fin_cases i; rfl
  have hp12' : (fun _ : Fin 1 ↦ path12 0) = pt4 1 := by ext i; fin_cases i; rfl
  have hp13 : (fun _ : Fin 1 ↦ path13 1) = pt4 3 := by ext i; fin_cases i; rfl
  have hp13' : (fun _ : Fin 1 ↦ path13 0) = pt4 1 := by ext i; fin_cases i; rfl
  rw [hp02, hp02', hp03, hp03', hp12, hp12', hp13, hp13']
  dsimp [example24iUnweighted, path02, path03, path12, path13]
  module

/-- Linear combination `c_{02} e_{02} + c_{03} e_{03} + c_{12} e_{12} + c_{13} e_{13}`
in `\Omega_1^w` for Example 2.4(i). -/
noncomputable def example24iOneElem (G : WeightedDigraph (Fin 4) ℤ)
    (hG : G.digraph = example24iDigraph) (c02 c03 c12 c13 : ℤ) :
    omegaWeightedSubmodule G.toWeightedPathComplex 1 :=
  ⟨c02 • basisPath path02 + c03 • basisPath path03 +
    c12 • basisPath path12 + c13 • basisPath path13, by
    refine ⟨?_, ?_⟩
    · refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (basisPath_mem_allowedRegular _ path02_regular
          (fun k ↦ by fin_cases k; rw [hG]; dsimp [example24iDigraph]; decide))
      · exact Submodule.smul_mem _ _ (basisPath_mem_allowedRegular _ path03_regular
          (fun k ↦ by fin_cases k; rw [hG]; dsimp [example24iDigraph]; decide))
      · exact Submodule.smul_mem _ _ (basisPath_mem_allowedRegular _ path12_regular
          (fun k ↦ by fin_cases k; rw [hG]; dsimp [example24iDigraph]; decide))
      · exact Submodule.smul_mem _ _ (basisPath_mem_allowedRegular _ path13_regular
          (fun k ↦ by fin_cases k; rw [hG]; dsimp [example24iDigraph]; decide))
    · intro p _
      have hp : p = fun _ : Fin 1 ↦ p 0 := by ext i; fin_cases i; rfl
      refine ⟨isRegularPath_zero p, ?_⟩
      rw [hp]
      exact G.toWeightedPathComplex.singleton_mem (p 0)⟩

lemma example24iOneElem_coeff (G : WeightedDigraph (Fin 4) ℤ)
    (hG : G.digraph = example24iDigraph) (c02 c03 c12 c13 : ℤ) :
    (example24iOneElem G hG c02 c03 c12 c13).1 path02 = c02 ∧
    (example24iOneElem G hG c02 c03 c12 c13).1 path03 = c03 ∧
    (example24iOneElem G hG c02 c03 c12 c13).1 path12 = c12 ∧
    (example24iOneElem G hG c02 c03 c12 c13).1 path13 = c13 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [example24iOneElem, path02, path03, path12, path13]

/-- Augmentation linear functional `\Omega_0^w \to \mathbb{Z}` summing vertex coefficients. -/
noncomputable def example24iUnweightedAug :
    omegaWeightedSubmodule example24iUnweighted.toWeightedPathComplex 0 →ₗ[ℤ] ℤ where
  toFun y := y.1 (pt4 0) + y.1 (pt4 1) + y.1 (pt4 2) + y.1 (pt4 3)
  map_add' y₁ y₂ := by simp; ring
  map_smul' r y := by simp; ring

/-- Example 2.4(i), unweighted ((i)):
`H_0^{\mathbf{w}}(G^{\mathbf{1}}) \cong \mathbb{Z}` over `\mathbb{Z}`. -/
noncomputable def example24iUnweighted_homology_zero :
    (weightedDigraphHomology example24iUnweighted 0) ≃ₗ[ℤ] ℤ := by
  refine homologyZeroEquivOfSurjective example24iUnweighted.toWeightedPathComplex
    example24iUnweightedAug ?_ ?_
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, example24iUnweightedAug,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨x, rfl⟩
      rw [example24iUnweighted_diff_apply]
      simp
      ring
    · intro hsum
      refine ⟨example24iOneElem example24iUnweighted rfl 0 (-y.1 (pt4 0)) (y.1 (pt4 2))
        (-y.1 (pt4 1) - y.1 (pt4 2)), Subtype.ext ?_⟩
      rw [example24iUnweighted_diff_apply]
      rcases example24iOneElem_coeff example24iUnweighted rfl 0 (-y.1 (pt4 0)) (y.1 (pt4 2))
        (-y.1 (pt4 1) - y.1 (pt4 2)) with ⟨h02, h03, h12, h13⟩
      rw [h02, h03, h12, h13]
      conv_rhs => rw [example24i_zero_decomp y.1]
      have hy3 : y.1 (pt4 3) = -y.1 (pt4 0) - y.1 (pt4 1) - y.1 (pt4 2) := by linarith
      rw [hy3]
      congr 1
      · congr 1
        · congr 1
          · congr 1; ring
          · congr 1; ring
        · congr 1; ring
      · congr 1; ring
  · intro k
    refine ⟨⟨k • basisPath (pt4 0), fun p _ ↦ ?_⟩, ?_⟩
    · have hp : p = fun _ : Fin 1 ↦ p 0 := by ext i; fin_cases i; rfl
      refine ⟨isRegularPath_zero p, ?_⟩
      rw [hp]
      exact example24iUnweighted.toWeightedPathComplex.singleton_mem (p 0)
    · simp [example24iUnweightedAug]

/-- Example 2.4(i), unweighted ((i)):
`H_1^{\mathbf{w}}(G^{\mathbf{1}}) \cong \mathbb{Z}` over `\mathbb{Z}`. -/
noncomputable def example24iUnweighted_homology_one :
    (weightedDigraphHomology example24iUnweighted 1) ≃ₗ[ℤ] ℤ := by
  let e1 := homologyOneEquivOfPathsTwoEmpty example24iUnweighted.toWeightedPathComplex
    (example24i_paths_ge_two example24iUnweighted rfl 0)
  let e2 : LinearMap.ker (omegaWeightedDifferential example24iUnweighted.toWeightedPathComplex 0)
      ≃ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ x.1.1 path02
      map_add' := fun x y ↦ rfl
      map_smul' := fun r x ↦ rfl
      invFun := fun k ↦
        ⟨example24iOneElem example24iUnweighted rfl k (-k) (-k) k, by
          rw [LinearMap.mem_ker]
          refine Subtype.ext ?_
          rw [example24iUnweighted_diff_apply]
          rcases example24iOneElem_coeff example24iUnweighted rfl k (-k) (-k) k with
            ⟨h02, h03, h12, h13⟩
          rw [h02, h03, h12, h13]
          simp⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hker :
            (omegaWeightedDifferential example24iUnweighted.toWeightedPathComplex 0 x.1).1 = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
        rw [example24iUnweighted_diff_apply] at hker
        have hc0 := congrArg (fun f ↦ f (pt4 0)) hker
        have hc1 := congrArg (fun f ↦ f (pt4 1)) hker
        have hc2 := congrArg (fun f ↦ f (pt4 2)) hker
        simp at hc0 hc1 hc2
        have h03 : x.1.1 path03 = -x.1.1 path02 := by linarith
        have h12 : x.1.1 path12 = -x.1.1 path02 := by linarith
        have h13 : x.1.1 path13 = x.1.1 path02 := by linarith
        dsimp [example24iOneElem]
        have hd := (example24i_one_decomp example24iUnweighted rfl x.1).symm
        rw [h03, h12, h13] at hd
        exact hd
      right_inv := fun k ↦ (example24iOneElem_coeff example24iUnweighted rfl k (-k) (-k) k).1 }
  exact e1.trans e2

/-- Example 2.4(i), unweighted ((i)):
`H_i^{\mathbf{w}}(G^{\mathbf{1}}) = 0` for all `i \ge 2`. -/
lemma example24iUnweighted_homology_ge_two :
    ∀ i ≥ 2, Subsingleton (weightedDigraphHomology example24iUnweighted i) := by
  intro i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  exact subsingleton_homology_of_subsingleton _ _
    (subsingleton_omega_of_paths_eq_empty _ _
      (example24i_paths_ge_two example24iUnweighted rfl m))

lemma example24iWeighted_diff_apply
    (x : omegaWeightedSubmodule example24iWeighted.toWeightedPathComplex 1) :
    (omegaWeightedDifferential example24iWeighted.toWeightedPathComplex 0 x).1 =
      (x.1 path02 + x.1 path12) • basisPath (pt4 2) +
      (x.1 path03 + x.1 path13) • basisPath (pt4 3) := by
  change regBoundary example24iWeighted.weight 0 x.1 = _
  conv_lhs => rw [example24i_one_decomp example24iWeighted rfl x]
  simp only [map_add, map_smul, regBoundary_zero_basisPath]
  have hp02 : (fun _ : Fin 1 ↦ path02 1) = pt4 2 := by ext i; fin_cases i; rfl
  have hp02' : (fun _ : Fin 1 ↦ path02 0) = pt4 0 := by ext i; fin_cases i; rfl
  have hp03 : (fun _ : Fin 1 ↦ path03 1) = pt4 3 := by ext i; fin_cases i; rfl
  have hp03' : (fun _ : Fin 1 ↦ path03 0) = pt4 0 := by ext i; fin_cases i; rfl
  have hp12 : (fun _ : Fin 1 ↦ path12 1) = pt4 2 := by ext i; fin_cases i; rfl
  have hp12' : (fun _ : Fin 1 ↦ path12 0) = pt4 1 := by ext i; fin_cases i; rfl
  have hp13 : (fun _ : Fin 1 ↦ path13 1) = pt4 3 := by ext i; fin_cases i; rfl
  have hp13' : (fun _ : Fin 1 ↦ path13 0) = pt4 1 := by ext i; fin_cases i; rfl
  rw [hp02, hp02', hp03, hp03', hp12, hp12', hp13, hp13']
  dsimp [example24iWeighted, path02, path03, path12, path13]
  module

/-- Projection `\Omega_0^w \to \mathbb{Z} \times \mathbb{Z}` onto the zero-weight vertices
`0, 1`. -/
noncomputable def example24iWeightedProj :
    omegaWeightedSubmodule example24iWeighted.toWeightedPathComplex 0 →ₗ[ℤ] ℤ × ℤ where
  toFun y := (y.1 (pt4 0), y.1 (pt4 1))
  map_add' y₁ y₂ := by simp
  map_smul' r y := by simp

/-- Example 2.4(i), weighted `\delta = (1, 1, 0, 0)` ((i)):
`H_0^{\mathbf{w}}(G^\delta) \cong \mathbb{Z}^2` over `\mathbb{Z}`. -/
noncomputable def example24iWeighted_homology_zero :
    (weightedDigraphHomology example24iWeighted 0) ≃ₗ[ℤ] (ℤ × ℤ) := by
  refine homologyZeroEquivOfSurjective example24iWeighted.toWeightedPathComplex
    example24iWeightedProj ?_ ?_
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, example24iWeightedProj,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩
      rw [example24iWeighted_diff_apply]
      simp
    · rintro ⟨hy0, hy1⟩
      refine ⟨example24iOneElem example24iWeighted rfl (y.1 (pt4 2)) (y.1 (pt4 3)) 0 0,
        Subtype.ext ?_⟩
      rw [example24iWeighted_diff_apply]
      rcases example24iOneElem_coeff example24iWeighted rfl (y.1 (pt4 2)) (y.1 (pt4 3)) 0 0 with
        ⟨h02, h03, h12, h13⟩
      rw [h02, h03, h12, h13]
      conv_rhs => rw [example24i_zero_decomp y.1]
      rw [hy0, hy1]
      simp
  · rintro ⟨a, b⟩
    refine ⟨⟨a • basisPath (pt4 0) + b • basisPath (pt4 1), fun p _ ↦ ?_⟩, ?_⟩
    · have hp : p = fun _ : Fin 1 ↦ p 0 := by ext i; fin_cases i; rfl
      refine ⟨isRegularPath_zero p, ?_⟩
      rw [hp]
      exact example24iWeighted.toWeightedPathComplex.singleton_mem (p 0)
    · simp [example24iWeightedProj]

/-- Example 2.4(i), weighted `\delta = (1, 1, 0, 0)` ((i)):
`H_1^{\mathbf{w}}(G^\delta) \cong \mathbb{Z}^2` over `\mathbb{Z}`. -/
noncomputable def example24iWeighted_homology_one :
    (weightedDigraphHomology example24iWeighted 1) ≃ₗ[ℤ] (ℤ × ℤ) := by
  let e1 := homologyOneEquivOfPathsTwoEmpty example24iWeighted.toWeightedPathComplex
    (example24i_paths_ge_two example24iWeighted rfl 0)
  let e2 : LinearMap.ker (omegaWeightedDifferential example24iWeighted.toWeightedPathComplex 0)
      ≃ₗ[ℤ] (ℤ × ℤ) :=
    { toFun := fun x ↦ (x.1.1 path02, x.1.1 path03)
      map_add' := fun x y ↦ rfl
      map_smul' := fun r x ↦ rfl
      invFun := fun p ↦
        ⟨example24iOneElem example24iWeighted rfl p.1 p.2 (-p.1) (-p.2), by
          rw [LinearMap.mem_ker]
          refine Subtype.ext ?_
          rw [example24iWeighted_diff_apply]
          rcases example24iOneElem_coeff example24iWeighted rfl p.1 p.2 (-p.1) (-p.2) with
            ⟨h02, h03, h12, h13⟩
          rw [h02, h03, h12, h13]
          simp⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        have hker :
            (omegaWeightedDifferential example24iWeighted.toWeightedPathComplex 0 x.1).1 = 0 :=
          congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
        rw [example24iWeighted_diff_apply] at hker
        have hc2 := congrArg (fun f ↦ f (pt4 2)) hker
        have hc3 := congrArg (fun f ↦ f (pt4 3)) hker
        simp at hc2 hc3
        have h12 : x.1.1 path12 = -x.1.1 path02 := by linarith
        have h13 : x.1.1 path13 = -x.1.1 path03 := by linarith
        dsimp [example24iOneElem]
        rw [← h12, ← h13]
        exact (example24i_one_decomp example24iWeighted rfl x.1).symm
      right_inv := fun p ↦ by
        rcases example24iOneElem_coeff example24iWeighted rfl p.1 p.2 (-p.1) (-p.2) with
          ⟨h02, h03, _, _⟩
        exact Prod.ext h02 h03 }
  exact e1.trans e2

/-- Example 2.4(i), weighted `\delta = (1, 1, 0, 0)` ((i)):
`H_i^{\mathbf{w}}(G^\delta) = 0` for all `i \ge 2`. -/
lemma example24iWeighted_homology_ge_two :
    ∀ i ≥ 2, Subsingleton (weightedDigraphHomology example24iWeighted i) := by
  intro i hi
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  exact subsingleton_homology_of_subsingleton _ _
    (subsingleton_omega_of_paths_eq_empty _ _
      (example24i_paths_ge_two example24iWeighted rfl m))

end Example24i

section Example24ii

/-- The underlying digraph of Example 2.4(ii) ((ii)) on `Fin 2` (`0=a, 1=b`)
with single directed edge `0 → 1`. -/
def example24iiDigraph : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

lemma example24iiDigraph_loopless : example24iiDigraph.IsLoopless :=
  fun _ h ↦ by dsimp [example24iiDigraph] at h; omega

/-- The unweighted (constant weight `1`) single-edge digraph of Example 2.4(ii). -/
def example24iiUnweighted : WeightedDigraph (Fin 2) ℤ where
  digraph := example24iiDigraph
  loopless := example24iiDigraph_loopless
  weight := fun _ ↦ 1

/-- The weighted single-edge digraph of Example 2.4(ii) with `\delta = (2, 4)`. -/
def example24iiWeighted : WeightedDigraph (Fin 2) ℤ where
  digraph := example24iiDigraph
  loopless := example24iiDigraph_loopless
  weight := ![2, 4]

/-- The canonical `0`-path `(i)` on `Fin 2`. -/
def pt2 (i : Fin 2) : ElemPath (Fin 2) 0 := fun _ ↦ i

@[simp]
lemma basisPath_pt2_apply {R : Type*} [CommRing R] (i j : Fin 2) :
    basisPath (R := R) (pt2 i) (pt2 j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')), basisPath_apply_of_ne]
    intro hp; exact h (congrFun hp 0)

/-- Elementary `1`-path `(0, 1)` on `Fin 2`. -/
def Path.id : ElemPath (Fin 2) 1 := ![0, 1]

lemma path01_regular : IsRegularPath Path.id := by
  intro k; fin_cases k; decide

lemma example24ii_paths_ge_two (G : WeightedDigraph (Fin 2) ℤ)
    (hG : G.digraph = example24iiDigraph) (m : ℕ) :
    G.toWeightedPathComplex.paths (m + 2) = ∅ := by
  ext p
  simp only [WeightedDigraph.mem_toWeightedPathComplex_paths, Set.mem_empty_iff_false,
    iff_false, not_forall, hG]
  by_cases h0 : example24iiDigraph.Adj (p (0 : Fin (m + 2)).castSucc) (p (0 : Fin (m + 2)).succ)
  · refine ⟨1, fun h1 ↦ ?_⟩
    dsimp [example24iiDigraph] at h0 h1
    rw [h0.2] at h1
    exact absurd h1.1 (by decide)
  · exact ⟨0, h0⟩

lemma example24ii_zero_decomp (y : RawPathModule (Fin 2) ℤ 0) :
    y = y (pt2 0) • basisPath (pt2 0) + y (pt2 1) • basisPath (pt2 1) := by
  ext q
  have hq : q = pt2 (q 0) := by ext i; fin_cases i; rfl
  rw [hq]
  obtain ⟨v, hv⟩ : ∃ v, q 0 = v := ⟨q 0, rfl⟩
  rw [hv]
  fin_cases v <;> simp

lemma example24ii_one_decomp (G : WeightedDigraph (Fin 2) ℤ)
    (hG : G.digraph = example24iiDigraph)
    (x : omegaWeightedSubmodule G.toWeightedPathComplex 1) :
    x.1 = x.1 Path.id • basisPath Path.id := by
  ext q
  by_cases h01 : q = Path.id
  · subst h01; simp
  · have hnot : q ∉ x.1.support := fun hr ↦ by
      have hadj := ((mem_allowedRegularSubmodule_iff _ 1 x.1).mp x.2.1 q hr).2 0
      rw [hG] at hadj
      dsimp [example24iiDigraph] at hadj
      apply h01
      ext i
      fin_cases i
      · exact congrArg Fin.val hadj.1
      · exact congrArg Fin.val hadj.2
    simp [Finsupp.notMem_support_iff.mp hnot, basisPath_apply_of_ne (Ne.symm h01)]

/-- Scalar multiple `c • e_{01}` in `\Omega_1^w` for Example 2.4(ii). -/
noncomputable def example24iiOneElem (G : WeightedDigraph (Fin 2) ℤ)
    (hG : G.digraph = example24iiDigraph) (c : ℤ) :
    omegaWeightedSubmodule G.toWeightedPathComplex 1 :=
  ⟨c • basisPath Path.id, by
    refine ⟨Submodule.smul_mem _ _ (basisPath_mem_allowedRegular _ path01_regular
      (fun k ↦ by fin_cases k; rw [hG]; exact ⟨rfl, rfl⟩)), fun p _ ↦ ?_⟩
    have hp : p = fun _ : Fin 1 ↦ p 0 := by ext i; fin_cases i; rfl
    refine ⟨isRegularPath_zero p, ?_⟩
    rw [hp]
    exact G.toWeightedPathComplex.singleton_mem (p 0)⟩

lemma example24iiUnweighted_diff_apply
    (x : omegaWeightedSubmodule example24iiUnweighted.toWeightedPathComplex 1) :
    (omegaWeightedDifferential example24iiUnweighted.toWeightedPathComplex 0 x).1 =
      (-x.1 Path.id) • basisPath (pt2 0) + (x.1 Path.id) • basisPath (pt2 1) := by
  change regBoundary example24iiUnweighted.weight 0 x.1 = _
  conv_lhs => rw [example24ii_one_decomp example24iiUnweighted rfl x]
  simp only [map_smul, regBoundary_zero_basisPath]
  have hp1 : (fun _ : Fin 1 ↦ Path.id 1) = pt2 1 := by ext i; fin_cases i; rfl
  have hp0 : (fun _ : Fin 1 ↦ Path.id 0) = pt2 0 := by ext i; fin_cases i; rfl
  rw [hp1, hp0]
  dsimp [example24iiUnweighted, Path.id]
  module

/-- Augmentation functional `\Omega_0^w \to \mathbb{Z}` summing vertex coefficients on `Fin 2`. -/
noncomputable def example24iiUnweightedAug :
    omegaWeightedSubmodule example24iiUnweighted.toWeightedPathComplex 0 →ₗ[ℤ] ℤ where
  toFun y := y.1 (pt2 0) + y.1 (pt2 1)
  map_add' y₁ y₂ := by simp; ring
  map_smul' r y := by simp; ring

/-- Example 2.4(ii), unweighted ((ii)):
`H_0^{\mathbf{w}}(G^{\mathbf{1}}) \cong \mathbb{Z}` over `\mathbb{Z}`. -/
noncomputable def example24iiUnweighted_homology_zero :
    (weightedDigraphHomology example24iiUnweighted 0) ≃ₗ[ℤ] ℤ := by
  refine homologyZeroEquivOfSurjective example24iiUnweighted.toWeightedPathComplex
    example24iiUnweightedAug ?_ ?_
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, example24iiUnweightedAug,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨x, rfl⟩
      rw [example24iiUnweighted_diff_apply]
      simp
    · intro hsum
      refine ⟨example24iiOneElem example24iiUnweighted rfl (-y.1 (pt2 0)), Subtype.ext ?_⟩
      rw [example24iiUnweighted_diff_apply]
      have hc : (example24iiOneElem example24iiUnweighted rfl (-y.1 (pt2 0))).1 Path.id =
          -y.1 (pt2 0) := by simp [example24iiOneElem]
      rw [hc]
      conv_rhs => rw [example24ii_zero_decomp y.1]
      have hy1 : y.1 (pt2 1) = -y.1 (pt2 0) := by linarith
      rw [hy1, neg_neg]
  · intro k
    refine ⟨⟨k • basisPath (pt2 0), fun p _ ↦ ?_⟩, ?_⟩
    · have hp : p = fun _ : Fin 1 ↦ p 0 := by ext i; fin_cases i; rfl
      refine ⟨isRegularPath_zero p, ?_⟩
      rw [hp]
      exact example24iiUnweighted.toWeightedPathComplex.singleton_mem (p 0)
    · simp [example24iiUnweightedAug]

/-- Example 2.4(ii), unweighted ((ii)):
`H_i^{\mathbf{w}}(G^{\mathbf{1}}) = 0` for all `i \ge 1`. -/
lemma example24iiUnweighted_homology_ge_one :
    ∀ i ≥ 1, Subsingleton (weightedDigraphHomology example24iiUnweighted i) := by
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | hgt
  · let e := homologyOneEquivOfPathsTwoEmpty example24iiUnweighted.toWeightedPathComplex
      (example24ii_paths_ge_two example24iiUnweighted rfl 0)
    have hker : Subsingleton
        (LinearMap.ker
          (omegaWeightedDifferential example24iiUnweighted.toWeightedPathComplex 0)) := by
      refine ⟨fun x y ↦ Subtype.ext (Subtype.ext ?_)⟩
      have hx :
          (omegaWeightedDifferential example24iiUnweighted.toWeightedPathComplex 0 x.1).1 = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
      have hy :
          (omegaWeightedDifferential example24iiUnweighted.toWeightedPathComplex 0 y.1).1 = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp y.2)
      rw [example24iiUnweighted_diff_apply] at hx hy
      have hx1 := congrArg (fun f ↦ f (pt2 1)) hx
      have hy1 := congrArg (fun f ↦ f (pt2 1)) hy
      simp only [Finsupp.add_apply, Finsupp.smul_apply, basisPath_pt2_apply,
        ↓reduceIte, zero_ne_one, smul_eq_mul, mul_zero, mul_one, zero_add,
        Finsupp.zero_apply] at hx1 hy1
      rw [example24ii_one_decomp example24iiUnweighted rfl x.1,
        example24ii_one_decomp example24iiUnweighted rfl y.1, hx1, hy1]
    exact e.toEquiv.subsingleton
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgt
    rw [Nat.add_comm]
    exact subsingleton_homology_of_subsingleton _ _
      (subsingleton_omega_of_paths_eq_empty _ _
        (example24ii_paths_ge_two example24iiUnweighted rfl m))

lemma example24iiWeighted_diff_apply
    (x : omegaWeightedSubmodule example24iiWeighted.toWeightedPathComplex 1) :
    (omegaWeightedDifferential example24iiWeighted.toWeightedPathComplex 0 x).1 =
      ((-4 : ℤ) * x.1 Path.id) • basisPath (pt2 0) +
        ((2 : ℤ) * x.1 Path.id) • basisPath (pt2 1) := by
  change regBoundary example24iiWeighted.weight 0 x.1 = _
  conv_lhs => rw [example24ii_one_decomp example24iiWeighted rfl x]
  simp only [map_smul, regBoundary_zero_basisPath]
  have hp1 : (fun _ : Fin 1 ↦ Path.id 1) = pt2 1 := by ext i; fin_cases i; rfl
  have hp0 : (fun _ : Fin 1 ↦ Path.id 0) = pt2 0 := by ext i; fin_cases i; rfl
  rw [hp1, hp0]
  dsimp [example24iiWeighted, Path.id]
  module

/-- Quotient projection `\Omega_0^w \to \mathbb{Z} \times \mathbb{Z}_2` for `\delta = (2, 4)`. -/
noncomputable def example24iiWeightedProj :
    omegaWeightedSubmodule example24iiWeighted.toWeightedPathComplex 0 →ₗ[ℤ] ℤ × ZMod 2 where
  toFun y := (y.1 (pt2 0) + 2 * y.1 (pt2 1), (y.1 (pt2 1) : ZMod 2))
  map_add' y₁ y₂ := by simp; ring
  map_smul' r y := by
    simp only [Submodule.coe_smul, Finsupp.smul_apply, smul_eq_mul, Int.cast_mul,
      RingHom.id_apply, Prod.smul_mk, zsmul_eq_mul]
    congr 1
    ring

/-- Example 2.4(ii), weighted `\delta = (2, 4)` ((ii)):
`H_0^{\mathbf{w}}(G^\delta) \cong \mathbb{Z} \oplus \mathbb{Z}_2` over `\mathbb{Z}`. -/
noncomputable def example24iiWeighted_homology_zero :
    (weightedDigraphHomology example24iiWeighted 0) ≃ₗ[ℤ] (ℤ × ZMod 2) := by
  refine homologyZeroEquivOfSurjective example24iiWeighted.toWeightedPathComplex
    example24iiWeightedProj ?_ ?_
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, example24iiWeightedProj,
      LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩
      rw [example24iiWeighted_diff_apply]
      simp only [Finsupp.add_apply, Finsupp.smul_apply, basisPath_pt2_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add, Int.cast_mul, Int.cast_ofNat]
      refine ⟨by ring, ?_⟩
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
    · rintro ⟨hlin, hmod⟩
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y.1 (pt2 1)) 2).mp hmod
      change y.1 (pt2 1) = 2 * c at hc
      refine ⟨example24iiOneElem example24iiWeighted rfl c, Subtype.ext ?_⟩
      rw [example24iiWeighted_diff_apply]
      have hc01 : (example24iiOneElem example24iiWeighted rfl c).1 Path.id = c := by
        simp [example24iiOneElem]
      rw [hc01]
      conv_rhs => rw [example24ii_zero_decomp y.1]
      have hy0 : y.1 (pt2 0) = -4 * c := by linarith
      rw [hy0, hc]
  · rintro ⟨a, b⟩
    let k : ℤ := (b.val : ℤ)
    refine ⟨⟨(a - 2 * k) • basisPath (pt2 0) + k • basisPath (pt2 1), fun p _ ↦ ?_⟩, ?_⟩
    · have hp : p = fun _ : Fin 1 ↦ p 0 := by ext i; fin_cases i; rfl
      refine ⟨isRegularPath_zero p, ?_⟩
      rw [hp]
      exact example24iiWeighted.toWeightedPathComplex.singleton_mem (p 0)
    · simp only [example24iiWeightedProj, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.add_apply, Finsupp.smul_apply, basisPath_pt2_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add]
      refine Prod.ext (by ring) ?_
      change ((b.val : ℤ) : ZMod 2) = b
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Example 2.4(ii), weighted `\delta = (2, 4)` ((ii)):
`H_i^{\mathbf{w}}(G^\delta) = 0` for all `i \ge 1`. -/
lemma example24iiWeighted_homology_ge_one :
    ∀ i ≥ 1, Subsingleton (weightedDigraphHomology example24iiWeighted i) := by
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | hgt
  · let e := homologyOneEquivOfPathsTwoEmpty example24iiWeighted.toWeightedPathComplex
      (example24ii_paths_ge_two example24iiWeighted rfl 0)
    have hker : Subsingleton
        (LinearMap.ker
          (omegaWeightedDifferential example24iiWeighted.toWeightedPathComplex 0)) := by
      refine ⟨fun x y ↦ Subtype.ext (Subtype.ext ?_)⟩
      have hx :
          (omegaWeightedDifferential example24iiWeighted.toWeightedPathComplex 0 x.1).1 = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp x.2)
      have hy :
          (omegaWeightedDifferential example24iiWeighted.toWeightedPathComplex 0 y.1).1 = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp y.2)
      rw [example24iiWeighted_diff_apply] at hx hy
      have hx1 := congrArg (fun f ↦ f (pt2 1)) hx
      have hy1 := congrArg (fun f ↦ f (pt2 1)) hy
      simp only [Finsupp.add_apply, Finsupp.smul_apply, basisPath_pt2_apply,
        ↓reduceIte, zero_ne_one, smul_eq_mul, mul_zero, mul_one, zero_add,
        Finsupp.zero_apply] at hx1 hy1
      have hx01 : x.1.1 Path.id = 0 := by linarith
      have hy01 : y.1.1 Path.id = 0 := by linarith
      rw [example24ii_one_decomp example24iiWeighted rfl x.1,
        example24ii_one_decomp example24iiWeighted rfl y.1, hx01, hy01]
    exact e.toEquiv.subsingleton
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgt
    rw [Nat.add_comm]
    exact subsingleton_homology_of_subsingleton _ _
      (subsingleton_omega_of_paths_eq_empty _ _
        (example24ii_paths_ge_two example24iiWeighted rfl m))

end Example24ii

section Theorem26Witness

/-- Source weighted path complex on `Fin 2` (edge `0 → 1`) with invertible weights `![1, 2]`
in `\mathbb{Q}`. -/
def exampleWitnessSource : WeightedPathComplex (Fin 2) ℚ :=
  ({ digraph := example24iiDigraph
     loopless := example24iiDigraph_loopless
     weight := ![1, 2] : WeightedDigraph (Fin 2) ℚ }).toWeightedPathComplex

/-- Target weighted path complex on `Fin 3` (nondecreasing sequences) with weights `![1, 2, 2]`
in `\mathbb{Q}`. -/
def exampleWitnessTarget : WeightedPathComplex (Fin 3) ℚ where
  paths n := { q | ∀ k : Fin n, q k.castSucc ≤ q k.succ }
  singleton_mem _ k := Fin.elim0 k
  init_mem hp k := by simpa [Fin.init] using hp k.castSucc
  tail_mem hp k := by simpa [Fin.tail] using hp k.succ
  weight := ![1, 2, 2]

/-- First weighted morphism `f_0 : 0 \mapsto 0, 1 \mapsto 1` from `exampleWitnessSource`
to `exampleWitnessTarget`. -/
def exampleWitnessHom₀ : WeightedPathComplex.Hom exampleWitnessSource exampleWitnessTarget where
  toFun := ![0, 1]
  map_path {n p} hp k := by
    have hadj : example24iiDigraph.Adj (p k.castSucc) (p k.succ) := hp k
    dsimp [example24iiDigraph] at hadj
    simp [mapElemPath_apply, hadj.1, hadj.2]
  weight_comp v := by
    fin_cases v <;> rfl

/-- Second weighted morphism `f_1 : 0 \mapsto 0, 1 \mapsto 2` from `exampleWitnessSource`
to `exampleWitnessTarget`. -/
def exampleWitnessHom₁ : WeightedPathComplex.Hom exampleWitnessSource exampleWitnessTarget where
  toFun := ![0, 2]
  map_path {n p} hp k := by
    have hadj : example24iiDigraph.Adj (p k.castSucc) (p k.succ) := hp k
    dsimp [example24iiDigraph] at hadj
    simp [mapElemPath_apply, hadj.1, hadj.2]
  weight_comp v := by
    fin_cases v <;> rfl

lemma exampleWitnessHom₀_ne_exampleWitnessHom₁ :
    exampleWitnessHom₀ ≠ exampleWitnessHom₁ := by
  intro h
  have h1 : exampleWitnessHom₀ 1 = exampleWitnessHom₁ 1 :=
    congrArg (fun φ : WeightedPathComplex.Hom exampleWitnessSource exampleWitnessTarget ↦ φ 1) h
  exact absurd h1 (by decide)

/-- Cylinder homotopy morphism witnessing `exampleWitnessHom₀ \simeq_1 exampleWitnessHom₁`. -/
def exampleWitnessCylinderHom :
    WeightedPathComplex.Hom exampleWitnessSource.cylinder exampleWitnessTarget where
  toFun := Sum.elim ![0, 1] ![0, 2]
  map_path {n q} hq := by
    have hmono : ∀ {a b : Fin 2}, example24iiDigraph.Adj a b →
        ∀ x y : Fin 2 ⊕ Fin 2, (x = Sum.inl a ∨ x = Sum.inr a) →
          (y = Sum.inl b ∨ y = Sum.inr b) →
          Sum.elim (![0, 1] : Fin 2 → Fin 3) (![0, 2] : Fin 2 → Fin 3) x ≤
            Sum.elim (![0, 1] : Fin 2 → Fin 3) (![0, 2] : Fin 2 → Fin 3) y := by
      intro a b hab x y hx hy
      dsimp [example24iiDigraph] at hab
      rcases hab with ⟨rfl, rfl⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
    have hdiag : ∀ a : Fin 2,
        Sum.elim (![0, 1] : Fin 2 → Fin 3) (![0, 2] : Fin 2 → Fin 3) (Sum.inl a) ≤
          Sum.elim (![0, 1] : Fin 2 → Fin 3) (![0, 2] : Fin 2 → Fin 3) (Sum.inr a) := by
      intro a; fin_cases a <;> decide
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨m, p, k, hp, hm, hq⟩
    · intro j
      exact hmono (hp j) _ _ (Or.inl rfl) (Or.inl rfl)
    · intro j
      exact hmono (hp j) _ _ (Or.inr rfl) (Or.inr rfl)
    · subst hm
      intro j
      simp only [mapElemPath_apply]
      rw [hq j.castSucc, hq j.succ]
      by_cases hj1 : j.castSucc.val ≤ k.val
      · by_cases hj2 : j.succ.val ≤ k.val
        · rw [PathComplex.cylBridge_of_le p k hj1, PathComplex.cylBridge_of_le p k hj2]
          let idx : Fin m := ⟨j.val, by
            have : j.val + 1 ≤ k.val := hj2
            have : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
            omega⟩
          have h1 : (⟨j.castSucc.val, Nat.lt_of_le_of_lt hj1 k.isLt⟩ : Fin (m + 1)) =
              idx.castSucc := by ext; rfl
          have h2 : (⟨j.succ.val, Nat.lt_of_le_of_lt hj2 k.isLt⟩ : Fin (m + 1)) =
              idx.succ := by ext; rfl
          rw [h1, h2]
          exact hmono (hp idx) _ _ (Or.inl rfl) (Or.inl rfl)
        · rw [PathComplex.cylBridge_of_le p k hj1,
            PathComplex.cylBridge_of_gt p k (Nat.lt_of_not_ge hj2)]
          have hjeq : j.val = k.val := by
            have : j.val ≤ k.val := hj1
            have : ¬ j.val + 1 ≤ k.val := hj2
            omega
          have h1 : (⟨j.castSucc.val, Nat.lt_of_le_of_lt hj1 k.isLt⟩ : Fin (m + 1)) = k := by
            ext; exact hjeq
          have h2 : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = k := by
            ext; dsimp; omega
          rw [h1, h2]
          exact hdiag (p k)
      · have hj1' : k.val < j.castSucc.val := Nat.lt_of_not_ge hj1
        have hj2' : k.val < j.succ.val := by dsimp at hj1' ⊢; omega
        have hjpos : 1 ≤ j.val := by
          have : k.val < j.val := hj1'
          omega
        rw [PathComplex.cylBridge_of_gt p k hj1', PathComplex.cylBridge_of_gt p k hj2']
        let idx : Fin m := ⟨j.val - 1, by
          have : k.val < j.val := hj1'
          have : j.val < m + 1 := j.isLt
          omega⟩
        have h1 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (m + 1)) = idx.castSucc := by
          ext; dsimp [idx]
        have h2 : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = idx.succ := by
          ext; dsimp [idx]; omega
        rw [h1, h2]
        exact hmono (hp idx) _ _ (Or.inr rfl) (Or.inr rfl)
  weight_comp x := by
    cases x with
    | inl v => fin_cases v <;> rfl
    | inr v => fin_cases v <;> rfl

lemma exampleWitness_weightedHomotopic :
    WeightedHomotopic exampleWitnessHom₀ exampleWitnessHom₁ := by
  refine WeightedOneStepHomotopic.weightedHomotopic ⟨exampleWitnessCylinderHom, ?_, ?_⟩
  · ext v; fin_cases v <;> rfl
  · ext v; fin_cases v <;> rfl

lemma exampleWitness_all_units :
    ∀ i : Fin 2, IsUnit (exampleWitnessSource.weight i) := by
  intro i
  fin_cases i
  · exact isUnit_one
  · refine Ne.isUnit ?_
    change (![1, 2] : Fin 2 → ℚ) 1 ≠ 0
    norm_num

/-- The source complex `exampleWitnessSource` has nontrivial weighted homology
`H_0^{\mathbf{w}}(P) \cong \mathbb{Q}`. -/
noncomputable def exampleWitnessSource_homology_zero :
    (weightedPathHomology exampleWitnessSource 0) ≃ₗ[ℚ] ℚ := by
  let aug : omegaWeightedSubmodule exampleWitnessSource 0 →ₗ[ℚ] ℚ :=
    { toFun := fun y ↦ y.1 (pt2 0) + 2 * y.1 (pt2 1)
      map_add' := fun y₁ y₂ ↦ by simp; ring
      map_smul' := fun r y ↦ by simp; ring }
  refine homologyZeroEquivOfSurjective exampleWitnessSource aug ?_ ?_
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker, aug,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨x, rfl⟩
      have hdecomp : x.1 = x.1 Path.id • basisPath Path.id := by
        ext q
        by_cases h01 : q = Path.id
        · subst h01; simp
        · have hnot : q ∉ x.1.support := fun hr ↦ by
            have hadj : example24iiDigraph.Adj (q 0) (q 1) :=
              ((mem_allowedRegularSubmodule_iff _ 1 x.1).mp x.2.1 q hr).2 0
            dsimp [example24iiDigraph] at hadj
            apply h01
            ext i; fin_cases i
            · exact congrArg Fin.val hadj.1
            · exact congrArg Fin.val hadj.2
          simp [Finsupp.notMem_support_iff.mp hnot, basisPath_apply_of_ne (Ne.symm h01)]
      change (regBoundary exampleWitnessSource.weight 0 x.1) (pt2 0) +
        2 * (regBoundary exampleWitnessSource.weight 0 x.1) (pt2 1) = 0
      rw [hdecomp, map_smul, regBoundary_zero_basisPath]
      have hp1 : (fun _ : Fin 1 ↦ Path.id 1) = pt2 1 := by ext i; fin_cases i; rfl
      have hp0 : (fun _ : Fin 1 ↦ Path.id 0) = pt2 0 := by ext i; fin_cases i; rfl
      rw [hp1, hp0]
      change x.1 Path.id *
        ((![1, 2] : Fin 2 → ℚ) (Path.id 0) • basisPath (R := ℚ) (pt2 1) -
          (![1, 2] : Fin 2 → ℚ) (Path.id 1) • basisPath (R := ℚ) (pt2 0)) (pt2 0) +
        2 * (x.1 Path.id *
          ((![1, 2] : Fin 2 → ℚ) (Path.id 0) • basisPath (R := ℚ) (pt2 1) -
            (![1, 2] : Fin 2 → ℚ) (Path.id 1) • basisPath (R := ℚ) (pt2 0)) (pt2 1)) = 0
      dsimp [Path.id]
      simp
      ring
    · intro hlin
      let x : omegaWeightedSubmodule exampleWitnessSource 1 :=
        ⟨y.1 (pt2 1) • basisPath Path.id, by
          refine ⟨Submodule.smul_mem _ _ (basisPath_mem_allowedRegular _ path01_regular
            (fun k ↦ by fin_cases k; exact ⟨rfl, rfl⟩)), fun p _ ↦ ?_⟩
          have hp : p = fun _ : Fin 1 ↦ p 0 := by ext i; fin_cases i; rfl
          refine ⟨isRegularPath_zero p, ?_⟩
          rw [hp]
          exact exampleWitnessSource.singleton_mem (p 0)⟩
      refine ⟨x, Subtype.ext ?_⟩
      change regBoundary exampleWitnessSource.weight 0 x.1 = y.1
      dsimp [x]
      rw [map_smul, regBoundary_zero_basisPath]
      have hp1 : (fun _ : Fin 1 ↦ Path.id 1) = pt2 1 := by ext i; fin_cases i; rfl
      have hp0 : (fun _ : Fin 1 ↦ Path.id 0) = pt2 0 := by ext i; fin_cases i; rfl
      rw [hp1, hp0]
      ext q
      have hq : q = pt2 (q 0) := by ext i; fin_cases i; rfl
      rw [hq]
      change (y.1 (pt2 1) •
        ((![1, 2] : Fin 2 → ℚ) (Path.id 0) • basisPath (R := ℚ) (pt2 1) -
          (![1, 2] : Fin 2 → ℚ) (Path.id 1) • basisPath (R := ℚ) (pt2 0))) (pt2 (q 0)) =
        y.1 (pt2 (q 0))
      dsimp [Path.id]
      obtain ⟨v, hv⟩ : ∃ v, q 0 = v := ⟨q 0, rfl⟩
      rw [hv]
      fin_cases v
      · simp; linarith
      · simp
  · intro q
    refine ⟨⟨q • basisPath (pt2 0), fun p _ ↦ ?_⟩, ?_⟩
    · have hp : p = fun _ : Fin 1 ↦ p 0 := by ext i; fin_cases i; rfl
      refine ⟨isRegularPath_zero p, ?_⟩
      rw [hp]
      exact exampleWitnessSource.singleton_mem (p 0)
    · simp [aug]

/-- Concrete non-vacuity witness for Theorem 2.6:
the two distinct weighted homotopic morphisms `exampleWitnessHom₀ ≠ exampleWitnessHom₁`
between nontrivial weighted path complexes over `\mathbb{Q}` with invertible vertex weights
induce equal maps on weighted path homology in every degree `n \ge 0`. -/
theorem theorem_2_6_nonvacuity_witness (n : ℕ) :
    weightedPathHomologyMap exampleWitnessHom₀ n =
      weightedPathHomologyMap exampleWitnessHom₁ n :=
  theorem_2_6 exampleWitness_weightedHomotopic exampleWitness_all_units n

end Theorem26Witness

end Papers.arxiv_2204_07813
