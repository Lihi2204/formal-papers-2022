module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Qing Ren, "Notes on finite
   totally $2$-closed permutation groups", arXiv:2202.09765, https://arxiv.org/abs/2202.09765.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.CoherentConfig
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2202_09765.Defs

/-!
# Orbital Coherent Configurations and Disjoint-Union Direct-Product $2$-Closures

Formalization of the concluding remarks on coherent configurations and direct-product $2$-closures
from Gang Chen and Qing Ren, *Notes on finite totally $2$-closed permutation groups*
(`arXiv:2202.09765v1`), proved under standard Lean axioms.

For any group $G$ acting on a finite set $\Omega$ (not necessarily transitively or on a nonempty
domain), the orbital adjacency matrices $\mathrm{Inv}(G)$ indexed by the diagonal $G$-orbits on
$\Omega \times \Omega$ form a coherent configuration `IsCoherentConfig`. Defining the automorphism
subgroup `coherentConfigAut` of a matrix family as the subgroup of $\mathrm{Sym}(\Omega)$ leaving
every basis relation invariant, Wielandt's $2$-closure satisfies the identity
$G^{(2), \Omega} = \mathrm{Aut}(\mathrm{Inv}(G))$.

Given any indexed family of permutation subgroups $G_i \le \mathrm{Sym}(\Omega_i)$, the direct
product $\prod_i G_i$ acts faithfully componentwise on the disjoint union
$\Omega = \bigsqcup_i \Omega_i$, and its $2$-closure decomposes as the componentwise product of
factor $2$-closures:
$$\left(\prod_i G_i\right)^{(2), \bigsqcup_i \Omega_i} = \prod_i G_i^{(2), \Omega_i}.$$
A concrete non-degenerate benchmark on $A_3 \times A_4 \le \mathrm{Sym}(\mathrm{Fin}\,3 \sqcup
\mathrm{Fin}\,4)$ illustrates both the non-homogeneous orbital coherent configuration and the
exact cardinality $(A_3 \times A_4)^{(2)} \cong A_3 \times S_4$ of order $3 \times 24 = 72$.

## Main declarations

- `Papers.arxiv_2202_09765.isCoherentConfig_orbitalAdjMatrix`: the orbital adjacency matrices of
  any group action on a finite set form a coherent configuration $\mathrm{Inv}(G)$, without
  transitivity or nonemptiness hypotheses.
- `Papers.arxiv_2202_09765.coherentConfigAut`,
  `Papers.arxiv_2202_09765.coherentConfigAut_def`,
  `Papers.arxiv_2202_09765.mem_coherentConfigAut_iff`,
  `Papers.arxiv_2202_09765.mem_coherentConfigAut_iff_matrixRel`: automorphism subgroup
  $\mathrm{Aut}(\mathcal{X}) \le \mathrm{Sym}(\Omega)$ preserving each basis matrix/relation.
- `Papers.arxiv_2202_09765.twoClosure_eq_coherentConfigAut_orbitalAdjMatrix`,
  `Papers.arxiv_2202_09765.twoClosure_subgroup_eq_coherentConfigAut_orbitalAdjMatrix`:
  $G^{(2), \Omega} = \mathrm{Aut}(\mathrm{Inv}(G))$ for general group actions and permutation
  subgroups $G \le \mathrm{Sym}(\Omega)$.
- `Papers.arxiv_2202_09765.sigmaPermHom`, `Papers.arxiv_2202_09765.sigmaPermHom_injective`,
  `Papers.arxiv_2202_09765.sigmaProdSubgroup`, `Papers.arxiv_2202_09765.sigmaProdToPermHom`,
  `Papers.arxiv_2202_09765.sigmaProdToPermHom_injective`,
  `Papers.arxiv_2202_09765.faithfulSMul_sigmaProdSubgroup`,
  `Papers.arxiv_2202_09765.sigmaProdSubgroupMulEquiv`: faithful componentwise permutation action
  and subgroup embedding of $\prod_i G_i$ in $\mathrm{Sym}(\bigsqcup_i \Omega_i)$.
- `Papers.arxiv_2202_09765.twoClosure_sigmaProdSubgroup_eq`,
  `Papers.arxiv_2202_09765.twoClosureSigmaProdMulEquiv`,
  `Papers.arxiv_2202_09765.twoClosure_finSigmaProdSubgroup_eq`,
  `Papers.arxiv_2202_09765.twoClosureFinSigmaProdMulEquiv`,
  `Papers.arxiv_2202_09765.coherentConfigAut_orbitalAdjMatrix_sigmaProdSubgroup_eq`: subgroup
  equality and group isomorphism $G^{(2), \Omega} = \prod_i G_i^{(2), \Omega_i}$ on arbitrary and
  finite disjoint unions.
- `Papers.arxiv_2202_09765.twoClosure_alternatingGroup_fin_three`,
  `Papers.arxiv_2202_09765.twoClosure_alternatingGroup_eq_top_of_four_le`,
  `Papers.arxiv_2202_09765.AltThreeFourOmega`,
  `Papers.arxiv_2202_09765.altThreeFourSubgroup`,
  `Papers.arxiv_2202_09765.natCard_twoClosure_sigmaProdSubgroup_altThreeFour`,
  `Papers.arxiv_2202_09765.not_exists_isAssociationScheme_orbital_altThreeFour`:
  non-degenerate $A_3 \times A_4$ benchmark of $2$-closure order $72$ with non-homogeneous
  $\mathrm{Inv}(G)$.

## Source correspondence

- Section 4 (`main.tex`, lines 516–517): `isCoherentConfig_orbitalAdjMatrix`, `coherentConfigAut`,
  `twoClosure_eq_coherentConfigAut_orbitalAdjMatrix`,
  `twoClosure_subgroup_eq_coherentConfigAut_orbitalAdjMatrix`.
- Section 4 (`main.tex`, lines 520–521): `sigmaPermHom`, `sigmaProdSubgroup`,
  `sigmaProdToPermHom_injective`, `faithfulSMul_sigmaProdSubgroup`, `sigmaProdSubgroupMulEquiv`,
  `twoClosure_sigmaProdSubgroup_eq`, `twoClosureSigmaProdMulEquiv`,
  `twoClosure_finSigmaProdSubgroup_eq`, `twoClosureFinSigmaProdMulEquiv`.
-/

public section

namespace Papers.arxiv_2202_09765

open scoped Matrix

/-! ### Orbital coherent configuration $\mathrm{Inv}(G)$ and $2$-closure automorphisms -/

section OrbitalCoherentConfig

/-- Every orbital adjacency matrix of a group action $G \curvearrowright \Omega$ is nonzero. -/
private lemma orbitalAdjMatrix_ne_zero (G Ω : Type*) [Group G] [MulAction G Ω]
    (ω : AssociationScheme.Orbital G Ω) :
    AssociationScheme.orbitalAdjMatrix G Ω ω ≠ 0 := by
  intro h0
  obtain ⟨⟨x, y⟩, hxy⟩ := MulAction.orbitRel.Quotient.nonempty_orbit ω
  have h1 : AssociationScheme.orbitalAdjMatrix G Ω ω x y = 1 := by
    rw [AssociationScheme.orbitalAdjMatrix_def]
    exact AssociationScheme.relAdjMatrix_apply_of_mem hxy
  have hz : AssociationScheme.orbitalAdjMatrix G Ω ω x y = 0 :=
    congrFun (congrFun h0 x) y
  exact one_ne_zero (h1.symm.trans hz)

/-- For any group $G$ acting on a finite set $\Omega$ (without requiring transitivity or
nonemptiness), the family of orbital adjacency matrices
$(\mathrm{orbitalAdjMatrix}\,G\,\Omega\,\omega)_{\omega \in \mathrm{Orbital}(G, \Omega)}$ forms a
coherent configuration $\mathrm{Inv}(G)$. -/
theorem isCoherentConfig_orbitalAdjMatrix (G Ω : Type*) [Group G] [Fintype Ω] [DecidableEq Ω]
    [MulAction G Ω] [Fintype (AssociationScheme.Orbital G Ω)] :
    IsCoherentConfig (AssociationScheme.orbitalAdjMatrix G Ω) := by
  classical
  rw [isCoherentConfig_iff]
  refine ⟨fun ω ↦ ?_, orbitalAdjMatrix_ne_zero G Ω, ?_, ?_, fun ω ↦ ?_, fun ω₁ ω₂ ↦ ?_⟩
  · rw [AssociationScheme.orbitalAdjMatrix_def]
    exact AssociationScheme.isZeroOneMatrix_relAdjMatrix _
  · let s : Finset (AssociationScheme.Orbital G Ω) :=
      Finset.univ.filter fun ω ↦ ∃ z : Ω, (z, z) ∈ MulAction.orbitRel.Quotient.orbit ω
    refine ⟨s, Matrix.ext fun x y ↦ ?_⟩
    rw [Matrix.sum_apply]
    by_cases hxy : x = y
    · subst hxy
      let ω₀ : AssociationScheme.Orbital G Ω :=
        Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (x, x)
      have hmem₀ : (x, x) ∈ MulAction.orbitRel.Quotient.orbit ω₀ :=
        MulAction.orbitRel.Quotient.mem_orbit.mpr rfl
      have hω₀s : ω₀ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ ω₀, ⟨x, hmem₀⟩⟩
      rw [Matrix.one_apply_eq, Finset.sum_eq_single ω₀]
      · rw [AssociationScheme.orbitalAdjMatrix_def]
        exact AssociationScheme.relAdjMatrix_apply_of_mem hmem₀
      · intro ω _ hne
        rw [AssociationScheme.orbitalAdjMatrix_def]
        refine AssociationScheme.relAdjMatrix_apply_of_notMem fun hmem ↦ hne ?_
        exact (MulAction.orbitRel.Quotient.mem_orbit.mp hmem).symm
      · intro habs
        exact False.elim (habs hω₀s)
    · rw [Matrix.one_apply_ne hxy]
      refine Finset.sum_eq_zero fun ω hωs ↦ ?_
      obtain ⟨_, ⟨z, hz⟩⟩ := Finset.mem_filter.mp hωs
      rw [AssociationScheme.orbitalAdjMatrix_def]
      refine AssociationScheme.relAdjMatrix_apply_of_notMem fun hmem ↦ hxy ?_
      have hq : Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (x, y) =
          Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (z, z) :=
        (MulAction.orbitRel.Quotient.mem_orbit.mp hmem).trans
          (MulAction.orbitRel.Quotient.mem_orbit.mp hz).symm
      obtain ⟨g, hg⟩ := Quotient.exact hq
      exact (congrArg Prod.fst hg).symm.trans (congrArg Prod.snd hg)
  · refine Matrix.ext fun x y ↦ ?_
    let ω₀ : AssociationScheme.Orbital G Ω :=
      Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (x, y)
    rw [Matrix.sum_apply, AssociationScheme.allOnes_apply, Finset.sum_eq_single ω₀]
    · rw [AssociationScheme.orbitalAdjMatrix_def]
      exact AssociationScheme.relAdjMatrix_apply_of_mem
        (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
    · intro ω _ hne
      rw [AssociationScheme.orbitalAdjMatrix_def]
      refine AssociationScheme.relAdjMatrix_apply_of_notMem fun hmem ↦ hne ?_
      exact (MulAction.orbitRel.Quotient.mem_orbit.mp hmem).symm
    · intro habs
      exact False.elim (habs (Finset.mem_univ ω₀))
  · obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep ω
    refine ⟨Quotient.mk (MulAction.orbitRel G (Ω × Ω)) p₀.swap, ?_⟩
    rw [AssociationScheme.orbitalAdjMatrix_def, AssociationScheme.orbitalAdjMatrix_def,
      AssociationScheme.transpose_relAdjMatrix]
    refine congrArg (AssociationScheme.relAdjMatrix ℂ) ?_
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.swap_prod_mk, MulAction.orbitRel.Quotient.mem_orbit, ← hp₀]
    constructor
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact Quotient.sound ⟨g, Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg)⟩
    · intro h
      obtain ⟨g, hg⟩ := Quotient.exact h
      exact Quotient.sound ⟨g, Prod.ext (congrArg Prod.snd hg) (congrArg Prod.fst hg)⟩
  · let c : AssociationScheme.Orbital G Ω → ℕ := fun ω₃ ↦
      let p₀ := (Quotient.exists_rep ω₃).choose
      (Finset.univ.filter fun z : Ω ↦
        (p₀.1, z) ∈ MulAction.orbitRel.Quotient.orbit ω₁ ∧
          (z, p₀.2) ∈ MulAction.orbitRel.Quotient.orbit ω₂).card
    refine ⟨fun ω₃ ↦ (c ω₃ : ℂ), Matrix.ext fun x y ↦ ?_⟩
    have hzo₁ : AssociationScheme.IsZeroOneMatrix (AssociationScheme.orbitalAdjMatrix G Ω ω₁) := by
      rw [AssociationScheme.orbitalAdjMatrix_def]
      exact AssociationScheme.isZeroOneMatrix_relAdjMatrix _
    have hzo₂ : AssociationScheme.IsZeroOneMatrix (AssociationScheme.orbitalAdjMatrix G Ω ω₂) := by
      rw [AssociationScheme.orbitalAdjMatrix_def]
      exact AssociationScheme.isZeroOneMatrix_relAdjMatrix _
    let ω₃ : AssociationScheme.Orbital G Ω :=
      Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (x, y)
    rw [AssociationScheme.mul_apply_eq_card_filter hzo₁ hzo₂ x y, Matrix.sum_apply,
      Finset.sum_eq_single ω₃]
    · have hmem₃ : AssociationScheme.orbitalAdjMatrix G Ω ω₃ x y = 1 := by
        rw [AssociationScheme.orbitalAdjMatrix_def]
        exact AssociationScheme.relAdjMatrix_apply_of_mem
          (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
      simp only [Matrix.smul_apply, hmem₃, smul_eq_mul, mul_one, Nat.cast_inj]
      let p₀ := (Quotient.exists_rep ω₃).choose
      have hp₀ : Quotient.mk (MulAction.orbitRel G (Ω × Ω)) p₀ = ω₃ :=
        (Quotient.exists_rep ω₃).choose_spec
      obtain ⟨g, hg⟩ := Quotient.exact hp₀.symm
      have hx : g • p₀.1 = x := congrArg Prod.fst hg
      have hy : g • p₀.2 = y := congrArg Prod.snd hg
      have hiff : ∀ {ω : AssociationScheme.Orbital G Ω} {a b : Ω},
          AssociationScheme.orbitalAdjMatrix G Ω ω a b = 1 ↔
            (a, b) ∈ MulAction.orbitRel.Quotient.orbit ω := by
        intro ω a b
        rw [AssociationScheme.orbitalAdjMatrix_def, ← AssociationScheme.mem_matrixRel_iff,
          AssociationScheme.matrixRel_relAdjMatrix]
      refine Finset.card_bij (fun z _ ↦ g⁻¹ • z) (fun z hz ↦ ?_)
        (fun _ _ _ _ h ↦ MulAction.injective g⁻¹ h) (fun z' hz' ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff,
          MulAction.orbitRel.Quotient.mem_orbit] at hz ⊢
        have hx' : g⁻¹ • x = p₀.1 := by rw [← hx, inv_smul_smul]
        have hy' : g⁻¹ • y = p₀.2 := by rw [← hy, inv_smul_smul]
        exact ⟨hz.1 ▸ Quotient.sound ⟨g⁻¹, Prod.ext hx' rfl⟩,
          hz.2 ▸ Quotient.sound ⟨g⁻¹, Prod.ext rfl hy'⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          MulAction.orbitRel.Quotient.mem_orbit] at hz'
        refine ⟨g • z', ?_, inv_smul_smul g z'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff,
          MulAction.orbitRel.Quotient.mem_orbit]
        exact ⟨hz'.1 ▸ Quotient.sound ⟨g, Prod.ext hx rfl⟩,
          hz'.2 ▸ Quotient.sound ⟨g, Prod.ext rfl hy⟩⟩
    · intro ω _ hne
      have h0 : AssociationScheme.orbitalAdjMatrix G Ω ω x y = 0 := by
        rw [AssociationScheme.orbitalAdjMatrix_def]
        refine AssociationScheme.relAdjMatrix_apply_of_notMem fun hmem ↦ hne ?_
        exact (MulAction.orbitRel.Quotient.mem_orbit.mp hmem).symm
      simp [h0]
    · intro habs
      exact False.elim (habs (Finset.mem_univ ω₃))

/-- The automorphism subgroup $\mathrm{Aut}(\mathcal{X}) \le \mathrm{Sym}(\Omega)$ of an indexed
matrix family $A = (A_i)_{i \in I}$ on $\Omega$, consisting of all permutations $\sigma \in
\mathrm{Sym}(\Omega)$ leaving each basis matrix (and hence each basis relation) invariant:
$A_i(\sigma(x), \sigma(y)) = A_i(x, y)$ for all $i \in I$ and $x, y \in \Omega$. -/
def coherentConfigAut {I Ω : Type*} (A : I → Matrix Ω Ω ℂ) : Subgroup (Equiv.Perm Ω) where
  carrier := { σ : Equiv.Perm Ω | ∀ (i : I) (x y : Ω), A i (σ x) (σ y) = A i x y }
  one_mem' _ _ _ := rfl
  mul_mem' {σ τ} hσ hτ i x y := (hσ i (τ x) (τ y)).trans (hτ i x y)
  inv_mem' {σ} hσ i x y := by
    have h := hσ i (σ⁻¹ x) (σ⁻¹ y)
    simpa using h.symm

/-- Definitional unfolding of the carrier of `coherentConfigAut`. -/
theorem coherentConfigAut_def {I Ω : Type*} (A : I → Matrix Ω Ω ℂ) :
    (coherentConfigAut A : Set (Equiv.Perm Ω)) =
      { σ : Equiv.Perm Ω | ∀ (i : I) (x y : Ω), A i (σ x) (σ y) = A i x y } := by
  rfl

/-- Membership characterization for `coherentConfigAut`. -/
@[simp, grind =]
theorem mem_coherentConfigAut_iff {I Ω : Type*} {A : I → Matrix Ω Ω ℂ} {σ : Equiv.Perm Ω} :
    σ ∈ coherentConfigAut A ↔ ∀ (i : I) (x y : Ω), A i (σ x) (σ y) = A i x y := by
  rfl

/-- Relational characterization of `coherentConfigAut` on $\{0, 1\}$-matrix configurations: a
permutation $\sigma \in \mathrm{Sym}(\Omega)$ belongs to `coherentConfigAut A` if and only if it
leaves every $1$-entry relation `matrixRel (A i)` invariant under `Prod.map σ σ`. -/
theorem mem_coherentConfigAut_iff_matrixRel {I Ω : Type*} {A : I → Matrix Ω Ω ℂ}
    (hzo : ∀ i, AssociationScheme.IsZeroOneMatrix (A i)) {σ : Equiv.Perm Ω} :
    σ ∈ coherentConfigAut A ↔
      ∀ i : I, Prod.map σ σ '' AssociationScheme.matrixRel (A i) =
        AssociationScheme.matrixRel (A i) := by
  rw [mem_coherentConfigAut_iff]
  constructor
  · intro hσ i
    ext ⟨x, y⟩
    simp only [Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq,
      AssociationScheme.mem_matrixRel_iff]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact (hσ i a b).trans hab
    · intro hxy
      refine ⟨σ⁻¹ x, σ⁻¹ y, ?_, σ.apply_symm_apply x, σ.apply_symm_apply y⟩
      have h := hσ i (σ⁻¹ x) (σ⁻¹ y)
      simpa [hxy] using h.symm
  · intro hrel i x y
    have hiff : (σ x, σ y) ∈ AssociationScheme.matrixRel (A i) ↔
        (x, y) ∈ AssociationScheme.matrixRel (A i) := by
      constructor
      · intro hmem
        rw [← hrel i] at hmem
        obtain ⟨⟨a, b⟩, hab, heq⟩ := hmem
        have ha : a = x := σ.injective (congrArg Prod.fst heq)
        have hb : b = y := σ.injective (congrArg Prod.snd heq)
        rwa [← ha, ← hb]
      · intro hmem
        rw [← hrel i]
        exact ⟨(x, y), hmem, rfl⟩
    rw [AssociationScheme.mem_matrixRel_iff, AssociationScheme.mem_matrixRel_iff] at hiff
    rcases hzo i x y with h0 | h1
    · have hσ0 : A i (σ x) (σ y) = 0 :=
        (hzo i (σ x) (σ y)).resolve_right fun hσ1 ↦ one_ne_zero ((hiff.mp hσ1).symm.trans h0)
      exact hσ0.trans h0.symm
    · exact (hiff.mpr h1).trans h1.symm

/-- Wielandt's $2$-closure of any group action $G \curvearrowright \Omega$ coincides with the
automorphism group of its orbital coherent configuration $\mathrm{Inv}(G)$:
$G^{(2), \Omega} = \mathrm{Aut}(\mathrm{Inv}(G))$. -/
theorem twoClosure_eq_coherentConfigAut_orbitalAdjMatrix (G Ω : Type*) [Group G]
    [MulAction G Ω] :
    twoClosure G Ω = coherentConfigAut (AssociationScheme.orbitalAdjMatrix G Ω) := by
  ext σ
  rw [mem_twoClosure_prod_iff, mem_coherentConfigAut_iff]
  constructor
  · intro hσ ω x y
    obtain ⟨g, hg⟩ := hσ x y
    have horb : (σ x, σ y) ∈ MulAction.orbitRel.Quotient.orbit ω ↔
        (x, y) ∈ MulAction.orbitRel.Quotient.orbit ω := by
      simp only [MulAction.orbitRel.Quotient.mem_orbit]
      have hq : @Quotient.mk'' _ (MulAction.orbitRel G (Ω × Ω)) (σ x, σ y) =
          @Quotient.mk'' _ (MulAction.orbitRel G (Ω × Ω)) (x, y) :=
        Quotient.sound ⟨g, hg.symm⟩
      rw [hq]
    rw [AssociationScheme.orbitalAdjMatrix_def]
    by_cases hmem : (x, y) ∈ MulAction.orbitRel.Quotient.orbit ω
    · rw [AssociationScheme.relAdjMatrix_apply_of_mem (horb.mpr hmem),
        AssociationScheme.relAdjMatrix_apply_of_mem hmem]
    · rw [AssociationScheme.relAdjMatrix_apply_of_notMem (mt horb.mp hmem),
        AssociationScheme.relAdjMatrix_apply_of_notMem hmem]
  · intro hσ x y
    let ω : AssociationScheme.Orbital G Ω :=
      Quotient.mk (MulAction.orbitRel G (Ω × Ω)) (x, y)
    have hxy : AssociationScheme.orbitalAdjMatrix G Ω ω x y = 1 := by
      rw [AssociationScheme.orbitalAdjMatrix_def]
      exact AssociationScheme.relAdjMatrix_apply_of_mem
        (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl)
    have hσxy : AssociationScheme.orbitalAdjMatrix G Ω ω (σ x) (σ y) = 1 :=
      (hσ ω x y).trans hxy
    have hmem : (σ x, σ y) ∈ MulAction.orbitRel.Quotient.orbit ω := by
      by_contra hnot
      rw [AssociationScheme.orbitalAdjMatrix_def,
        AssociationScheme.relAdjMatrix_apply_of_notMem hnot] at hσxy
      exact zero_ne_one hσxy
    obtain ⟨g, hg⟩ := Quotient.exact (MulAction.orbitRel.Quotient.mem_orbit.mp hmem)
    exact ⟨g, hg.symm⟩

/-- Specialization of `twoClosure_eq_coherentConfigAut_orbitalAdjMatrix` to a concrete permutation
subgroup $G \le \mathrm{Sym}(\Omega)$: $G^{(2), \Omega} = \mathrm{Aut}(\mathrm{Inv}(G))$. -/
theorem twoClosure_subgroup_eq_coherentConfigAut_orbitalAdjMatrix {Ω : Type*}
    (G : Subgroup (Equiv.Perm Ω)) :
    twoClosure G Ω = coherentConfigAut (AssociationScheme.orbitalAdjMatrix G Ω) :=
  twoClosure_eq_coherentConfigAut_orbitalAdjMatrix G Ω

end OrbitalCoherentConfig

/-! ### Direct product $2$-closure on a disjoint union -/

section DisjointUnionDirectProduct

/-- Canonical injective monoid homomorphism $\prod_{i \in \iota} \mathrm{Sym}(\Omega_i) \to
\mathrm{Sym}(\bigsqcup_{i \in \iota} \Omega_i)$ acting fiberwise on each summand via
`Equiv.Perm.sigmaCongrRight`. -/
def sigmaPermHom {ι : Type*} {Ω : ι → Type*} :
    (∀ i, Equiv.Perm (Ω i)) →* Equiv.Perm (Σ i, Ω i) :=
  Equiv.Perm.sigmaCongrRightHom Ω

/-- Definitional unfolding of `sigmaPermHom` as `Equiv.Perm.sigmaCongrRightHom`. -/
theorem sigmaPermHom_def {ι : Type*} {Ω : ι → Type*} :
    @sigmaPermHom ι Ω = Equiv.Perm.sigmaCongrRightHom Ω := by
  rfl

/-- Pointwise evaluation of `sigmaPermHom` on a disjoint-union element `⟨i, x⟩`. -/
@[simp, grind =]
theorem sigmaPermHom_apply {ι : Type*} {Ω : ι → Type*}
    (f : ∀ i, Equiv.Perm (Ω i)) (i : ι) (x : Ω i) :
    sigmaPermHom f ⟨i, x⟩ = ⟨i, f i x⟩ := by
  rfl

/-- Injectivity of `sigmaPermHom`: distinct families of summand permutations induce distinct
permutations on $\bigsqcup_{i \in \iota} \Omega_i$. -/
theorem sigmaPermHom_injective {ι : Type*} {Ω : ι → Type*} :
    Function.Injective (@sigmaPermHom ι Ω) :=
  Equiv.Perm.sigmaCongrRightHom_injective

/-- For a family of permutation subgroups $G_i \le \mathrm{Sym}(\Omega_i)$, `sigmaProdSubgroup G`
is the direct-product permutation subgroup $\prod_{i \in \iota} G_i \le
\mathrm{Sym}(\bigsqcup_{i \in \iota} \Omega_i)$ acting componentwise on the disjoint union. -/
def sigmaProdSubgroup {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) : Subgroup (Equiv.Perm (Σ i, Ω i)) :=
  (Subgroup.pi Set.univ G).map sigmaPermHom

/-- Definitional unfolding of `sigmaProdSubgroup`. -/
theorem sigmaProdSubgroup_def {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) :
    sigmaProdSubgroup G = (Subgroup.pi Set.univ G).map sigmaPermHom := by
  rfl

/-- Membership characterization for `sigmaProdSubgroup`. -/
@[simp, grind =]
theorem mem_sigmaProdSubgroup_iff {ι : Type*} {Ω : ι → Type*}
    {G : ∀ i, Subgroup (Equiv.Perm (Ω i))} {σ : Equiv.Perm (Σ i, Ω i)} :
    σ ∈ sigmaProdSubgroup G ↔
      ∃ f : ∀ i, Equiv.Perm (Ω i), (∀ i, f i ∈ G i) ∧ sigmaPermHom f = σ := by
  simp [sigmaProdSubgroup_def, Subgroup.mem_pi]

/-- Canonical monoid homomorphism embedding the external direct product $\prod_{i \in \iota} G_i$
into $\mathrm{Sym}(\bigsqcup_{i \in \iota} \Omega_i)$. -/
def sigmaProdToPermHom {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) :
    (∀ i, G i) →* Equiv.Perm (Σ i, Ω i) where
  toFun g := sigmaPermHom fun i ↦ (g i : Equiv.Perm (Ω i))
  map_one' := sigmaPermHom.map_one
  map_mul' f g :=
    sigmaPermHom.map_mul (fun i ↦ (f i : Equiv.Perm (Ω i))) (fun i ↦ (g i : Equiv.Perm (Ω i)))

/-- Definitional evaluation of `sigmaProdToPermHom` in terms of `sigmaPermHom`. -/
theorem sigmaProdToPermHom_def {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) (g : ∀ i, G i) :
    sigmaProdToPermHom G g = sigmaPermHom fun i ↦ (g i : Equiv.Perm (Ω i)) := by
  rfl

/-- Pointwise evaluation of `sigmaProdToPermHom` on `⟨i, x⟩`. -/
@[simp, grind =]
theorem sigmaProdToPermHom_apply {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) (g : ∀ i, G i) (i : ι) (x : Ω i) :
    sigmaProdToPermHom G g ⟨i, x⟩ = ⟨i, (g i : Equiv.Perm (Ω i)) x⟩ := by
  rfl

/-- The external direct product $\prod_{i \in \iota} G_i$ embeds faithfully into
$\mathrm{Sym}(\bigsqcup_{i \in \iota} \Omega_i)$ via `sigmaProdToPermHom`. -/
theorem sigmaProdToPermHom_injective {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) :
    Function.Injective (sigmaProdToPermHom G) := by
  intro f g hfg
  have h : sigmaPermHom (fun i ↦ (f i : Equiv.Perm (Ω i))) =
      sigmaPermHom (fun i ↦ (g i : Equiv.Perm (Ω i))) := hfg
  have hfun := sigmaPermHom_injective h
  ext i x
  exact Equiv.congr_fun (congrFun hfun i) x

/-- The range of `sigmaProdToPermHom G` in $\mathrm{Sym}(\bigsqcup_{i \in \iota} \Omega_i)$ equals
`sigmaProdSubgroup G`. -/
theorem sigmaProdToPermHom_range_eq {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) :
    (sigmaProdToPermHom G).range = sigmaProdSubgroup G := by
  ext σ
  rw [MonoidHom.mem_range, mem_sigmaProdSubgroup_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨fun i ↦ (g i : Equiv.Perm (Ω i)), fun i ↦ (g i).2, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fun i ↦ ⟨f i, hf i⟩, rfl⟩

/-- The direct-product subgroup `sigmaProdSubgroup G` acts faithfully on the disjoint union
$\bigsqcup_{i \in \iota} \Omega_i$. -/
theorem faithfulSMul_sigmaProdSubgroup {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) :
    FaithfulSMul (sigmaProdSubgroup G) (Σ i, Ω i) :=
  ⟨fun h ↦ Subtype.ext (Equiv.ext h)⟩

/-- Canonical group isomorphism $\left(\prod_{i \in \iota} G_i\right) \simeq^*
\mathrm{sigmaProdSubgroup}\,G$. -/
noncomputable def sigmaProdSubgroupMulEquiv {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) :
    (∀ i, G i) ≃* sigmaProdSubgroup G :=
  MulEquiv.ofBijective
    ((sigmaProdToPermHom G).codRestrict (sigmaProdSubgroup G) fun g ↦ by
      rw [← sigmaProdToPermHom_range_eq]
      exact ⟨g, rfl⟩)
    ⟨fun f g h ↦ sigmaProdToPermHom_injective G (congrArg Subtype.val h),
      fun ⟨σ, hσ⟩ ↦ by
        rw [← sigmaProdToPermHom_range_eq] at hσ
        obtain ⟨g, rfl⟩ := hσ
        exact ⟨g, rfl⟩⟩

/-- Underlying permutation coercion of `sigmaProdSubgroupMulEquiv`. -/
@[simp, grind =]
theorem coe_sigmaProdSubgroupMulEquiv {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) (g : ∀ i, G i) :
    (sigmaProdSubgroupMulEquiv G g : Equiv.Perm (Σ i, Ω i)) = sigmaProdToPermHom G g := by
  rfl

/-- Dependent Sigma reconstruction from an equality on first components. -/
private lemma sigma_mk_eq_of_fst_eq {ι : Type*} {Ω : ι → Type*} {p : Σ i, Ω i} {i : ι}
    (h : p.1 = i) : (⟨i, h ▸ p.2⟩ : Σ j, Ω j) = p := by
  rcases p with ⟨j, β⟩
  change j = i at h
  subst h
  rfl

/-- Every permutation in `twoClosure (sigmaProdSubgroup G) (Σ i, Ω i)` preserves each summand index
of the disjoint union. -/
private lemma fst_apply_eq_of_mem_twoClosure_sigmaProdSubgroup {ι : Type*} {Ω : ι → Type*}
    {G : ∀ i, Subgroup (Equiv.Perm (Ω i))} {x : Equiv.Perm (Σ i, Ω i)}
    (hx : x ∈ twoClosure (sigmaProdSubgroup G) (Σ i, Ω i)) (p : Σ i, Ω i) :
    (x p).1 = p.1 := by
  obtain ⟨g, hp, _⟩ := (mem_twoClosure_iff.mp hx) p p
  obtain ⟨f, _, hf⟩ := mem_sigmaProdSubgroup_iff.mp g.2
  have hgp : g • p = sigmaPermHom f p := by
    change (g : Equiv.Perm (Σ i, Ω i)) p = sigmaPermHom f p
    rw [hf]
  rcases p with ⟨i, α⟩
  rw [hp, hgp, sigmaPermHom_apply]

/-- Decomposition of a summand-preserving permutation on $\bigsqcup_{i \in \iota} \Omega_i$ into a
family of fiber permutations via `sigmaPermHom`. -/
private def unSigmaPerm {ι : Type*} {Ω : ι → Type*} (x : Equiv.Perm (Σ i, Ω i))
    (h₁ : ∀ (i : ι) (α : Ω i), (x ⟨i, α⟩).1 = i)
    (h₂ : ∀ (i : ι) (α : Ω i), (x⁻¹ ⟨i, α⟩).1 = i) :
    ∀ i, Equiv.Perm (Ω i) := fun i ↦
  { toFun := fun α ↦ h₁ i α ▸ (x ⟨i, α⟩).2
    invFun := fun α ↦ h₂ i α ▸ (x⁻¹ ⟨i, α⟩).2
    left_inv := fun α ↦ by
      let β : Ω i := h₁ i α ▸ (x ⟨i, α⟩).2
      have hβ : (⟨i, β⟩ : Σ j, Ω j) = x ⟨i, α⟩ := sigma_mk_eq_of_fst_eq (h₁ i α)
      have hγ : (⟨i, h₂ i β ▸ (x⁻¹ ⟨i, β⟩).2⟩ : Σ j, Ω j) = ⟨i, α⟩ := by
        calc (⟨i, h₂ i β ▸ (x⁻¹ ⟨i, β⟩).2⟩ : Σ j, Ω j)
          _ = x⁻¹ ⟨i, β⟩ := sigma_mk_eq_of_fst_eq (h₂ i β)
          _ = x⁻¹ (x ⟨i, α⟩) := congrArg (⇑x⁻¹) hβ
          _ = ⟨i, α⟩ := x.symm_apply_apply ⟨i, α⟩
      exact eq_of_heq (Sigma.mk.inj_iff.mp hγ).2
    right_inv := fun α ↦ by
      let β : Ω i := h₂ i α ▸ (x⁻¹ ⟨i, α⟩).2
      have hβ : (⟨i, β⟩ : Σ j, Ω j) = x⁻¹ ⟨i, α⟩ := sigma_mk_eq_of_fst_eq (h₂ i α)
      have hγ : (⟨i, h₁ i β ▸ (x ⟨i, β⟩).2⟩ : Σ j, Ω j) = ⟨i, α⟩ := by
        calc (⟨i, h₁ i β ▸ (x ⟨i, β⟩).2⟩ : Σ j, Ω j)
          _ = x ⟨i, β⟩ := sigma_mk_eq_of_fst_eq (h₁ i β)
          _ = x (x⁻¹ ⟨i, α⟩) := congrArg (⇑x) hβ
          _ = ⟨i, α⟩ := x.apply_symm_apply ⟨i, α⟩
      exact eq_of_heq (Sigma.mk.inj_iff.mp hγ).2 }

private lemma sigmaPermHom_unSigmaPerm {ι : Type*} {Ω : ι → Type*} (x : Equiv.Perm (Σ i, Ω i))
    (h₁ : ∀ (i : ι) (α : Ω i), (x ⟨i, α⟩).1 = i)
    (h₂ : ∀ (i : ι) (α : Ω i), (x⁻¹ ⟨i, α⟩).1 = i) :
    sigmaPermHom (unSigmaPerm x h₁ h₂) = x := by
  ext ⟨i, α⟩ : 1
  rw [sigmaPermHom_apply]
  exact sigma_mk_eq_of_fst_eq (h₁ i α)

/-- **Direct-product $2$-closure theorem on a disjoint union**: for any indexed family of
permutation subgroups $G_i \le \mathrm{Sym}(\Omega_i)$, the $2$-closure of
$G = \prod_{i \in \iota} G_i$ acting componentwise on $\Omega = \bigsqcup_{i \in \iota} \Omega_i$
equals $\prod_{i \in \iota} G_i^{(2), \Omega_i}$ as subgroups of $\mathrm{Sym}(\Omega)$. -/
theorem twoClosure_sigmaProdSubgroup_eq {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) :
    twoClosure (sigmaProdSubgroup G) (Σ i, Ω i) =
      sigmaProdSubgroup (fun i ↦ twoClosure (G i) (Ω i)) := by
  classical
  ext x
  constructor
  · intro hx
    have hxinv : x⁻¹ ∈ twoClosure (sigmaProdSubgroup G) (Σ i, Ω i) :=
      (twoClosure (sigmaProdSubgroup G) (Σ i, Ω i)).inv_mem hx
    have h₁ : ∀ (i : ι) (α : Ω i), (x ⟨i, α⟩).1 = i :=
      fun i α ↦ fst_apply_eq_of_mem_twoClosure_sigmaProdSubgroup hx ⟨i, α⟩
    have h₂ : ∀ (i : ι) (α : Ω i), (x⁻¹ ⟨i, α⟩).1 = i :=
      fun i α ↦ fst_apply_eq_of_mem_twoClosure_sigmaProdSubgroup hxinv ⟨i, α⟩
    let f := unSigmaPerm x h₁ h₂
    have hfx : sigmaPermHom f = x := sigmaPermHom_unSigmaPerm x h₁ h₂
    rw [mem_sigmaProdSubgroup_iff]
    refine ⟨f, fun i ↦ ?_, hfx⟩
    rw [mem_twoClosure_iff]
    intro α β
    obtain ⟨g, hα, hβ⟩ := (mem_twoClosure_iff.mp hx) ⟨i, α⟩ ⟨i, β⟩
    obtain ⟨g₀, hg₀, hgf⟩ := mem_sigmaProdSubgroup_iff.mp g.2
    refine ⟨⟨g₀ i, hg₀ i⟩, ?_, ?_⟩
    · have hα' : (⟨i, f i α⟩ : Σ j, Ω j) = ⟨i, g₀ i α⟩ := by
        calc (⟨i, f i α⟩ : Σ j, Ω j)
          _ = x ⟨i, α⟩ := by rw [← hfx, sigmaPermHom_apply]
          _ = (g : Equiv.Perm (Σ j, Ω j)) ⟨i, α⟩ := hα
          _ = ⟨i, g₀ i α⟩ := by rw [← hgf, sigmaPermHom_apply]
      exact eq_of_heq (Sigma.mk.inj_iff.mp hα').2
    · have hβ' : (⟨i, f i β⟩ : Σ j, Ω j) = ⟨i, g₀ i β⟩ := by
        calc (⟨i, f i β⟩ : Σ j, Ω j)
          _ = x ⟨i, β⟩ := by rw [← hfx, sigmaPermHom_apply]
          _ = (g : Equiv.Perm (Σ j, Ω j)) ⟨i, β⟩ := hβ
          _ = ⟨i, g₀ i β⟩ := by rw [← hgf, sigmaPermHom_apply]
      exact eq_of_heq (Sigma.mk.inj_iff.mp hβ').2
  · intro hx
    obtain ⟨f, hf, rfl⟩ := mem_sigmaProdSubgroup_iff.mp hx
    rw [mem_twoClosure_iff]
    rintro ⟨i, α⟩ ⟨j, β⟩
    by_cases hij : i = j
    · subst hij
      obtain ⟨gᵢ, hα, hβ⟩ := (mem_twoClosure_iff.mp (hf i)) α β
      let g₀ : ∀ k, Equiv.Perm (Ω k) := Function.update 1 i (gᵢ : Equiv.Perm (Ω i))
      have hg₀ : ∀ k, g₀ k ∈ G k := fun k ↦ by
        by_cases hki : k = i
        · subst hki
          simp [g₀]
        · simp [g₀, hki, (G k).one_mem]
      refine ⟨⟨sigmaPermHom g₀, mem_sigmaProdSubgroup_iff.mpr ⟨g₀, hg₀, rfl⟩⟩, ?_, ?_⟩
      · change (⟨i, f i α⟩ : Σ k, Ω k) = ⟨i, g₀ i α⟩
        simp [g₀, hα, Subgroup.smul_def, Equiv.Perm.smul_def]
      · change (⟨i, f i β⟩ : Σ k, Ω k) = ⟨i, g₀ i β⟩
        simp [g₀, hβ, Subgroup.smul_def, Equiv.Perm.smul_def]
    · obtain ⟨gᵢ, hα, _⟩ := (mem_twoClosure_iff.mp (hf i)) α α
      obtain ⟨gⱼ, hβ, _⟩ := (mem_twoClosure_iff.mp (hf j)) β β
      let g₀ : ∀ k, Equiv.Perm (Ω k) :=
        Function.update (Function.update 1 i (gᵢ : Equiv.Perm (Ω i))) j (gⱼ : Equiv.Perm (Ω j))
      have hg₀ : ∀ k, g₀ k ∈ G k := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj
          simp [g₀]
        · by_cases hki : k = i
          · subst hki
            simp [g₀, hij]
          · simp [g₀, hkj, hki, (G k).one_mem]
      refine ⟨⟨sigmaPermHom g₀, mem_sigmaProdSubgroup_iff.mpr ⟨g₀, hg₀, rfl⟩⟩, ?_, ?_⟩
      · change (⟨i, f i α⟩ : Σ k, Ω k) = ⟨i, g₀ i α⟩
        simp [g₀, hij, hα, Subgroup.smul_def, Equiv.Perm.smul_def]
      · change (⟨j, f j β⟩ : Σ k, Ω k) = ⟨j, g₀ j β⟩
        simp [g₀, hβ, Subgroup.smul_def, Equiv.Perm.smul_def]

/-- Canonical group isomorphism identifying the $2$-closure of $\prod_{i \in \iota} G_i$ on
$\bigsqcup_{i \in \iota} \Omega_i$ with the direct product $\prod_{i \in \iota} G_i^{(2), \Omega_i}$
of factor $2$-closures. -/
noncomputable def twoClosureSigmaProdMulEquiv {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) :
    twoClosure (sigmaProdSubgroup G) (Σ i, Ω i) ≃* ∀ i, twoClosure (G i) (Ω i) :=
  (MulEquiv.subgroupCongr (twoClosure_sigmaProdSubgroup_eq G)).trans
    (sigmaProdSubgroupMulEquiv (fun i ↦ twoClosure (G i) (Ω i))).symm

/-- Inverse evaluation of `twoClosureSigmaProdMulEquiv`: a tuple of factor $2$-closure elements acts
componentwise via `sigmaProdToPermHom`. -/
@[simp, grind =]
theorem coe_twoClosureSigmaProdMulEquiv_symm {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) (f : ∀ i, twoClosure (G i) (Ω i)) :
    ((twoClosureSigmaProdMulEquiv G).symm f : Equiv.Perm (Σ i, Ω i)) =
      sigmaProdToPermHom (fun i ↦ twoClosure (G i) (Ω i)) f := by
  simp [twoClosureSigmaProdMulEquiv]

/-- Finite-product specialization of `twoClosure_sigmaProdSubgroup_eq` over `Fin n`: for
$G_i \le \mathrm{Sym}(\Omega_i)$ ($i = 1, \dots, n$), the $2$-closure of
$G_1 \times \cdots \times G_n$ on $\bigsqcup_{i=1}^n \Omega_i$ equals
$G_1^{(2), \Omega_1} \times \cdots \times G_n^{(2), \Omega_n}$. -/
theorem twoClosure_finSigmaProdSubgroup_eq {n : ℕ} {Ω : Fin n → Type*}
    (G : ∀ i : Fin n, Subgroup (Equiv.Perm (Ω i))) :
    twoClosure (sigmaProdSubgroup G) (Σ i : Fin n, Ω i) =
      sigmaProdSubgroup (fun i ↦ twoClosure (G i) (Ω i)) :=
  twoClosure_sigmaProdSubgroup_eq G

/-- Bundled group isomorphism for the `Fin n`-indexed disjoint-union $2$-closure
$(G_1 \times \cdots \times G_n)^{(2), \Omega} \simeq^*
G_1^{(2), \Omega_1} \times \cdots \times G_n^{(2), \Omega_n}$. -/
noncomputable def twoClosureFinSigmaProdMulEquiv {n : ℕ} {Ω : Fin n → Type*}
    (G : ∀ i : Fin n, Subgroup (Equiv.Perm (Ω i))) :
    twoClosure (sigmaProdSubgroup G) (Σ i : Fin n, Ω i) ≃*
      ∀ i : Fin n, twoClosure (G i) (Ω i) :=
  twoClosureSigmaProdMulEquiv G

/-- Coherent-configuration automorphism decomposition on a disjoint union: combining
$G^{(2), \Omega} = \mathrm{Aut}(\mathrm{Inv}(G))$ with the disjoint-union direct-product formula
identifies $\mathrm{Aut}(\mathrm{Inv}(\prod_i G_i))$ with $\prod_i \mathrm{Aut}(\mathrm{Inv}(G_i))$
inside $\mathrm{Sym}(\bigsqcup_i \Omega_i)$. -/
theorem coherentConfigAut_orbitalAdjMatrix_sigmaProdSubgroup_eq {ι : Type*} {Ω : ι → Type*}
    (G : ∀ i, Subgroup (Equiv.Perm (Ω i))) :
    coherentConfigAut (AssociationScheme.orbitalAdjMatrix (sigmaProdSubgroup G) (Σ i, Ω i)) =
      sigmaProdSubgroup
        (fun i ↦ coherentConfigAut (AssociationScheme.orbitalAdjMatrix (G i) (Ω i))) := by
  simp_rw [← twoClosure_eq_coherentConfigAut_orbitalAdjMatrix]
  exact twoClosure_sigmaProdSubgroup_eq G

end DisjointUnionDirectProduct

/-! ### Non-degenerate benchmark: $A_3 \times A_4$ on $\mathrm{Fin}\,3 \sqcup \mathrm{Fin}\,4$ -/

section AlternatingBenchmark

/-- The alternating group $A_3 \le \mathrm{Sym}(\mathrm{Fin}\,3)$ of order $3$ is $2$-closed in its
natural degree-$3$ action. -/
theorem twoClosure_alternatingGroup_fin_three :
    twoClosure (alternatingGroup (Fin 3)) (Fin 3) = alternatingGroup (Fin 3) := by
  apply le_antisymm _ (subgroup_le_twoClosure _)
  intro σ hσ
  obtain ⟨g, h0, h1⟩ := (mem_twoClosure_iff.mp hσ) 0 1
  have h2 : σ 2 = (g : Equiv.Perm (Fin 3)) 2 := by
    let h : Equiv.Perm (Fin 3) := (g : Equiv.Perm (Fin 3))⁻¹ * σ
    have hh0 : h 0 = 0 := by
      change (g : Equiv.Perm (Fin 3))⁻¹ (σ 0) = 0
      rw [h0]
      exact (g : Equiv.Perm (Fin 3)).symm_apply_apply 0
    have hh1 : h 1 = 1 := by
      change (g : Equiv.Perm (Fin 3))⁻¹ (σ 1) = 1
      rw [h1]
      exact (g : Equiv.Perm (Fin 3)).symm_apply_apply 1
    have hh2 : h 2 = 2 := by
      have hne0 : (h 2).val ≠ 0 := fun heq ↦ by
        have := h.injective ((Fin.ext heq).trans hh0.symm)
        omega
      have hne1 : (h 2).val ≠ 1 := fun heq ↦ by
        have := h.injective ((Fin.ext heq).trans hh1.symm)
        omega
      have hlt : (h 2).val < 3 := (h 2).isLt
      exact Fin.ext (by omega)
    calc σ 2 = (g : Equiv.Perm (Fin 3)) (h 2) := by
          change σ 2 = (g : Equiv.Perm (Fin 3)) ((g : Equiv.Perm (Fin 3))⁻¹ (σ 2))
          exact ((g : Equiv.Perm (Fin 3)).apply_symm_apply (σ 2)).symm
      _ = (g : Equiv.Perm (Fin 3)) 2 := congrArg _ hh2
  have hσg : σ = (g : Equiv.Perm (Fin 3)) := by
    refine Equiv.ext fun x ↦ ?_
    match x with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
  rw [hσg]
  exact g.2

/-- On any finite set $\Omega$ of cardinality at least $4$, the alternating group
$A_\Omega \le \mathrm{Sym}(\Omega)$ is $2$-transitive and therefore has $2$-closure equal to the
full symmetric group $\top = \mathrm{Sym}(\Omega)$. -/
theorem twoClosure_alternatingGroup_eq_top_of_four_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (h : 4 ≤ Fintype.card Ω) :
    twoClosure (alternatingGroup Ω) Ω = ⊤ := by
  rw [eq_top_iff]
  intro σ _
  rw [mem_twoClosure_iff]
  intro α β
  by_cases hsign : Equiv.Perm.sign σ = 1
  · exact ⟨⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, rfl, rfl⟩
  · have hsign_neg : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact False.elim (hsign h1)
      · exact hm1
    have hpair_le : ({α, β} : Finset Ω).card ≤ 2 := Finset.card_insert_le α {β}
    have hcard_rest : 1 < (Finset.univ \ ({α, β} : Finset Ω)).card := by
      have hsub := Finset.le_card_sdiff ({α, β} : Finset Ω) Finset.univ
      rw [Finset.card_univ] at hsub
      omega
    obtain ⟨γ, hγ, δ, hδ, hγδ⟩ := Finset.one_lt_card.mp hcard_rest
    have hγα : α ≠ γ := by
      intro heq
      subst heq
      exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_insert_self α {β})
    have hδα : α ≠ δ := by
      intro heq
      subst heq
      exact (Finset.mem_sdiff.mp hδ).2 (Finset.mem_insert_self α {β})
    have hγβ : β ≠ γ := by
      intro heq
      subst heq
      exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self β))
    have hδβ : β ≠ δ := by
      intro heq
      subst heq
      exact (Finset.mem_sdiff.mp hδ).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self β))
    let g : Equiv.Perm Ω := σ * Equiv.swap γ δ
    have hg_mem : g ∈ alternatingGroup Ω := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, hsign_neg, Equiv.Perm.sign_swap hγδ]
      decide
    refine ⟨⟨g, hg_mem⟩, ?_, ?_⟩
    · change σ α = σ (Equiv.swap γ δ α)
      rw [Equiv.swap_apply_of_ne_of_ne hγα hδα]
    · change σ β = σ (Equiv.swap γ δ β)
      rw [Equiv.swap_apply_of_ne_of_ne hγβ hδβ]

/-- In particular, $A_4 \le \mathrm{Sym}(\mathrm{Fin}\,4)$ has $2$-closure equal to
$\top = \mathrm{Sym}(\mathrm{Fin}\,4)$. -/
theorem twoClosure_alternatingGroup_fin_four :
    twoClosure (alternatingGroup (Fin 4)) (Fin 4) = ⊤ :=
  twoClosure_alternatingGroup_eq_top_of_four_le (by simp)

/-- Two-component finite domain family $\Omega_0 = \mathrm{Fin}\,3$, $\Omega_1 = \mathrm{Fin}\,4$
for the $A_3 \times A_4$ disjoint-union $2$-closure benchmark. -/
abbrev AltThreeFourOmega (i : Fin 2) : Type := Fin (3 + i.val)

/-- Componentwise alternating-group family $G_0 = A_3 \le \mathrm{Sym}(\mathrm{Fin}\,3)$ and
$G_1 = A_4 \le \mathrm{Sym}(\mathrm{Fin}\,4)$. -/
def altThreeFourSubgroup : ∀ i : Fin 2, Subgroup (Equiv.Perm (AltThreeFourOmega i))
  | 0 => alternatingGroup (Fin 3)
  | 1 => alternatingGroup (Fin 4)

private def finTwoPiEquiv (α : Fin 2 → Type*) : (∀ i : Fin 2, α i) ≃ α 0 × α 1 where
  toFun f := (f 0, f 1)
  invFun p
    | 0 => p.1
    | 1 => p.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

/-- The direct product $A_3 \times A_4$ acting faithfully on
$\mathrm{Fin}\,3 \sqcup \mathrm{Fin}\,4$ has cardinality $3 \times 12 = 36$. -/
theorem natCard_sigmaProdSubgroup_altThreeFour :
    Nat.card (sigmaProdSubgroup altThreeFourSubgroup) = 36 := by
  rw [Nat.card_congr (sigmaProdSubgroupMulEquiv altThreeFourSubgroup).symm.toEquiv]
  rw [Nat.card_congr (finTwoPiEquiv fun i ↦ altThreeFourSubgroup i)]
  change Nat.card (alternatingGroup (Fin 3) × alternatingGroup (Fin 4)) = 36
  rw [Nat.card_prod, nat_card_alternatingGroup, nat_card_alternatingGroup]
  norm_num [Nat.factorial]

/-- The $2$-closure of $A_3 \times A_4$ on $\mathrm{Fin}\,3 \sqcup \mathrm{Fin}\,4$ is isomorphic
to $A_3 \times S_4$ and has exact cardinality $3 \times 24 = 72$. -/
theorem natCard_twoClosure_sigmaProdSubgroup_altThreeFour :
    Nat.card (twoClosure (sigmaProdSubgroup altThreeFourSubgroup)
      (Σ i : Fin 2, AltThreeFourOmega i)) = 72 := by
  rw [Nat.card_congr (twoClosureFinSigmaProdMulEquiv altThreeFourSubgroup).toEquiv]
  rw [Nat.card_congr (finTwoPiEquiv fun i ↦
    twoClosure (altThreeFourSubgroup i) (AltThreeFourOmega i))]
  change Nat.card (twoClosure (alternatingGroup (Fin 3)) (Fin 3) ×
    twoClosure (alternatingGroup (Fin 4)) (Fin 4)) = 72
  rw [Nat.card_prod, twoClosure_alternatingGroup_fin_three,
    twoClosure_alternatingGroup_fin_four, nat_card_alternatingGroup,
    Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_perm]
  norm_num [Nat.factorial]

/-- Equivalently, the automorphism group $\mathrm{Aut}(\mathrm{Inv}(A_3 \times A_4))$ of the
orbital coherent configuration on $\mathrm{Fin}\,3 \sqcup \mathrm{Fin}\,4$ has cardinality $72$. -/
theorem natCard_coherentConfigAut_altThreeFour :
    Nat.card (coherentConfigAut (AssociationScheme.orbitalAdjMatrix
      (sigmaProdSubgroup altThreeFourSubgroup) (Σ i : Fin 2, AltThreeFourOmega i))) = 72 := by
  rw [← twoClosure_eq_coherentConfigAut_orbitalAdjMatrix]
  exact natCard_twoClosure_sigmaProdSubgroup_altThreeFour

/-- Strict subgroup inclusion $A_3 \times A_4 < (A_3 \times A_4)^{(2), \Omega}$ on
$\Omega = \mathrm{Fin}\,3 \sqcup \mathrm{Fin}\,4$. -/
theorem sigmaProdSubgroup_altThreeFour_lt_twoClosure :
    sigmaProdSubgroup altThreeFourSubgroup <
      twoClosure (sigmaProdSubgroup altThreeFourSubgroup)
        (Σ i : Fin 2, AltThreeFourOmega i) := by
  refine lt_of_le_of_ne (subgroup_le_twoClosure _) fun heq ↦ ?_
  have hcard := congrArg (fun H : Subgroup _ ↦ Nat.card H) heq
  rw [natCard_sigmaProdSubgroup_altThreeFour,
    natCard_twoClosure_sigmaProdSubgroup_altThreeFour] at hcard
  omega

/-- Because $A_3 \times A_4$ has two orbits on $\mathrm{Fin}\,3 \sqcup \mathrm{Fin}\,4$, its
orbital coherent configuration $\mathrm{Inv}(A_3 \times A_4)$ is a genuine non-homogeneous
coherent configuration (not an association scheme for any choice of distinguished orbital). -/
theorem not_exists_isAssociationScheme_orbital_altThreeFour :
    ∃ inst : Fintype (AssociationScheme.Orbital (sigmaProdSubgroup altThreeFourSubgroup)
        (Σ i : Fin 2, AltThreeFourOmega i)),
      @IsCoherentConfig _ _ _ _ inst
        (AssociationScheme.orbitalAdjMatrix (sigmaProdSubgroup altThreeFourSubgroup)
          (Σ i : Fin 2, AltThreeFourOmega i)) ∧
      ¬ ∃ ω₀, @IsAssociationScheme _ _ _ _ inst ω₀
        (AssociationScheme.orbitalAdjMatrix (sigmaProdSubgroup altThreeFourSubgroup)
          (Σ i : Fin 2, AltThreeFourOmega i)) := by
  classical
  let inst : Fintype (AssociationScheme.Orbital (sigmaProdSubgroup altThreeFourSubgroup)
      (Σ i : Fin 2, AltThreeFourOmega i)) := Fintype.ofFinite _
  refine ⟨inst, isCoherentConfig_orbitalAdjMatrix _ _, ?_⟩
  rintro ⟨ω₀, hAS⟩
  have h1 := (@isAssociationScheme_iff_isCoherentConfig _ _ _ _ inst ω₀ _).mp hAS |>.2
  let x₀ : Σ i : Fin 2, AltThreeFourOmega i := ⟨0, (0 : AltThreeFourOmega 0)⟩
  let x₁ : Σ i : Fin 2, AltThreeFourOmega i := ⟨1, (0 : AltThreeFourOmega 1)⟩
  have hx₀ : AssociationScheme.orbitalAdjMatrix (sigmaProdSubgroup altThreeFourSubgroup)
      (Σ i : Fin 2, AltThreeFourOmega i) ω₀ x₀ x₀ = 1 := by
    simp [h1]
  have hx₁ : AssociationScheme.orbitalAdjMatrix (sigmaProdSubgroup altThreeFourSubgroup)
      (Σ i : Fin 2, AltThreeFourOmega i) ω₀ x₁ x₁ = 1 := by
    simp [h1]
  have hm₀ : (x₀, x₀) ∈ MulAction.orbitRel.Quotient.orbit ω₀ := by
    by_contra hnot
    rw [AssociationScheme.orbitalAdjMatrix_def,
      AssociationScheme.relAdjMatrix_apply_of_notMem hnot] at hx₀
    exact zero_ne_one hx₀
  have hm₁ : (x₁, x₁) ∈ MulAction.orbitRel.Quotient.orbit ω₀ := by
    by_contra hnot
    rw [AssociationScheme.orbitalAdjMatrix_def,
      AssociationScheme.relAdjMatrix_apply_of_notMem hnot] at hx₁
    exact zero_ne_one hx₁
  have hq : Quotient.mk _ (x₁, x₁) = Quotient.mk _ (x₀, x₀) :=
    (MulAction.orbitRel.Quotient.mem_orbit.mp hm₁).trans
      (MulAction.orbitRel.Quotient.mem_orbit.mp hm₀).symm
  obtain ⟨g, hg⟩ := Quotient.exact hq
  obtain ⟨f, _, hf⟩ := mem_sigmaProdSubgroup_iff.mp g.2
  have hgx₀ : (g • x₀).1 = 0 := by
    change ((g : Equiv.Perm (Σ i : Fin 2, AltThreeFourOmega i))
      ⟨0, (0 : AltThreeFourOmega 0)⟩).1 = 0
    rw [← hf, sigmaPermHom_apply]
  have h10 : (1 : Fin 2) = 0 := by
    have hfst := congrArg (fun p : (Σ i : Fin 2, AltThreeFourOmega i) × _ ↦ p.1.1) hg
    simpa [x₁, hgx₀] using hfst.symm
  omega

end AlternatingBenchmark

end Papers.arxiv_2202_09765
