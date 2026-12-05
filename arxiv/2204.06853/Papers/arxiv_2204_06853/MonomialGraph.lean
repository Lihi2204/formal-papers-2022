module

/- Source paper attribution (adapted work):
Adapted from "On the Shannon capacity of sums and products of graphs" by Alexander Schrijver,
arXiv:2204.06853 (https://arxiv.org/abs/2204.06853).
Copyright © 2022 Alexander Schrijver.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code at
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: Alexander Schrijver has not endorsed or reviewed this adapted work. -/

public import PaperLib.Combinatorics.SpectralGraph.ShannonPower

/-!
# Monomial Graphs and Strong-Product Isomorphism Laws

This module constructs genuine monomial graphs $G_1^{e_1} \boxtimes \cdots \boxtimes G_n^{e_n}$
on `SimpleGraph` carriers for exponent multi-indices `e : Fin n →₀ ℕ` and establishes their
structural isomorphism laws and Shannon capacity evaluations:

1. **Monomial graphs (`Papers.arxiv_2204_06853.monomialGraph`)**: For an exponent multi-index
   `e : Fin n →₀ ℕ`, the monomial graph $G_1^{e_1} \boxtimes \cdots \boxtimes G_n^{e_n}$ is
   realized as the indexed strong product `SimpleGraph.strongProdPi fun i ↦ (G i).strongPow (e i)`
   on `∀ i : Fin n, Fin (e i) → V i`, together with its adjacency characterization
   `monomialGraph_adj`.
2. **Structural isomorphism laws**: Canonical graph isomorphisms at exponent `0`
   (`monomialGraphZeroIso`), single-variable exponent `Finsupp.single i₀ 1`
   (`monomialGraphSingleIso`), exponent addition `e₁ + e₂` (`monomialGraphAddIso`), scalar
   multiplication `k • e` (`monomialGraphSmulIso`), and indexed strong products of monomial graphs
   (`monomialGraphStrongProdPiIso`).
3. **Shannon capacity and nonemptiness**: Exact Shannon capacity evaluations at `0`
   (`shannonCapacity_monomialGraph_zero`) and `Finsupp.single i₀ 1`
   (`shannonCapacity_monomialGraph_single`), and vertex-set nonemptiness when all base vertex
   types are nonempty (`nonempty_monomialGraph`).

## Main declarations

* `Papers.arxiv_2204_06853.monomialGraph`,
  `Papers.arxiv_2204_06853.monomialGraph_def`,
  `Papers.arxiv_2204_06853.monomialGraph_adj`.
* `Papers.arxiv_2204_06853.monomialGraphZeroIso`,
  `Papers.arxiv_2204_06853.monomialGraphSingleIso`,
  `Papers.arxiv_2204_06853.monomialGraphAddIso`,
  `Papers.arxiv_2204_06853.monomialGraphAddIso_apply`,
  `Papers.arxiv_2204_06853.monomialGraphAddIso_symm_apply`,
  `Papers.arxiv_2204_06853.monomialGraphSmulIso`,
  `Papers.arxiv_2204_06853.monomialGraphSmulIso_apply`,
  `Papers.arxiv_2204_06853.monomialGraphSmulIso_symm_apply`,
  `Papers.arxiv_2204_06853.monomialGraphStrongProdPiIso`.
* `Papers.arxiv_2204_06853.shannonCapacity_monomialGraph_zero`,
  `Papers.arxiv_2204_06853.shannonCapacity_monomialGraph_single`,
  `Papers.arxiv_2204_06853.nonempty_monomialGraph`.

## Source correspondence

Corresponds to `main.tex`:

* Section 1 (`Introduction`, ): strong product of graphs with unit $K_1$,
  monomial graph evaluation $G_1^{e_1} \cdots G_n^{e_n}$ for $e \in \mathbb{N}^n$, and exponent
  algebra (`monomialGraph`, `monomialGraphZeroIso`, `monomialGraphSingleIso`,
  `monomialGraphAddIso`, `monomialGraphSmulIso`, `monomialGraphStrongProdPiIso`).
* Section 4 (`Extension to polynomials`): nonemptiness of monomial graphs when each $G_i$ has at
  least one vertex (`nonempty_monomialGraph`) and product fusion into monomial summands
  (`monomialGraphStrongProdPiIso`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_06853

open SimpleGraph
open scoped Finset

section MonomialGraph

/-- The **monomial graph** $G_1^{e_1} \boxtimes \cdots \boxtimes G_n^{e_n}$ for an exponent vector
`e : Fin n →₀ ℕ`, defined as the indexed strong product of strong powers `(G i).strongPow (e i)`. -/
@[expose] def monomialGraph {n : ℕ} {V : Fin n → Type*} (G : ∀ i : Fin n, SimpleGraph (V i))
    (e : Fin n →₀ ℕ) : SimpleGraph (∀ i : Fin n, Fin (e i) → V i) :=
  strongProdPi fun i ↦ (G i).strongPow (e i)

/-- Definitional unfolding of `Papers.arxiv_2204_06853.monomialGraph`. -/
theorem monomialGraph_def {n : ℕ} {V : Fin n → Type*} (G : ∀ i : Fin n, SimpleGraph (V i))
    (e : Fin n →₀ ℕ) :
    monomialGraph G e = strongProdPi fun i ↦ (G i).strongPow (e i) :=
  rfl

/-- Adjacency characterization for `Papers.arxiv_2204_06853.monomialGraph`. -/
@[simp, grind =]
theorem monomialGraph_adj {n : ℕ} {V : Fin n → Type*} {G : ∀ i : Fin n, SimpleGraph (V i)}
    {e : Fin n →₀ ℕ} {u v : ∀ i : Fin n, Fin (e i) → V i} :
    (monomialGraph G e).Adj u v ↔
      u ≠ v ∧ ∀ (i : Fin n) (j : Fin (e i)), u i j = v i j ∨ (G i).Adj (u i j) (v i j) := by
  rw [monomialGraph_def, strongProdPi_adj]
  refine and_congr_right fun _ ↦ ⟨fun h i j ↦ ?_, fun h i ↦ ?_⟩
  · rcases h i with heq | hadj
    · exact Or.inl (congrFun heq j)
    · exact (strongPow_adj.mp hadj).2 j
  · by_cases heq : u i = v i
    · exact Or.inl heq
    · exact Or.inr (strongPow_adj.mpr ⟨heq, h i⟩)

/-- The monomial graph at exponent `0` is canonically isomorphic to `(⊤ : SimpleGraph Unit)`. -/
def monomialGraphZeroIso {n : ℕ} {V : Fin n → Type*} (G : ∀ i : Fin n, SimpleGraph (V i)) :
    monomialGraph G 0 ≃g (⊤ : SimpleGraph Unit) where
  toFun _ := ()
  invFun _ _ j := Fin.elim0 j
  left_inv u := funext fun _ ↦ funext fun j ↦ j.elim0
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    have huv : u = v := funext fun _ ↦ funext fun j ↦ j.elim0
    simp [huv]

/-- The monomial graph at `Finsupp.single i₀ 1` is canonically isomorphic to `G i₀`. -/
noncomputable def monomialGraphSingleIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (i₀ : Fin n) :
    monomialGraph G (Finsupp.single i₀ 1) ≃g G i₀ where
  toFun u := u i₀ (Fin.cast Finsupp.single_eq_same.symm 0)
  invFun v i j :=
    if h : i = i₀ then h ▸ v
    else Fin.elim0 (Fin.cast (Finsupp.single_eq_of_ne h) j)
  left_inv u := by
    ext i j
    by_cases h : i = i₀
    · subst h
      dsimp only
      rw [dite_eq_left rfl]
      congr 1
      refine Fin.ext ?_
      have hlt : j.val < 1 := lt_of_lt_of_eq j.isLt Finsupp.single_eq_same
      simp [Nat.lt_one_iff.mp hlt]
    · exact Fin.elim0 (Fin.cast (Finsupp.single_eq_of_ne h) j)
  right_inv v := by
    dsimp only
    rw [dite_eq_left rfl]
  map_rel_iff' {u v} := by
    have h_inj : ∀ x y : ∀ i : Fin n, Fin ((Finsupp.single i₀ 1) i) → V i,
        x i₀ (Fin.cast Finsupp.single_eq_same.symm 0) =
          y i₀ (Fin.cast Finsupp.single_eq_same.symm 0) → x = y := by
      intro x y hxy
      ext i j
      by_cases h : i = i₀
      · subst h
        have hj : j = Fin.cast Finsupp.single_eq_same.symm 0 := by
          refine Fin.ext ?_
          have hlt : j.val < 1 := lt_of_lt_of_eq j.isLt Finsupp.single_eq_same
          simp [Nat.lt_one_iff.mp hlt]
        rw [hj, hxy]
      · exact Fin.elim0 (Fin.cast (Finsupp.single_eq_of_ne h) j)
    simp only [Equiv.coe_fn_mk, monomialGraph_adj]
    constructor
    · intro hadj
      refine ⟨fun heq ↦ (G i₀).ne_of_adj hadj (congrFun (congrFun heq i₀) _), fun i j ↦ ?_⟩
      by_cases h : i = i₀
      · subst h
        have hj : j = Fin.cast Finsupp.single_eq_same.symm 0 := by
          refine Fin.ext ?_
          have hlt : j.val < 1 := lt_of_lt_of_eq j.isLt Finsupp.single_eq_same
          simp [Nat.lt_one_iff.mp hlt]
        rw [hj]
        exact Or.inr hadj
      · exact Fin.elim0 (Fin.cast (Finsupp.single_eq_of_ne h) j)
    · rintro ⟨hne, hcoord⟩
      rcases hcoord i₀ (Fin.cast Finsupp.single_eq_same.symm 0) with heq | hadj
      · exact absurd (h_inj u v heq) hne
      · exact hadj

/-- Additive isomorphism law for monomial graphs:
`monomialGraph G (e₁ + e₂) ≃g monomialGraph G e₁ ⊠ monomialGraph G e₂`. -/
@[expose] noncomputable def monomialGraphAddIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (e₁ e₂ : Fin n →₀ ℕ) :
    monomialGraph G (e₁ + e₂) ≃g monomialGraph G e₁ ⊠ monomialGraph G e₂ where
  toFun u := (fun i j ↦ u i (Fin.castAdd (e₂ i) j), fun i k ↦ u i (Fin.natAdd (e₁ i) k))
  invFun p i m := Fin.append (p.1 i) (p.2 i) m
  left_inv u := funext fun i ↦ funext
    (Fin.addCases (fun j ↦ Fin.append_left _ _ j) fun k ↦ Fin.append_right _ _ k)
  right_inv p := Prod.ext
    (funext fun i ↦ funext fun j ↦ Fin.append_left _ _ j)
    (funext fun i ↦ funext fun k ↦ Fin.append_right _ _ k)
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, strongProd_adj, monomialGraph_adj]
    constructor
    · rintro ⟨hne, h1, h2⟩
      refine ⟨fun heq ↦ hne (Prod.ext (funext fun i ↦ funext fun j ↦ ?_)
        (funext fun i ↦ funext fun k ↦ ?_)), fun i m ↦ ?_⟩
      · exact congrFun (congrFun heq i) _
      · exact congrFun (congrFun heq i) _
      · refine Fin.addCases
          (motive := fun x ↦ u i x = v i x ∨ (G i).Adj (u i x) (v i x))
          (fun j ↦ ?_) (fun k ↦ ?_) m
        · rcases h1 with h1eq | ⟨_, h1c⟩
          · exact Or.inl (congrFun (congrFun h1eq i) j)
          · exact h1c i j
        · rcases h2 with h2eq | ⟨_, h2c⟩
          · exact Or.inl (congrFun (congrFun h2eq i) k)
          · exact h2c i k
    · rintro ⟨hne, hcoord⟩
      have hpair :
          (fun i j ↦ u i (Fin.castAdd (e₂ i) j), fun i k ↦ u i (Fin.natAdd (e₁ i) k)) ≠
          (fun i j ↦ v i (Fin.castAdd (e₂ i) j), fun i k ↦ v i (Fin.natAdd (e₁ i) k)) := by
        intro hp
        apply hne
        ext i m
        refine Fin.addCases (motive := fun x ↦ u i x = v i x)
          (fun j ↦ congrFun (congrFun (congrArg Prod.fst hp) i) j)
          (fun k ↦ congrFun (congrFun (congrArg Prod.snd hp) i) k) m
      refine ⟨hpair, ?_, ?_⟩
      · by_cases h1eq :
            (fun i j ↦ u i (Fin.castAdd (e₂ i) j)) = fun i j ↦ v i (Fin.castAdd (e₂ i) j)
        · exact Or.inl h1eq
        · exact Or.inr ⟨h1eq, fun i j ↦ hcoord i _⟩
      · by_cases h2eq :
            (fun i k ↦ u i (Fin.natAdd (e₁ i) k)) = fun i k ↦ v i (Fin.natAdd (e₁ i) k)
        · exact Or.inl h2eq
        · exact Or.inr ⟨h2eq, fun i k ↦ hcoord i _⟩

/-- Forward evaluation of `Papers.arxiv_2204_06853.monomialGraphAddIso`. -/
theorem monomialGraphAddIso_apply {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (e₁ e₂ : Fin n →₀ ℕ)
    (u : ∀ i : Fin n, Fin ((e₁ + e₂) i) → V i) :
    monomialGraphAddIso G e₁ e₂ u =
      (fun i j ↦ u i (Fin.castAdd (e₂ i) j), fun i k ↦ u i (Fin.natAdd (e₁ i) k)) :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2204_06853.monomialGraphAddIso`. -/
theorem monomialGraphAddIso_symm_apply {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (e₁ e₂ : Fin n →₀ ℕ)
    (p : (∀ i : Fin n, Fin (e₁ i) → V i) × (∀ i : Fin n, Fin (e₂ i) → V i))
    (i : Fin n) (m : Fin ((e₁ + e₂) i)) :
    (monomialGraphAddIso G e₁ e₂).symm p i m = Fin.append (p.1 i) (p.2 i) m :=
  rfl

/-- Scalar-multiple isomorphism law for monomial graphs:
`monomialGraph G (k • e) ≃g (monomialGraph G e).strongPow k`. -/
@[expose] noncomputable def monomialGraphSmulIso {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (k : ℕ) (e : Fin n →₀ ℕ) :
    monomialGraph G (k • e) ≃g (monomialGraph G e).strongPow k where
  toFun u t i j :=
    u i (Fin.cast (Finsupp.smul_apply k e i).symm (finProdFinEquiv (t, j)))
  invFun U i m :=
    let p := finProdFinEquiv.symm (Fin.cast (Finsupp.smul_apply k e i) m)
    U p.1 i p.2
  left_inv u := by
    ext i m
    dsimp only
    rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
    rfl
  right_inv U := by
    ext t i j
    dsimp only
    have hcast :
        Fin.cast (Finsupp.smul_apply k e i)
          (Fin.cast (Finsupp.smul_apply k e i).symm (finProdFinEquiv (t, j))) =
          finProdFinEquiv (t, j) := Fin.ext rfl
    rw [hcast, finProdFinEquiv.symm_apply_apply]
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, strongPow_adj, monomialGraph_adj]
    constructor
    · rintro ⟨hne, houter⟩
      refine ⟨fun heq ↦ hne (funext fun t ↦ funext fun i ↦ funext fun j ↦
        congrFun (congrFun heq i) _), fun i m ↦ ?_⟩
      let p := finProdFinEquiv.symm (Fin.cast (Finsupp.smul_apply k e i) m)
      have hm_eq : Fin.cast (Finsupp.smul_apply k e i).symm (finProdFinEquiv (p.1, p.2)) = m := by
        rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
        exact Fin.ext rfl
      rcases houter p.1 with hteq | ⟨_, hinner⟩
      · left
        have heval := congrFun (congrFun hteq i) p.2
        rwa [hm_eq] at heval
      · have heval := hinner i p.2
        rwa [hm_eq] at heval
    · rintro ⟨hne, hcoord⟩
      refine ⟨fun heq ↦ hne (funext fun i ↦ funext fun m ↦ ?_), fun t ↦ ?_⟩
      · have hp := congrFun (congrFun (congrFun heq
          (finProdFinEquiv.symm (Fin.cast (Finsupp.smul_apply k e i) m)).1) i)
          (finProdFinEquiv.symm (Fin.cast (Finsupp.smul_apply k e i) m)).2
        have hm_eq : Fin.cast (Finsupp.smul_apply k e i).symm
            (finProdFinEquiv ((finProdFinEquiv.symm (Fin.cast (Finsupp.smul_apply k e i) m)).1,
              (finProdFinEquiv.symm (Fin.cast (Finsupp.smul_apply k e i) m)).2)) = m := by
          rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
          exact Fin.ext rfl
        rwa [hm_eq] at hp
      · by_cases hteq :
            (fun i j ↦ u i (Fin.cast (Finsupp.smul_apply k e i).symm (finProdFinEquiv (t, j)))) =
            fun i j ↦ v i (Fin.cast (Finsupp.smul_apply k e i).symm (finProdFinEquiv (t, j)))
        · exact Or.inl hteq
        · exact Or.inr ⟨hteq, fun i j ↦ hcoord i _⟩

/-- Forward evaluation of `Papers.arxiv_2204_06853.monomialGraphSmulIso`. -/
theorem monomialGraphSmulIso_apply {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (k : ℕ) (e : Fin n →₀ ℕ)
    (u : ∀ i : Fin n, Fin ((k • e) i) → V i) (t : Fin k) (i : Fin n) (j : Fin (e i)) :
    monomialGraphSmulIso G k e u t i j =
      u i (Fin.cast (Finsupp.smul_apply k e i).symm (finProdFinEquiv (t, j))) :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2204_06853.monomialGraphSmulIso`. -/
theorem monomialGraphSmulIso_symm_apply {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (k : ℕ) (e : Fin n →₀ ℕ)
    (U : Fin k → ∀ i : Fin n, Fin (e i) → V i) (i : Fin n) (m : Fin ((k • e) i)) :
    (monomialGraphSmulIso G k e).symm U i m =
      let p := finProdFinEquiv.symm (Fin.cast (Finsupp.smul_apply k e i) m)
      U p.1 i p.2 :=
  rfl

/-- Indexed strong products of monomial graphs fuse into the monomial graph of the sum exponent:
`strongProdPi (fun t : Fin k ↦ monomialGraph G (φ t)) ≃g monomialGraph G (∑ t : Fin k, φ t)`. -/
noncomputable def monomialGraphStrongProdPiIso {n k : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (φ : Fin k → (Fin n →₀ ℕ)) :
    strongProdPi (fun t : Fin k ↦ monomialGraph G (φ t)) ≃g
      monomialGraph G (∑ t : Fin k, φ t) where
  toFun u i m :=
    let hsum : (∑ t : Fin k, φ t) i = ∑ t : Fin k, φ t i := by simp
    let p := finSigmaFinEquiv.symm (Fin.cast hsum m)
    u p.1 i p.2
  invFun v t i j :=
    let hsum : (∑ t : Fin k, φ t) i = ∑ t : Fin k, φ t i := by simp
    v i (Fin.cast hsum.symm (finSigmaFinEquiv (⟨t, j⟩ : (t : Fin k) × Fin (φ t i))))
  left_inv u := by
    ext t i j
    dsimp only
    have hsum : (∑ s : Fin k, φ s) i = ∑ s : Fin k, φ s i := by simp
    have hcast :
        Fin.cast hsum (Fin.cast hsum.symm
          (finSigmaFinEquiv (⟨t, j⟩ : (s : Fin k) × Fin (φ s i)))) =
          finSigmaFinEquiv (⟨t, j⟩ : (s : Fin k) × Fin (φ s i)) := Fin.ext rfl
    rw [hcast, finSigmaFinEquiv.symm_apply_apply]
  right_inv v := by
    ext i m
    dsimp only
    rw [Sigma.eta, finSigmaFinEquiv.apply_symm_apply]
    rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, monomialGraph_adj, strongProdPi_adj]
    constructor
    · rintro ⟨hne, hcoord⟩
      refine ⟨fun heq ↦ hne (funext fun i ↦ funext fun m ↦ ?_), fun t ↦ ?_⟩
      · have hsum : (∑ s : Fin k, φ s) i = ∑ s : Fin k, φ s i := by simp
        let p := finSigmaFinEquiv.symm (Fin.cast hsum m)
        exact congrFun (congrFun (congrFun heq p.1) i) p.2
      · by_cases hteq : u t = v t
        · exact Or.inl hteq
        · refine Or.inr ⟨hteq, fun i j ↦ ?_⟩
          have hsum : (∑ s : Fin k, φ s) i = ∑ s : Fin k, φ s i := by simp
          have hc := hcoord i
            (Fin.cast hsum.symm (finSigmaFinEquiv (⟨t, j⟩ : (s : Fin k) × Fin (φ s i))))
          have hcast :
              Fin.cast hsum (Fin.cast hsum.symm
                (finSigmaFinEquiv (⟨t, j⟩ : (s : Fin k) × Fin (φ s i)))) =
                finSigmaFinEquiv (⟨t, j⟩ : (s : Fin k) × Fin (φ s i)) := Fin.ext rfl
          rw [hcast, finSigmaFinEquiv.symm_apply_apply] at hc
          exact hc
    · rintro ⟨hne, houter⟩
      refine ⟨fun heq ↦ hne (funext fun t ↦ funext fun i ↦ funext fun j ↦ ?_), fun i m ↦ ?_⟩
      · have hsum : (∑ s : Fin k, φ s) i = ∑ s : Fin k, φ s i := by simp
        have hp := congrFun (congrFun heq i)
          (Fin.cast hsum.symm (finSigmaFinEquiv (⟨t, j⟩ : (s : Fin k) × Fin (φ s i))))
        have hcast :
            Fin.cast hsum (Fin.cast hsum.symm
              (finSigmaFinEquiv (⟨t, j⟩ : (s : Fin k) × Fin (φ s i)))) =
              finSigmaFinEquiv (⟨t, j⟩ : (s : Fin k) × Fin (φ s i)) := Fin.ext rfl
        rw [hcast, finSigmaFinEquiv.symm_apply_apply] at hp
        exact hp
      · have hsum : (∑ s : Fin k, φ s) i = ∑ s : Fin k, φ s i := by simp
        let p := finSigmaFinEquiv.symm (Fin.cast hsum m)
        rcases houter p.1 with hteq | ⟨_, hinner⟩
        · exact Or.inl (congrFun (congrFun hteq i) p.2)
        · exact hinner i p.2

/-- The monomial graph at exponent `0` has Shannon capacity `1`. -/
theorem shannonCapacity_monomialGraph_zero {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) :
    (monomialGraph G 0).shannonCapacity = 1 := by
  rw [(monomialGraphZeroIso G).shannonCapacity_eq, shannonCapacity_top]

/-- The monomial graph at `Finsupp.single i₀ 1` has Shannon capacity `(G i₀).shannonCapacity`. -/
theorem shannonCapacity_monomialGraph_single {n : ℕ} {V : Fin n → Type*}
    (G : ∀ i : Fin n, SimpleGraph (V i)) (i₀ : Fin n) :
    (monomialGraph G (Finsupp.single i₀ 1)).shannonCapacity = (G i₀).shannonCapacity :=
  (monomialGraphSingleIso G i₀).shannonCapacity_eq

/-- Every monomial graph built from nonempty vertex types has a nonempty vertex set. -/
theorem nonempty_monomialGraph {n : ℕ} {V : Fin n → Type*} [∀ i, Nonempty (V i)]
    (e : Fin n →₀ ℕ) : Nonempty (∀ i : Fin n, Fin (e i) → V i) :=
  ⟨fun i _ ↦ Classical.arbitrary (V i)⟩

end MonomialGraph

end Papers.arxiv_2204_06853
