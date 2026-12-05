module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Larki, "Exel-Pardo algebras of
   self-similar $k$-graphs", arXiv:2202.06906, https://arxiv.org/abs/2202.06906. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06906.BoundaryQuotient
public import Papers.arxiv_2202_06906.ExelPardoAlgebra
import all Papers.arxiv_2202_06906.ExelPardoAlgebra

/-!
# Section 3 (Part 2): Theorem 3.6 — The Zappa-Szép Isomorphism

This module formalizes the second part of Section 3 of Hossein Larki,
*Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v1`):

* Theorem 3.6 (, `main.tex:324-374`): For a single-vertex self-similar $k$-graph
  $(G, \Lambda)$ ($\Lambda^0 = \{v_0\}$) such that $g \mapsto \varphi(g, \mu)$ is surjective for
  every $\mu \in \Lambda$, there is an explicit $R$-algebra $*$-isomorphism
  $$\pi : \mathrm{EP}_R(G, \Lambda) \simeq_\star \mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$$
  sending $s_\mu \mapsto t_{(\mu, e_G)}$ and $u_{v_0, g} \mapsto t_{(v_0, g)}$
  (`exelPardoStarAlgEquivBoundaryQuotient`).
  (Note: `main.tex:325` contains a typographical slip printing $q_{(v, g)}$ for $t_{(v, g)}$, as
  confirmed by `main.tex:330, 345, 353`.)
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## Orthogonal-idempotent product and sum identities -/

/-- For a family of pairwise orthogonal idempotents $\{p_i : i \in \iota\}$ in a ring $A$,
$\sum_{i \in s} p_i$ is idempotent and satisfies
$\left(\sum_{i \in s_1} p_i\right)\left(\sum_{j \in s_2} p_j\right) = \sum_{i \in s_1 \cap s_2} p_i$
(cf. `main.tex:335, 371`). -/
theorem sum_mul_sum_of_orth_idem {ι A : Type*} [DecidableEq ι] [NonUnitalRing A]
    {p : ι → A} (hidem : ∀ i, p i * p i = p i)
    (horth : ∀ {i j}, i ≠ j → p i * p j = 0) (s₁ s₂ : Finset ι) :
    (∑ i ∈ s₁, p i) * (∑ j ∈ s₂, p j) = ∑ i ∈ s₁ ∩ s₂, p i := by
  rw [Finset.sum_mul]
  have h1 : ∀ i ∈ s₁, p i * ∑ j ∈ s₂, p j = if i ∈ s₂ then p i else 0 := fun i _ ↦ by
    rw [Finset.mul_sum]
    by_cases hi : i ∈ s₂
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ horth hji.symm) (fun h ↦ (h hi).elim), hidem]
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun j hj ↦ horth fun h ↦ hi (h ▸ hj)
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  rfl

/-- For a list of subsets $S_1, \dots, S_l$ of a family of pairwise orthogonal idempotents
$\{p_i\}$, $\prod_{r=1}^l \left(1 - \sum_{i \in S_r} p_i\right) =
1 - \sum_{i \in \bigcup_{r=1}^l S_r} p_i$ (`main.tex:335, 371`). -/
theorem list_prod_one_sub_sum_of_orth_idem {ι A : Type*} [DecidableEq ι] [Ring A]
    {p : ι → A} (hidem : ∀ i, p i * p i = p i)
    (horth : ∀ {i j}, i ≠ j → p i * p j = 0) (L : List (Finset ι)) :
    (L.map fun s ↦ (1 : A) - ∑ i ∈ s, p i).prod =
      1 - ∑ i ∈ L.foldr (· ∪ ·) ∅, p i := by
  induction L with
  | nil => simp
  | cons s Ls ih =>
    rw [List.map_cons, List.prod_cons, ih, List.foldr_cons]
    have hmul : (1 - ∑ i ∈ s, p i) * (1 - ∑ i ∈ Ls.foldr (· ∪ ·) ∅, p i) =
        1 - ∑ i ∈ s, p i - ∑ i ∈ Ls.foldr (· ∪ ·) ∅, p i +
          (∑ i ∈ s, p i) * (∑ i ∈ Ls.foldr (· ∪ ·) ∅, p i) := by noncomm_ring
    rw [hmul, sum_mul_sum_of_orth_idem hidem horth]
    have hunion := Finset.sum_union_inter (s₁ := s) (s₂ := Ls.foldr (· ∪ ·) ∅) (f := p)
    have hdiff : ∑ i ∈ s ∪ Ls.foldr (· ∪ ·) ∅, p i =
        ∑ i ∈ s, p i + ∑ i ∈ Ls.foldr (· ∪ ·) ∅, p i -
          ∑ i ∈ s ∩ Ls.foldr (· ∪ ·) ∅, p i :=
      eq_sub_of_add_eq hunion
    rw [hdiff]
    abel

/-- Special case of `list_prod_one_sub_sum_of_orth_idem` for a list of singletons
(`main.tex:335`). -/
theorem list_prod_one_sub_of_orth_idem {ι A : Type*} [DecidableEq ι] [Ring A]
    {p : ι → A} (hidem : ∀ i, p i * p i = p i)
    (horth : ∀ {i j}, i ≠ j → p i * p j = 0) (L : List ι) :
    (L.map fun i ↦ (1 : A) - p i).prod = 1 - ∑ i ∈ L.toFinset, p i := by
  have h := list_prod_one_sub_sum_of_orth_idem hidem horth (L.map ({·}))
  rw [List.map_map] at h
  have h1 : (L.map (fun i ↦ (1 : A) - p i)) =
      L.map ((fun s : Finset ι ↦ (1 : A) - ∑ i ∈ s, p i) ∘ fun i ↦ {i}) := by
    refine List.map_congr_left fun i _ ↦ ?_; simp
  have h2 : ∀ M : List ι, (M.map ({·} : ι → Finset ι)).foldr (· ∪ ·) ∅ = M.toFinset := by
    intro M
    induction M with
    | nil => rfl
    | cons a as ih => simp [ih]
  rw [h1, h, h2 L]

/-! ## Theorem 3.6: $\mathrm{EP}_R(G, \Lambda) \simeq_\star \mathcal{Q}_R^{\mathrm{alg}}$ -/

section Theorem3_6

variable {R : Type w} [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} [SingleVertexKGraph Γ] {S : SelfSimilarKGraph G Γ}

/-! ### Unital structure on $\mathrm{EP}_R(G, \Lambda)$ in the single-vertex case -/

/-- In a single-vertex self-similar $k$-graph ($\Lambda^0 = \{v_0\}$), $s_{v_0}$ is a left
identity of $\mathrm{EP}_R(G, \Lambda)$ (cf. Lemma 2.8, `main.tex:236, 340`). -/
theorem s_v₀_mul_exelPardo (a : ExelPardoAlgebra R S) :
    ExelPardoAlgebra.s R S (SingleVertexKGraph.v₀ Γ) * a = a := by
  have ha : a ∈ ExelPardoAlgebra.spanMonomials R S := by
    rw [ExelPardoAlgebra.span_monomials_eq_top]; trivial
  change a ∈ Submodule.span R (ExelPardoAlgebra.spanningMonomialSet R S) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, g, ν, _, rfl⟩
    rw [ExelPardoAlgebra.monomial_def, ← mul_assoc, ← mul_assoc,
      ← SingleVertexKGraph.r_eq (Γ := Γ) μ,
      (ExelPardoAlgebra.isExelPardoFamily R S).kp.s_range_mul_s]
  | zero => rw [mul_zero]
  | add x y _ _ hx hy => rw [mul_add, hx, hy]
  | smul c x _ hx => rw [mul_smul_comm, hx]

/-- In a single-vertex self-similar $k$-graph ($\Lambda^0 = \{v_0\}$), $s_{v_0}$ is a right
identity of $\mathrm{EP}_R(G, \Lambda)$. -/
theorem mul_s_v₀_exelPardo (a : ExelPardoAlgebra R S) :
    a * ExelPardoAlgebra.s R S (SingleVertexKGraph.v₀ Γ) = a := by
  have h := congrArg star (s_v₀_mul_exelPardo (R := R) (S := S) (star a))
  rw [star_mul, star_star,
    (ExelPardoAlgebra.isExelPardoFamily R S).kp.ck1_star (SingleVertexKGraph.d_v₀ (Γ := Γ))] at h
  exact h

/-- Multiplicative identity $1_{\mathrm{EP}} = s_{v_0}$ on `ExelPardoAlgebra R S` in the
single-vertex case (`main.tex:236, 340`). -/
@[instance_reducible]
noncomputable def singleVertexOne : One (ExelPardoAlgebra R S) :=
  ⟨ExelPardoAlgebra.s R S (SingleVertexKGraph.v₀ Γ)⟩

/-- Relative to the single-vertex unit $1_{\mathrm{EP}} = s_{v_0}$, `ExelPardoAlgebra R S` carries
a canonical unital `Ring` structure (`main.tex:236, 340`). -/
@[instance_reducible]
noncomputable def singleVertexRing : Ring (ExelPardoAlgebra R S) :=
  { (inferInstance : NonUnitalRing (ExelPardoAlgebra R S)), singleVertexOne (R := R) (S := S) with
    one_mul := s_v₀_mul_exelPardo (R := R) (S := S)
    mul_one := mul_s_v₀_exelPardo (R := R) (S := S) }

/-- The `StarRing` instance on `ExelPardoAlgebra R S` compatible with `singleVertexRing`. -/
@[instance_reducible]
noncomputable def singleVertexStarRing :
    @StarRing (ExelPardoAlgebra R S)
      (singleVertexRing (R := R) (S := S)).toNonUnitalNonAssocSemiring where
  star := star
  star_involutive := star_star
  star_mul := star_mul
  star_add := star_add

/-- Relative to `singleVertexRing`, `ExelPardoAlgebra R S` carries a canonical unital `Algebra R`
structure (`main.tex:236, 340`). -/
@[instance_reducible]
noncomputable def singleVertexAlgebra :
    @Algebra R (ExelPardoAlgebra R S) _ (singleVertexRing (R := R) (S := S)).toSemiring := by
  let : Ring (ExelPardoAlgebra R S) := singleVertexRing (R := R) (S := S)
  exact Algebra.ofModule smul_mul_assoc mul_smul_comm

/-! ### Step 1: The $(G, \Lambda)$-family in $\mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$
and the homomorphism $\pi$ -/

/-- For every $n \in \mathbb{N}^k$, the set of cylinders $\{\mu\Lambda : \mu \in \Lambda^n\}$ is a
foundation set in $\mathcal{J}(\Lambda)$ (`main.tex:333`). -/
theorem isFoundationSet_rowSlice_cylinderIdeal (n : Fin k → ℕ) :
    IsFoundationSet (SingleVertexMonoid Γ)
      ((Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n).image (cylinderIdeal Γ)) := by
  classical
  rw [isFoundationSet_iff]
  refine ⟨fun X hX ↦ ?_, fun Y hY ⟨⟨η⟩, hηY⟩ ↦ ?_⟩
  · rw [Finset.mem_image] at hX; rcases hX with ⟨μ, _, rfl⟩
    exact cylinderIdeal_mem_constructibleRightIdeals μ
  · rcases isUniformCylinderUnion_iff.mp
        (isUniformCylinderUnion_of_mem_constructibleRightIdeals hY) with ⟨m, E, hE, rfl⟩
    rcases mem_cylinderUnion.mp hηY with ⟨ν, hνE, _⟩
    have hdν : Γ.d ν = m := hE ν hνE
    let l := m ⊔ n
    have hml : m ≤ l := le_sup_left
    have hnl : n ≤ l := le_sup_right
    rcases Γ.rowSlice_nonempty (Γ.d_s ν) (l - m) with ⟨α, hα⟩
    rw [Γ.mem_rowSlice] at hα
    have hdl : Γ.d (Γ.comp ν α) = l := by
      rw [SingleVertexKGraph.d_comp_all (Γ := Γ), hdν, hα.2.2]
      ext i; exact Nat.add_sub_of_le (hml i)
    let μ := Γ.prefixOf (Γ.comp ν α) n
    have hμ_slice : μ ∈ Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n := by
      rw [SingleVertexKGraph.mem_rowSlice_v₀]; exact Γ.d_prefixOf (hdl ▸ hnl)
    refine ⟨cylinderIdeal Γ μ, Finset.mem_image_of_mem _ hμ_slice, ⟨⟨Γ.comp ν α⟩, ?_, ?_⟩⟩
    · rw [mem_cylinderIdeal_iff_prefixOf, Γ.d_prefixOf (hdl ▸ hnl)]
      exact ⟨hdl ▸ hnl, rfl⟩
    · exact mem_cylinderUnion.mpr ⟨ν, hνE, mem_cylinderIdeal.mpr ⟨α, rfl⟩⟩

/-- Cylinder-product identity $t_{(\mu, 1)} q_{\Lambda \bowtie G} t_{(\mu, 1)}^* =
q_{\mu\Lambda \times G}$ in $\mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$ (`main.tex:337`). -/
theorem t_one_mul_star_t_one_eq_q_cylinder (μ : Λ) :
    BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨μ, 1⟩ *
        star (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨μ, 1⟩) =
      BoundaryQuotientAlgebra.q R (ZappaSzepProduct S) (prodUniv S (cylinderIdeal Γ μ)) := by
  have h := BoundaryQuotientAlgebra.t_q_star_t (R := R) (M := ZappaSzepProduct S)
    ⟨μ, 1⟩ univ_mem_constructibleRightIdeals
  have hcyl : leftMulSet (⟨μ⟩ : SingleVertexMonoid Γ) Set.univ = cylinderIdeal Γ μ := by
    ext ⟨η⟩
    simp only [mem_leftMulSet, Set.mem_univ, true_and, mem_cylinderIdeal,
      SingleVertexMonoid.ext_iff, SingleVertexMonoid.mul_path]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.path, ha⟩, fun ⟨α, hα⟩ ↦ ⟨⟨α⟩, hα⟩⟩
  rw [BoundaryQuotientAlgebra.q_univ, mul_one, ← prodUniv_univ (S := S),
    leftMulSet_prodUniv_one, hcyl] at h
  exact h

/-- Pairwise orthogonality of $\{t_{(\mu, 1)} t_{(\mu, 1)}^* : d(\mu) = n\}$ in
$\mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$ (`main.tex:335`). -/
theorem t_one_proj_orth {μ ν : Λ} (hd : Γ.d μ = Γ.d ν) (hne : μ ≠ ν) :
    (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨μ, 1⟩ *
        star (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨μ, 1⟩)) *
      (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨ν, 1⟩ *
        star (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨ν, 1⟩)) = 0 := by
  rw [t_one_mul_star_t_one_eq_q_cylinder, t_one_mul_star_t_one_eq_q_cylinder,
    BoundaryQuotientAlgebra.q_mul_q
      (prodUniv_mem_constructibleRightIdeals (cylinderIdeal_mem_constructibleRightIdeals μ))
      (prodUniv_mem_constructibleRightIdeals (cylinderIdeal_mem_constructibleRightIdeals ν)),
    ← prodUniv_inter, cylinderIdeal_inter_eq_empty_of_d_eq_of_ne hd hne, prodUniv_empty,
    BoundaryQuotientAlgebra.q_empty]

variable (R S) in
/-- Candidate path generators $S_\mu := t_{(\mu, e_G)}$ in
$\mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$ (`main.tex:330`). -/
noncomputable def bqS (μ : Λ) : BoundaryQuotientAlgebra R (ZappaSzepProduct S) :=
  BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨μ, 1⟩

variable (R S) in
/-- Candidate group generators $U_{v_0, g} := t_{(v_0, g)}$ in
$\mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$ (`main.tex:330`). -/
noncomputable def bqU (v : Λ) (g : G) : BoundaryQuotientAlgebra R (ZappaSzepProduct S) :=
  if Γ.d v = 0 then BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩
  else 0

theorem bqU_mul_star_bqU (g : G) :
    BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩ *
      star (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩) = 1 := by
  have h := BoundaryQuotientAlgebra.t_q_star_t (R := R) (M := ZappaSzepProduct S)
    ⟨SingleVertexKGraph.v₀ Γ, g⟩ univ_mem_constructibleRightIdeals
  rw [BoundaryQuotientAlgebra.q_univ, mul_one] at h
  have hset :
      leftMulSet (⟨SingleVertexKGraph.v₀ Γ, g⟩ : ZappaSzepProduct S) Set.univ = Set.univ := by
    rw [← prodUniv_univ (S := S), leftMulSet_prodUniv]
    simp only [Set.image_univ_of_surjective (actMonoid_bijective (S := S) g).2,
      SingleVertexMonoid.ofPath_v₀, leftMulSet_one, prodUniv_univ]
  rw [hset, BoundaryQuotientAlgebra.q_univ] at h
  exact h

/-- Verification that `(bqS, bqU)` is a $(G, \Lambda)$-family in
$\mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$ (`main.tex:331-342`). -/
theorem isExelPardoFamily_bq
    (hphi : ∀ μ : Λ, Function.Surjective (fun g : G ↦ S.phi g μ)) :
    IsExelPardoFamily S (bqS R S) (bqU R S) := by
  have hck2 : ∀ {μ ν : Λ}, Γ.s μ = Γ.r ν → bqS R S (Γ.comp μ ν) = bqS R S μ * bqS R S ν := by
    intro μ ν _
    rw [bqS, bqS, bqS, BoundaryQuotientAlgebra.t_mul]
    congr 1; ext <;> simp [S.one_act, S.phi_one]
  have hck3 : ∀ μ : Λ, star (bqS R S μ) * bqS R S μ = bqS R S (Γ.s μ) := fun μ ↦ by
    rw [bqS, bqS, SingleVertexKGraph.s_eq (Γ := Γ) μ, ZappaSzepProduct.mk_v₀_one,
      BoundaryQuotientAlgebra.t_one, BoundaryQuotientAlgebra.star_t_mul_t]
  have hck3_orth : ∀ {μ ν : Λ}, Γ.d μ = Γ.d ν → μ ≠ ν → star (bqS R S μ) * bqS R S ν = 0 := by
    intro μ ν hd hne
    have h0 : (bqS R S μ * star (bqS R S μ)) * (bqS R S ν * star (bqS R S ν)) = 0 :=
      t_one_proj_orth (R := R) (S := S) hd hne
    have h1 : star (bqS R S μ) * ((bqS R S μ * star (bqS R S μ)) *
        (bqS R S ν * star (bqS R S ν))) * bqS R S ν = 0 := by
      rw [h0, mul_zero, zero_mul]
    have h2 : star (bqS R S μ) * ((bqS R S μ * star (bqS R S μ)) *
        (bqS R S ν * star (bqS R S ν))) * bqS R S ν =
        (star (bqS R S μ) * bqS R S μ) * (star (bqS R S μ) * bqS R S ν) *
          (star (bqS R S ν) * bqS R S ν) := by noncomm_ring
    rw [h2] at h1
    have hs1 : star (bqS R S μ) * bqS R S μ = 1 := BoundaryQuotientAlgebra.star_t_mul_t _
    have hs2 : star (bqS R S ν) * bqS R S ν = 1 := BoundaryQuotientAlgebra.star_t_mul_t _
    rw [hs1, hs2, one_mul, mul_one] at h1
    exact h1
  have hkp : IsKumjianPaskFamily Γ (bqS R S) :=
    { partial_isometry := IsKumjianPaskFamily.partial_isometry_of_ck2_ck3 hck2 hck3
      ck1_idem := fun {v} hv ↦ by
        rw [SingleVertexKGraph.eq_v₀ (Γ := Γ) hv, bqS, ZappaSzepProduct.mk_v₀_one,
          BoundaryQuotientAlgebra.t_one, one_mul]
      ck1_star := fun {v} hv ↦ by
        rw [SingleVertexKGraph.eq_v₀ (Γ := Γ) hv, bqS, ZappaSzepProduct.mk_v₀_one,
          BoundaryQuotientAlgebra.t_one, star_one]
      ck1_orth := fun {v w} hv hw hne ↦
        (hne ((SingleVertexKGraph.eq_v₀ (Γ := Γ) hv).trans
          (SingleVertexKGraph.eq_v₀ (Γ := Γ) hw).symm)).elim
      ck2 := hck2
      ck3 := hck3
      ck3_orth := hck3_orth
      ck4 := fun {v} hv n ↦ by
        classical
        rw [SingleVertexKGraph.eq_v₀ (Γ := Γ) hv]
        have hF_lam := isFoundationSet_rowSlice_cylinderIdeal (Γ := Γ) n
        have hF_zs : IsFoundationSet (ZappaSzepProduct S)
            (((Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n).image (cylinderIdeal Γ)).image
              (prodUniv S)) :=
          (isFoundationSet_zappaSzep_iff hphi
            (fun _ hX ↦ hF_lam.mem_constructibleRightIdeals hX)).mp hF_lam
        let L := (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n).toList
        let LZ := L.map fun μ ↦ prodUniv S (cylinderIdeal Γ μ)
        have hLZ_toFinset : LZ.toFinset =
            ((Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n).image (cylinderIdeal Γ)).image
              (prodUniv S) := by
          ext Z; simp [LZ, L, Finset.mem_image]
        have hprod0 : (LZ.map fun X ↦
            (1 : BoundaryQuotientAlgebra R (ZappaSzepProduct S)) -
              BoundaryQuotientAlgebra.q R (ZappaSzepProduct S) X).prod = 0 :=
          BoundaryQuotientAlgebra.prod_one_sub_q_eq_zero (hLZ_toFinset ▸ hF_zs)
        have hprod_eq : (LZ.map fun X ↦
            (1 : BoundaryQuotientAlgebra R (ZappaSzepProduct S)) -
              BoundaryQuotientAlgebra.q R (ZappaSzepProduct S) X).prod =
            (L.map fun μ ↦ (1 : BoundaryQuotientAlgebra R (ZappaSzepProduct S)) -
              (if Γ.d μ = n then bqS R S μ * star (bqS R S μ) else 0)).prod := by
          rw [List.map_map]
          congr 1; refine List.map_congr_left fun μ hμ ↦ ?_
          have hdμ : Γ.d μ = n := by
            rw [Finset.mem_toList, SingleVertexKGraph.mem_rowSlice_v₀] at hμ; exact hμ
          simp only [Function.comp_def, hdμ, ↓reduceIte, bqS, t_one_mul_star_t_one_eq_q_cylinder]
        rw [hprod_eq] at hprod0
        have hidem : ∀ μ : Λ,
            (if Γ.d μ = n then bqS R S μ * star (bqS R S μ) else 0) *
              (if Γ.d μ = n then bqS R S μ * star (bqS R S μ) else 0) =
            (if Γ.d μ = n then bqS R S μ * star (bqS R S μ) else 0) := fun μ ↦ by
          split_ifs with h
          · have hμc := prodUniv_mem_constructibleRightIdeals (S := S)
              (cylinderIdeal_mem_constructibleRightIdeals μ)
            rw [bqS, t_one_mul_star_t_one_eq_q_cylinder,
              BoundaryQuotientAlgebra.q_mul_q hμc hμc, Set.inter_self]
          · rw [mul_zero]
        have horth : ∀ {μ ν : Λ}, μ ≠ ν →
            (if Γ.d μ = n then bqS R S μ * star (bqS R S μ) else 0) *
              (if Γ.d ν = n then bqS R S ν * star (bqS R S ν) else 0) = 0 := by
          intro μ ν hne
          split_ifs with hμ hν
          · exact t_one_proj_orth (hμ.trans hν.symm) hne
          · exact mul_zero _
          · exact zero_mul _
          · exact mul_zero _
        rw [list_prod_one_sub_of_orth_idem hidem horth L, Finset.toList_toFinset,
          sub_eq_zero] at hprod0
        rw [bqS, ZappaSzepProduct.mk_v₀_one, BoundaryQuotientAlgebra.t_one, hprod0]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        rw [SingleVertexKGraph.mem_rowSlice_v₀] at hμ; simp [hμ] }
  refine ⟨hkp, fun g hv ↦ by simp [bqU, hv], fun {v} hv ↦ ?_, fun {v} hv g ↦ ?_,
    fun {v} hv g μ ↦ ?_, fun {v w} hv hw g h ↦ ?_⟩
  · simp only [bqU, bqS, hv, ↓reduceIte]
    rw [SingleVertexKGraph.eq_v₀ (Γ := Γ) hv]
  · simp only [bqU, hv, ↓reduceIte, S.d_act]
    have hmul : BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩ *
        BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⁻¹⟩ = 1 := by
      rw [BoundaryQuotientAlgebra.t_mul]
      have h1 : (⟨SingleVertexKGraph.v₀ Γ, g⟩ * ⟨SingleVertexKGraph.v₀ Γ, g⁻¹⟩ :
          ZappaSzepProduct S) = 1 := by ext <;> simp
      rw [h1, BoundaryQuotientAlgebra.t_one]
    calc star (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩)
        = star (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩) *
            1 := (mul_one _).symm
      _ = star (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩) *
            (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩ *
              BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⁻¹⟩) := by
          rw [hmul]
      _ = (star (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩) *
            BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩) *
          BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⁻¹⟩ := by
          noncomm_ring
      _ = BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⁻¹⟩ := by
          rw [BoundaryQuotientAlgebra.star_t_mul_t, one_mul]
  · have hv0 : v = SingleVertexKGraph.v₀ Γ := SingleVertexKGraph.eq_v₀ (Γ := Γ) hv
    have hact_r : S.act g (Γ.r μ) = SingleVertexKGraph.v₀ Γ := by
      rw [SingleVertexKGraph.r_eq (Γ := Γ) μ, SingleVertexKGraph.act_v₀]
    have hact_s : Γ.d (S.act g (Γ.s μ)) = 0 := by rw [S.d_act]; exact Γ.d_s μ
    simp only [bqU, bqS, hv, hact_s, ↓reduceIte]
    rw [hv0, hact_r]
    simp only [↓reduceIte, BoundaryQuotientAlgebra.t_mul]
    congr 1; ext <;> simp
  · have hvw : v = S.act g w := by
      rw [SingleVertexKGraph.eq_v₀ (Γ := Γ) hv, SingleVertexKGraph.eq_v₀ (Γ := Γ) hw,
        SingleVertexKGraph.act_v₀]
    simp only [bqU, hv, hw, ↓reduceIte]
    simp only [hvw, ↓reduceIte, BoundaryQuotientAlgebra.t_mul]
    congr 1; ext <;> simp

variable (R S) in
/-- The canonical $*$-algebra homomorphism
$\pi : \mathrm{EP}_R(G, \Lambda) \to \mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$
of Theorem 3.6 (`main.tex:342`). -/
noncomputable def piHom (hphi : ∀ μ : Λ, Function.Surjective (fun g : G ↦ S.phi g μ)) :
    ExelPardoAlgebra R S →⋆ₙₐ[R] BoundaryQuotientAlgebra R (ZappaSzepProduct S) :=
  ExelPardoAlgebra.lift (bqS R S) (bqU R S) (isExelPardoFamily_bq hphi)

/-! ### Step 2: The boundary-quotient family in $\mathrm{EP}_R(G, \Lambda)$
and the inverse homomorphism $\rho$ -/

/-- For a uniform-degree finite set $E \subseteq \Lambda^n$, expanding each $s_\mu s_\mu^*$ at any
higher degree $m \ge n$ via (CK4) yields the sum over all degree-$m$ paths in $\bigcup_{\mu \in E}
\mu\Lambda$ (`main.tex:368-369`). -/
theorem sum_rangeProj_refine {E : Finset Λ} {n m : Fin k → ℕ}
    [DecidablePred fun η : Λ ↦ (⟨η⟩ : SingleVertexMonoid Γ) ∈ cylinderUnion Γ E]
    (hE : ∀ μ ∈ E, Γ.d μ = n) (hnm : n ≤ m) :
    ∑ μ ∈ E, ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ) =
      ∑ η ∈ (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) m).filter
          (fun η ↦ (⟨η⟩ : SingleVertexMonoid Γ) ∈ cylinderUnion Γ E),
        ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) := by
  have hKP := (ExelPardoAlgebra.isExelPardoFamily R S).kp
  have hstep : ∀ μ ∈ E, ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ) =
      ∑ α ∈ Γ.rowSlice (SingleVertexKGraph.v₀ Γ) (m - n),
        ExelPardoAlgebra.s R S (Γ.comp μ α) * star (ExelPardoAlgebra.s R S (Γ.comp μ α)) := by
    intro μ _
    calc ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ)
        = (ExelPardoAlgebra.s R S μ * ExelPardoAlgebra.s R S (SingleVertexKGraph.v₀ Γ)) *
            star (ExelPardoAlgebra.s R S μ) := by
          rw [← SingleVertexKGraph.s_eq (Γ := Γ) μ, hKP.s_mul_s_source]
      _ = ExelPardoAlgebra.s R S μ *
            (∑ α ∈ Γ.rowSlice (SingleVertexKGraph.v₀ Γ) (m - n),
              ExelPardoAlgebra.s R S α * star (ExelPardoAlgebra.s R S α)) *
            star (ExelPardoAlgebra.s R S μ) := by
          rw [← hKP.ck4 (SingleVertexKGraph.d_v₀ (Γ := Γ)) (m - n)]
      _ = ∑ α ∈ Γ.rowSlice (SingleVertexKGraph.v₀ Γ) (m - n),
            (ExelPardoAlgebra.s R S μ * ExelPardoAlgebra.s R S α) *
              star (ExelPardoAlgebra.s R S μ * ExelPardoAlgebra.s R S α) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [star_mul]; noncomm_ring
      _ = ∑ α ∈ Γ.rowSlice (SingleVertexKGraph.v₀ Γ) (m - n),
            ExelPardoAlgebra.s R S (Γ.comp μ α) *
              star (ExelPardoAlgebra.s R S (Γ.comp μ α)) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hKP.ck2 (SingleVertexKGraph.s_eq_r (Γ := Γ) μ α)]
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ ↦ Γ.comp p.1 p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨μ, α⟩ hp
    rw [Finset.mem_product] at hp
    rw [Finset.mem_filter, SingleVertexKGraph.mem_rowSlice_v₀,
      SingleVertexKGraph.d_comp_all (Γ := Γ), hE μ hp.1,
      SingleVertexKGraph.mem_rowSlice_v₀.mp hp.2]
    refine ⟨by ext i; exact Nat.add_sub_of_le (hnm i),
      mem_cylinderUnion.mpr ⟨μ, hp.1, mem_cylinderIdeal.mpr ⟨α, rfl⟩⟩⟩
  · rintro ⟨μ₁, α₁⟩ hp₁ ⟨μ₂, α₂⟩ hp₂ hcomp
    rw [Finset.mem_product] at hp₁ hp₂
    have hμeq : μ₁ = μ₂ := by
      have h1 := Γ.prefixOf_comp_left (SingleVertexKGraph.s_eq_r (Γ := Γ) μ₁ α₁)
      have h2 := Γ.prefixOf_comp_left (SingleVertexKGraph.s_eq_r (Γ := Γ) μ₂ α₂)
      rw [hE μ₁ hp₁.1] at h1; rw [hE μ₂ hp₂.1] at h2; rw [← h1, hcomp, h2]
    subst hμeq
    exact Prod.ext rfl (SingleVertexKGraph.comp_left_cancel_all (Γ := Γ) hcomp)
  · intro η hη
    rw [Finset.mem_filter, SingleVertexKGraph.mem_rowSlice_v₀] at hη
    have hη_pref : Γ.prefixOf η n ∈ E :=
      (mem_cylinderUnion_iff_prefixOf_mem hE (hη.1 ▸ hnm)).mp hη.2
    refine ⟨(Γ.prefixOf η n, Γ.suffixOf η n), Finset.mem_product.mpr ⟨hη_pref, ?_⟩,
      Γ.comp_prefixOf_suffixOf (hη.1 ▸ hnm)⟩
    rw [SingleVertexKGraph.mem_rowSlice_v₀, Γ.d_suffixOf (hη.1 ▸ hnm), hη.1]

/-- Well-definedness of $Q_X := \sum_{\mu \in E} s_\mu s_\mu^*$ independent of the uniform-degree
presentation $X = \bigcup_{\mu \in E} \mu\Lambda$ (`main.tex:353`). -/
theorem sum_rangeProj_eq_of_cylinderUnion_eq {E₁ E₂ : Finset Λ} {n₁ n₂ : Fin k → ℕ}
    (hE₁ : ∀ μ ∈ E₁, Γ.d μ = n₁) (hE₂ : ∀ ν ∈ E₂, Γ.d ν = n₂)
    (hEq : cylinderUnion Γ E₁ = cylinderUnion Γ E₂) :
    ∑ μ ∈ E₁, ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ) =
      ∑ ν ∈ E₂, ExelPardoAlgebra.s R S ν * star (ExelPardoAlgebra.s R S ν) := by
  classical
  rw [sum_rangeProj_refine (R := R) (S := S) hE₁ (le_sup_left : n₁ ≤ n₁ ⊔ n₂),
    sum_rangeProj_refine (R := R) (S := S) hE₂ (le_sup_right : n₂ ≤ n₁ ⊔ n₂), hEq]

variable (R S) in
/-- Candidate isometry family $T_{(\mu, g)} := s_\mu u_{v_0, g}$ in $\mathrm{EP}_R(G, \Lambda)$
(`main.tex:353`). -/
noncomputable def epT (p : ZappaSzepProduct S) : ExelPardoAlgebra R S :=
  ExelPardoAlgebra.s R S p.fst * ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd

variable (R S) in
/-- Candidate projection family $Q_{(\bigcup_{\mu \in E} \mu\Lambda) \times G} :=
\sum_{\mu \in E} s_\mu s_\mu^*$ in $\mathrm{EP}_R(G, \Lambda)$ (`main.tex:353`). -/
noncomputable def epQ (Z : Set (ZappaSzepProduct S)) : ExelPardoAlgebra R S := by
  classical
  exact if hZ : Z ∈ constructibleRightIdeals (ZappaSzepProduct S) ∧
      ∃ (n : Fin k → ℕ) (E : Finset Λ),
        (∀ μ ∈ E, Γ.d μ = n) ∧ Z = prodUniv S (cylinderUnion Γ E) then
    ∑ μ ∈ hZ.2.choose_spec.choose,
      ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ)
  else 0

theorem epQ_eq_sum_of_cylinderUnion {E : Finset Λ} {n : Fin k → ℕ}
    (hE : ∀ μ ∈ E, Γ.d μ = n)
    (hZ : prodUniv S (cylinderUnion Γ E) ∈ constructibleRightIdeals (ZappaSzepProduct S)) :
    epQ R S (prodUniv S (cylinderUnion Γ E)) =
      ∑ μ ∈ E, ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ) := by
  classical
  have hex : prodUniv S (cylinderUnion Γ E) ∈ constructibleRightIdeals (ZappaSzepProduct S) ∧
      ∃ (n' : Fin k → ℕ) (E' : Finset Λ),
        (∀ μ ∈ E', Γ.d μ = n') ∧
          prodUniv S (cylinderUnion Γ E) = prodUniv S (cylinderUnion Γ E') :=
    ⟨hZ, n, E, hE, rfl⟩
  simp only [epQ, hex]
  have hEq : cylinderUnion Γ hex.2.choose_spec.choose = cylinderUnion Γ E := by
    have h1 := hex.2.choose_spec.choose_spec.2
    rw [prodUniv_eq_iff] at h1
    exact h1.symm
  exact sum_rangeProj_eq_of_cylinderUnion_eq hex.2.choose_spec.choose_spec.1 hE hEq

/-- Product identity $Q_X Q_Y = Q_{X \cap Y}$ in $\mathrm{EP}_R(G, \Lambda)$ using Lemma 3.5 and
`[pin13, Lemma 3.3]` (`main.tex:355-361`). -/
theorem sum_rangeProj_mul_sum_rangeProj {E₁ E₂ : Finset Λ} {n₁ n₂ : Fin k → ℕ}
    (hE₁ : ∀ μ ∈ E₁, Γ.d μ = n₁) (hE₂ : ∀ ν ∈ E₂, Γ.d ν = n₂) :
    (∑ μ ∈ E₁, ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ)) *
      (∑ ν ∈ E₂, ExelPardoAlgebra.s R S ν * star (ExelPardoAlgebra.s R S ν)) =
    ∑ η ∈ E₁.biUnion (fun μ ↦ (extFinset Γ μ E₂).image (Γ.comp μ)),
      ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) := by
  classical
  have hKP := (ExelPardoAlgebra.isExelPardoFamily R S).kp
  let m := n₁ ⊔ n₂
  rw [sum_rangeProj_refine (R := R) (S := S) hE₁ (le_sup_left : n₁ ≤ m),
    sum_rangeProj_refine (R := R) (S := S) hE₂ (le_sup_right : n₂ ≤ m)]
  have hidem : ∀ η : Λ,
      (if Γ.d η = m then ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) else 0) *
        (if Γ.d η = m then ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) else 0) =
      (if Γ.d η = m then ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) else 0) := by
    intro η
    split_ifs
    · exact hKP.rangeProj_idem η
    · exact mul_zero 0
  have horth : ∀ {η₁ η₂ : Λ}, η₁ ≠ η₂ →
      (if Γ.d η₁ = m then ExelPardoAlgebra.s R S η₁ * star (ExelPardoAlgebra.s R S η₁) else 0) *
        (if Γ.d η₂ = m then ExelPardoAlgebra.s R S η₂ * star (ExelPardoAlgebra.s R S η₂) else 0) =
      0 := by
    intro η₁ η₂ hne
    split_ifs with h1 h2
    · exact hKP.rangeProj_mul_rangeProj_of_d_eq_of_ne (h1.trans h2.symm) hne
    · exact mul_zero _
    · exact zero_mul _
    · exact mul_zero _
  have hcong : ∀ F : Finset Λ, (∀ η ∈ F, Γ.d η = m) →
      ∑ η ∈ F, ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) =
        ∑ η ∈ F, if Γ.d η = m then
          ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) else 0 := fun F hF ↦
    Finset.sum_congr rfl fun η hη ↦ by simp [hF η hη]
  have hF1 : ∀ η ∈ (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) m).filter
      (fun η ↦ (⟨η⟩ : SingleVertexMonoid Γ) ∈ cylinderUnion Γ E₁), Γ.d η = m := fun η hη ↦
    SingleVertexKGraph.mem_rowSlice_v₀.mp (Finset.mem_filter.mp hη).1
  have hF2 : ∀ η ∈ (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) m).filter
      (fun η ↦ (⟨η⟩ : SingleVertexMonoid Γ) ∈ cylinderUnion Γ E₂), Γ.d η = m := fun η hη ↦
    SingleVertexKGraph.mem_rowSlice_v₀.mp (Finset.mem_filter.mp hη).1
  rw [hcong _ hF1, hcong _ hF2, sum_mul_sum_of_orth_idem hidem horth]
  have hinter_f : (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) m).filter
        (fun η ↦ (⟨η⟩ : SingleVertexMonoid Γ) ∈ cylinderUnion Γ E₁) ∩
      (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) m).filter
        (fun η ↦ (⟨η⟩ : SingleVertexMonoid Γ) ∈ cylinderUnion Γ E₂) =
      (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) m).filter
        (fun η ↦ (⟨η⟩ : SingleVertexMonoid Γ) ∈
          cylinderUnion Γ (E₁.biUnion fun μ ↦ (extFinset Γ μ E₂).image (Γ.comp μ))) := by
    ext η
    simp only [Finset.mem_inter, Finset.mem_filter, ← inter_cylinderUnion_eq_cylinderUnion,
      Set.mem_inter_iff]
    tauto
  rw [hinter_f, ← hcong _ (fun η hη ↦
    SingleVertexKGraph.mem_rowSlice_v₀.mp (Finset.mem_filter.mp hη).1)]
  have hE12 : ∀ η ∈ E₁.biUnion (fun μ ↦ (extFinset Γ μ E₂).image (Γ.comp μ)), Γ.d η = m := by
    intro η hη
    rw [Finset.mem_biUnion] at hη; rcases hη with ⟨μ, hμE₁, hη⟩
    rw [Finset.mem_image] at hη; rcases hη with ⟨α, hα, rfl⟩
    rw [SingleVertexKGraph.d_comp_all (Γ := Γ), d_of_mem_extFinset hE₂ hα, hE₁ μ hμE₁]
    ext i; exact Nat.add_sub_of_le (le_sup_left (a := n₁) (b := n₂) i)
  exact (sum_rangeProj_refine (R := R) (S := S) hE12 (le_refl m)).symm

private theorem IsKumjianPaskFamily.s_mul_s_source_eq_self_of_s_eq {A : Type*} [NonUnitalRing A]
    [StarRing A] {s : Λ → A} (hKP : IsKumjianPaskFamily Γ s) {μ : Λ}
    (hs : Γ.s μ = SingleVertexKGraph.v₀ Γ) :
    s μ * s (SingleVertexKGraph.v₀ Γ) = s μ := by
  rw [← hs]; exact hKP.s_mul_s_source μ

/-- Verification that `(epT, epQ)` is a boundary-quotient family in $\mathrm{EP}_R(G, \Lambda)$
equipped with `singleVertexRing` (`main.tex:354-373`). -/
theorem isBoundaryQuotientFamily_ep
    (hphi : ∀ μ : Λ, Function.Surjective (fun g : G ↦ S.phi g μ)) :
    @IsBoundaryQuotientFamily (ZappaSzepProduct S) _ (ExelPardoAlgebra R S)
      (singleVertexRing (R := R) (S := S)) (singleVertexStarRing (R := R) (S := S))
      (epT R S) (epQ R S) := by
  classical
  let : Ring (ExelPardoAlgebra R S) := singleVertexRing (R := R) (S := S)
  let : StarRing (ExelPardoAlgebra R S) := singleVertexStarRing (R := R) (S := S)
  have hEP := ExelPardoAlgebra.isExelPardoFamily R S
  have hKP := hEP.kp
  have hv₀ : Γ.d (SingleVertexKGraph.v₀ Γ) = 0 := SingleVertexKGraph.d_v₀ (Γ := Γ)
  have h1_def : (1 : ExelPardoAlgebra R S) = ExelPardoAlgebra.s R S (SingleVertexKGraph.v₀ Γ) := rfl
  refine
    { q_of_not_mem := fun hZ ↦ by simp [epQ, hZ]
      star_t_mul_t := fun p ↦ by
        rw [epT, star_mul, hEP.star_u hv₀, SingleVertexKGraph.act_v₀]
        calc ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd⁻¹ *
              star (ExelPardoAlgebra.s R S p.fst) *
              (ExelPardoAlgebra.s R S p.fst *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd)
            = ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd⁻¹ *
                (star (ExelPardoAlgebra.s R S p.fst) * ExelPardoAlgebra.s R S p.fst) *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd := by noncomm_ring
          _ = ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd⁻¹ *
                ExelPardoAlgebra.s R S (SingleVertexKGraph.v₀ Γ) *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd := by
              rw [hKP.ck3, SingleVertexKGraph.s_eq (Γ := Γ)]
          _ = ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd⁻¹ *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd := by
              rw [hEP.u_mul_s_vertex hv₀ hv₀, SingleVertexKGraph.act_v₀]; simp
          _ = 1 := by
              rw [hEP.u_mul_u hv₀ hv₀, SingleVertexKGraph.act_v₀, inv_mul_cancel, hEP.u_one hv₀]
              simp [h1_def]
      q_star := fun Z ↦ by
        dsimp only [epQ]; split_ifs with hZ
        · rw [star_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ by simp [star_mul]
        · exact star_zero _
      t_mul := fun p q ↦ by
        rw [epT, epT, epT]
        calc (ExelPardoAlgebra.s R S p.fst *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd) *
              (ExelPardoAlgebra.s R S q.fst *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) q.snd)
            = ExelPardoAlgebra.s R S p.fst *
                (ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd *
                  ExelPardoAlgebra.s R S q.fst) *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) q.snd := by noncomm_ring
          _ = (ExelPardoAlgebra.s R S p.fst * ExelPardoAlgebra.s R S (S.act p.snd q.fst)) *
                (ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) (S.phi p.snd q.fst) *
                  ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) q.snd) := by
              rw [hEP.u_mul_s hv₀, SingleVertexKGraph.r_eq (Γ := Γ),
                SingleVertexKGraph.s_eq (Γ := Γ), SingleVertexKGraph.act_v₀]
              simp only [↓reduceIte]; noncomm_ring
          _ = ExelPardoAlgebra.s R S (p * q).fst *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) (p * q).snd := by
              rw [← hKP.ck2 (SingleVertexKGraph.s_eq_r (Γ := Γ) p.fst (S.act p.snd q.fst)),
                hEP.u_mul_u hv₀ hv₀, SingleVertexKGraph.act_v₀]; simp
      t_q_star_t := fun p {Z} hZ ↦ by
        rcases (mem_constructibleRightIdeals_zappaSzep_iff hphi).mp hZ with ⟨X, hX, rfl⟩
        rcases isUniformCylinderUnion_iff.mp
            (isUniformCylinderUnion_of_mem_constructibleRightIdeals hX) with ⟨n, E, hE, rfl⟩
        have hleft : leftMulSet p (prodUniv S (cylinderUnion Γ E)) =
            prodUniv S (cylinderUnion Γ (E.image (fun μ ↦ Γ.comp p.fst (S.act p.snd μ)))) := by
          rw [leftMulSet_prodUniv]
          have himg : actMonoid S p.snd '' cylinderUnion Γ E =
              cylinderUnion Γ (E.image (S.act p.snd)) := by
            ext ⟨η⟩; simp only [Set.mem_image, mem_cylinderUnion, Finset.mem_image,
              mem_cylinderIdeal, actMonoid_path, SingleVertexMonoid.ext_iff]
            constructor
            · rintro ⟨⟨w⟩, ⟨μ, hμ, α, hcomp⟩, rfl⟩
              rw [hcomp]
              exact ⟨S.act p.snd μ, ⟨μ, hμ, rfl⟩, S.act (S.phi p.snd μ) α,
                SingleVertexKGraph.act_comp_all (Γ := Γ) S p.snd μ α⟩
            · rintro ⟨_, ⟨μ, hμ, rfl⟩, β, rfl⟩
              refine ⟨⟨Γ.comp μ (S.act (S.phi p.snd μ)⁻¹ β)⟩, ⟨μ, hμ, _, rfl⟩, ?_⟩
              rw [SingleVertexKGraph.act_comp_all (Γ := Γ), S.act_act_inv]
          rw [himg, leftMulSet_cylinderUnion, Finset.image_image]; rfl
        have hE' : ∀ η ∈ E.image (fun μ ↦ Γ.comp p.fst (S.act p.snd μ)),
            Γ.d η = Γ.d p.fst + n := by
          intro η hη; rw [Finset.mem_image] at hη; rcases hη with ⟨μ, hμ, rfl⟩
          rw [SingleVertexKGraph.d_comp_all (Γ := Γ), S.d_act, hE μ hμ]
        have hZ' : leftMulSet p (prodUniv S (cylinderUnion Γ E)) ∈
            constructibleRightIdeals (ZappaSzepProduct S) :=
          leftMul_mem_constructibleRightIdeals hZ p
        rw [epQ_eq_sum_of_cylinderUnion hE hZ, hleft,
          epQ_eq_sum_of_cylinderUnion hE' (hleft ▸ hZ'), epT, star_mul, hEP.star_u hv₀,
          SingleVertexKGraph.act_v₀, Finset.mul_sum, Finset.sum_mul, Finset.sum_image]
        · refine Finset.sum_congr rfl fun μ _ ↦ ?_
          have hu_s : ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd *
              ExelPardoAlgebra.s R S μ =
              ExelPardoAlgebra.s R S (S.act p.snd μ) *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) (S.phi p.snd μ) := by
            rw [hEP.u_mul_s hv₀, SingleVertexKGraph.r_eq (Γ := Γ),
              SingleVertexKGraph.s_eq (Γ := Γ), SingleVertexKGraph.act_v₀]; simp
          have hu_s_star := congrArg star hu_s
          rw [star_mul, star_mul, hEP.star_u hv₀, hEP.star_u hv₀,
            SingleVertexKGraph.act_v₀, SingleVertexKGraph.act_v₀] at hu_s_star
          calc ExelPardoAlgebra.s R S p.fst *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd *
                (ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ)) *
                (ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd⁻¹ *
                  star (ExelPardoAlgebra.s R S p.fst))
              = ExelPardoAlgebra.s R S p.fst *
                  ((ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd *
                      ExelPardoAlgebra.s R S μ) *
                    (star (ExelPardoAlgebra.s R S μ) *
                      ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd⁻¹)) *
                  star (ExelPardoAlgebra.s R S p.fst) := by noncomm_ring
            _ = ExelPardoAlgebra.s R S p.fst *
                  (ExelPardoAlgebra.s R S (S.act p.snd μ) *
                    (ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) (S.phi p.snd μ) *
                      ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) (S.phi p.snd μ)⁻¹) *
                    star (ExelPardoAlgebra.s R S (S.act p.snd μ))) *
                  star (ExelPardoAlgebra.s R S p.fst) := by
                rw [hu_s, hu_s_star]; noncomm_ring
            _ = (ExelPardoAlgebra.s R S p.fst * ExelPardoAlgebra.s R S (S.act p.snd μ)) *
                  star (ExelPardoAlgebra.s R S p.fst * ExelPardoAlgebra.s R S (S.act p.snd μ)) := by
                rw [hEP.u_mul_u hv₀ hv₀, SingleVertexKGraph.act_v₀, mul_inv_cancel, hEP.u_one hv₀]
                simp only [↓reduceIte]
                rw [hKP.s_mul_s_source_eq_self_of_s_eq (SingleVertexKGraph.s_eq (Γ := Γ) _),
                  star_mul]
                noncomm_ring
            _ = ExelPardoAlgebra.s R S (Γ.comp p.fst (S.act p.snd μ)) *
                  star (ExelPardoAlgebra.s R S (Γ.comp p.fst (S.act p.snd μ))) := by
                rw [hKP.ck2 (SingleVertexKGraph.s_eq_r (Γ := Γ) p.fst (S.act p.snd μ))]
        · intro μ₁ _ μ₂ _ h
          exact S.act_injective p.snd (SingleVertexKGraph.comp_left_cancel_all (Γ := Γ) h)
      q_univ := by
        have h := epQ_eq_sum_of_cylinderUnion (R := R) (S := S) (E := {SingleVertexKGraph.v₀ Γ})
          (n := 0) (fun μ hμ ↦ by rw [Finset.mem_singleton] at hμ; subst hμ; exact hv₀)
          (by rw [cylinderUnion_singleton, cylinderIdeal_v₀, prodUniv_univ]
              exact univ_mem_constructibleRightIdeals)
        rw [cylinderUnion_singleton, cylinderIdeal_v₀, prodUniv_univ, Finset.sum_singleton,
          hKP.ck1_star hv₀, hKP.ck1_idem hv₀] at h
        exact h
      q_empty := by
        have h := epQ_eq_sum_of_cylinderUnion (R := R) (S := S) (E := ∅) (n := 0)
          (fun _ h ↦ (Finset.notMem_empty _ h).elim)
          (by rw [cylinderUnion_empty, prodUniv_empty]; exact empty_mem_constructibleRightIdeals)
        rw [cylinderUnion_empty, prodUniv_empty, Finset.sum_empty] at h
        exact h
      q_mul_q := fun {Z₁ Z₂} hZ₁ hZ₂ ↦ by
        rcases (mem_constructibleRightIdeals_zappaSzep_iff hphi).mp hZ₁ with ⟨X₁, hX₁, rfl⟩
        rcases (mem_constructibleRightIdeals_zappaSzep_iff hphi).mp hZ₂ with ⟨X₂, hX₂, rfl⟩
        rcases isUniformCylinderUnion_iff.mp
            (isUniformCylinderUnion_of_mem_constructibleRightIdeals hX₁) with ⟨n₁, E₁, hE₁, rfl⟩
        rcases isUniformCylinderUnion_iff.mp
            (isUniformCylinderUnion_of_mem_constructibleRightIdeals hX₂) with ⟨n₂, E₂, hE₂, rfl⟩
        rw [epQ_eq_sum_of_cylinderUnion hE₁ hZ₁, epQ_eq_sum_of_cylinderUnion hE₂ hZ₂,
          ← prodUniv_inter, inter_cylinderUnion_eq_cylinderUnion]
        have hE12 : ∀ η ∈ E₁.biUnion (fun μ ↦ (extFinset Γ μ E₂).image (Γ.comp μ)),
            Γ.d η = n₁ ⊔ n₂ := by
          intro η hη
          rw [Finset.mem_biUnion] at hη; rcases hη with ⟨μ, hμE₁, hη⟩
          rw [Finset.mem_image] at hη; rcases hη with ⟨α, hα, rfl⟩
          rw [SingleVertexKGraph.d_comp_all (Γ := Γ), d_of_mem_extFinset hE₂ hα, hE₁ μ hμE₁]
          ext i; exact Nat.add_sub_of_le (le_sup_left (a := n₁) (b := n₂) i)
        rw [epQ_eq_sum_of_cylinderUnion hE12
          (by rw [← inter_cylinderUnion_eq_cylinderUnion, prodUniv_inter]
              exact inter_mem_constructibleRightIdeals hZ₁ hZ₂)]
        exact sum_rangeProj_mul_sum_rangeProj hE₁ hE₂
      foundation_prod := fun L hF ↦ by
        have hmem : ∀ Z ∈ L, ∃ (n : Fin k → ℕ) (E : Finset Λ),
            (∀ μ ∈ E, Γ.d μ = n) ∧ Z = prodUniv S (cylinderUnion Γ E) := fun Z hZ ↦ by
          have hZc : Z ∈ constructibleRightIdeals (ZappaSzepProduct S) :=
            hF.mem_constructibleRightIdeals (List.mem_toFinset.mpr hZ)
          rcases (mem_constructibleRightIdeals_zappaSzep_iff hphi).mp hZc with ⟨X, hX, rfl⟩
          rcases isUniformCylinderUnion_iff.mp
              (isUniformCylinderUnion_of_mem_constructibleRightIdeals hX) with ⟨n, E, hE, rfl⟩
          exact ⟨n, E, hE, rfl⟩
        let degOf : Set (ZappaSzepProduct S) → (Fin k → ℕ) := fun Z ↦
          if h : ∃ (n : Fin k → ℕ) (E : Finset Λ),
              (∀ μ ∈ E, Γ.d μ = n) ∧ Z = prodUniv S (cylinderUnion Γ E) then h.choose else 0
        let N : Fin k → ℕ := L.foldr (fun Z acc ↦ degOf Z ⊔ acc) 0
        have hdeg_le : ∀ Z ∈ L, degOf Z ≤ N := by
          intro Z hZ
          have hgen : ∀ M : List (Set (ZappaSzepProduct S)),
              Z ∈ M → degOf Z ≤ M.foldr (fun W acc ↦ degOf W ⊔ acc) 0 := by
            intro M hZM
            induction M with
            | nil => simp at hZM
            | cons A As ih =>
              rw [List.foldr_cons]
              rcases List.mem_cons.mp hZM with rfl | hZ'
              · exact le_sup_left
              · exact le_trans (ih hZ') le_sup_right
          exact hgen L hZ
        let sliceOf : Set (ZappaSzepProduct S) → Finset Λ := fun Z ↦
          (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) N).filter fun η ↦
            (⟨η, 1⟩ : ZappaSzepProduct S) ∈ Z
        have hq_eq : ∀ Z ∈ L, epQ R S Z =
            ∑ η ∈ sliceOf Z,
              (if Γ.d η = N then ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η)
               else 0) := by
          intro Z hZ
          have hex : ∃ (n : Fin k → ℕ) (E : Finset Λ),
              (∀ μ ∈ E, Γ.d μ = n) ∧ Z = prodUniv S (cylinderUnion Γ E) := hmem Z hZ
          have hspec := hex.choose_spec
          have hE := hspec.choose_spec.1
          have hZeq : Z = prodUniv S (cylinderUnion Γ hspec.choose) := hspec.choose_spec.2
          have hleN : hex.choose ≤ N := by
            have hd : degOf Z = hex.choose := by simp [degOf, hex]
            rw [← hd]; exact hdeg_le Z hZ
          have hZc : Z ∈ constructibleRightIdeals (ZappaSzepProduct S) :=
            hF.mem_constructibleRightIdeals (List.mem_toFinset.mpr hZ)
          rw [hZeq, epQ_eq_sum_of_cylinderUnion hE (hZeq ▸ hZc),
            sum_rangeProj_refine (R := R) (S := S) hE hleN]
          have hfilt : (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) N).filter
              (fun η ↦ (⟨η⟩ : SingleVertexMonoid Γ) ∈ cylinderUnion Γ hspec.choose) =
              sliceOf (prodUniv S (cylinderUnion Γ hspec.choose)) := by
            ext η; simp [sliceOf]
          rw [hfilt]
          refine Finset.sum_congr rfl fun η hη ↦ ?_
          have hdη : Γ.d η = N :=
            SingleVertexKGraph.mem_rowSlice_v₀.mp (Finset.mem_filter.mp hη).1
          simp [hdη]
        have hidem : ∀ η : Λ,
            (if Γ.d η = N then
              ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) else 0) *
            (if Γ.d η = N then
              ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) else 0) =
            (if Γ.d η = N then
              ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) else 0) := by
          intro η
          split_ifs
          · exact hKP.rangeProj_idem η
          · exact mul_zero 0
        have horth : ∀ {η₁ η₂ : Λ}, η₁ ≠ η₂ →
            (if Γ.d η₁ = N then
              ExelPardoAlgebra.s R S η₁ * star (ExelPardoAlgebra.s R S η₁) else 0) *
            (if Γ.d η₂ = N then
              ExelPardoAlgebra.s R S η₂ * star (ExelPardoAlgebra.s R S η₂) else 0) = 0 := by
          intro η₁ η₂ hne
          split_ifs with h1 h2
          · exact hKP.rangeProj_mul_rangeProj_of_d_eq_of_ne (h1.trans h2.symm) hne
          · exact mul_zero _
          · exact zero_mul _
          · exact mul_zero _
        have hmap : (L.map fun Z ↦ (1 : ExelPardoAlgebra R S) - epQ R S Z) =
            (L.map sliceOf).map fun s ↦ (1 : ExelPardoAlgebra R S) -
              ∑ η ∈ s, (if Γ.d η = N then
                ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η) else 0) := by
          rw [List.map_map]
          refine List.map_congr_left fun Z hZ ↦ ?_
          simp only [Function.comp_def, hq_eq Z hZ]
        rw [hmap, list_prod_one_sub_sum_of_orth_idem hidem horth]
        have hunion_eq : (L.map sliceOf).foldr (· ∪ ·) ∅ =
            Γ.rowSlice (SingleVertexKGraph.v₀ Γ) N := by
          have hmem_foldr : ∀ (M : List (Set (ZappaSzepProduct S))) (η : Λ),
              η ∈ (M.map sliceOf).foldr (· ∪ ·) ∅ ↔ ∃ Z ∈ M, η ∈ sliceOf Z := fun M η ↦ by
            induction M with
            | nil => simp
            | cons A As ih => simp [ih]
          ext η; rw [hmem_foldr]
          constructor
          · rintro ⟨Z, _, hη⟩; exact (Finset.mem_filter.mp hη).1
          · intro hη
            have hη_d : Γ.d η = N := SingleVertexKGraph.mem_rowSlice_v₀.mp hη
            have hY_mem : prodUniv S (cylinderIdeal Γ η) ∈
                constructibleRightIdeals (ZappaSzepProduct S) :=
              prodUniv_mem_constructibleRightIdeals (cylinderIdeal_mem_constructibleRightIdeals η)
            have hY_ne : (prodUniv S (cylinderIdeal Γ η)).Nonempty :=
              prodUniv_nonempty_iff.mpr (cylinderIdeal_nonempty η)
            rcases hF.exists_inter_nonempty hY_mem hY_ne with ⟨Z, hZF, ⟨p, hpZ, hpη⟩⟩
            have hZL : Z ∈ L := List.mem_toFinset.mp hZF
            refine ⟨Z, hZL, Finset.mem_filter.mpr ⟨hη, ?_⟩⟩
            have hex := hmem Z hZL
            have hspec := hex.choose_spec
            have hE := hspec.choose_spec.1
            have hZeq : Z = prodUniv S (cylinderUnion Γ hspec.choose) := hspec.choose_spec.2
            have hleN : hex.choose ≤ N := by
              have hd : degOf Z = hex.choose := by simp [degOf, hex]
              rw [← hd]; exact hdeg_le Z hZL
            rw [hZeq, mem_prodUniv] at hpZ ⊢
            rw [mem_prodUniv, mem_cylinderIdeal_iff_prefixOf, hη_d] at hpη
            rw [mem_cylinderUnion_iff_prefixOf_mem hE (le_trans hleN hpη.1)] at hpZ
            rw [mem_cylinderUnion_iff_prefixOf_mem hE (hη_d ▸ hleN),
              ← hpη.2, Γ.prefixOf_prefixOf hleN hpη.1]
            exact hpZ
        rw [hunion_eq]
        have hsum_eq : ∑ η ∈ Γ.rowSlice (SingleVertexKGraph.v₀ Γ) N,
            (if Γ.d η = N then ExelPardoAlgebra.s R S η * star (ExelPardoAlgebra.s R S η)
             else 0) = 1 := by
          rw [h1_def, hKP.ck4 hv₀ N]
          refine Finset.sum_congr rfl fun η hη ↦ ?_
          rw [SingleVertexKGraph.mem_rowSlice_v₀] at hη; simp [hη]
        rw [hsum_eq, sub_self] }

variable (R S) in
/-- The inverse $*$-algebra homomorphism
$\rho : \mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G) \to \mathrm{EP}_R(G, \Lambda)$
of Theorem 3.6 (`main.tex:373`). -/
noncomputable def rhoHom (hphi : ∀ μ : Λ, Function.Surjective (fun g : G ↦ S.phi g μ)) :
    BoundaryQuotientAlgebra R (ZappaSzepProduct S) →⋆ₙₐ[R] ExelPardoAlgebra R S :=
  let : Ring (ExelPardoAlgebra R S) := singleVertexRing (R := R) (S := S)
  let : StarRing (ExelPardoAlgebra R S) := singleVertexStarRing (R := R) (S := S)
  let : Algebra R (ExelPardoAlgebra R S) := singleVertexAlgebra (R := R) (S := S)
  (BoundaryQuotientAlgebra.lift (epT R S) (epQ R S)
    (isBoundaryQuotientFamily_ep hphi)).toNonUnitalStarAlgHom

/-- Key surjectivity identity of Theorem 3.6 (`main.tex:349`): for every uniform-degree
$X = \bigcup_{\mu \in E} \mu\Lambda \in \mathcal{J}(\Lambda)$,
$q_{X \times G} = \sum_{\mu \in E} t_{(\mu, 1)} t_{(\mu, 1)}^*$ in
$\mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$. -/
theorem q_prodUniv_cylinderUnion_eq_sum
    (hphi : ∀ μ : Λ, Function.Surjective (fun g : G ↦ S.phi g μ))
    {E : Finset Λ} {n : Fin k → ℕ} (hE : ∀ μ ∈ E, Γ.d μ = n)
    (hZ : prodUniv S (cylinderUnion Γ E) ∈ constructibleRightIdeals (ZappaSzepProduct S)) :
    BoundaryQuotientAlgebra.q R (ZappaSzepProduct S) (prodUniv S (cylinderUnion Γ E)) =
      ∑ μ ∈ E, bqS R S μ * star (bqS R S μ) := by
  classical
  let qZ := BoundaryQuotientAlgebra.q R (ZappaSzepProduct S) (prodUniv S (cylinderUnion Γ E))
  have h1 : ∀ μ ∈ E, qZ * (bqS R S μ * star (bqS R S μ)) = bqS R S μ * star (bqS R S μ) := by
    intro μ hμ
    rw [bqS, t_one_mul_star_t_one_eq_q_cylinder, BoundaryQuotientAlgebra.q_mul_q hZ
      (prodUniv_mem_constructibleRightIdeals (cylinderIdeal_mem_constructibleRightIdeals μ)),
      ← prodUniv_inter, Set.inter_eq_right.mpr (fun x hx ↦ mem_cylinderUnion.mpr ⟨μ, hμ, hx⟩)]
  have hsum_q : qZ * ∑ μ ∈ E, bqS R S μ * star (bqS R S μ) =
      ∑ μ ∈ E, bqS R S μ * star (bqS R S μ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl h1
  have hck4 := (isExelPardoFamily_bq (R := R) (S := S) hphi).kp.ck4
    (SingleVertexKGraph.d_v₀ (Γ := Γ)) n
  rw [bqS, ZappaSzepProduct.mk_v₀_one, BoundaryQuotientAlgebra.t_one] at hck4
  have hsub : E ⊆ Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n := fun μ hμ ↦
    SingleVertexKGraph.mem_rowSlice_v₀.mpr (hE μ hμ)
  have hrest : ∀ μ ∈ (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n) \ E,
      qZ * (bqS R S μ * star (bqS R S μ)) = 0 := by
    intro μ hμ
    rw [Finset.mem_sdiff, SingleVertexKGraph.mem_rowSlice_v₀] at hμ
    rw [bqS, t_one_mul_star_t_one_eq_q_cylinder, BoundaryQuotientAlgebra.q_mul_q hZ
      (prodUniv_mem_constructibleRightIdeals (cylinderIdeal_mem_constructibleRightIdeals μ)),
      ← prodUniv_inter]
    have hempty : cylinderUnion Γ E ∩ cylinderIdeal Γ μ = ∅ := by
      ext x; simp only [Set.mem_inter_iff, mem_cylinderUnion, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨ν, hνE, hxν⟩, hxμ⟩
      have hne : ν ≠ μ := fun h ↦ hμ.2 (h ▸ hνE)
      have h0 : x ∈ cylinderIdeal Γ ν ∩ cylinderIdeal Γ μ := ⟨hxν, hxμ⟩
      rw [cylinderIdeal_inter_eq_empty_of_d_eq_of_ne ((hE ν hνE).trans hμ.1.symm) hne] at h0
      exact h0
    rw [hempty, prodUniv_empty, BoundaryQuotientAlgebra.q_empty]
  calc qZ = qZ * 1 := (mul_one _).symm
    _ = qZ * ∑ μ ∈ Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n, bqS R S μ * star (bqS R S μ) := by
        rw [← hck4]
    _ = qZ * (∑ μ ∈ E, bqS R S μ * star (bqS R S μ) +
          ∑ μ ∈ (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n) \ E, bqS R S μ * star (bqS R S μ)) := by
        rw [Finset.sum_sdiff_eq_sub hsub, add_sub_cancel]
    _ = qZ * (∑ μ ∈ E, bqS R S μ * star (bqS R S μ)) +
          ∑ μ ∈ (Γ.rowSlice (SingleVertexKGraph.v₀ Γ) n) \ E,
            qZ * (bqS R S μ * star (bqS R S μ)) := by
        rw [mul_add]; congr 1; rw [Finset.mul_sum]
    _ = ∑ μ ∈ E, bqS R S μ * star (bqS R S μ) := by
        rw [hsum_q, Finset.sum_eq_zero hrest, add_zero]

variable (R S) in
/-- Theorem 3.6 (`main.tex:324-374`, , inspired by `[li19-boundary, Theorem 3.3]`):
Let $(G, \Lambda)$ be a single-vertex self-similar $k$-graph ($\Lambda^0 = \{v_0\}$) such that
$g \mapsto \varphi(g, \mu)$ is surjective for every $\mu \in \Lambda$. Then there is a unique
$R$-algebra $*$-isomorphism
$$\pi : \mathrm{EP}_R(G, \Lambda) \simeq_{\star} \mathcal{Q}_R^{\mathrm{alg}}(\Lambda \bowtie G)$$
with $\pi(s_\mu) = t_{(\mu, e_G)}$ and $\pi(u_{v_0, g}) = t_{(v_0, g)}$ for all $\mu \in \Lambda$
and $g \in G$. (Note: `main.tex:325` contains a typographical slip printing $q_{(v, g)}$ for
$t_{(v, g)}$, as confirmed by `main.tex:330, 345, 353`.) -/
noncomputable def exelPardoStarAlgEquivBoundaryQuotient
    (hphi : ∀ μ : Λ, Function.Surjective (fun g : G ↦ S.phi g μ)) :
    ExelPardoAlgebra R S ≃⋆ₐ[R] BoundaryQuotientAlgebra R (ZappaSzepProduct S) :=
  StarAlgEquiv.ofNonUnitalStarAlgHom (piHom R S hphi) (rhoHom R S hphi)
    (by
      apply ExelPardoAlgebra.hom_ext
      · intro μ
        have hv₀ := SingleVertexKGraph.d_v₀ (Γ := Γ)
        have hEP := ExelPardoAlgebra.isExelPardoFamily R S
        simp only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_id, id_eq, piHom,
          ExelPardoAlgebra.lift_s, bqS, rhoHom]
        let : Ring (ExelPardoAlgebra R S) := singleVertexRing (R := R) (S := S)
        let : StarRing (ExelPardoAlgebra R S) := singleVertexStarRing (R := R) (S := S)
        let : Algebra R (ExelPardoAlgebra R S) := singleVertexAlgebra (R := R) (S := S)
        change BoundaryQuotientAlgebra.lift (epT R S) (epQ R S)
            (isBoundaryQuotientFamily_ep hphi)
            (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨μ, 1⟩) =
          ExelPardoAlgebra.s R S μ
        rw [BoundaryQuotientAlgebra.lift_t, epT, hEP.u_one hv₀,
          ← SingleVertexKGraph.s_eq (Γ := Γ) μ, hEP.kp.s_mul_s_source]
      · intro v hv g
        have hv0 : v = SingleVertexKGraph.v₀ Γ := SingleVertexKGraph.eq_v₀ (Γ := Γ) hv
        have hEP := ExelPardoAlgebra.isExelPardoFamily R S
        simp only [NonUnitalStarAlgHom.comp_apply, NonUnitalStarAlgHom.coe_id, id_eq, piHom,
          ExelPardoAlgebra.lift_u, bqU, hv, ↓reduceIte, rhoHom]
        let : Ring (ExelPardoAlgebra R S) := singleVertexRing (R := R) (S := S)
        let : StarRing (ExelPardoAlgebra R S) := singleVertexStarRing (R := R) (S := S)
        let : Algebra R (ExelPardoAlgebra R S) := singleVertexAlgebra (R := R) (S := S)
        change BoundaryQuotientAlgebra.lift (epT R S) (epQ R S)
            (isBoundaryQuotientFamily_ep hphi)
            (BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩) =
          ExelPardoAlgebra.u R S v g
        rw [BoundaryQuotientAlgebra.lift_t, epT, hv0,
          hEP.s_mul_u (SingleVertexKGraph.d_v₀ (Γ := Γ)) (SingleVertexKGraph.d_v₀ (Γ := Γ)) g]
        simp)
    (by
      let : Ring (ExelPardoAlgebra R S) := singleVertexRing (R := R) (S := S)
      let : StarRing (ExelPardoAlgebra R S) := singleVertexStarRing (R := R) (S := S)
      let : Algebra R (ExelPardoAlgebra R S) := singleVertexAlgebra (R := R) (S := S)
      have h1_pi : piHom R S hphi (1 : ExelPardoAlgebra R S) = 1 := by
        change piHom R S hphi (ExelPardoAlgebra.s R S (SingleVertexKGraph.v₀ Γ)) = 1
        rw [piHom, ExelPardoAlgebra.lift_s, bqS, ZappaSzepProduct.mk_v₀_one,
          BoundaryQuotientAlgebra.t_one]
      let piU : ExelPardoAlgebra R S →⋆ₐ[R] BoundaryQuotientAlgebra R (ZappaSzepProduct S) :=
        { piHom R S hphi with
          map_one' := h1_pi
          commutes' := fun r ↦ by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
            change piHom R S hphi (r • (1 : ExelPardoAlgebra R S)) = r • 1
            rw [map_smul, h1_pi] }
      let rhoU : BoundaryQuotientAlgebra R (ZappaSzepProduct S) →⋆ₐ[R] ExelPardoAlgebra R S :=
        BoundaryQuotientAlgebra.lift (epT R S) (epQ R S) (isBoundaryQuotientFamily_ep hphi)
      have hcompU : piU.comp rhoU = StarAlgHom.id R _ := by
        apply BoundaryQuotientAlgebra.hom_ext
        · intro p
          simp only [StarAlgHom.comp_apply, StarAlgHom.coe_id, id_eq, rhoU,
            BoundaryQuotientAlgebra.lift_t, epT]
          change piHom R S hphi
              (ExelPardoAlgebra.s R S p.fst *
                ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) p.snd) =
            BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) p
          rw [map_mul, piHom, ExelPardoAlgebra.lift_s, ExelPardoAlgebra.lift_u, bqS, bqU,
            SingleVertexKGraph.d_v₀ (Γ := Γ)]
          simp only [↓reduceIte, BoundaryQuotientAlgebra.t_mul]
          congr 1; ext <;> simp [S.one_act, S.phi_one]
        · intro Z hZ
          rcases (mem_constructibleRightIdeals_zappaSzep_iff hphi).mp hZ with ⟨X, hX, rfl⟩
          rcases isUniformCylinderUnion_iff.mp
              (isUniformCylinderUnion_of_mem_constructibleRightIdeals hX) with ⟨n, E, hE, rfl⟩
          simp only [StarAlgHom.comp_apply, StarAlgHom.coe_id, id_eq, rhoU,
            BoundaryQuotientAlgebra.lift_q, epQ_eq_sum_of_cylinderUnion hE hZ]
          change piHom R S hphi
              (∑ μ ∈ E, ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ)) =
            BoundaryQuotientAlgebra.q R (ZappaSzepProduct S) (prodUniv S (cylinderUnion Γ E))
          rw [map_sum, q_prodUniv_cylinderUnion_eq_sum hphi hE hZ]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [map_mul, map_star, piHom, ExelPardoAlgebra.lift_s]
      ext a
      exact congrArg (fun f : _ →⋆ₐ[R] _ ↦ f a) hcompU)

@[simp] theorem exelPardoStarAlgEquivBoundaryQuotient_s
    (hphi : ∀ μ : Λ, Function.Surjective (fun g : G ↦ S.phi g μ)) (μ : Λ) :
    exelPardoStarAlgEquivBoundaryQuotient R S hphi (ExelPardoAlgebra.s R S μ) =
      BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨μ, 1⟩ :=
  ExelPardoAlgebra.lift_s (bqS R S) (bqU R S) (isExelPardoFamily_bq hphi) μ

@[simp] theorem exelPardoStarAlgEquivBoundaryQuotient_u
    (hphi : ∀ μ : Λ, Function.Surjective (fun g : G ↦ S.phi g μ)) (g : G) :
    exelPardoStarAlgEquivBoundaryQuotient R S hphi
        (ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) g) =
      BoundaryQuotientAlgebra.t R (ZappaSzepProduct S) ⟨SingleVertexKGraph.v₀ Γ, g⟩ := by
  change piHom R S hphi (ExelPardoAlgebra.u R S (SingleVertexKGraph.v₀ Γ) g) = _
  rw [piHom, ExelPardoAlgebra.lift_u, bqU, SingleVertexKGraph.d_v₀ (Γ := Γ)]
  simp

end Theorem3_6

end

end Papers.arxiv_2202_06906
