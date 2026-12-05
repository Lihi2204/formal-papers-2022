module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Ualbai Umirbaev,
   "Automorphisms of affine Veronese surfaces", arXiv:2210.12781,
   https://arxiv.org/abs/2210.12781. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12781.NGradedSubgroups
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneRentschler
public import TauCeti.GroupTheory.GraphOfGroups.OneEdge
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Amalgamated Free Product Presentations of `G_n` and `Aut_K(V_n)` (Sec. 7)

This module formalizes Corollaries `c1` and `c2` and Theorem `t2` of Section 7 of Bakhyt Aitzhanova
and Ualbai Umirbaev, *Automorphisms of affine Veronese surfaces* (`arXiv:2210.12781`,
`main.tex:670–724`):

- **Corollary `c1`** (`nGradedSubgroupEquivPushoutI`, `main.tex:670`): for `2 ≤ n` over a field
  `K` of characteristic zero, `G_n ≃* \mathrm{GL}_2(K) *_B T_n`.
- **Scalar-root subgroup `E`** (`nGradedScalarRootsSubgroup n K`, `main.tex:684`) and
  **Corollary `c2`** (`nGradedSubgroupQuotientEquivVeroneseAut`, `main.tex:684`): for `2 ≤ n`
  over an algebraically closed field `K` of characteristic zero, `G_n / E ≃* \mathrm{Aut}_K(V_n)`.
- **Theorem `t2`** (`veroneseAutEquivPushoutI`, `main.tex:706`): for `2 ≤ n` over an
  algebraically closed field `K` of characteristic zero,
  `\mathrm{Aut}_K(V_n) ≃* \overline{\mathrm{GL}_2(K)} *_{\overline{B}} \overline{T_n}`.

## Source correspondence

- Section 7, Corollary 2 (`main.tex:670`): `nGradedSubgroupEquivPushoutI`.
- Section 7, Corollary 3 (`main.tex:684`): `nGradedScalarRootsSubgroup`,
  `ker_veroneseAutHom_eq_nGradedScalarRootsSubgroup`, `nGradedSubgroupQuotientEquivVeroneseAut`.
- Section 7, Theorem 2 (`main.tex:706`): `veroneseAutEquivPushoutI`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12781

open MvPolynomial MvPolynomial.PlaneAutomorphism

/-! ### 1. Corollary `c1`: Amalgamated free product `G_n ≃* GL_2(K) *_B T_n` -/

section Corollary1

/-- Inclusion of `B = nGradedBorelSubgroup n K` into
`\mathrm{GL}_2(K) = nGradedLinearSubgroup n K`. -/
noncomputable def nGradedBorelLeftMap (n : ℕ) (K : Type*) [Field K] :
    nGradedBorelSubgroup n K →* nGradedLinearSubgroup n K :=
  Subgroup.inclusion inf_le_left

/-- Inclusion of `B = nGradedBorelSubgroup n K` into `T_n = nGradedTriangularSubgroup n K`. -/
noncomputable def nGradedBorelRightMap (n : ℕ) (K : Type*) [Field K] :
    nGradedBorelSubgroup n K →* nGradedTriangularSubgroup n K :=
  Subgroup.inclusion inf_le_right

/-- Vertex-group family `false ↦ \mathrm{GL}_2(K)`, `true ↦ T_n` for `\mathrm{GL}_2(K) *_B T_n`. -/
def nGradedVertexGroup (n : ℕ) (K : Type*) [Field K] : Bool → Type _
  | false => nGradedLinearSubgroup n K
  | true => nGradedTriangularSubgroup n K

/-- Group instance on each vertex group of `nGradedVertexGroup n K`. -/
noncomputable instance instGroupNGradedVertexGroup (n : ℕ) (K : Type*) [Field K] (b : Bool) :
    Group (nGradedVertexGroup n K b) := by
  cases b <;> dsimp [nGradedVertexGroup] <;> infer_instance

/-- Vertex-indexed family of monomorphisms for the amalgamated free product
`\mathrm{GL}_2(K) *_B T_n`. -/
noncomputable def nGradedSegmentMaps (n : ℕ) (K : Type*) [Field K] :
    ∀ b : Bool, nGradedBorelSubgroup n K →* nGradedVertexGroup n K b
  | false => nGradedBorelLeftMap n K
  | true => nGradedBorelRightMap n K

/-- Vertex-group inclusions from `\mathrm{GL}_2(K)` and `T_n` into `G_n`. -/
noncomputable def vertexToNGradedSubgroup (n : ℕ) (K : Type*) [Field K] :
    ∀ b : Bool, nGradedVertexGroup n K b →* nGradedSubgroup n K
  | false => (nGradedLinearSubgroup n K).subtype
  | true => (nGradedTriangularSubgroup n K).subtype

/-- Canonical homomorphism `\mathrm{GL}_2(K) *_B T_n →* G_n`. -/
noncomputable def pushoutIToNGradedSubgroup (n : ℕ) (K : Type*) [Field K] :
    Monoid.PushoutI (nGradedSegmentMaps n K) →* nGradedSubgroup n K :=
  Monoid.PushoutI.lift
    (vertexToNGradedSubgroup n K)
    (nGradedBorelSubgroup n K).subtype
    (by
      intro b
      cases b <;> exact MonoidHom.ext fun _ ↦ rfl)

private noncomputable def vertexGroupVal {n : ℕ} {K : Type*} [Field K] :
    ∀ {b : Bool}, nGradedVertexGroup n K b → nGradedSubgroup n K
  | false, g => g.1
  | true, g => g.1

private lemma pushoutIToNGradedSubgroup_reduced_word {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K]
    (w : Monoid.CoprodI.Word (nGradedVertexGroup n K))
    (hw : Monoid.PushoutI.Reduced (nGradedSegmentMaps n K) w)
    (hne : w ≠ Monoid.CoprodI.Word.empty) :
    ∃ (b : Bool) (aw : AltWord K b),
      ((pushoutIToNGradedSubgroup n K) (Monoid.PushoutI.ofCoprodI w.prod)).1 = aw.eval := by
  rcases w with ⟨l, hne1, hchain⟩
  have hl_ne : l ≠ [] := fun h0 ↦ hne (Monoid.CoprodI.Word.ext h0)
  have hletter : ∀ x ∈ l,
      (x.1 = false ∧ (vertexGroupVal x.2).1 ∈ affineSubgroup (Fin 2) K ∧
        (vertexGroupVal x.2).1 ∉ jonquieresSubgroup K) ∨
      (x.1 = true ∧ (vertexGroupVal x.2).1 ∈ jonquieresSubgroup K ∧
        (vertexGroupVal x.2).1 ∉ affineSubgroup (Fin 2) K) := by
    intro x hx
    have hx_not_range : x.2 ∉ (nGradedSegmentMaps n K x.1).range := hw x hx
    rcases x with ⟨b, g⟩
    cases b
    · have hgA : g.1.1 ∈ affineSubgroup (Fin 2) K :=
        coe_mem_affineSubgroup_of_mem_nGradedLinearSubgroup g.2
      have hg_not_J : g.1.1 ∉ jonquieresSubgroup K := fun hJ ↦
        hx_not_range ⟨⟨g.1, (mem_nGradedBorelSubgroup_iff_mem_inter hn g.1).mpr ⟨hgA, hJ⟩⟩, rfl⟩
      exact Or.inl ⟨rfl, hgA, hg_not_J⟩
    · have hgJ : g.1.1 ∈ jonquieresSubgroup K :=
        coe_mem_jonquieresSubgroup_of_mem_nGradedTriangularSubgroup g.2
      have hg_not_A : g.1.1 ∉ affineSubgroup (Fin 2) K := fun hA ↦
        hx_not_range ⟨⟨g.1, (mem_nGradedBorelSubgroup_iff_mem_inter hn g.1).mpr ⟨hA, hgJ⟩⟩, rfl⟩
      exact Or.inr ⟨rfl, hgJ, hg_not_A⟩
  have heval_letter : ∀ x : Σ b, nGradedVertexGroup n K b,
      ((pushoutIToNGradedSubgroup n K) (Monoid.PushoutI.of x.1 x.2)).1 =
        (vertexGroupVal x.2).1 := by
    rintro ⟨b, g⟩
    cases b <;> rfl
  suffices hall : ∀ l : List (Σ b, nGradedVertexGroup n K b),
      l ≠ [] →
      l.IsChain (fun x y ↦ x.1 ≠ y.1) →
      (∀ x ∈ l,
        (x.1 = false ∧ (vertexGroupVal x.2).1 ∈ affineSubgroup (Fin 2) K ∧
          (vertexGroupVal x.2).1 ∉ jonquieresSubgroup K) ∨
        (x.1 = true ∧ (vertexGroupVal x.2).1 ∈ jonquieresSubgroup K ∧
          (vertexGroupVal x.2).1 ∉ affineSubgroup (Fin 2) K)) →
      ∃ (b : Bool) (aw : AltWord K b),
        (∀ y ∈ l.getLast?, y.1 = b) ∧
        ((pushoutIToNGradedSubgroup n K)
          (Monoid.PushoutI.ofCoprodI (l.map fun x ↦ Monoid.CoprodI.of x.2).prod)).1 = aw.eval by
    obtain ⟨b, aw, _, hev⟩ := hall l hl_ne hchain hletter
    exact ⟨b, aw, hev⟩
  intro l
  induction l using List.reverseRecOn with
  | nil => intro h0; exact absurd rfl h0
  | append_singleton l' x ih =>
    intro _ hch hlx
    by_cases hl'_empty : l' = []
    · subst hl'_empty
      simp only [List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Monoid.PushoutI.ofCoprodI_of, heval_letter, List.getLast?_singleton,
        Option.mem_def, Option.some.injEq]
      rcases hlx x List.mem_cons_self with ⟨hx0, hgA, hg_not_J⟩ | ⟨hx1, hgJ, hg_not_A⟩
      · refine ⟨false, AltWord.singleA (vertexGroupVal x.2).1 hgA hg_not_J,
          fun y hy ↦ hy ▸ hx0, rfl⟩
      · refine ⟨true, AltWord.singleJ (vertexGroupVal x.2).1 hgJ hg_not_A,
          fun y hy ↦ hy ▸ hx1, rfl⟩
    · have hch' : l'.IsChain (fun a b ↦ a.1 ≠ b.1) := (List.isChain_append.mp hch).1
      have hadj : ∀ y ∈ l'.getLast?, y.1 ≠ x.1 := by
        intro y hy
        exact (List.isChain_append.mp hch).2.2 y hy x (by simp)
      obtain ⟨b', aw', hlast', hev'⟩ :=
        ih hl'_empty hch' (fun y hy ↦ hlx y (List.mem_append_left _ hy))
      have hprod : ((pushoutIToNGradedSubgroup n K)
          (Monoid.PushoutI.ofCoprodI ((l' ++ [x]).map fun z ↦ Monoid.CoprodI.of z.2).prod)).1 =
          aw'.eval * (vertexGroupVal x.2).1 := by
        have h1 : ((l' ++ [x]).map fun z ↦ Monoid.CoprodI.of z.2).prod =
            (l'.map fun z ↦ Monoid.CoprodI.of z.2).prod * Monoid.CoprodI.of x.2 := by
          rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
        have h2 : Monoid.PushoutI.ofCoprodI
            ((l' ++ [x]).map fun z ↦ Monoid.CoprodI.of z.2).prod =
            (Monoid.PushoutI.ofCoprodI (l'.map fun z ↦ Monoid.CoprodI.of z.2).prod :
              Monoid.PushoutI (nGradedSegmentMaps n K)) *
              Monoid.PushoutI.of x.1 x.2 := by
          rw [h1, map_mul, Monoid.PushoutI.ofCoprodI_of]
        rw [h2, map_mul, Subgroup.coe_mul, hev', heval_letter]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hl'_empty)
      have hy_eq : y.1 = b' := hlast' y hy
      have hne_bx : b' ≠ x.1 := hy_eq ▸ hadj y hy
      simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq]
      rcases hlx x (List.mem_append_right _ List.mem_cons_self) with
        ⟨hx0, hgA, hg_not_J⟩ | ⟨hx1, hgJ, hg_not_A⟩
      · have hb'1 : b' = true := by cases b' <;> simp_all
        subst hb'1
        refine ⟨false, AltWord.snocA aw' (vertexGroupVal x.2).1 hgA hg_not_J,
          fun z hz ↦ hz ▸ hx0, hprod⟩
      · have hb'0 : b' = false := by cases b' <;> simp_all
        subst hb'0
        refine ⟨true, AltWord.snocJ aw' (vertexGroupVal x.2).1 hgJ hg_not_A,
          fun z hz ↦ hz ▸ hx1, hprod⟩

/-- **Corollary `c1`** (`main.tex:670`): for `2 ≤ n` over a field `K` of characteristic zero,
the `n`-graded automorphism group `G_n = nGradedSubgroup n K` is canonically isomorphic to the
amalgamated free product `\mathrm{GL}_2(K) *_B T_n`. -/
noncomputable def nGradedSubgroupEquivPushoutI {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] :
    nGradedSubgroup n K ≃* Monoid.PushoutI (nGradedSegmentMaps n K) :=
  (MulEquiv.ofBijective (pushoutIToNGradedSubgroup n K)
    ⟨(injective_iff_map_eq_one _).mpr fun x hx ↦ by
      classical
      have hφ : ∀ i, Function.Injective (nGradedSegmentMaps n K i) := fun i ↦ by
        cases i
        · exact Subgroup.inclusion_injective inf_le_left
        · exact Subgroup.inclusion_injective inf_le_right
      obtain ⟨d⟩ := Monoid.PushoutI.NormalWord.transversal_nonempty (nGradedSegmentMaps n K) hφ
      obtain ⟨w, rfl⟩ := (Monoid.PushoutI.NormalWord.equiv (d := d)).symm.surjective x
      have hw_red : Monoid.PushoutI.Reduced (nGradedSegmentMaps n K) w.toWord := by
        intro z hz hm
        have hzn : z.2 ∈ d.set z.1 := w.normalized z.1 z.2 hz
        have hinj := (d.compl z.1).1
        have hpair : (⟨⟨z.2, hm⟩, ⟨1, d.one_mem z.1⟩⟩ :
            (nGradedSegmentMaps n K z.1).range × d.set z.1) =
            ⟨⟨1, one_mem _⟩, ⟨z.2, hzn⟩⟩ := by
          apply hinj
          simp
        have hz1 : z.2 = 1 := by
          have := congrArg (fun p ↦ p.2.1) hpair
          exact this.symm
        exact w.ne_one z hz hz1
      have hw_empty : w.toWord = Monoid.CoprodI.Word.empty := by
        by_contra hw_ne
        obtain ⟨b, aw, hev⟩ := pushoutIToNGradedSubgroup_reduced_word hn w.toWord hw_red hw_ne
        have hx_prod : (pushoutIToNGradedSubgroup n K) w.prod = 1 := hx
        have hx' : (w.head : nGradedSubgroup n K) *
            (pushoutIToNGradedSubgroup n K) (Monoid.PushoutI.ofCoprodI w.toWord.prod) = 1 := by
          rw [Monoid.PushoutI.NormalWord.prod, map_mul] at hx_prod
          have hbase : (pushoutIToNGradedSubgroup n K)
              (Monoid.PushoutI.base (nGradedSegmentMaps n K) w.head) =
              (w.head : nGradedSubgroup n K) := by
            simp [pushoutIToNGradedSubgroup]
          rwa [hbase] at hx_prod
        have hword_eq :
            ((pushoutIToNGradedSubgroup n K) (Monoid.PushoutI.ofCoprodI w.toWord.prod)).1 =
              (w.head : nGradedSubgroup n K)⁻¹.1 := by
          have := eq_inv_of_mul_eq_one_right hx'
          exact congrArg Subtype.val this
        have hmem_B : (w.head : nGradedSubgroup n K)⁻¹ ∈ nGradedBorelSubgroup n K :=
          (nGradedBorelSubgroup n K).inv_mem w.head.2
        have hmem_inter := (mem_nGradedBorelSubgroup_iff_mem_inter hn _).mp hmem_B
        rw [← hword_eq, hev] at hmem_inter
        cases b
        · exact aw.eval_not_mem_jonquieres hmem_inter.2
        · exact aw.eval_not_mem_affine hmem_inter.1
      have hhead1 : (w.head : nGradedSubgroup n K) = 1 := by
        have hx_prod : (pushoutIToNGradedSubgroup n K) w.prod = 1 := hx
        rw [Monoid.PushoutI.NormalWord.prod, hw_empty] at hx_prod
        simpa [pushoutIToNGradedSubgroup] using hx_prod
      have hw_head : w.head = 1 := Subtype.ext hhead1
      have hw_eq_empty : w = Monoid.PushoutI.NormalWord.empty :=
        Monoid.PushoutI.NormalWord.ext hw_head (congrArg Monoid.CoprodI.Word.toList hw_empty)
      rw [hw_eq_empty]
      exact Monoid.PushoutI.NormalWord.prod_empty,
    by
      rw [← MonoidHom.range_eq_top, eq_top_iff,
        ← nGradedLinearSubgroup_sup_nGradedTriangularSubgroup_eq_top (K := K) hn,
        sup_le_iff]
      refine ⟨?_, ?_⟩
      · rintro σ hσ
        exact ⟨Monoid.PushoutI.of (φ := nGradedSegmentMaps n K) false ⟨σ, hσ⟩, rfl⟩
      · rintro σ hσ
        exact ⟨Monoid.PushoutI.of (φ := nGradedSegmentMaps n K) true ⟨σ, hσ⟩, rfl⟩⟩).symm

end Corollary1

/-! ### 2. Corollary `c2`: `Aut(V_n) ≃* G_n / E` -/

section Corollary2

private lemma algEquiv_C_c2 {K : Type*} [Field K]
    (σ : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K) (r : K) :
    σ (C r) = C r := by
  rw [← algebraMap_eq, σ.commutes, algebraMap_eq]

/-- The normal subgroup `E = \{ \epsilon\,\mathrm{id} \mid \epsilon^n = 1 \} \le G_n` of scalar
`n`-th roots of unity acting diagonally on `K[X_0, X_1]`. -/
noncomputable def nGradedScalarRootsSubgroup (n : ℕ) (K : Type*) [Field K] :
    Subgroup (nGradedSubgroup n K) where
  carrier := { σ | ∃ ε : K, ε ^ n = 1 ∧ σ.1 (X 0) = C ε * X 0 ∧ σ.1 (X 1) = C ε * X 1 }
  mul_mem' := by
    rintro σ₁ σ₂ ⟨ε₁, hε₁, h₁0, h₁1⟩ ⟨ε₂, hε₂, h₂0, h₂1⟩
    refine ⟨ε₁ * ε₂, by rw [mul_pow, hε₁, hε₂, mul_one], ?_, ?_⟩
    · change σ₁.1 (σ₂.1 (X 0)) = _
      rw [h₂0, map_mul, algEquiv_C_c2, h₁0, C_mul]; ring
    · change σ₁.1 (σ₂.1 (X 1)) = _
      rw [h₂1, map_mul, algEquiv_C_c2, h₁1, C_mul]; ring
  one_mem' := ⟨1, one_pow n, by simp, by simp⟩
  inv_mem' := by
    rintro σ ⟨ε, hε, h0, h1⟩
    have hε0 : ε ≠ 0 := by
      rintro rfl
      have h0' : σ.1 (X 0) = 0 := by simp only [map_zero, zero_mul] at h0; exact h0
      exact X_ne_zero (0 : Fin 2) (σ.1.injective (h0'.trans (map_zero _).symm))
    refine ⟨ε⁻¹, by rw [inv_pow, hε, inv_one], ?_, ?_⟩
    · apply σ.1.injective
      change σ.1 (σ.1.symm (X 0)) = _
      rw [σ.1.apply_symm_apply, map_mul, algEquiv_C_c2, h0, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hε0, C_1, one_mul]
    · apply σ.1.injective
      change σ.1 (σ.1.symm (X 1)) = _
      rw [σ.1.apply_symm_apply, map_mul, algEquiv_C_c2, h1, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hε0, C_1, one_mul]

private lemma scalarRoot_apply_mem_nGradedPiece_one {n : ℕ} {K : Type*} [Field K]
    {e : nGradedSubgroup n K} {ε : K} (hε : ε ^ n = 1)
    (he0 : e.1 (X 0) = C ε * X 0) (he1 : e.1 (X 1) = C ε * X 1)
    {p : MvPolynomial (Fin 2) K} (hp : p ∈ nGradedPiece n K 1) :
    e.1 p = C ε * p := by
  have hsum : p = ∑ d ∈ p.support, C (p.coeff d) * (X 0 ^ d 0 * X 1 ^ d 1) := by
    conv_lhs => rw [p.as_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  rw [hsum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, algEquiv_C_c2, map_mul, map_pow, map_pow, he0, he1, mul_pow, mul_pow,
    ← C_pow, ← C_pow]
  have hdeg : (d.degree : ZMod n) = 1 := hp d hd
  have hmod : d.degree ≡ 1 [MOD n] :=
    (ZMod.natCast_eq_natCast_iff d.degree 1 n).mp (by simpa using hdeg)
  have heps : ε ^ d 0 * ε ^ d 1 = ε := by
    rw [← pow_add]
    have hdeg_eq : d 0 + d 1 = d.degree := (finTwo_finsupp_degree d).symm
    rw [hdeg_eq, ← Nat.div_add_mod d.degree n, pow_add, pow_mul, hε, one_pow, one_mul, hmod]
    conv_rhs => rw [← pow_one ε, ← Nat.div_add_mod 1 n, pow_add, pow_mul, hε, one_pow, one_mul]
  have hre : (C (ε ^ d 0) * X (0 : Fin 2) ^ d 0) * (C (ε ^ d 1) * X 1 ^ d 1) =
      C (ε ^ d 0 * ε ^ d 1) * (X 0 ^ d 0 * X 1 ^ d 1) := by
    rw [C_mul]; ring
  rw [hre, heps]
  ring

/-- Normality of the scalar-root subgroup `nGradedScalarRootsSubgroup n K` in
`nGradedSubgroup n K`. -/
instance instNormalNGradedScalarRootsSubgroup (n : ℕ) (K : Type*) [Field K] :
    (nGradedScalarRootsSubgroup n K).Normal where
  conj_mem := by
    rintro e ⟨ε, hε, he0, he1⟩ g
    have hg_inv0 : g.1.symm (X 0) ∈ nGradedPiece n K 1 := g⁻¹.2.1
    have hg_inv1 : g.1.symm (X 1) ∈ nGradedPiece n K 1 := g⁻¹.2.2
    have hcomm0 := scalarRoot_apply_mem_nGradedPiece_one hε he0 he1 hg_inv0
    have hcomm1 := scalarRoot_apply_mem_nGradedPiece_one hε he0 he1 hg_inv1
    refine ⟨ε, hε, ?_, ?_⟩
    · change g.1 (e.1 (g.1.symm (X 0))) = _
      rw [hcomm0, map_mul, algEquiv_C_c2, g.1.apply_symm_apply]
    · change g.1 (e.1 (g.1.symm (X 1))) = _
      rw [hcomm1, map_mul, algEquiv_C_c2, g.1.apply_symm_apply]

/-- Every element of `E = nGradedScalarRootsSubgroup n K` (`1 ≤ n`) belongs to the Borel
subgroup `B = nGradedBorelSubgroup n K`. -/
theorem nGradedScalarRootsSubgroup_le_nGradedBorelSubgroup {n : ℕ} (hn : 1 ≤ n)
    (K : Type*) [Field K] :
    nGradedScalarRootsSubgroup n K ≤ nGradedBorelSubgroup n K := by
  rintro σ ⟨ε, hε, h0, h1⟩
  have hε0 : ε ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at hε
    exact zero_ne_one hε
  refine ⟨⟨?_, ?_⟩, ⟨ε, ε, 0, hε0, hε0, by simp, by simpa using h0, by simpa using h1⟩⟩
  · rw [h0]; simpa using (isHomogeneous_C (Fin 2) ε).mul (isHomogeneous_X K 0)
  · rw [h1]; simpa using (isHomogeneous_C (Fin 2) ε).mul (isHomogeneous_X K 1)

private lemma isHomogeneous_one_c2 {n : ℕ} (hn : 2 ≤ n) {K : Type*} [Field K]
    {p : MvPolynomial (Fin 2) K} (hp : p ∈ nGradedPiece n K 1) (hdeg : p.totalDegree ≤ 1) :
    p.IsHomogeneous 1 := by
  have hlin := eq_linear_of_totalDegree_le_one hdeg
  have hc0 : p.coeff 0 = 0 := by
    by_contra hne
    have h01 := hp 0 (mem_support_iff.mpr hne)
    simp only [finTwo_finsupp_degree, Finsupp.zero_apply, add_zero, Nat.cast_zero] at h01
    have : Fact (1 < n) := ⟨by omega⟩
    exact zero_ne_one h01
  rw [hlin, hc0, map_zero, add_zero]
  refine IsHomogeneous.add ?_ ?_
  · simpa using (isHomogeneous_C (Fin 2) _).mul (isHomogeneous_X K (0 : Fin 2))
  · simpa using (isHomogeneous_C (Fin 2) _).mul (isHomogeneous_X K (1 : Fin 2))

/-- For `2 ≤ n` over any field `K`, the kernel of `veroneseAutHom n (by omega) K` equals
`nGradedScalarRootsSubgroup n K`. -/
theorem ker_veroneseAutHom_eq_nGradedScalarRootsSubgroup {n : ℕ} (hn : 2 ≤ n)
    (K : Type*) [Field K] :
    (veroneseAutHom n (by omega) K).ker = nGradedScalarRootsSubgroup n K := by
  ext σ
  rw [MonoidHom.mem_ker]
  constructor
  · intro hker
    have hgen : ∀ (i : ℕ) (hi : i ≤ n),
        σ.1 ((X 0 : MvPolynomial (Fin 2) K) ^ (n - i) * X 1 ^ i) =
          (X 0 : MvPolynomial (Fin 2) K) ^ (n - i) * X 1 ^ i := fun i hi ↦ by
      have h := congr_arg
        (fun f : veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K ↦
          (f (veroneseGenElem n K i hi) : MvPolynomial (Fin 2) K)) hker
      simpa [veroneseGenElem_coe, map_mul, map_pow] using h
    have h0n : σ.1 (X 0) ^ n = (X 0 : MvPolynomial (Fin 2) K) ^ n := by
      simpa using hgen 0 (Nat.zero_le n)
    have h1n : σ.1 (X 1) ^ n = (X 1 : MvPolynomial (Fin 2) K) ^ n := by
      simpa using hgen n le_rfl
    have htd_pow : ∀ {p : MvPolynomial (Fin 2) K} (hp : p ≠ 0) (m : ℕ),
        (p ^ m).totalDegree = m * p.totalDegree := by
      intro p hp m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', totalDegree_mul_of_isDomain hp (pow_ne_zero m hp), ih, Nat.succ_mul]
        ring
    have hdeg0 : (σ.1 (X 0)).totalDegree = 1 := by
      have htd := congr_arg MvPolynomial.totalDegree h0n
      have hne0 : σ.1 (X (0 : Fin 2)) ≠ 0 := by
        intro h0
        exact X_ne_zero (0 : Fin 2) (σ.1.injective (h0.trans (map_zero _).symm))
      rw [htd_pow hne0 n, htd_pow (X_ne_zero (0 : Fin 2)) n, totalDegree_X, mul_one] at htd
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (htd.trans (mul_one n).symm)
    have hdeg1 : (σ.1 (X 1)).totalDegree = 1 := by
      have htd := congr_arg MvPolynomial.totalDegree h1n
      have hne1 : σ.1 (X (1 : Fin 2)) ≠ 0 := by
        intro h0
        exact X_ne_zero (1 : Fin 2) (σ.1.injective (h0.trans (map_zero _).symm))
      rw [htd_pow hne1 n, htd_pow (X_ne_zero (1 : Fin 2)) n, totalDegree_X, mul_one] at htd
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (htd.trans (mul_one n).symm)
    have hhom0 : (σ.1 (X 0)).IsHomogeneous 1 :=
      isHomogeneous_one_c2 hn σ.2.1 (le_of_eq hdeg0)
    have hhom1 : (σ.1 (X 1)).IsHomogeneous 1 :=
      isHomogeneous_one_c2 hn σ.2.2 (le_of_eq hdeg1)
    set a := (σ.1 (X 0)).coeff (Finsupp.single 0 1)
    set b := (σ.1 (X 0)).coeff (Finsupp.single 1 1)
    set c := (σ.1 (X 1)).coeff (Finsupp.single 0 1)
    set d := (σ.1 (X 1)).coeff (Finsupp.single 1 1)
    have hlin0 : σ.1 (X 0) = C a * X 0 + C b * X 1 := by
      have hlin := eq_linear_of_totalDegree_le_one (le_of_eq hdeg0)
      have hc0 : (σ.1 (X 0)).coeff 0 = 0 := hhom0.coeff_eq_zero (d := 0) (by simp)
      rw [hlin, hc0, map_zero, add_zero]
    have hlin1 : σ.1 (X 1) = C c * X 0 + C d * X 1 := by
      have hlin := eq_linear_of_totalDegree_le_one (le_of_eq hdeg1)
      have hc0 : (σ.1 (X 1)).coeff 0 = 0 := hhom1.coeff_eq_zero (d := 0) (by simp)
      rw [hlin, hc0, map_zero, add_zero]
    have hb0 : b = 0 := by
      have hev := congr_arg (eval ![0, 1]) h0n
      simp only [hlin0, map_pow, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, zero_add,
        zero_pow (by omega : n ≠ 0)] at hev
      exact eq_zero_of_pow_eq_zero hev
    have hc0 : c = 0 := by
      have hev := congr_arg (eval ![1, 0]) h1n
      simp only [hlin1, map_pow, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one, add_zero,
        zero_pow (by omega : n ≠ 0)] at hev
      exact eq_zero_of_pow_eq_zero hev
    have h0_eq : σ.1 (X 0) = C a * X 0 := by simp [hlin0, hb0]
    have h1_eq : σ.1 (X 1) = C d * X 1 := by simp [hlin1, hc0]
    have han : a ^ n = 1 := by
      have hev := congr_arg (eval ![1, 0]) h0n
      simp only [h0_eq, map_pow, map_mul, eval_C, eval_X, Matrix.cons_val_zero, mul_one,
        one_pow] at hev
      exact hev
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at han
      exact zero_ne_one han
    have hmixed := hgen 1 (by omega)
    simp only [map_mul, map_pow, h0_eq, h1_eq, mul_pow, pow_one] at hmixed
    have hev_mix := congr_arg (eval ![1, 1]) hmixed
    simp only [map_mul, eval_C, eval_pow, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_pow, mul_one] at hev_mix
    have hd_eq_a : d = a := by
      have han' : a ^ (n - 1) * a = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), han]
      apply mul_left_cancel₀ (pow_ne_zero (n - 1) ha0)
      exact hev_mix.trans han'.symm
    exact ⟨a, han, h0_eq, by rw [h1_eq, hd_eq_a]⟩
  · rintro ⟨ε, hε, h0, h1⟩
    apply AlgEquiv.ext
    rintro ⟨x, hx⟩
    apply Subtype.ext
    change σ.1 x = x
    rw [← mem_nGradedPiece_zero_iff_mem_veroneseSubalgebra] at hx
    have hsum : x = ∑ d ∈ x.support, C (x.coeff d) * (X 0 ^ d 0 * X 1 ^ d 1) := by
      conv_lhs => rw [x.as_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [map_mul, algEquiv_C_c2, map_mul, map_pow, map_pow, h0, h1, mul_pow, mul_pow,
      ← C_pow, ← C_pow]
    have hdeg0 : (d.degree : ZMod n) = 0 := hx d hd
    rw [finTwo_finsupp_degree, CharP.cast_eq_zero_iff (ZMod n) n] at hdeg0
    obtain ⟨q, hq⟩ := hdeg0
    have heps : ε ^ d 0 * ε ^ d 1 = 1 := by
      rw [← pow_add, hq, pow_mul, hε, one_pow]
    have hre : (C (ε ^ d 0) * X (0 : Fin 2) ^ d 0) * (C (ε ^ d 1) * X 1 ^ d 1) =
        C (ε ^ d 0 * ε ^ d 1) * (X 0 ^ d 0 * X 1 ^ d 1) := by
      rw [C_mul]; ring
    rw [hre, heps, C_1, one_mul]

/-- **Corollary `c2`** (`main.tex:684`): for `2 ≤ n` over an algebraically closed field `K` of
characteristic zero, `\mathrm{Aut}_K(V_n)` is isomorphic to `G_n / E`. -/
noncomputable def nGradedSubgroupQuotientEquivVeroneseAut {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    (nGradedSubgroup n K ⧸ nGradedScalarRootsSubgroup n K) ≃*
      (veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K) :=
  (QuotientGroup.quotientMulEquivOfEq
      (ker_veroneseAutHom_eq_nGradedScalarRootsSubgroup hn K).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective
      (veroneseAutHom n (by omega) K) (veroneseAutHom_surjective hn))

/-- Evaluation of `nGradedSubgroupQuotientEquivVeroneseAut` on a coset `↑σ`. -/
@[simp]
theorem nGradedSubgroupQuotientEquivVeroneseAut_mk {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (σ : nGradedSubgroup n K) :
    nGradedSubgroupQuotientEquivVeroneseAut hn
        (σ : nGradedSubgroup n K ⧸ nGradedScalarRootsSubgroup n K) =
      veroneseAutHom n (by omega) K σ :=
  rfl

end Corollary2

/-! ### 3. Theorem `t2`: `Aut(V_n) ≃* \overline{GL_2(K)} *_{\overline{B}} \overline{T_n}` -/

section Theorem2

/-- The quotient subgroup `\overline{\mathrm{GL}_2(K)} = \mathrm{GL}_2(K) / E` inside `G_n / E`. -/
noncomputable def quotientNGradedLinearSubgroup (n : ℕ) (K : Type*) [Field K] :
    Subgroup (nGradedSubgroup n K ⧸ nGradedScalarRootsSubgroup n K) :=
  (nGradedLinearSubgroup n K).map (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K))

/-- The quotient subgroup `\overline{T_n} = T_n / E` inside `G_n / E`. -/
noncomputable def quotientNGradedTriangularSubgroup (n : ℕ) (K : Type*) [Field K] :
    Subgroup (nGradedSubgroup n K ⧸ nGradedScalarRootsSubgroup n K) :=
  (nGradedTriangularSubgroup n K).map (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K))

/-- The quotient Borel subgroup `\overline{B} = B / E` inside `G_n / E`. -/
noncomputable def quotientNGradedBorelSubgroup (n : ℕ) (K : Type*) [Field K] :
    Subgroup (nGradedSubgroup n K ⧸ nGradedScalarRootsSubgroup n K) :=
  (nGradedBorelSubgroup n K).map (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K))

/-- Inclusion of `\overline{B}` into `\overline{\mathrm{GL}_2(K)}`. -/
noncomputable def quotientBorelLeftMap (n : ℕ) (K : Type*) [Field K] :
    quotientNGradedBorelSubgroup n K →* quotientNGradedLinearSubgroup n K :=
  Subgroup.inclusion (Subgroup.map_mono inf_le_left)

/-- Injectivity of `quotientBorelLeftMap`. -/
theorem quotientBorelLeftMap_injective (n : ℕ) (K : Type*) [Field K] :
    Function.Injective (quotientBorelLeftMap n K) :=
  Subgroup.inclusion_injective (Subgroup.map_mono inf_le_left)

/-- Inclusion of `\overline{B}` into `\overline{T_n}`. -/
noncomputable def quotientBorelRightMap (n : ℕ) (K : Type*) [Field K] :
    quotientNGradedBorelSubgroup n K →* quotientNGradedTriangularSubgroup n K :=
  Subgroup.inclusion (Subgroup.map_mono inf_le_right)

/-- Injectivity of `quotientBorelRightMap`. -/
theorem quotientBorelRightMap_injective (n : ℕ) (K : Type*) [Field K] :
    Function.Injective (quotientBorelRightMap n K) :=
  Subgroup.inclusion_injective (Subgroup.map_mono inf_le_right)

/-- Vertex-group family `false ↦ \overline{\mathrm{GL}_2(K)}`, `true ↦ \overline{T_n}`. -/
def quotientVertexGroup (n : ℕ) (K : Type*) [Field K] : Bool → Type _
  | false => quotientNGradedLinearSubgroup n K
  | true => quotientNGradedTriangularSubgroup n K

/-- Group instance on each vertex group of `quotientVertexGroup n K`. -/
noncomputable instance instGroupQuotientVertexGroup (n : ℕ) (K : Type*) [Field K] (b : Bool) :
    Group (quotientVertexGroup n K b) := by
  cases b <;> dsimp [quotientVertexGroup] <;> infer_instance

/-- Vertex-indexed family of monomorphisms for the amalgamated free product
`\overline{\mathrm{GL}_2(K)} *_{\overline{B}} \overline{T_n}`. -/
noncomputable def quotientSegmentMaps (n : ℕ) (K : Type*) [Field K] :
    ∀ b : Bool, quotientNGradedBorelSubgroup n K →* quotientVertexGroup n K b
  | false => quotientBorelLeftMap n K
  | true => quotientBorelRightMap n K

/-- Vertex-group inclusions from `\overline{\mathrm{GL}_2(K)}` and `\overline{T_n}` into
`G_n / E`. -/
noncomputable def vertexToNGradedQuotient (n : ℕ) (K : Type*) [Field K] :
    ∀ b : Bool, quotientVertexGroup n K b →*
      (nGradedSubgroup n K ⧸ nGradedScalarRootsSubgroup n K)
  | false => (quotientNGradedLinearSubgroup n K).subtype
  | true => (quotientNGradedTriangularSubgroup n K).subtype

/-- Canonical homomorphism `\overline{\mathrm{GL}_2(K)} *_{\overline{B}} \overline{T_n} →*
G_n / E`. -/
noncomputable def pushoutIToNGradedQuotient (n : ℕ) (K : Type*) [Field K] :
    Monoid.PushoutI (quotientSegmentMaps n K) →*
      (nGradedSubgroup n K ⧸ nGradedScalarRootsSubgroup n K) :=
  Monoid.PushoutI.lift
    (vertexToNGradedQuotient n K)
    (quotientNGradedBorelSubgroup n K).subtype
    (by
      intro b
      cases b <;> exact MonoidHom.ext fun _ ↦ rfl)

/-- Canonical projection `\mathrm{GL}_2(K) →* \overline{\mathrm{GL}_2(K)}`. -/
noncomputable def linearToQuotientLinearHom (n : ℕ) (K : Type*) [Field K] :
    nGradedLinearSubgroup n K →* quotientNGradedLinearSubgroup n K where
  toFun a := ⟨QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) a.1,
    Subgroup.mem_map_of_mem _ a.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)

/-- Canonical projection `T_n →* \overline{T_n}`. -/
noncomputable def triangularToQuotientTriangularHom (n : ℕ) (K : Type*) [Field K] :
    nGradedTriangularSubgroup n K →* quotientNGradedTriangularSubgroup n K where
  toFun t := ⟨QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) t.1,
    Subgroup.mem_map_of_mem _ t.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)

/-- Vertex-group projections from `\mathrm{GL}_2(K)` and `T_n` into
`\overline{\mathrm{GL}_2(K)} *_{\overline{B}} \overline{T_n}`. -/
noncomputable def vertexToQuotientPushoutI (n : ℕ) (K : Type*) [Field K] :
    ∀ b : Bool, nGradedVertexGroup n K b →* Monoid.PushoutI (quotientSegmentMaps n K)
  | false =>
    (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false).comp
      (linearToQuotientLinearHom n K)
  | true =>
    (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true).comp
      (triangularToQuotientTriangularHom n K)

/-- Canonical projection `B →* \overline{B}`. -/
noncomputable def borelToQuotientBorelHom (n : ℕ) (K : Type*) [Field K] :
    nGradedBorelSubgroup n K →* quotientNGradedBorelSubgroup n K where
  toFun b := ⟨QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) b.1,
    Subgroup.mem_map_of_mem _ b.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.1 y.1)

/-- Canonical homomorphism `G_n →* \overline{\mathrm{GL}_2(K)} *_{\overline{B}} \overline{T_n}`. -/
noncomputable def nGradedSubgroupToQuotientPushoutI (n : ℕ) (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] :
    nGradedSubgroup n K →* Monoid.PushoutI (quotientSegmentMaps n K) :=
  (Monoid.PushoutI.lift
    (vertexToQuotientPushoutI n K)
    ((Monoid.PushoutI.base (quotientSegmentMaps n K)).comp (borelToQuotientBorelHom n K))
    (by
      intro b
      cases b
      · exact MonoidHom.ext fun x ↦
          Monoid.PushoutI.of_apply_eq_base (quotientSegmentMaps n K) false
            (borelToQuotientBorelHom n K x)
      · exact MonoidHom.ext fun x ↦
          Monoid.PushoutI.of_apply_eq_base (quotientSegmentMaps n K) true
            (borelToQuotientBorelHom n K x))).comp
    (nGradedSubgroupEquivPushoutI hn (K := K)).toMonoidHom

/-- The scalar-root subgroup `E` lies in the kernel of `nGradedSubgroupToQuotientPushoutI`. -/
lemma nGradedScalarRootsSubgroup_le_ker_toQuotientPushoutI {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] :
    nGradedScalarRootsSubgroup n K ≤ (nGradedSubgroupToQuotientPushoutI n hn (K := K)).ker := by
  intro e he
  rw [MonoidHom.mem_ker]
  have heB : e ∈ nGradedBorelSubgroup n K :=
    nGradedScalarRootsSubgroup_le_nGradedBorelSubgroup (by omega : 1 ≤ n) K he
  have he_eq : (nGradedSubgroupEquivPushoutI hn (K := K)) e =
      Monoid.PushoutI.base (nGradedSegmentMaps n K) ⟨e, heB⟩ := by
    apply (nGradedSubgroupEquivPushoutI hn (K := K)).symm.injective
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [nGradedSubgroupToQuotientPushoutI, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    he_eq, Monoid.PushoutI.lift_base, MonoidHom.comp_apply]
  have hmk1 : QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) e = 1 :=
    (QuotientGroup.eq_one_iff e).mpr he
  have hsub1 : borelToQuotientBorelHom n K ⟨e, heB⟩ = 1 := Subtype.ext hmk1
  rw [hsub1, map_one]

/-- Canonical homomorphism
`G_n / E →* \overline{\mathrm{GL}_2(K)} *_{\overline{B}} \overline{T_n}`. -/
noncomputable def nGradedQuotientToPushoutIHom (n : ℕ) (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] :
    (nGradedSubgroup n K ⧸ nGradedScalarRootsSubgroup n K) →*
      Monoid.PushoutI (quotientSegmentMaps n K) :=
  QuotientGroup.lift (nGradedScalarRootsSubgroup n K)
    (nGradedSubgroupToQuotientPushoutI n hn (K := K))
    (nGradedScalarRootsSubgroup_le_ker_toQuotientPushoutI hn (K := K))

/-- Left-inverse identity for `nGradedQuotientEquivPushoutI`. -/
lemma pushoutIToNGradedQuotient_comp_toPushoutIHom {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] :
    (pushoutIToNGradedQuotient n K).comp (nGradedQuotientToPushoutIHom n hn (K := K)) =
      MonoidHom.id _ := by
  have hL : nGradedLinearSubgroup n K ≤
      ((pushoutIToNGradedQuotient n K).comp
        (nGradedSubgroupToQuotientPushoutI n hn (K := K))).eqLocus
        (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K)) := by
    intro y hyL
    change pushoutIToNGradedQuotient n K (nGradedSubgroupToQuotientPushoutI n hn (K := K) y) =
      QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) y
    let y₀ : nGradedVertexGroup n K false := ⟨y, hyL⟩
    have hy_eq : (nGradedSubgroupEquivPushoutI hn (K := K)) y =
        Monoid.PushoutI.of (φ := nGradedSegmentMaps n K) false y₀ := by
      apply (nGradedSubgroupEquivPushoutI hn (K := K)).symm.injective
      rw [MulEquiv.symm_apply_apply]
      rfl
    let q₀ : quotientVertexGroup n K false := linearToQuotientLinearHom n K ⟨y, hyL⟩
    have h1 : nGradedSubgroupToQuotientPushoutI n hn (K := K) y =
        Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false q₀ := by
      rw [nGradedSubgroupToQuotientPushoutI, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, hy_eq]
      exact Monoid.PushoutI.lift_of _ _ _ y₀
    rw [h1, pushoutIToNGradedQuotient]
    exact Monoid.PushoutI.lift_of _ _ _ q₀
  have hT : nGradedTriangularSubgroup n K ≤
      ((pushoutIToNGradedQuotient n K).comp
        (nGradedSubgroupToQuotientPushoutI n hn (K := K))).eqLocus
        (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K)) := by
    intro y hyT
    change pushoutIToNGradedQuotient n K (nGradedSubgroupToQuotientPushoutI n hn (K := K) y) =
      QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) y
    let y₁ : nGradedVertexGroup n K true := ⟨y, hyT⟩
    have hy_eq : (nGradedSubgroupEquivPushoutI hn (K := K)) y =
        Monoid.PushoutI.of (φ := nGradedSegmentMaps n K) true y₁ := by
      apply (nGradedSubgroupEquivPushoutI hn (K := K)).symm.injective
      rw [MulEquiv.symm_apply_apply]
      rfl
    let q₁ : quotientVertexGroup n K true := triangularToQuotientTriangularHom n K ⟨y, hyT⟩
    have h1 : nGradedSubgroupToQuotientPushoutI n hn (K := K) y =
        Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true q₁ := by
      rw [nGradedSubgroupToQuotientPushoutI, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, hy_eq]
      exact Monoid.PushoutI.lift_of _ _ _ y₁
    rw [h1, pushoutIToNGradedQuotient]
    exact Monoid.PushoutI.lift_of _ _ _ q₁
  have htop : ((pushoutIToNGradedQuotient n K).comp
      (nGradedSubgroupToQuotientPushoutI n hn (K := K))).eqLocus
      (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K)) = ⊤ :=
    top_unique (by
      rw [← nGradedLinearSubgroup_sup_nGradedTriangularSubgroup_eq_top (K := K) hn]
      exact sup_le hL hT)
  refine MonoidHom.ext fun q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, nGradedQuotientToPushoutIHom,
      QuotientGroup.lift_mk]
    have hmem : g ∈ ((pushoutIToNGradedQuotient n K).comp
        (nGradedSubgroupToQuotientPushoutI n hn (K := K))).eqLocus
        (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K)) := by
      rw [htop]; trivial
    exact hmem

private lemma toPushoutIHom_of_false {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] (x : quotientVertexGroup n K false) :
    nGradedQuotientToPushoutIHom n hn (K := K)
      (pushoutIToNGradedQuotient n K
        (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x)) =
      Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x := by
  have hp : pushoutIToNGradedQuotient n K
      (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x) =
      vertexToNGradedQuotient n K false x :=
    Monoid.PushoutI.lift_of _ _ _ x
  let xL : quotientNGradedLinearSubgroup n K := x
  obtain ⟨g, hgL, hg_mk⟩ := Subgroup.mem_map.mp xL.2
  have hsub : vertexToNGradedQuotient n K false x =
      QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) g := hg_mk.symm
  let g₀ : nGradedVertexGroup n K false := ⟨g, hgL⟩
  have hg_eq : (nGradedSubgroupEquivPushoutI hn (K := K)) g =
      Monoid.PushoutI.of (φ := nGradedSegmentMaps n K) false g₀ := by
    apply (nGradedSubgroupEquivPushoutI hn (K := K)).symm.injective
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hlift_g : nGradedSubgroupToQuotientPushoutI n hn (K := K) g =
      vertexToQuotientPushoutI n K false g₀ := by
    rw [nGradedSubgroupToQuotientPushoutI, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hg_eq]
    exact Monoid.PushoutI.lift_of _ _ _ g₀
  have hlift_mk : nGradedQuotientToPushoutIHom n hn (K := K)
      (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) g) =
      nGradedSubgroupToQuotientPushoutI n hn (K := K) g :=
    QuotientGroup.lift_mk' _ _ g
  have hx_eq : (linearToQuotientLinearHom n K ⟨g, hgL⟩ : quotientVertexGroup n K false) = x :=
    Subtype.ext hg_mk
  exact (congrArg (nGradedQuotientToPushoutIHom n hn (K := K)) (hp.trans hsub)).trans
    ((hlift_mk.trans hlift_g).trans
      (congrArg (fun z : quotientVertexGroup n K false ↦
        Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false z) hx_eq))

private lemma toPushoutIHom_of_true {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] (x : quotientVertexGroup n K true) :
    nGradedQuotientToPushoutIHom n hn (K := K)
      (pushoutIToNGradedQuotient n K
        (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x)) =
      Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x := by
  have hp : pushoutIToNGradedQuotient n K
      (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x) =
      vertexToNGradedQuotient n K true x :=
    Monoid.PushoutI.lift_of _ _ _ x
  let xT : quotientNGradedTriangularSubgroup n K := x
  obtain ⟨g, hgT, hg_mk⟩ := Subgroup.mem_map.mp xT.2
  have hsub : vertexToNGradedQuotient n K true x =
      QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) g := hg_mk.symm
  let g₁ : nGradedVertexGroup n K true := ⟨g, hgT⟩
  have hg_eq : (nGradedSubgroupEquivPushoutI hn (K := K)) g =
      Monoid.PushoutI.of (φ := nGradedSegmentMaps n K) true g₁ := by
    apply (nGradedSubgroupEquivPushoutI hn (K := K)).symm.injective
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hlift_g : nGradedSubgroupToQuotientPushoutI n hn (K := K) g =
      vertexToQuotientPushoutI n K true g₁ := by
    rw [nGradedSubgroupToQuotientPushoutI, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hg_eq]
    exact Monoid.PushoutI.lift_of _ _ _ g₁
  have hlift_mk : nGradedQuotientToPushoutIHom n hn (K := K)
      (QuotientGroup.mk' (nGradedScalarRootsSubgroup n K) g) =
      nGradedSubgroupToQuotientPushoutI n hn (K := K) g :=
    QuotientGroup.lift_mk' _ _ g
  have hx_eq : (triangularToQuotientTriangularHom n K ⟨g, hgT⟩ :
      quotientVertexGroup n K true) = x :=
    Subtype.ext hg_mk
  exact (congrArg (nGradedQuotientToPushoutIHom n hn (K := K)) (hp.trans hsub)).trans
    ((hlift_mk.trans hlift_g).trans
      (congrArg (fun z : quotientVertexGroup n K true ↦
        Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true z) hx_eq))

/-- Right-inverse identity for `nGradedQuotientEquivPushoutI`. -/
lemma toPushoutIHom_comp_pushoutIToNGradedQuotient {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] :
    (nGradedQuotientToPushoutIHom n hn (K := K)).comp (pushoutIToNGradedQuotient n K) =
      MonoidHom.id _ :=
  Monoid.PushoutI.hom_ext_nonempty fun b ↦ by
    cases b
    · exact MonoidHom.ext (toPushoutIHom_of_false hn)
    · exact MonoidHom.ext (toPushoutIHom_of_true hn)

/-- Isomorphism `G_n / E ≃* \overline{\mathrm{GL}_2(K)} *_{\overline{B}} \overline{T_n}`. -/
noncomputable def nGradedQuotientEquivPushoutI {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] :
    (nGradedSubgroup n K ⧸ nGradedScalarRootsSubgroup n K) ≃*
      Monoid.PushoutI (quotientSegmentMaps n K) :=
  MonoidHom.toMulEquiv
    (nGradedQuotientToPushoutIHom n hn (K := K))
    (pushoutIToNGradedQuotient n K)
    (pushoutIToNGradedQuotient_comp_toPushoutIHom hn (K := K))
    (toPushoutIHom_comp_pushoutIToNGradedQuotient hn (K := K))

/-- Action of `(nGradedQuotientEquivPushoutI hn).symm` on `Monoid.PushoutI.of false x`. -/
@[simp]
theorem nGradedQuotientEquivPushoutI_symm_of_false {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] (x : quotientVertexGroup n K false) :
    (nGradedQuotientEquivPushoutI hn (K := K)).symm
        (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x) =
      (x : quotientNGradedLinearSubgroup n K).1 := by
  change pushoutIToNGradedQuotient n K
      (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) false x) =
    vertexToNGradedQuotient n K false x
  exact Monoid.PushoutI.lift_of _ _ _ x

/-- Action of `(nGradedQuotientEquivPushoutI hn).symm` on `Monoid.PushoutI.of true x`. -/
@[simp]
theorem nGradedQuotientEquivPushoutI_symm_of_true {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] (x : quotientVertexGroup n K true) :
    (nGradedQuotientEquivPushoutI hn (K := K)).symm
        (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x) =
      (x : quotientNGradedTriangularSubgroup n K).1 := by
  change pushoutIToNGradedQuotient n K
      (Monoid.PushoutI.of (φ := quotientSegmentMaps n K) true x) =
    vertexToNGradedQuotient n K true x
  exact Monoid.PushoutI.lift_of _ _ _ x

/-- **Theorem `t2`** (`main.tex:706`): for `2 ≤ n` over an algebraically closed field `K` of
characteristic zero, the automorphism group of the affine Veronese surface `V_n` decomposes as
the amalgamated free product
`\mathrm{Aut}_K(V_n) ≃* \overline{\mathrm{GL}_2(K)} *_{\overline{B}} \overline{T_n}`. -/
noncomputable def veroneseAutEquivPushoutI {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    (veroneseSubalgebra n K ≃ₐ[K] veroneseSubalgebra n K) ≃*
      Monoid.PushoutI (quotientSegmentMaps n K) :=
  (nGradedSubgroupQuotientEquivVeroneseAut hn).symm.trans
    (nGradedQuotientEquivPushoutI hn)

/-- Action of `(veroneseAutEquivPushoutI hn).symm` on any element of `PushoutI`. -/
@[simp]
theorem veroneseAutEquivPushoutI_symm_apply {n : ℕ} (hn : 2 ≤ n)
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (x : Monoid.PushoutI (quotientSegmentMaps n K)) :
    (veroneseAutEquivPushoutI hn (K := K)).symm x =
      nGradedSubgroupQuotientEquivVeroneseAut hn
        ((nGradedQuotientEquivPushoutI hn).symm x) :=
  rfl

end Theorem2

end Papers.arxiv_2210_12781
