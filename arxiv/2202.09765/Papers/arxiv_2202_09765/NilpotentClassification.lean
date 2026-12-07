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

public import PaperLib.GroupTheory.Finite.Fitting
public import Mathlib.GroupTheory.Solvable
public import Papers.arxiv_2202_09765.Preliminaries
public import Papers.arxiv_2202_09765.UniversalEmbedding

import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.Semidihedral
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Classification of Finite Nilpotent Totally $2$-Closed Groups

Formalization of the Fitting subgroup and center $2$-closure properties, the $p$-group dichotomy,
coprime direct products of nilpotent totally $2$-closed groups, nilpotency of finite solvable
totally $2$-closed groups, and the classification of finite nilpotent totally $2$-closed groups
from Gang Chen and Qing Ren, *Notes on finite totally $2$-closed permutation groups*
(`arXiv:2202.09765v2`), proved under standard Lean axioms.

Combining the unconditional cyclicity of normal abelian subgroups in finite totally $2$-closed
groups with Huppert's normal-abelian-cyclic $p$-group dichotomy and Suzuki's classification of
finite $2$-groups admitting a cyclic maximal subgroup shows that every nontrivial finite totally
$2$-closed $p$-group is either cyclic or generalized quaternion. Decomposing a finite nilpotent
group into coprime Hall factors then yields both directions of the Abdollahi–Arezoomand
classification: a finite nilpotent group is totally $2$-closed if and only if it is cyclic or
isomorphic to the direct product $Q_{2^k} \times C_m$ of a generalized quaternion group ($k \ge 1$)
with a cyclic group of odd order $m$.

## Main declarations

- `Papers.arxiv_2202_09765.twoClosure_fittingSubgroup_eq_range`: $2$-closedness of the Fitting
  subgroup $F(G)$ in every finite faithful $G$-set when $G$ is finite and totally $2$-closed.
- `Papers.arxiv_2202_09765.isTotallyTwoClosed_center`,
  `Papers.arxiv_2202_09765.isCyclic_center_of_isTotallyTwoClosed`: unconditional total $2$-closure
  and cyclicity of the center $Z(G)$ of a finite totally $2$-closed group.
- `Papers.arxiv_2202_09765.isTotallyTwoClosed_centralizer_of_sup_centralizer_eq_top`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_fittingSubgroup_of_sup_centralizer_eq_top`:
  total $2$-closure of $C_G(N)$ and $F(G)$ under the inner-conjugation hypotheses
  $G = C_G(N) C_G(C_G(N))$ and $G = F(G) C_G(F(G))$.
- `Papers.arxiv_2202_09765.counterexample_corollary3_1_centralizer_descent`: counterexample on
  `CounterexampleGroup` refuting the unguarded wreath-descent step for $C_G(N)$ in Corollary 3.1.
- `Papers.arxiv_2202_09765.isCyclic_or_isGeneralizedQuaternionGroup_of_isPGroup`: every finite
  nontrivial totally $2$-closed $p$-group is cyclic or generalized quaternion.
- `Papers.arxiv_2202_09765.isCyclic_or_prod_quaternion_odd_of_isNilpotent`: every finite nilpotent
  totally $2$-closed group is cyclic or isomorphic to $Q_{2^k} \times C_m$ with $k \ge 1$ and $m$
  odd.
- `Papers.arxiv_2202_09765.isTotallyTwoClosed_prod_of_coprime`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_of_internal_prod_coprime`: external and internal
  coprime direct products of finite nilpotent totally $2$-closed groups are totally $2$-closed.
- `Papers.arxiv_2202_09765.isTotallyTwoClosed_of_isCyclic`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_of_isCyclic_or_prod_quaternion_odd`,
  `Papers.arxiv_2202_09765.isNilpotent_isTotallyTwoClosed_iff`: converse total $2$-closure and
  full classification equivalence for finite nilpotent groups.
- `Papers.arxiv_2202_09765.isNilpotent_of_isSolvable_of_isTotallyTwoClosed`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_fittingSubgroup_of_isNilpotent`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_centralizer_of_isNilpotent`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_fittingSubgroup_of_isSolvable`,
  `Papers.arxiv_2202_09765.isTotallyTwoClosed_centralizer_of_isSolvable`: nilpotency of finite
  solvable totally $2$-closed groups and unconditional total $2$-closure of $F(G)$ and $C_G(N)$ in
  finite nilpotent and solvable totally $2$-closed groups.
- `Papers.arxiv_2202_09765.witness_quaternionTwo_prod_zmodThree`,
  `Papers.arxiv_2202_09765.not_isTotallyTwoClosed_dihedralFour`,
  `Papers.arxiv_2202_09765.not_isTotallyTwoClosed_quaternionTwo_prod_zmodTwo`: intended-domain
  joint non-vacuity witness on $Q_2 \times C_3$ (order $24$) and sharpness witnesses on $D_4$ and
  $Q_2 \times C_2$.

## Source correspondence

- Section 1 (`main.tex`, line 234, `[A21-1, Theorem 2.2]`):
  `isNilpotent_of_isSolvable_of_isTotallyTwoClosed`.
- Section 3, Corollary 3.1 (, `main.tex`, lines 433–437) and `[A21-1, Lemma 3.5]`:
  `twoClosure_fittingSubgroup_eq_range`, `isTotallyTwoClosed_center`,
  `isTotallyTwoClosed_centralizer_of_sup_centralizer_eq_top`,
  `isTotallyTwoClosed_fittingSubgroup_of_sup_centralizer_eq_top`,
  `counterexample_corollary3_1_centralizer_descent`,
  `isTotallyTwoClosed_fittingSubgroup_of_isNilpotent`,
  `isTotallyTwoClosed_centralizer_of_isNilpotent`,
  `isTotallyTwoClosed_fittingSubgroup_of_isSolvable`,
  `isTotallyTwoClosed_centralizer_of_isSolvable`.
- Section 3, Lemma 3.1 (, `main.tex`, lines 439–442):
  `isCyclic_center_of_isTotallyTwoClosed`.
- Section 3, Theorem 3.4 (, `main.tex`, lines 458–466):
  `isCyclic_or_isGeneralizedQuaternionGroup_of_isPGroup`.
- Section 3, Corollary 3.2 (, `main.tex`, line 471):
  `isCyclic_or_prod_quaternion_odd_of_isNilpotent`.
- Section 3, Theorem 3.5 / Theorem C (, `main.tex`, lines 476–494):
  `isTotallyTwoClosed_prod_of_coprime`, `isTotallyTwoClosed_of_internal_prod_coprime`.
- Section 3, Corollary 3.3 (, `main.tex`, lines 496–499):
  `isTotallyTwoClosed_of_isCyclic`, `isTotallyTwoClosed_of_isCyclic_or_prod_quaternion_odd`.
- Section 3, Corollary 3.4 (, `main.tex`, lines 505–507):
  `isNilpotent_isTotallyTwoClosed_iff`.

## Formalization Notes

- Section 3, Corollary 3.1 (, `arXiv:2202.09765v2`, lines 433–437): the compiled
  proof (`main.tex`, line 435, following `[A21-1, Theorem B, Propositions 3.6–3.7]`) applies
  Theorem 3.2 / Theorem A to descend $2$-closedness in induced wreath actions
  (`twoClosure_centralizer_eq_range` and `twoClosure_fittingSubgroup_eq_range`) to arbitrary
  faithful actions of $C_G(N)$, $Z(G)$, and $F(G)$. As shown by `counterexample_theoremA_unguarded`
  and `counterexample_corollary3_1_centralizer_descent`, unguarded fiberwise $2$-closure descent
  fails even for $C = C_G(N)$ of a normal subgroup $N \trianglelefteq G$, requiring the
  inner-conjugation condition $G = K C_G(K)$. For $K = Z(G)$, $C_G(Z(G)) = G$ holds automatically,
  so `isTotallyTwoClosed_center` and Lemma 3.1 (`isCyclic_center_of_isTotallyTwoClosed`) hold
  without extra hypotheses. For $C_G(N)$ and $F(G)$, descent is proved under
  $G = C_G(N) C_G(C_G(N))$ and $G = F(G) C_G(F(G))$ respectively, and proved without
  inner-conjugation hypotheses for all finite nilpotent and solvable totally $2$-closed groups.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2202_09765

universe u v

/-! ### Fitting subgroup, centralizers, and center of a finite totally $2$-closed group -/

private theorem faithfulSMul_subgroup {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]
    [FaithfulSMul G Ω] (H : Subgroup G) : FaithfulSMul H Ω where
  eq_of_smul_eq_smul h := Subtype.ext (eq_of_smul_eq_smul (α := Ω) h)

private theorem range_toPermHom_subgroup_eq_map {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]
    (H : Subgroup G) :
    (MulAction.toPermHom H Ω).range = H.map (MulAction.toPermHom G Ω) := by
  ext y
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.1, h.2, Equiv.ext fun _ ↦ rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, Equiv.ext fun _ ↦ rfl⟩

private theorem twoClosure_subgroup_eq_twoClosure_map {G : Type*} {Ω : Type*} [Group G]
    [MulAction G Ω] (H : Subgroup G) :
    twoClosure H Ω = twoClosure (H.map (MulAction.toPermHom G Ω)) Ω := by
  ext x
  simp only [mem_twoClosure_iff]
  constructor
  · intro hx α β
    obtain ⟨h, h₁, h₂⟩ := hx α β
    exact ⟨⟨MulAction.toPerm (h : G), ⟨h.1, h.2, rfl⟩⟩, h₁, h₂⟩
  · intro hx α β
    obtain ⟨⟨_, g, hg, rfl⟩, h₁, h₂⟩ := hx α β
    exact ⟨⟨g, hg⟩, h₁, h₂⟩

/-- If $G$ is a finite totally $2$-closed group and $\Omega$ is any finite faithful $G$-set, then
the $2$-closure of the Fitting subgroup $F(G)$ on $\Omega$ coincides with the permutation image of
$F(G)$. -/
theorem twoClosure_fittingSubgroup_eq_range {G : Type u} {Ω : Type v} [Group G] [Finite G]
    (hG : IsTotallyTwoClosed G) [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω] :
    twoClosure (Subgroup.fittingSubgroup G) Ω =
      (MulAction.toPermHom (Subgroup.fittingSubgroup G) Ω).range := by
  let F := Subgroup.fittingSubgroup G
  let φ := MulAction.toPermHom G Ω
  have hφ_inj : Function.Injective φ := MulAction.toPerm_injective
  have : FaithfulSMul F Ω := faithfulSMul_subgroup F
  apply le_antisymm _ (range_toPermHom_le_twoClosure F Ω)
  have htwo_nil : Group.IsNilpotent (twoClosure F Ω) :=
    (isNilpotent_twoClosure_iff_of_faithful (G := F) (Ω := Ω)).mp inferInstance
  have htwo_le : twoClosure F Ω ≤ φ.range :=
    (twoClosure_subgroup_le F Ω).trans hG.twoClosure_eq_range.le
  let M : Subgroup G := (twoClosure F Ω).comap φ
  have hM_norm : M.Normal := by
    refine ⟨fun m hm g ↦ ?_⟩
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
    have hnorm_map : ∀ x ∈ φ.range, ∀ n ∈ F.map φ, x * n * x⁻¹ ∈ F.map φ := by
      rintro _ ⟨x, rfl⟩ _ ⟨f, hf, rfl⟩
      exact ⟨x * f * x⁻¹, Subgroup.instNormalFittingSubgroup.conj_mem f hf x, by simp⟩
    have hm_map : φ m ∈ twoClosure (F.map φ) Ω :=
      (twoClosure_subgroup_eq_twoClosure_map (Ω := Ω) F) ▸ hm
    have hconj := normal_twoClosure_of_normal φ.range (F.map φ) hnorm_map (φ g) ⟨g, rfl⟩ (φ m)
      hm_map
    rwa [← twoClosure_subgroup_eq_twoClosure_map (Ω := Ω) F] at hconj
  let ψ : M →* twoClosure F Ω :=
    (φ.comp M.subtype).codRestrict (twoClosure F Ω) fun m ↦ m.2
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦
    M.subtype_injective (hφ_inj (congrArg Subtype.val hxy))
  have hM_nil : Group.IsNilpotent M :=
    (Group.isNilpotent_congr (MonoidHom.ofInjective hψ_inj)).mpr (Subgroup.isNilpotent _)
  have hMF : M ≤ F := Subgroup.le_fittingSubgroup_iff_of_normal.mpr hM_nil
  intro x hx
  obtain ⟨g, hg⟩ := htwo_le hx
  have hgM : g ∈ M := by rw [Subgroup.mem_comap, hg]; exact hx
  rw [range_toPermHom_subgroup_eq_map]
  exact ⟨g, hMF hgM, hg⟩

private theorem isTotallyTwoClosed_normal_of_sup_centralizer_eq_top {G : Type u} [Group G]
    [Finite G] (K : Subgroup G) [K.Normal]
    (hInner : K ⊔ Subgroup.centralizer (K : Set G) = ⊤)
    (hClosed : ∀ (Ω : Type u) [Finite Ω] [MulAction G Ω] [FaithfulSMul G Ω],
      twoClosure K Ω = (MulAction.toPermHom K Ω).range) :
    IsTotallyTwoClosed K := by
  by_cases hsub : Subsingleton K
  · exact isTotallyTwoClosed_of_subsingleton
  · have : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
    rw [isTotallyTwoClosed_iff]
    intro Δ _ _ _
    let Ω : Type u := QuotientWreathSet K Δ
    have hfaith : FaithfulSMul G Ω :=
      faithfulSMul_wreathProductSet_of_nontrivial (QuotientGroup.mk' K) (QuotientGroup.ker_mk' K)
        (quotientWreathTransversal_spec K) Δ
    exact twoClosure_eq_range_of_quotientWreathSet K hInner (@hClosed Ω inferInstance _ hfaith)

private theorem normal_centralizer_of_normal {G : Type*} [Group G] (N : Subgroup G)
    [hN : N.Normal] : (Subgroup.centralizer (N : Set G)).Normal := by
  refine ⟨fun c hc g ↦ Subgroup.mem_centralizer_iff.mpr fun n hn ↦ ?_⟩
  have hn' : g⁻¹ * n * g ∈ N := by simpa using hN.conj_mem n hn g⁻¹
  have hcomm := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * n * g) hn'
  calc
    n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [hcomm]
    _ = (g * c * g⁻¹) * n := by group

/-- If $G$ is a finite totally $2$-closed group and $N \trianglelefteq G$ is a normal subgroup
whose centralizer $C = C_G(N)$ satisfies $G = C C_G(C)$, then $C_G(N)$ is totally $2$-closed. -/
theorem isTotallyTwoClosed_centralizer_of_sup_centralizer_eq_top {G : Type*} [Group G] [Finite G]
    (hG : IsTotallyTwoClosed G) (N : Subgroup G) [N.Normal]
    (hInner : Subgroup.centralizer (N : Set G) ⊔
      Subgroup.centralizer (Subgroup.centralizer (N : Set G) : Set G) = ⊤) :
    IsTotallyTwoClosed (Subgroup.centralizer (N : Set G)) := by
  have : (Subgroup.centralizer (N : Set G)).Normal := normal_centralizer_of_normal N
  exact isTotallyTwoClosed_normal_of_sup_centralizer_eq_top (Subgroup.centralizer (N : Set G))
    hInner fun _ _ _ _ ↦ twoClosure_centralizer_eq_range hG N

/-- If $G$ is a finite totally $2$-closed group satisfying $G = F(G) C_G(F(G))$, then its Fitting
subgroup $F(G)$ is totally $2$-closed. -/
theorem isTotallyTwoClosed_fittingSubgroup_of_sup_centralizer_eq_top {G : Type*} [Group G]
    [Finite G] (hG : IsTotallyTwoClosed G)
    (hInner : Subgroup.fittingSubgroup G ⊔
      Subgroup.centralizer (Subgroup.fittingSubgroup G : Set G) = ⊤) :
    IsTotallyTwoClosed (Subgroup.fittingSubgroup G) :=
  isTotallyTwoClosed_normal_of_sup_centralizer_eq_top (Subgroup.fittingSubgroup G) hInner
    fun _ _ _ _ ↦ twoClosure_fittingSubgroup_eq_range hG

/-- The center $Z(G)$ of every finite totally $2$-closed group $G$ is totally $2$-closed. -/
theorem isTotallyTwoClosed_center {G : Type*} [Group G] [Finite G] (hG : IsTotallyTwoClosed G) :
    IsTotallyTwoClosed (Subgroup.center G) := by
  have hEq : Subgroup.center G = Subgroup.centralizer ((⊤ : Subgroup G) : Set G) := by
    ext g
    simp [Subgroup.mem_center_iff, Subgroup.mem_centralizer_iff]
  rw [hEq]
  refine isTotallyTwoClosed_centralizer_of_sup_centralizer_eq_top hG ⊤ ?_
  rw [eq_top_iff]
  intro g _
  refine Subgroup.mem_sup_right (Subgroup.mem_centralizer_iff.mpr fun z hz ↦ ?_)
  have hz' : z ∈ Subgroup.center G := hEq ▸ hz
  exact (Subgroup.mem_center_iff.mp hz' g).symm

/-- The center $Z(G)$ of every finite totally $2$-closed group $G$ is cyclic. -/
theorem isCyclic_center_of_isTotallyTwoClosed {G : Type*} [Group G] [Finite G]
    (hG : IsTotallyTwoClosed G) : IsCyclic (Subgroup.center G) :=
  isCyclic_of_isTotallyTwoClosed_of_isMulCommutative (isTotallyTwoClosed_center hG)

/-! ### Classification of finite totally $2$-closed $p$-groups -/

private theorem not_isTotallyTwoClosed_of_proper_mul_abelian {M : Type*} [Group M] [Finite M]
    (hnc : ¬ IsMulCommutative M) {H K : Subgroup M} [IsMulCommutative H] [IsMulCommutative K]
    (hH : H < ⊤) (hK : K < ⊤) (hHK : (H : Set M) * (K : Set M) = Set.univ)
    (hInf : H ⊓ K = ⊥) : ¬ IsTotallyTwoClosed M := by
  intro hM
  obtain ⟨_, _, _, _, ⟨e⟩, _, _⟩ := prod_of_mul_eq_univ_of_inf_eq_bot hM hH hK hHK hInf
  have hcomm_prod : IsMulCommutative (H × K) :=
    ⟨⟨fun p q ↦ Prod.ext (mul_comm' p.1 q.1) (mul_comm' p.2 q.2)⟩⟩
  refine hnc ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨p, rfl⟩ := e.surjective x
  obtain ⟨q, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, mul_comm']

private theorem not_isTotallyTwoClosed_semidirect_of_comm {A B : Type*} [CommGroup A] [Finite A]
    [Nontrivial A] [CommGroup B] [Finite B] [Nontrivial B] (φ : B →* MulAut A)
    (hnc : ¬ IsMulCommutative (A ⋊[φ] B)) : ¬ IsTotallyTwoClosed (A ⋊[φ] B) := by
  have : Finite (A ⋊[φ] B) := Finite.of_equiv (A × B)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun g ↦ (g.left, g.right), fun _ ↦ rfl, fun _ ↦ rfl⟩
  let H : Subgroup (A ⋊[φ] B) := (SemidirectProduct.inl : A →* A ⋊[φ] B).range
  let K : Subgroup (A ⋊[φ] B) := (SemidirectProduct.inr : B →* A ⋊[φ] B).range
  have : IsMulCommutative H := ⟨⟨by
    rintro ⟨_, a₁, rfl⟩ ⟨_, a₂, rfl⟩
    apply Subtype.ext
    change SemidirectProduct.inl a₁ * SemidirectProduct.inl a₂ =
      SemidirectProduct.inl a₂ * SemidirectProduct.inl a₁
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  have : IsMulCommutative K := ⟨⟨by
    rintro ⟨_, b₁, rfl⟩ ⟨_, b₂, rfl⟩
    apply Subtype.ext
    change SemidirectProduct.inr b₁ * SemidirectProduct.inr b₂ =
      SemidirectProduct.inr b₂ * SemidirectProduct.inr b₁
    rw [← map_mul, ← map_mul, mul_comm]⟩⟩
  have hH_lt : H < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    obtain ⟨b, hb⟩ := exists_ne (1 : B)
    obtain ⟨a, ha⟩ := (htop ▸ Subgroup.mem_top (SemidirectProduct.inr b : A ⋊[φ] B))
    exact hb (congrArg SemidirectProduct.right ha).symm
  have hK_lt : K < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    obtain ⟨b, hb⟩ := (htop ▸ Subgroup.mem_top (SemidirectProduct.inl a : A ⋊[φ] B))
    exact ha (congrArg SemidirectProduct.left hb).symm
  have hHK : (H : Set (A ⋊[φ] B)) * (K : Set (A ⋊[φ] B)) = Set.univ := by
    ext g
    simp only [Set.mem_univ, iff_true]
    exact Set.mem_mul.mpr ⟨SemidirectProduct.inl g.left, ⟨g.left, rfl⟩,
      SemidirectProduct.inr g.right, ⟨g.right, rfl⟩,
      SemidirectProduct.ext (by simp) (by simp)⟩
  have hInf : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have ha1 : a = 1 := (congrArg SemidirectProduct.left hb).symm
    rw [ha1, map_one]
    exact Subgroup.mem_bot.mpr rfl
  exact not_isTotallyTwoClosed_of_proper_mul_abelian hnc hH_lt hK_lt hHK hInf

private theorem not_isTotallyTwoClosed_dihedralGroup {m : ℕ} (hm : 3 ≤ m) :
    ¬ IsTotallyTwoClosed (DihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩
  have hnc : ¬ IsMulCommutative (DihedralGroup m) := by
    intro hcomm
    have h := hcomm.is_comm.comm (DihedralGroup.r (1 : ZMod m)) (DihedralGroup.sr 0)
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub, zero_add] at h
    have h2 : (2 : ZMod m) = 0 := by
      have hadd := congrArg (· + 1) (DihedralGroup.sr.inj h)
      simpa [one_add_one_eq_two] using hadd.symm
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  let H : Subgroup (DihedralGroup m) := TauCeti.dihedralRotations m
  let K : Subgroup (DihedralGroup m) := Subgroup.zpowers (DihedralGroup.sr (0 : ZMod m))
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    TauCeti.sr_notMem_dihedralRotations (0 : ZMod m)
      (by change DihedralGroup.sr (0 : ZMod m) ∈ H; rw [htop]; trivial)
  have hK_lt : K < ⊤ := lt_top_iff_ne_top.mpr (TauCeti.zpowers_dihedralSr_ne_top (by omega) 0)
  have hcomp := TauCeti.isComplement'_dihedralRotations_zpowers_sr (n := m) 0
  have hHK : (H : Set (DihedralGroup m)) * (K : Set (DihedralGroup m)) = Set.univ :=
    Set.eq_univ_of_forall fun g ↦ by
      obtain ⟨⟨x, y⟩, hxy⟩ := hcomp.2 g
      exact Set.mem_mul.mpr ⟨x.1, x.2, y.1, y.2, hxy⟩
  exact not_isTotallyTwoClosed_of_proper_mul_abelian hnc hH_lt hK_lt hHK
    (disjoint_iff.mp hcomp.disjoint)

/-- Every finite nontrivial totally $2$-closed $p$-group ($p$ prime) is either cyclic or a
generalized quaternion group. -/
theorem isCyclic_or_isGeneralizedQuaternionGroup_of_isPGroup {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] [Nontrivial G] (hP : IsPGroup p G) (hG : IsTotallyTwoClosed G) :
    IsCyclic G ∨ IsGeneralizedQuaternionGroup G := by
  by_cases hcyc : IsCyclic G
  · exact Or.inl hcyc
  · right
    have hAb : ∀ A : Subgroup G, A.Normal → IsMulCommutative A → IsCyclic A :=
      fun A _ _ ↦ isCyclic_of_normal_abelian_of_isTotallyTwoClosed hG A
    rcases isPGroup_forall_normal_abelian_isCyclic_dichotomy hP hAb with
      ⟨_, hGcyc⟩ | ⟨hp2, A, hAcyc, hAidx⟩
    · exact (hcyc hGcyc).elim
    · have hP2 : IsPGroup 2 G := hp2 ▸ hP
      obtain ⟨n, hcard⟩ := hP2.exists_card_eq
      have hn2 : 2 ≤ n := IsPGroup.two_le_of_card_two_pow_not_isCyclic hcard hcyc
      have : IsCyclic A := hAcyc
      rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hcyc hAidx with
        he | ⟨_, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
      · exfalso
        obtain ⟨e⟩ := he
        exact not_isTotallyTwoClosed_zmod_prod (n := 2) (m := 2 ^ (n - 1)) (le_rfl : 2 ≤ 2)
          (by positivity) (dvd_pow_self 2 (by omega)) ((MulEquiv.isTotallyTwoClosed_iff e).mp hG)
      · exfalso
        have : Fact (1 < 2 ^ ((n - 3) + 2)) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
        have : Fact (1 < 2) := ⟨by decide⟩
        exact not_isTotallyTwoClosed_semidirect_of_comm _
          (ModularMaximalCyclicGroup.not_isMulCommutative Nat.prime_two (n - 3))
          ((MulEquiv.isTotallyTwoClosed_iff e).mp hG)
      · exfalso
        have hm3 : 3 ≤ 2 ^ (n - 1) :=
          le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        exact not_isTotallyTwoClosed_dihedralGroup hm3
          ((MulEquiv.isTotallyTwoClosed_iff e).mp hG)
      · exact isGeneralizedQuaternionGroup_iff.mpr ⟨n - 2, by omega, ⟨e⟩⟩
      · exfalso
        have : Fact (1 < 2 ^ ((n - 4) + 3)) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
        have : Fact (1 < 2) := ⟨by decide⟩
        exact not_isTotallyTwoClosed_semidirect_of_comm _
          (SemidihedralGroup.not_isMulCommutative (n - 4))
          ((MulEquiv.isTotallyTwoClosed_iff e).mp hG)

/-! ### Direct product decompositions and necessary condition for finite nilpotent groups -/

private theorem commute_of_mem_normal_inf_eq_bot {G : Type*} [Group G] {M N : Subgroup G}
    [hM : M.Normal] [hN : N.Normal] (hInf : M ⊓ N = ⊥) {m n : G} (hm : m ∈ M) (hn : n ∈ N) :
    m * n = n * m := by
  have hcM : m * n * m⁻¹ * n⁻¹ ∈ M := by
    simpa [mul_assoc] using mul_mem hm (hM.conj_mem m⁻¹ (inv_mem hm) n)
  have hcN : m * n * m⁻¹ * n⁻¹ ∈ N := mul_mem (hN.conj_mem n hn m) (inv_mem hn)
  have hcMN : m * n * m⁻¹ * n⁻¹ ∈ M ⊓ N := ⟨hcM, hcN⟩
  rw [hInf, Subgroup.mem_bot] at hcMN
  exact eq_of_mul_inv_eq_one (by simpa [mul_inv_rev, mul_assoc] using hcMN)

private noncomputable def mulEquivOfNormalInfBotSupEqTop {G : Type*} [Group G]
    {M N : Subgroup G} [M.Normal] [N.Normal] (hInf : M ⊓ N = ⊥) (hSup : M ⊔ N = ⊤) :
    M × N ≃* G := by
  let φ : M × N →* G :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      map_one' := mul_one 1
      map_mul' := fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ ↦ by
        change (m₁.1 * m₂.1) * (n₁.1 * n₂.1) = (m₁.1 * n₁.1) * (m₂.1 * n₂.1)
        calc
          (m₁.1 * m₂.1) * (n₁.1 * n₂.1) = m₁.1 * (m₂.1 * n₁.1) * n₂.1 := by group
          _ = m₁.1 * (n₁.1 * m₂.1) * n₂.1 := by
                rw [commute_of_mem_normal_inf_eq_bot hInf m₂.2 n₁.2]
          _ = (m₁.1 * n₁.1) * (m₂.1 * n₂.1) := by group }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    rintro ⟨m, n⟩ hmn
    change m.1 * n.1 = 1 at hmn
    have hmN : m.1 ∈ N := by rw [eq_inv_of_mul_eq_one_left hmn]; exact inv_mem n.2
    have hmMN : m.1 ∈ M ⊓ N := ⟨m.2, hmN⟩
    rw [hInf, Subgroup.mem_bot] at hmMN
    have hn1 : n.1 = 1 := by simpa [hmMN] using hmn
    exact Prod.ext (Subtype.ext hmMN) (Subtype.ext hn1)
  · intro g
    have hMul : ((M ⊔ N : Subgroup G) : Set G) = (M : Set G) * (N : Set G) :=
      Subgroup.normal_mul M N
    have hg : g ∈ (M : Set G) * (N : Set G) := by rw [← hMul, hSup]; trivial
    obtain ⟨m, hm, n, hn, rfl⟩ := Set.mem_mul.mp hg
    exact ⟨(⟨m, hm⟩, ⟨n, hn⟩), rfl⟩

private theorem inf_eq_bot_and_sup_eq_top_of_normal_coprime_card {G : Type*} [Group G] [Finite G]
    {M N : Subgroup G} [M.Normal] [N.Normal] (hcop : Nat.Coprime (Nat.card M) (Nat.card N))
    (hcard : Nat.card M * Nat.card N = Nat.card G) :
    M ⊓ N = ⊥ ∧ M ⊔ N = ⊤ := by
  have hInf : M ⊓ N = ⊥ :=
    Subgroup.card_eq_one.mp
      (Nat.eq_one_of_dvd_coprimes hcop (Subgroup.card_dvd_of_le inf_le_left)
        (Subgroup.card_dvd_of_le inf_le_right))
  refine ⟨hInf, ?_⟩
  let φ : M × N →* ↥(M ⊔ N) :=
    { toFun := fun p ↦ ⟨p.1.1 * p.2.1, Subgroup.mul_mem_sup p.1.2 p.2.2⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ ↦ Subtype.ext <| by
        change (m₁.1 * m₂.1) * (n₁.1 * n₂.1) = (m₁.1 * n₁.1) * (m₂.1 * n₂.1)
        calc
          (m₁.1 * m₂.1) * (n₁.1 * n₂.1) = m₁.1 * (m₂.1 * n₁.1) * n₂.1 := by group
          _ = m₁.1 * (n₁.1 * m₂.1) * n₂.1 := by
                rw [commute_of_mem_normal_inf_eq_bot hInf m₂.2 n₁.2]
          _ = (m₁.1 * n₁.1) * (m₂.1 * n₂.1) := by group }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨m, n⟩ hmn
    have hmn' : m.1 * n.1 = 1 := congrArg Subtype.val hmn
    have hmN : m.1 ∈ N := by rw [eq_inv_of_mul_eq_one_left hmn']; exact inv_mem n.2
    have hmMN : m.1 ∈ M ⊓ N := ⟨m.2, hmN⟩
    rw [hInf, Subgroup.mem_bot] at hmMN
    have hn1 : n.1 = 1 := by simpa [hmMN] using hmn'
    exact Prod.ext (Subtype.ext hmMN) (Subtype.ext hn1)
  have hle : Nat.card G ≤ Nat.card ↥(M ⊔ N) := by
    rw [← hcard, ← Nat.card_prod]
    exact Nat.card_le_card_of_injective φ hφ_inj
  exact Subgroup.eq_top_of_card_eq (M ⊔ N)
    (le_antisymm (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)) hle)

private theorem isTotallyTwoClosed_left_of_prod {A B : Type*} [Group A] [Finite A] [Group B]
    [Finite B] (hAB : IsTotallyTwoClosed (A × B)) : IsTotallyTwoClosed A := by
  by_cases hsubA : Subsingleton A
  · exact isTotallyTwoClosed_of_subsingleton
  · by_cases hsubB : Subsingleton B
    · let e : A × B ≃* A :=
        { toFun := Prod.fst
          invFun := fun a ↦ (a, 1)
          left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (Subsingleton.elim 1 b)
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
      exact (MulEquiv.isTotallyTwoClosed_iff e).mp hAB
    · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsubA
      have : Nontrivial B := not_subsingleton_iff_nontrivial.mp hsubB
      let H : Subgroup (A × B) := (MonoidHom.inl A B).range
      let K : Subgroup (A × B) := (MonoidHom.inr A B).range
      have hH_lt : H < ⊤ := by
        rw [lt_top_iff_ne_top]; intro htop
        obtain ⟨b, hb⟩ := exists_ne (1 : B)
        obtain ⟨a, ha⟩ := htop ▸ Subgroup.mem_top ((1, b) : A × B)
        exact hb (congrArg Prod.snd ha).symm
      have hK_lt : K < ⊤ := by
        rw [lt_top_iff_ne_top]; intro htop
        obtain ⟨a, ha⟩ := exists_ne (1 : A)
        obtain ⟨b, hb⟩ := htop ▸ Subgroup.mem_top ((a, 1) : A × B)
        exact ha (congrArg Prod.fst hb).symm
      have hHK : (H : Set (A × B)) * (K : Set (A × B)) = Set.univ := by
        ext ⟨a, b⟩
        simp only [Set.mem_univ, iff_true]
        exact Set.mem_mul.mpr ⟨(a, 1), ⟨a, rfl⟩, (1, b), ⟨b, rfl⟩,
          Prod.ext (mul_one a) (one_mul b)⟩
      have hInf : H ⊓ K = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨a, b⟩ ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
        have hb1 : b = 1 := (congrArg Prod.snd ha').symm
        have ha1 : a = 1 := (congrArg Prod.fst hb').symm
        rw [ha1, hb1]
        exact Subgroup.mem_bot.mpr rfl
      obtain ⟨_, _, _, _, _, hTH, _⟩ := prod_of_mul_eq_univ_of_inf_eq_bot hAB hH_lt hK_lt hHK hInf
      let eA : A ≃* H := MonoidHom.ofInjective (f := MonoidHom.inl A B) fun _ _ h ↦
        congrArg Prod.fst h
      exact (MulEquiv.isTotallyTwoClosed_iff eA).mpr hTH

private theorem isTotallyTwoClosed_right_of_prod {A B : Type*} [Group A] [Finite A] [Group B]
    [Finite B] (hAB : IsTotallyTwoClosed (A × B)) : IsTotallyTwoClosed B :=
  isTotallyTwoClosed_left_of_prod ((MulEquiv.isTotallyTwoClosed_iff MulEquiv.prodComm).mp hAB)

private theorem isCyclic_of_odd_card_of_isNilpotent :
    ∀ c : ℕ, ∀ {C : Type*} [Group C] [Finite C] [Group.IsNilpotent C],
      Nat.card C = c → Odd c → IsTotallyTwoClosed C → IsCyclic C := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro C _ _ _ hc hOdd hTC
    rcases le_or_gt c 1 with hc1 | hc_gt1
    · have hc_eq1 : c = 1 := by have := hc ▸ Nat.card_pos (α := C); omega
      have : Subsingleton C := (Nat.card_eq_one_iff_unique.mp (hc.trans hc_eq1)).1
      infer_instance
    · let p : ℕ := c.minFac
      have hp : p.Prime := Nat.minFac_prime hc_gt1.ne'
      have : Fact p.Prime := ⟨hp⟩
      have hp_dvd : p ∣ c := c.minFac_dvd
      have hp_odd : 2 < p := by
        rcases lt_or_eq_of_le hp.two_le with hlt | h2p
        · exact hlt
        · exact (hOdd.not_two_dvd_nat (h2p ▸ hp_dvd)).elim
      let u : ℕ := c.factorization p
      have hu_pos : 1 ≤ u :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hp_dvd)
      have hpu_dvd : p ^ u ∣ c := Nat.ordProj_dvd c p
      let r : ℕ := c / p ^ u
      have hcr : p ^ u * r = c := Nat.mul_div_cancel' hpu_dvd
      have hcop : Nat.Coprime (p ^ u) r := (Nat.coprime_ordCompl hp (by omega)).pow_left u
      have hr_odd : Odd r := by
        rcases Nat.even_or_odd r with ⟨t, ht⟩ | hrodd
        · exfalso
          exact hOdd.not_two_dvd_nat ⟨p ^ u * t, by rw [← hcr, ht]; ring⟩
        · exact hrodd
      have hpu_gt1 : 1 < p ^ u := one_lt_pow₀ hp.one_lt (by omega)
      have hr_lt : r < c := by
        have hr_pos : 0 < r := by by_contra! hr0; simp [Nat.le_zero.mp hr0] at hcr; omega
        nlinarith
      obtain ⟨Q, hQ_card, hQ_norm⟩ :=
        Group.IsNilpotent.exists_normal_card_eq_of_dvd_card (G := C) (hc.symm ▸ hpu_dvd)
      obtain ⟨R, hR_card, hR_norm⟩ :=
        Group.IsNilpotent.exists_normal_card_eq_of_dvd_card (G := C)
          ⟨p ^ u, by rw [hc, ← hcr, mul_comm]⟩
      obtain ⟨hInf, hSup⟩ := inf_eq_bot_and_sup_eq_top_of_normal_coprime_card
        (M := Q) (N := R) (by rwa [hQ_card, hR_card]) (by rw [hQ_card, hR_card, hcr, hc])
      let eQR : Q × R ≃* C := mulEquivOfNormalInfBotSupEqTop hInf hSup
      have hTQR : IsTotallyTwoClosed (Q × R) := (MulEquiv.isTotallyTwoClosed_iff eQR).mpr hTC
      have hTQ : IsTotallyTwoClosed Q := isTotallyTwoClosed_left_of_prod hTQR
      have hTR : IsTotallyTwoClosed R := isTotallyTwoClosed_right_of_prod hTQR
      have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (hQ_card.symm ▸ hpu_gt1)
      have hQ_cyc : IsCyclic Q :=
        isCyclic_of_isPGroup_odd_of_forall_normal_abelian_isCyclic hp_odd
          (IsPGroup.of_card hQ_card)
          (fun A _ _ ↦ isCyclic_of_normal_abelian_of_isTotallyTwoClosed hTQ A)
      have hR_cyc : IsCyclic R := ih r hr_lt hR_card hr_odd hTR
      have hQR_cyc : IsCyclic (Q × R) :=
        Group.isCyclic_prod_iff.mpr ⟨hQ_cyc, hR_cyc, by rwa [hQ_card, hR_card]⟩
      exact isCyclic_of_surjective eQR eQR.surjective

/-- Every finite nilpotent totally $2$-closed group $G$ is either cyclic or isomorphic to a direct
product $Q_{2^k} \times C_m$ of a generalized quaternion group ($k \ge 1$) with a cyclic group of
odd order $m$. -/
theorem isCyclic_or_prod_quaternion_odd_of_isNilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hG : IsTotallyTwoClosed G) :
    IsCyclic G ∨
      ∃ k m : ℕ, 1 ≤ k ∧ Odd m ∧
        Nonempty (G ≃* QuaternionGroup (2 ^ k) × Multiplicative (ZMod m)) := by
  let c : ℕ := Nat.card G
  have hc_pos : 0 < c := Nat.card_pos
  let v : ℕ := c.factorization 2
  have h2_dvd : 2 ^ v ∣ c := Nat.ordProj_dvd c 2
  let m : ℕ := c / 2 ^ v
  have hcm : 2 ^ v * m = c := Nat.mul_div_cancel' h2_dvd
  have hcop : Nat.Coprime (2 ^ v) m :=
    (Nat.coprime_ordCompl Nat.prime_two hc_pos.ne').pow_left v
  have hOdd : Odd m := by
    have hndvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hc_pos.ne'
    exact Nat.not_even_iff_odd.mp fun hev ↦ hndvd (even_iff_two_dvd.mp hev)
  obtain ⟨P, hP_card, hP_norm⟩ :=
    Group.IsNilpotent.exists_normal_card_eq_of_dvd_card (G := G) h2_dvd
  obtain ⟨C, hC_card, hC_norm⟩ :=
    Group.IsNilpotent.exists_normal_card_eq_of_dvd_card (G := G)
      ⟨2 ^ v, by change c = m * 2 ^ v; rw [← hcm, mul_comm]⟩
  obtain ⟨hInf, hSup⟩ := inf_eq_bot_and_sup_eq_top_of_normal_coprime_card
    (M := P) (N := C) (by rwa [hP_card, hC_card]) (by rw [hP_card, hC_card, hcm])
  let ePC : P × C ≃* G := mulEquivOfNormalInfBotSupEqTop hInf hSup
  have hTPC : IsTotallyTwoClosed (P × C) := (MulEquiv.isTotallyTwoClosed_iff ePC).mpr hG
  have hTP : IsTotallyTwoClosed P := isTotallyTwoClosed_left_of_prod hTPC
  have hTC : IsTotallyTwoClosed C := isTotallyTwoClosed_right_of_prod hTPC
  have hC_cyc : IsCyclic C := isCyclic_of_odd_card_of_isNilpotent m hC_card hOdd hTC
  by_cases hsubP : Subsingleton P
  · have hPC_cyc : IsCyclic (P × C) :=
      Group.isCyclic_prod_iff.mpr ⟨inferInstance, hC_cyc, by rwa [hP_card, hC_card]⟩
    exact Or.inl (isCyclic_of_surjective ePC ePC.surjective)
  · have : Nontrivial P := not_subsingleton_iff_nontrivial.mp hsubP
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rcases isCyclic_or_isGeneralizedQuaternionGroup_of_isPGroup (IsPGroup.of_card hP_card) hTP with
      hP_cyc | hP_quat
    · have hPC_cyc : IsCyclic (P × C) :=
        Group.isCyclic_prod_iff.mpr ⟨hP_cyc, hC_cyc, by rwa [hP_card, hC_card]⟩
      exact Or.inl (isCyclic_of_surjective ePC ePC.surjective)
    · obtain ⟨k, hk, ⟨eP⟩⟩ := isGeneralizedQuaternionGroup_iff.mp hP_quat
      let eC : Multiplicative (ZMod m) ≃* C := hC_card ▸ zmodCyclicMulEquiv hC_cyc
      exact Or.inr ⟨k, m, hk, hOdd, ⟨ePC.symm.trans (eP.prodCongr eC.symm)⟩⟩

/-! ### Coprime direct products of finite nilpotent totally $2$-closed groups -/

private theorem exists_coprime_factorization_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    ∀ c : ℕ, 0 < c →
      ∃ j l : ℕ, j * l = c ∧ Nat.Coprime j l ∧ Nat.Coprime l a ∧ Nat.Coprime j b := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc
    rcases le_or_gt c 1 with hc1 | hc_gt1
    · have hc_eq1 : c = 1 := by omega
      subst hc_eq1
      exact ⟨1, 1, rfl, Nat.coprime_one_left 1, Nat.coprime_one_left a, Nat.coprime_one_left b⟩
    · let p : ℕ := c.minFac
      have hp : p.Prime := Nat.minFac_prime hc_gt1.ne'
      let v : ℕ := c.factorization p
      have hv_pos : 1 ≤ v :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using c.minFac_dvd)
      have hpv_dvd : p ^ v ∣ c := Nat.ordProj_dvd c p
      let c' : ℕ := c / p ^ v
      have hcc' : p ^ v * c' = c := Nat.mul_div_cancel' hpv_dvd
      have hc'_pos : 0 < c' := by by_contra! h0; simp [Nat.le_zero.mp h0] at hcc'; omega
      have hpv_gt1 : 1 < p ^ v := one_lt_pow₀ hp.one_lt (by omega)
      have hc'_lt : c' < c := by nlinarith
      have hp_ndvd_c' : ¬ p ∣ c' := Nat.not_dvd_ordCompl hp hc.ne'
      obtain ⟨j', l', hj'l', hcop_j'l', hcop_l'a, hcop_j'b⟩ := ih c' hc'_lt hc'_pos
      by_cases hpa : p ∣ a
      · have hpb : ¬ p ∣ b := fun hdivb ↦
          hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hdivb)
        have hpl' : ¬ p ∣ l' := fun hdivl' ↦
          hp.not_dvd_one (hcop_l'a.gcd_eq_one ▸ Nat.dvd_gcd hdivl' hpa)
        refine ⟨p ^ v * j', l', by rw [mul_assoc, hj'l', hcc'], ?_, hcop_l'a, ?_⟩
        · exact ((hp.coprime_iff_not_dvd.mpr hpl').pow_left v).mul_left hcop_j'l'
        · exact ((hp.coprime_iff_not_dvd.mpr hpb).pow_left v).mul_left hcop_j'b
      · have hpj' : ¬ p ∣ j' := fun hdivj' ↦
          hp_ndvd_c' (dvd_trans hdivj' ⟨l', hj'l'.symm⟩)
        refine ⟨j', p ^ v * l', by rw [← mul_assoc, mul_comm j', mul_assoc, hj'l', hcc'],
          ?_, ?_, hcop_j'b⟩
        · exact ((hp.coprime_iff_not_dvd.mpr hpj').symm.pow_right v).mul_right hcop_j'l'
        · exact ((hp.coprime_iff_not_dvd.mpr hpa).pow_left v).mul_left hcop_l'a

private theorem mem_normal_of_pow_eq_one_of_coprime_index {M : Type*} [Group M] {N : Subgroup M}
    [N.Normal] {l a : ℕ} (hl : 0 < l) (hidx : Nat.card (M ⧸ N) = l) (hcop : Nat.Coprime l a)
    {x : M} (hx : x ^ a = 1) : x ∈ N := by
  have : Finite (M ⧸ N) := Nat.finite_of_card_ne_zero (hidx.trans_ne hl.ne')
  let q : M ⧸ N := x
  have hql : q ^ l = 1 := hidx ▸ pow_card_eq_one'
  have hqa : q ^ a = 1 := by rw [← QuotientGroup.mk_pow, hx, QuotientGroup.mk_one]
  have hdvd : orderOf q ∣ 1 :=
    hcop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hql) (orderOf_dvd_of_pow_eq_one hqa)
  exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd))

private theorem mem_of_mul_mem_of_commute_of_coprime {Q : Type*} [Group Q] {S : Subgroup Q}
    {u v : Q} {j l : ℕ} (hcop : Nat.Coprime j l) (hcomm : Commute u v) (huj : u ^ j = 1)
    (hvl : v ^ l = 1) (huv : u * v ∈ S) : u ∈ S := by
  have hul : u ^ l ∈ S := by
    have hpow := S.pow_mem huv l
    rwa [hcomm.mul_pow, hvl, mul_one] at hpow
  have hbez := Nat.gcd_eq_gcd_ab j l
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hzpow : u = (u ^ j) ^ Nat.gcdA j l * (u ^ l) ^ Nat.gcdB j l := by
    conv_lhs => rw [← zpow_one u, hbez, zpow_add, zpow_mul, zpow_natCast, zpow_mul, zpow_natCast]
  rw [hzpow, huj, one_zpow, one_mul]
  exact S.zpow_mem hul _

/-- If $H$ and $K$ are finite nilpotent totally $2$-closed groups of coprime orders
($\gcd(|H|, |K|) = 1$), then their external direct product $H \times K$ is totally $2$-closed. -/
theorem isTotallyTwoClosed_prod_of_coprime {H K : Type*} [Group H] [Finite H] [Group.IsNilpotent H]
    [Group K] [Finite K] [Group.IsNilpotent K] (hcop : Nat.Coprime (Nat.card H) (Nat.card K))
    (hH : IsTotallyTwoClosed H) (hK : IsTotallyTwoClosed K) :
    IsTotallyTwoClosed (H × K) := by
  rw [isTotallyTwoClosed_iff]
  intro Ω _ _ _
  apply le_antisymm _ (range_toPermHom_le_twoClosure (H × K) Ω)
  let M := twoClosure (H × K) Ω
  have hM_nil : Group.IsNilpotent M :=
    (isNilpotent_twoClosure_iff_of_faithful (G := H × K) (Ω := Ω)).mp inferInstance
  let c : ℕ := Nat.card M
  have hc_pos : 0 < c := Nat.card_pos
  obtain ⟨j, l, hjl, hcop_jl, hcop_lH, hcop_jK⟩ :=
    exists_coprime_factorization_of_coprime hcop c hc_pos
  have hj_pos : 0 < j := by by_contra! hj0; simp [Nat.le_zero.mp hj0] at hjl; omega
  have hl_pos : 0 < l := by by_contra! hl0; simp [Nat.le_zero.mp hl0] at hjl; omega
  obtain ⟨J, hJ_card, hJ_norm⟩ :=
    Group.IsNilpotent.exists_normal_card_eq_of_dvd_card (G := M) ⟨l, hjl.symm⟩
  obtain ⟨L, hL_card, hL_norm⟩ :=
    Group.IsNilpotent.exists_normal_card_eq_of_dvd_card (G := M) ⟨j, hjl.symm.trans (mul_comm j l)⟩
  obtain ⟨hInf, hSup⟩ := inf_eq_bot_and_sup_eq_top_of_normal_coprime_card
    (M := J) (N := L) (by rwa [hJ_card, hL_card]) (by rw [hJ_card, hL_card, hjl])
  let eJL : J × L ≃* M := mulEquivOfNormalInfBotSupEqTop hInf hSup
  have hcommJL : ∀ (y z : M), y ∈ J → z ∈ L → Commute y.1 z.1 := fun y z hy hz ↦ by
    rw [commute_iff_eq]
    exact congrArg (Subtype.val : M → Equiv.Perm Ω) (commute_of_mem_normal_inf_eq_bot hInf hy hz)
  have hQJ_card : Nat.card (M ⧸ J) = l := by
    have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup J
    rw [hJ_card] at hq
    exact Nat.mul_right_cancel hj_pos (hq.symm.trans ((mul_comm l j).trans hjl).symm)
  have hQL_card : Nat.card (M ⧸ L) = j := by
    have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup L
    rw [hL_card] at hq
    exact Nat.mul_right_cancel hl_pos (hq.symm.trans hjl.symm)
  let actH : MulAction H Ω := MulAction.compHom Ω (MonoidHom.inl H K)
  let actK : MulAction K Ω := MulAction.compHom Ω (MonoidHom.inr H K)
  have hfaithH : @FaithfulSMul H Ω actH.toSMul :=
    ⟨fun h ↦ congrArg Prod.fst (eq_of_smul_eq_smul (α := Ω) h)⟩
  have hfaithK : @FaithfulSMul K Ω actK.toSMul :=
    ⟨fun h ↦ congrArg Prod.snd (eq_of_smul_eq_smul (α := Ω) h)⟩
  let φH : H →* M :=
    { toFun := fun h ↦ ⟨MulAction.toPerm (h, (1 : K)),
        range_toPermHom_le_twoClosure (H × K) Ω ⟨(h, 1), rfl⟩⟩
      map_one' := Subtype.ext <| Equiv.ext fun ω ↦ one_smul (H × K) ω
      map_mul' := fun h₁ h₂ ↦ Subtype.ext <| Equiv.ext fun ω ↦ by
        change (h₁ * h₂, (1 : K)) • ω = (h₁, (1 : K)) • ((h₂, (1 : K)) • ω)
        rw [← mul_smul, Prod.mk_mul_mk, mul_one] }
  let φK : K →* M :=
    { toFun := fun k ↦ ⟨MulAction.toPerm ((1 : H), k),
        range_toPermHom_le_twoClosure (H × K) Ω ⟨(1, k), rfl⟩⟩
      map_one' := Subtype.ext <| Equiv.ext fun ω ↦ one_smul (H × K) ω
      map_mul' := fun k₁ k₂ ↦ Subtype.ext <| Equiv.ext fun ω ↦ by
        change ((1 : H), k₁ * k₂) • ω = ((1 : H), k₁) • (((1 : H), k₂) • ω)
        rw [← mul_smul, Prod.mk_mul_mk, mul_one] }
  have hφH_mem : ∀ h : H, φH h ∈ J := fun h ↦ by
    cases nonempty_fintype H
    exact mem_normal_of_pow_eq_one_of_coprime_index hl_pos hQJ_card hcop_lH
      (by rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one])
  have hφK_mem : ∀ k : K, φK k ∈ L := fun k ↦ by
    cases nonempty_fintype K
    exact mem_normal_of_pow_eq_one_of_coprime_index hj_pos hQL_card hcop_jK
      (by rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one])
  intro x hx
  obtain ⟨⟨y, z⟩, hyz⟩ := eJL.surjective ⟨x, hx⟩
  have hx_eq : x = y.1.1 * z.1.1 := congrArg Subtype.val hyz.symm
  have hy_two : y.1.1 ∈ @twoClosure H Ω _ actH := by
    rw [@mem_twoClosure_iff H Ω _ actH]
    intro α β
    obtain ⟨⟨h, k⟩, hα, hβ⟩ := (mem_twoClosure_iff.mp y.1.2) α β
    let u : M := y.1⁻¹ * φH h
    have huJ : u ∈ J := mul_mem (inv_mem y.2) (hφH_mem h)
    have hu_pow_j : u.1 ^ j = 1 :=
      congrArg (fun v : J ↦ v.1.1) (hJ_card ▸ pow_card_eq_one' (x := (⟨u, huJ⟩ : J)))
    have hk_pow_l : (φK k).1 ^ l = 1 :=
      congrArg (fun v : L ↦ v.1.1) (hL_card ▸ pow_card_eq_one' (x := (⟨φK k, hφK_mem k⟩ : L)))
    let S : Subgroup (Equiv.Perm Ω) :=
      MulAction.stabilizer (Equiv.Perm Ω) α ⊓ MulAction.stabilizer (Equiv.Perm Ω) β
    have huk_mem : u.1 * (φK k).1 ∈ S := by
      have hprod : ∀ ω : Ω, (h, k) • ω = ((φH h).1 * (φK k).1) ω := fun ω ↦ by
        change (h, k) • ω = (h, (1 : K)) • (((1 : H), k) • ω)
        rw [← mul_smul, Prod.mk_mul_mk, mul_one, one_mul]
      refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
      · rw [MulAction.mem_stabilizer_iff]
        change y.1.1.symm (((φH h).1 * (φK k).1) α) = α
        rw [← hprod α, ← hα, Equiv.symm_apply_apply]
      · rw [MulAction.mem_stabilizer_iff]
        change y.1.1.symm (((φH h).1 * (φK k).1) β) = β
        rw [← hprod β, ← hβ, Equiv.symm_apply_apply]
    have hu_mem : u.1 ∈ S :=
      mem_of_mul_mem_of_commute_of_coprime hcop_jl (hcommJL u (φK k) huJ (hφK_mem k))
        hu_pow_j hk_pow_l huk_mem
    refine ⟨h, ?_, ?_⟩
    · have h1 : y.1.1.symm ((h, (1 : K)) • α) = α :=
        MulAction.mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hu_mem).1
      change y.1.1 α = (h, (1 : K)) • α
      exact (congrArg y.1.1 h1.symm).trans (Equiv.apply_symm_apply _ _)
    · have h2 : y.1.1.symm ((h, (1 : K)) • β) = β :=
        MulAction.mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hu_mem).2
      change y.1.1 β = (h, (1 : K)) • β
      exact (congrArg y.1.1 h2.symm).trans (Equiv.apply_symm_apply _ _)
  have hz_two : z.1.1 ∈ @twoClosure K Ω _ actK := by
    rw [@mem_twoClosure_iff K Ω _ actK]
    intro α β
    obtain ⟨⟨h, k⟩, hα, hβ⟩ := (mem_twoClosure_iff.mp z.1.2) α β
    let v : M := z.1⁻¹ * φK k
    have hvL : v ∈ L := mul_mem (inv_mem z.2) (hφK_mem k)
    have hv_pow_l : v.1 ^ l = 1 :=
      congrArg (fun w : L ↦ w.1.1) (hL_card ▸ pow_card_eq_one' (x := (⟨v, hvL⟩ : L)))
    have hh_pow_j : (φH h).1 ^ j = 1 :=
      congrArg (fun w : J ↦ w.1.1) (hJ_card ▸ pow_card_eq_one' (x := (⟨φH h, hφH_mem h⟩ : J)))
    let S : Subgroup (Equiv.Perm Ω) :=
      MulAction.stabilizer (Equiv.Perm Ω) α ⊓ MulAction.stabilizer (Equiv.Perm Ω) β
    have hvh_mem : v.1 * (φH h).1 ∈ S := by
      have hprod : ∀ ω : Ω, (h, k) • ω = ((φK k).1 * (φH h).1) ω := fun ω ↦ by
        change (h, k) • ω = ((1 : H), k) • ((h, (1 : K)) • ω)
        rw [← mul_smul, Prod.mk_mul_mk, one_mul, mul_one]
      refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
      · rw [MulAction.mem_stabilizer_iff]
        change z.1.1.symm (((φK k).1 * (φH h).1) α) = α
        rw [← hprod α, ← hα, Equiv.symm_apply_apply]
      · rw [MulAction.mem_stabilizer_iff]
        change z.1.1.symm (((φK k).1 * (φH h).1) β) = β
        rw [← hprod β, ← hβ, Equiv.symm_apply_apply]
    have hv_mem : v.1 ∈ S :=
      mem_of_mul_mem_of_commute_of_coprime hcop_jl.symm
        ((hcommJL (φH h) v (hφH_mem h) hvL).symm) hv_pow_l hh_pow_j hvh_mem
    refine ⟨k, ?_, ?_⟩
    · have h1 : z.1.1.symm (((1 : H), k) • α) = α :=
        MulAction.mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hv_mem).1
      change z.1.1 α = ((1 : H), k) • α
      exact (congrArg z.1.1 h1.symm).trans (Equiv.apply_symm_apply _ _)
    · have h2 : z.1.1.symm (((1 : H), k) • β) = β :=
        MulAction.mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hv_mem).2
      change z.1.1 β = ((1 : H), k) • β
      exact (congrArg z.1.1 h2.symm).trans (Equiv.apply_symm_apply _ _)
  rw [@IsTotallyTwoClosed.twoClosure_eq_range H Ω _ hH _ actH hfaithH] at hy_two
  rw [@IsTotallyTwoClosed.twoClosure_eq_range K Ω _ hK _ actK hfaithK] at hz_two
  obtain ⟨h₀, hh₀⟩ := hy_two
  obtain ⟨k₀, hk₀⟩ := hz_two
  have hyω : ∀ ω' : Ω, y.1.1 ω' = (h₀, (1 : K)) • ω' :=
    fun ω' ↦ (DFunLike.congr_fun hh₀ ω').symm
  have hzω : ∀ ω' : Ω, z.1.1 ω' = ((1 : H), k₀) • ω' :=
    fun ω' ↦ (DFunLike.congr_fun hk₀ ω').symm
  refine ⟨(h₀, k₀), Equiv.ext fun ω ↦ ?_⟩
  change (h₀, k₀) • ω = x ω
  rw [hx_eq, Equiv.Perm.mul_apply, hzω, hyω, ← mul_smul, Prod.mk_mul_mk, mul_one, one_mul]

/-- Internal direct product formulation: if $G$ is a finite nilpotent group decomposed internally
by normal totally $2$-closed subgroups $H, K \trianglelefteq G$ with $H \cap K = \bot$,
$H \sqcup K = \top$, and $\gcd(|H|, |K|) = 1$, then $G$ is totally $2$-closed. -/
theorem isTotallyTwoClosed_of_internal_prod_coprime {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {H K : Subgroup G} [H.Normal] [K.Normal] (hinf : H ⊓ K = ⊥)
    (hsup : H ⊔ K = ⊤) (hcop : Nat.Coprime (Nat.card H) (Nat.card K))
    (hH : IsTotallyTwoClosed H) (hK : IsTotallyTwoClosed K) :
    IsTotallyTwoClosed G :=
  (MulEquiv.isTotallyTwoClosed_iff (mulEquivOfNormalInfBotSupEqTop hinf hsup)).mp
    (isTotallyTwoClosed_prod_of_coprime hcop hH hK)

/-! ### Converse, full classification, and nilpotent centralizer specialization -/

private theorem isTotallyTwoClosed_zmod_pos :
    ∀ n : ℕ, 0 < n → IsTotallyTwoClosed (Multiplicative (ZMod n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases le_or_gt n 1 with hn1 | hn_gt1
    · have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      exact isTotallyTwoClosed_of_subsingleton
    · let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn_gt1.ne'
      have : Fact p.Prime := ⟨hp⟩
      let v : ℕ := n.factorization p
      have hv_pos : 1 ≤ v :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using n.minFac_dvd)
      have hpv_dvd : p ^ v ∣ n := Nat.ordProj_dvd n p
      let m : ℕ := n / p ^ v
      have hnm : p ^ v * m = n := Nat.mul_div_cancel' hpv_dvd
      have hm_pos : 0 < m := by by_contra! hm0; simp [Nat.le_zero.mp hm0] at hnm; omega
      have hpv_gt1 : 1 < p ^ v := one_lt_pow₀ hp.one_lt (by omega)
      have hm_lt : m < n := by nlinarith
      have hcop : Nat.Coprime (p ^ v) m := (Nat.coprime_ordCompl hp (by omega)).pow_left v
      have : NeZero (p ^ v) := ⟨pow_ne_zero v hp.ne_zero⟩
      have : NeZero m := ⟨hm_pos.ne'⟩
      have hcard_pv : Nat.card (Multiplicative (ZMod (p ^ v))) = p ^ v := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have hcard_m : Nat.card (Multiplicative (ZMod m)) = m := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      have hprod_closed :
          IsTotallyTwoClosed (Multiplicative (ZMod (p ^ v)) × Multiplicative (ZMod m)) :=
        isTotallyTwoClosed_prod_of_coprime (by rwa [hcard_pv, hcard_m])
          (isTotallyTwoClosed_zmod_prime_pow p v) (ih m hm_lt hm_pos)
      have hprod_cyc : IsCyclic (Multiplicative (ZMod (p ^ v)) × Multiplicative (ZMod m)) :=
        Group.isCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, by rwa [hcard_pv, hcard_m]⟩
      have hprod_card :
          Nat.card (Multiplicative (ZMod (p ^ v)) × Multiplicative (ZMod m)) = n := by
        rw [Nat.card_prod, hcard_pv, hcard_m, hnm]
      let e : Multiplicative (ZMod n) ≃*
          Multiplicative (ZMod (p ^ v)) × Multiplicative (ZMod m) :=
        hprod_card ▸ zmodCyclicMulEquiv hprod_cyc
      exact (MulEquiv.isTotallyTwoClosed_iff e).mpr hprod_closed

/-- Every finite cyclic group is totally $2$-closed. -/
theorem isTotallyTwoClosed_of_isCyclic {G : Type*} [Group G] [Finite G] [hcyc : IsCyclic G] :
    IsTotallyTwoClosed G :=
  (MulEquiv.isTotallyTwoClosed_iff (zmodCyclicMulEquiv hcyc)).mp
    (isTotallyTwoClosed_zmod_pos (Nat.card G) Nat.card_pos)

/-- Every finite group that is either cyclic or isomorphic to the direct product
$Q_{2^k} \times C_m$ of a generalized quaternion group ($k \ge 1$) with a cyclic group of odd
order $m$ is totally $2$-closed. -/
theorem isTotallyTwoClosed_of_isCyclic_or_prod_quaternion_odd {G : Type*} [Group G] [Finite G]
    (h : IsCyclic G ∨
      ∃ k m : ℕ, 1 ≤ k ∧ Odd m ∧
        Nonempty (G ≃* QuaternionGroup (2 ^ k) × Multiplicative (ZMod m))) :
    IsTotallyTwoClosed G := by
  rcases h with hcyc | ⟨k, m, -, hOdd, ⟨e⟩⟩
  · exact @isTotallyTwoClosed_of_isCyclic G _ _ hcyc
  · have hm_pos : 0 < m := hOdd.pos
    have : NeZero m := ⟨hm_pos.ne'⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    have : Group.IsNilpotent (QuaternionGroup (2 ^ k)) :=
      (QuaternionGroup.isNilpotent_iff (2 ^ k)).mpr ⟨k, rfl⟩
    have hcardQ : Nat.card (QuaternionGroup (2 ^ k)) = 2 ^ (k + 2) :=
      QuaternionGroup.nat_card_two_pow k
    have hcardZ : Nat.card (Multiplicative (ZMod m)) = m := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hcop : Nat.Coprime (Nat.card (QuaternionGroup (2 ^ k)))
        (Nat.card (Multiplicative (ZMod m))) := by
      rw [hcardQ, hcardZ]
      exact hOdd.coprime_two_left.pow_left (k + 2)
    have hprod : IsTotallyTwoClosed (QuaternionGroup (2 ^ k) × Multiplicative (ZMod m)) :=
      isTotallyTwoClosed_prod_of_coprime hcop (isTotallyTwoClosed_quaternionGroup_two_pow k)
        isTotallyTwoClosed_of_isCyclic
    exact (MulEquiv.isTotallyTwoClosed_iff e).mpr hprod

/-- **Classification of finite nilpotent totally $2$-closed groups**: a finite nilpotent group $G$
is totally $2$-closed if and only if $G$ is cyclic or $G \simeq_* Q_{2^k} \times C_m$ for some
$k \ge 1$ and some odd integer $m$. -/
theorem isNilpotent_isTotallyTwoClosed_iff {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] :
    IsTotallyTwoClosed G ↔
      IsCyclic G ∨
        ∃ k m : ℕ, 1 ≤ k ∧ Odd m ∧
          Nonempty (G ≃* QuaternionGroup (2 ^ k) × Multiplicative (ZMod m)) :=
  ⟨isCyclic_or_prod_quaternion_odd_of_isNilpotent,
    isTotallyTwoClosed_of_isCyclic_or_prod_quaternion_odd⟩

/-- In any finite nilpotent totally $2$-closed group $G$, the Fitting subgroup $F(G)$ is
unconditionally totally $2$-closed. -/
theorem isTotallyTwoClosed_fittingSubgroup_of_isNilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hG : IsTotallyTwoClosed G) :
    IsTotallyTwoClosed (Subgroup.fittingSubgroup G) := by
  have htop : Subgroup.fittingSubgroup G = ⊤ := Subgroup.fittingSubgroup_eq_top_iff.mpr ‹_›
  exact (MulEquiv.isTotallyTwoClosed_iff
    ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv)).mpr hG

private theorem centralizer_subset_quaternion_eq_top_or_isCyclic {k : ℕ} (hk : 1 ≤ k)
    (S : Set (QuaternionGroup (2 ^ k))) :
    Subgroup.centralizer S = ⊤ ∨ IsCyclic (Subgroup.centralizer S) := by
  let n : ℕ := 2 ^ k
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  have hn0 : n ≠ 0 := by omega
  by_cases hxa : ∃ j : ZMod (2 * n), QuaternionGroup.xa j ∈ S
  · right
    obtain ⟨j, hjS⟩ := hxa
    have hle : Subgroup.centralizer S ≤ Subgroup.zpowers (QuaternionGroup.xa j) := by
      intro g hg
      have hcomm : QuaternionGroup.xa j * g = g * QuaternionGroup.xa j :=
        Subgroup.mem_centralizer_iff.mp hg (QuaternionGroup.xa j) hjS
      rcases g with i | l
      · rw [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa] at hcomm
        have hii : i + i = 0 := by
          have h := QuaternionGroup.xa.inj hcomm
          calc
            i + i = (j + i) - (j - i) := by ring
            _ = 0 := sub_eq_zero.mpr h
        have hsq : (QuaternionGroup.a i : QuaternionGroup n) ^ 2 = 1 := by
          rw [sq, QuaternionGroup.a_mul_a, hii, QuaternionGroup.a_zero]
        by_cases ha1 : (QuaternionGroup.a i : QuaternionGroup n) = 1
        · rw [ha1]; exact one_mem _
        · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have hord : orderOf (QuaternionGroup.a i : QuaternionGroup n) = 2 :=
            orderOf_eq_prime hsq ha1
          rw [(QuaternionGroup.orderOf_eq_two_iff hn0).mp hord]
          exact Subgroup.mem_zpowers_iff.mpr ⟨2, QuaternionGroup.xa_sq j⟩
      · rw [QuaternionGroup.xa_mul_xa, QuaternionGroup.xa_mul_xa] at hcomm
        have hlj : (l - j) + (l - j) = 0 := by
          have h := QuaternionGroup.a.inj hcomm
          calc
            (l - j) + (l - j) = ((n : ZMod (2 * n)) + l - j) - ((n : ZMod (2 * n)) + j - l) := by
              ring
            _ = 0 := sub_eq_zero.mpr h
        have hsq : (QuaternionGroup.a (l - j) : QuaternionGroup n) ^ 2 = 1 := by
          rw [sq, QuaternionGroup.a_mul_a, hlj, QuaternionGroup.a_zero]
        by_cases ha1 : (QuaternionGroup.a (l - j) : QuaternionGroup n) = 1
        · have hlj0 : l - j = 0 := QuaternionGroup.a.inj (ha1.trans QuaternionGroup.a_zero.symm)
          rw [sub_eq_zero.mp hlj0]
          exact Subgroup.mem_zpowers _
        · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have hord : orderOf (QuaternionGroup.a (l - j) : QuaternionGroup n) = 2 :=
            orderOf_eq_prime hsq ha1
          have han : (QuaternionGroup.a (l - j) : QuaternionGroup n) = QuaternionGroup.a n :=
            (QuaternionGroup.orderOf_eq_two_iff hn0).mp hord
          have hl_eq : QuaternionGroup.xa l =
              QuaternionGroup.xa j * (QuaternionGroup.a (l - j) : QuaternionGroup n) := by
            rw [QuaternionGroup.xa_mul_a, add_sub_cancel]
          rw [hl_eq, han, ← QuaternionGroup.xa_sq j]
          exact Subgroup.mem_zpowers_iff.mpr
            ⟨3, by rw [show (3 : ℤ) = 1 + 2 by rfl, zpow_add]; simp⟩
    exact Subgroup.isCyclic_of_le hle
  · push Not at hxa
    by_cases hcent : S ⊆ (Subgroup.center (QuaternionGroup n) : Set (QuaternionGroup n))
    · left
      rw [eq_top_iff]
      intro g _
      exact Subgroup.mem_centralizer_iff.mpr fun s hs ↦
        (Subgroup.mem_center_iff.mp (hcent hs) g).symm
    · right
      obtain ⟨s, hsS, hs_not_cent⟩ := Set.not_subset.mp hcent
      have hs_rot : ∃ i : ZMod (2 * n), s = QuaternionGroup.a i := by
        rcases s with i | j
        · exact ⟨i, rfl⟩
        · exact (hxa j hsS).elim
      obtain ⟨i, rfl⟩ := hs_rot
      have hii_ne : i + i ≠ 0 := by
        intro hii
        have hsq : (QuaternionGroup.a i : QuaternionGroup n) ^ 2 = 1 := by
          rw [sq, QuaternionGroup.a_mul_a, hii, QuaternionGroup.a_zero]
        have hmem_cent : (QuaternionGroup.a i : QuaternionGroup n) ∈
            Subgroup.center (QuaternionGroup n) := by
          rw [QuaternionGroup.center_eq_zpowers_a hn2]
          by_cases ha1 : (QuaternionGroup.a i : QuaternionGroup n) = 1
          · rw [ha1]; exact one_mem _
          · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
            rw [(QuaternionGroup.orderOf_eq_two_iff hn0).mp (orderOf_eq_prime hsq ha1)]
            exact Subgroup.mem_zpowers _
        exact hs_not_cent hmem_cent
      have hle : Subgroup.centralizer S ≤ TauCeti.quaternionRotations n := by
        intro g hg
        have hcomm : QuaternionGroup.a i * g = g * QuaternionGroup.a i :=
          Subgroup.mem_centralizer_iff.mp hg (QuaternionGroup.a i) hsS
        rcases g with l | l
        · exact TauCeti.a_mem_quaternionRotations l
        · rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] at hcomm
          have h := QuaternionGroup.xa.inj hcomm
          exfalso
          exact hii_ne (by calc
            i + i = (l + i) - (l - i) := by ring
            _ = 0 := sub_eq_zero.mpr h.symm)
      exact Subgroup.isCyclic_of_le hle

/-- In any finite nilpotent totally $2$-closed group $G$, the centralizer $C_G(N)$ of every
subgroup $N \le G$ is unconditionally totally $2$-closed. -/
theorem isTotallyTwoClosed_centralizer_of_isNilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] (hG : IsTotallyTwoClosed G) (N : Subgroup G) :
    IsTotallyTwoClosed (Subgroup.centralizer (N : Set G)) := by
  rcases isCyclic_or_prod_quaternion_odd_of_isNilpotent hG with hcyc | ⟨k, m, hk, hOdd, ⟨e⟩⟩
  · have : IsCyclic (Subgroup.centralizer (N : Set G)) :=
      @Subgroup.isCyclic G _ hcyc _
    exact isTotallyTwoClosed_of_isCyclic
  · let Q := QuaternionGroup (2 ^ k)
    let Z := Multiplicative (ZMod m)
    have hm_pos : 0 < m := hOdd.pos
    have : NeZero m := ⟨hm_pos.ne'⟩
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    let S₁ : Set Q := Prod.fst '' ((N.map e.toMonoidHom : Subgroup (Q × Z)) : Set (Q × Z))
    let C₁ : Subgroup Q := Subgroup.centralizer S₁
    have htoCent : ∀ x : Subgroup.centralizer (N : Set G), (e x.1).1 ∈ C₁ := fun x ↦
      Subgroup.mem_centralizer_iff.mpr <| by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨n, hn, hpn⟩ := hp
        have hpn' : e n = p := hpn
        rw [← hpn']
        have hnx : e (n * x.1) = e (x.1 * n) :=
          congrArg e (Subgroup.mem_centralizer_iff.mp x.2 n hn)
        rw [map_mul, map_mul] at hnx
        exact congrArg Prod.fst hnx
    have hinvCent : ∀ p : C₁ × Z, e.symm (p.1.1, p.2) ∈ Subgroup.centralizer (N : Set G) :=
      fun p ↦ Subgroup.mem_centralizer_iff.mpr fun n hn ↦ e.injective <| by
        rw [map_mul, map_mul, e.apply_symm_apply]
        have hmem : (e n).1 ∈ S₁ := ⟨e n, ⟨n, hn, rfl⟩, rfl⟩
        have h1 : (e n).1 * p.1.1 = p.1.1 * (e n).1 :=
          Subgroup.mem_centralizer_iff.mp p.1.2 (e n).1 hmem
        exact Prod.ext h1 (mul_comm (e n).2 p.2)
    let eCent : Subgroup.centralizer (N : Set G) ≃* C₁ × Z :=
      { toFun := fun x ↦ (⟨(e x.1).1, htoCent x⟩, (e x.1).2)
        invFun := fun p ↦ ⟨e.symm (p.1.1, p.2), hinvCent p⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun ⟨⟨q, _⟩, z⟩ ↦ by
          have hqz : e (e.symm (q, z)) = (q, z) := e.apply_symm_apply (q, z)
          exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Q × Z → Q) hqz))
            (congrArg (Prod.snd : Q × Z → Z) hqz)
        map_mul' := fun x y ↦ by
          have hmul : e (x.1 * y.1) = e x.1 * e y.1 := e.map_mul x.1 y.1
          exact Prod.ext (Subtype.ext (congrArg (Prod.fst : Q × Z → Q) hmul))
            (congrArg (Prod.snd : Q × Z → Z) hmul) }
    rcases centralizer_subset_quaternion_eq_top_or_isCyclic hk S₁ with htop | hcyc₁
    · let eTop : C₁ × Z ≃* Q × Z :=
        ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv).prodCongr (MulEquiv.refl Z)
      exact isTotallyTwoClosed_of_isCyclic_or_prod_quaternion_odd
        (Or.inr ⟨k, m, hk, hOdd, ⟨eCent.trans eTop⟩⟩)
    · have hdvd : Nat.card C₁ ∣ 2 ^ (k + 2) :=
        QuaternionGroup.nat_card_two_pow k ▸ Subgroup.card_subgroup_dvd_card C₁
      have hcop_pow : Nat.Coprime (2 ^ (k + 2)) m := hOdd.coprime_two_left.pow_left (k + 2)
      have hcop₁ : Nat.Coprime (Nat.card C₁) (Nat.card Z) := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        exact hcop_pow.coprime_dvd_left hdvd
      have hcyc_prod : IsCyclic (C₁ × Z) :=
        Group.isCyclic_prod_iff.mpr ⟨hcyc₁, inferInstance, hcop₁⟩
      have hcyc_cent : IsCyclic (Subgroup.centralizer (N : Set G)) :=
        isCyclic_of_surjective eCent.symm eCent.symm.surjective
      exact isTotallyTwoClosed_of_isCyclic

/-! ### Finite solvable totally $2$-closed groups and centralizer descent counterexample -/

/-- Every finite solvable totally $2$-closed group is nilpotent. -/
theorem isNilpotent_of_isSolvable_of_isTotallyTwoClosed {G : Type u} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : IsTotallyTwoClosed G) : Group.IsNilpotent G := by
  suffices h : ∀ (n : ℕ) (M : Type u) [Group M] [Finite M] [Group.IsSolvable M],
      Nat.card M = n → IsTotallyTwoClosed M → Group.IsNilpotent M from
    h (Nat.card G) G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ hn hTM
    rcases le_or_gt n 1 with hn1 | hn_gt1
    · have h1 : Nat.card M = 1 := by have := Nat.card_pos (α := M); omega
      have : Subsingleton M := (Nat.card_eq_one_iff_unique.mp h1).1
      infer_instance
    · let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn_gt1.ne'
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨P, hP⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := M) {p}
      obtain ⟨K, hK⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := M) ({p}ᶜ : Set ℕ)
      obtain ⟨S, hSP⟩ := Subgroup.isHallPiSubgroup_singleton_iff.mp hP
      have hP_pgroup : IsPGroup p P := hSP ▸ S.isPGroup
      have : Group.IsNilpotent P := hP_pgroup.isNilpotent
      by_cases hP_top : P = ⊤
      · let e : P ≃* M := (MulEquiv.subgroupCongr hP_top).trans Subgroup.topEquiv
        exact (Group.isNilpotent_congr e).mp inferInstance
      · have hP_lt : P < ⊤ := lt_top_iff_ne_top.mpr hP_top
        have hp_dvd_M : p ∣ Nat.card M := hn.symm ▸ n.minFac_dvd
        have hK_lt : K < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro hK_top
          have hcardK : Nat.card K = Nat.card M :=
            Nat.card_congr ((MulEquiv.subgroupCongr hK_top).trans Subgroup.topEquiv).toEquiv
          exact (Set.mem_compl_iff _ _).mp
            ((isPiGroup_iff_prime_dvd_card.mp hK.isPiGroup) p hp (hcardK.symm ▸ hp_dvd_M))
            (Set.mem_singleton p)
        have hcop_PK : Nat.Coprime (Nat.card P) (Nat.card K) := by
          by_contra hncop
          obtain ⟨q, hq, hdP, hdK⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
          have hqp : q = p := Set.mem_singleton_iff.mp
            ((isPiGroup_iff_prime_dvd_card.mp hP.isPiGroup) q hq hdP)
          exact (Set.mem_compl_iff _ _).mp
            ((isPiGroup_iff_prime_dvd_card.mp hK.isPiGroup) q hq hdK)
            (Set.mem_singleton_iff.mpr hqp)
        have hmul_card : Nat.card P * Nat.card K = Nat.card M := by
          classical
          rw [hP.natCard_eq_prod, hK.natCard_eq_prod]
          have hpart : (Nat.card M).primeFactors.filter (· ∈ ({p} : Set ℕ)) ∪
              (Nat.card M).primeFactors.filter (· ∈ ({p}ᶜ : Set ℕ)) =
              (Nat.card M).primeFactors := by
            ext q
            simp only [Finset.mem_union, Finset.mem_filter, Set.mem_singleton_iff,
              Set.mem_compl_iff]
            tauto
          have hdisj : Disjoint ((Nat.card M).primeFactors.filter (· ∈ ({p} : Set ℕ)))
              ((Nat.card M).primeFactors.filter (· ∈ ({p}ᶜ : Set ℕ))) :=
            Finset.disjoint_left.mpr fun q h₁ h₂ ↦
              (Set.mem_compl_iff _ _).mp (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
          rw [← Finset.prod_union hdisj, hpart]
          exact (Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne').symm
        have hInf : P ⊓ K = ⊥ :=
          Subgroup.card_eq_one.mp
            (Nat.eq_one_of_dvd_coprimes hcop_PK (Subgroup.card_dvd_of_le inf_le_left)
              (Subgroup.card_dvd_of_le inf_le_right))
        have hPK_univ : (P : Set M) * (K : Set M) = Set.univ := by
          cases nonempty_fintype M
          cases nonempty_fintype P
          cases nonempty_fintype K
          let f : P × K → M := fun q ↦ q.1.1 * q.2.1
          have hf_inj : Function.Injective f := by
            rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
            change a₁.1 * b₁.1 = a₂.1 * b₂.1 at hab
            have hmem : a₂.1⁻¹ * a₁.1 ∈ P ⊓ K := by
              refine ⟨P.mul_mem (P.inv_mem a₂.2) a₁.2, ?_⟩
              have heq : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
                calc
                  a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
                  _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [hab]
                  _ = b₂.1 * b₁.1⁻¹ := by group
              rw [heq]
              exact K.mul_mem b₂.2 (K.inv_mem b₁.2)
            rw [hInf, Subgroup.mem_bot] at hmem
            have ha : a₁.1 = a₂.1 := (inv_mul_eq_one.mp hmem).symm
            rw [ha] at hab
            have hb : b₁.1 = b₂.1 := mul_left_cancel hab
            exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
          have hcard_eq : Fintype.card (P × K) = Fintype.card M := by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hmul_card]
          have hf_surj : Function.Surjective f :=
            ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩).2
          ext x
          simp only [Set.mem_univ, iff_true]
          obtain ⟨⟨a, b⟩, rfl⟩ := hf_surj x
          exact Set.mem_mul.mpr ⟨a.1, a.2, b.1, b.2, rfl⟩
        obtain ⟨_, _, _, _, ⟨ePK⟩, _, hTK⟩ :=
          prod_of_mul_eq_univ_of_inf_eq_bot hTM hP_lt hK_lt hPK_univ hInf
        have hP_gt1 : 1 < Nat.card P := by
          have hSP_card : Nat.card S = Nat.card P :=
            Nat.card_congr (MulEquiv.subgroupCongr hSP).toEquiv
          have hp_dvd_S : p ∣ Nat.card S := by
            rw [S.card_eq_multiplicity]
            exact dvd_pow_self p (hp.factorization_pos_of_dvd Nat.card_pos.ne' hp_dvd_M).ne'
          exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd Nat.card_pos (hSP_card ▸ hp_dvd_S))
        have hK_lt_n : Nat.card K < n := by
          have hposK : 0 < Nat.card K := Nat.card_pos
          rw [← hn, ← hmul_card]
          nlinarith
        have : Group.IsNilpotent K := ih (Nat.card K) hK_lt_n K rfl hTK
        exact (Group.isNilpotent_congr ePK).mp inferInstance

/-- In any finite solvable totally $2$-closed group $G$, the Fitting subgroup $F(G)$ is
unconditionally totally $2$-closed. -/
theorem isTotallyTwoClosed_fittingSubgroup_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : IsTotallyTwoClosed G) :
    IsTotallyTwoClosed (Subgroup.fittingSubgroup G) := by
  have : Group.IsNilpotent G := isNilpotent_of_isSolvable_of_isTotallyTwoClosed hG
  exact isTotallyTwoClosed_fittingSubgroup_of_isNilpotent hG

/-- In any finite solvable totally $2$-closed group $G$, the centralizer $C_G(N)$ of every
subgroup $N \le G$ is unconditionally totally $2$-closed. -/
theorem isTotallyTwoClosed_centralizer_of_isSolvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : IsTotallyTwoClosed G) (N : Subgroup G) :
    IsTotallyTwoClosed (Subgroup.centralizer (N : Set G)) := by
  have : Group.IsNilpotent G := isNilpotent_of_isSolvable_of_isTotallyTwoClosed hG
  exact isTotallyTwoClosed_centralizer_of_isNilpotent hG N

/-- Counterexample to the unguarded wreath-descent step for centralizers of normal subgroups in
`CounterexampleGroup` ($G = C_2^3 \rtimes C_2$, $N \cong C_2^3$): $C_G(N) = N$ and on
$\Omega = \mathrm{QuotientWreathSet}\;N\;\Delta$ both $G^{(2),\Omega} = G$ and
$C_G(N)^{(2),\Omega} = C_G(N)$ hold, yet $C_G(N)$ is not totally $2$-closed. -/
theorem counterexample_corollary3_1_centralizer_descent :
    Subgroup.centralizer (counterexampleNormal : Set CounterexampleGroup) = counterexampleNormal ∧
      twoClosure CounterexampleGroup (QuotientWreathSet counterexampleNormal CounterexampleDelta) =
        (MulAction.toPermHom CounterexampleGroup
          (QuotientWreathSet counterexampleNormal CounterexampleDelta)).range ∧
      twoClosure (Subgroup.centralizer (counterexampleNormal : Set CounterexampleGroup))
          (QuotientWreathSet counterexampleNormal CounterexampleDelta) =
        (MulAction.toPermHom
          (Subgroup.centralizer (counterexampleNormal : Set CounterexampleGroup))
          (QuotientWreathSet counterexampleNormal CounterexampleDelta)).range ∧
      ¬ IsTotallyTwoClosed
          (Subgroup.centralizer (counterexampleNormal : Set CounterexampleGroup)) := by
  refine ⟨centralizer_counterexampleNormal_eq, counterexample_theoremA_unguarded.1, ?_, ?_⟩
  · rw [centralizer_counterexampleNormal_eq]
    exact counterexample_theoremA_unguarded.2.1
  · rw [centralizer_counterexampleNormal_eq]
    exact fun h ↦ counterexample_theoremA_unguarded.2.2 h.twoClosure_eq_range

/-! ### Intended-domain joint non-vacuity and sharpness witnesses -/

/-- Joint intended-domain non-vacuity witness on $Q_2 \times C_3$ of order $24$: it is a finite
nilpotent non-abelian (hence non-cyclic) coprime direct product that is totally $2$-closed and has
cyclic center. -/
theorem witness_quaternionTwo_prod_zmodThree :
    Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 3)) = 24 ∧
      Group.IsNilpotent (QuaternionGroup 2 × Multiplicative (ZMod 3)) ∧
      ¬ IsMulCommutative (QuaternionGroup 2 × Multiplicative (ZMod 3)) ∧
      ¬ IsCyclic (QuaternionGroup 2 × Multiplicative (ZMod 3)) ∧
      Nat.Coprime (Nat.card (QuaternionGroup 2)) (Nat.card (Multiplicative (ZMod 3))) ∧
      IsTotallyTwoClosed (QuaternionGroup 2 × Multiplicative (ZMod 3)) ∧
      IsCyclic (Subgroup.center (QuaternionGroup 2 × Multiplicative (ZMod 3))) := by
  have hcardQ : Nat.card (QuaternionGroup 2) = 8 := by
    rw [QuaternionGroup.nat_card]
  have hcardZ : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcard : Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 3)) = 24 := by
    rw [Nat.card_prod, hcardQ, hcardZ]
  have hnilQ : Group.IsNilpotent (QuaternionGroup 2) :=
    (QuaternionGroup.isNilpotent_iff 2).mpr ⟨1, rfl⟩
  have hnil : Group.IsNilpotent (QuaternionGroup 2 × Multiplicative (ZMod 3)) := inferInstance
  have hnotComm : ¬ IsMulCommutative (QuaternionGroup 2 × Multiplicative (ZMod 3)) := by
    intro hcomm
    have h := congrArg Prod.fst
      (hcomm.is_comm.comm
        ((QuaternionGroup.xa (0 : ZMod (2 * 2)), 1) :
          QuaternionGroup 2 × Multiplicative (ZMod 3))
        (QuaternionGroup.a 1, 1))
    change QuaternionGroup.xa (0 : ZMod (2 * 2)) * QuaternionGroup.a 1 =
      QuaternionGroup.a 1 * QuaternionGroup.xa 0 at h
    rw [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa] at h
    exact absurd (QuaternionGroup.xa.inj h) (by decide)
  have hnotCyc : ¬ IsCyclic (QuaternionGroup 2 × Multiplicative (ZMod 3)) :=
    fun hcyc ↦ hnotComm hcyc.isMulCommutative
  have hcop : Nat.Coprime (Nat.card (QuaternionGroup 2)) (Nat.card (Multiplicative (ZMod 3))) := by
    rw [hcardQ, hcardZ]; decide
  have hclosed : IsTotallyTwoClosed (QuaternionGroup 2 × Multiplicative (ZMod 3)) :=
    isTotallyTwoClosed_of_isCyclic_or_prod_quaternion_odd
      (Or.inr ⟨1, 3, le_rfl, ⟨1, rfl⟩, ⟨MulEquiv.refl _⟩⟩)
  exact ⟨hcard, hnil, hnotComm, hnotCyc, hcop, hclosed,
    isCyclic_center_of_isTotallyTwoClosed hclosed⟩

/-- The dihedral $2$-group $D_4$ (`DihedralGroup 4`) of order $8$ is not totally $2$-closed. -/
theorem not_isTotallyTwoClosed_dihedralFour : ¬ IsTotallyTwoClosed (DihedralGroup 4) :=
  not_isTotallyTwoClosed_dihedralGroup (by decide : 3 ≤ 4)

/-- Sharpness witness for the coprimality hypothesis $\gcd(|H|, |K|) = 1$ in coprime nilpotent
direct products and the oddness hypothesis in $Q_{2^k} \times C_m$: both `QuaternionGroup 2` and
`Multiplicative (ZMod 2)` are finite nilpotent totally $2$-closed groups, yet their direct product
$Q_2 \times C_2$ of order $16$ has non-cyclic Klein-four center and is therefore not totally
$2$-closed. -/
theorem not_isTotallyTwoClosed_quaternionTwo_prod_zmodTwo :
    ¬ IsTotallyTwoClosed (QuaternionGroup 2 × Multiplicative (ZMod 2)) := by
  intro hclosed
  let G := QuaternionGroup 2 × Multiplicative (ZMod 2)
  let Z := Subgroup.center G
  have hZcyc : IsCyclic Z := isCyclic_center_of_isTotallyTwoClosed hclosed
  have hexp2 : ∀ z : Z, z ^ 2 = 1 := by
    rintro ⟨⟨q, u⟩, hz⟩
    apply Subtype.ext
    have hq_cent : q ∈ Subgroup.center (QuaternionGroup 2) := by
      rw [Subgroup.mem_center_iff]
      intro x
      exact congrArg Prod.fst (Subgroup.mem_center_iff.mp hz (x, 1))
    rw [QuaternionGroup.center_eq_zpowers_a (le_rfl : 2 ≤ 2)] at hq_cent
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq_cent
    have hq2 : ((QuaternionGroup.a 2 : QuaternionGroup 2) ^ t) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm t, zpow_mul, zpow_natCast, sq,
        QuaternionGroup.a_mul_a]
      have ha0 : (QuaternionGroup.a (2 + 2) : QuaternionGroup 2) = 1 := by
        rw [show (2 + 2 : ZMod 4) = 0 by decide, QuaternionGroup.a_zero]
      rw [ha0, one_zpow]
    have hu2 : u ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_one, nsmul_eq_mul, Nat.cast_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    exact Prod.ext hq2 hu2
  obtain ⟨g₀, hg₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hZcyc
  have hcard_le2 : Nat.card Z ≤ 2 := by
    rw [← Subgroup.card_top (G := Z), ← hg₀, Nat.card_zpowers]
    exact Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one (hexp2 g₀))
  have ha2_cent : (QuaternionGroup.a 2 : QuaternionGroup 2) ∈
      Subgroup.center (QuaternionGroup 2) := by
    rw [QuaternionGroup.center_eq_zpowers_a (le_rfl : 2 ≤ 2)]
    exact Subgroup.mem_zpowers _
  let ι : Bool × Bool → Z := fun ⟨b₁, b₂⟩ ↦
    ⟨(if b₁ then QuaternionGroup.a 2 else 1, if b₂ then Multiplicative.ofAdd 1 else 1),
      Subgroup.mem_center_iff.mpr fun ⟨x, y⟩ ↦ Prod.ext
        (by
          change x * (if b₁ then QuaternionGroup.a 2 else 1) =
            (if b₁ then QuaternionGroup.a 2 else 1) * x
          cases b₁ with
          | false => simp
          | true => exact Subgroup.mem_center_iff.mp ha2_cent x)
        (mul_comm y _)⟩
  have hι_inj : Function.Injective ι := by
    rintro ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ h
    have h1 : (if b₁ then (QuaternionGroup.a 2 : QuaternionGroup 2) else 1) =
        (if c₁ then QuaternionGroup.a 2 else 1) := congrArg (fun z : Z ↦ z.1.1) h
    have h2 : (if b₂ then (Multiplicative.ofAdd (1 : ZMod 2)) else 1) =
        (if c₂ then Multiplicative.ofAdd 1 else 1) := congrArg (fun z : Z ↦ z.1.2) h
    have ha2_ne1 : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 := by
      rw [QuaternionGroup.one_def]; decide
    have hu_ne1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
      intro h0; exact absurd (Multiplicative.ofAdd.injective h0) (by decide)
    have hb₁ : b₁ = c₁ := by
      cases b₁ <;> cases c₁
      · rfl
      · exact absurd h1.symm ha2_ne1
      · exact absurd h1 ha2_ne1
      · rfl
    have hb₂ : b₂ = c₂ := by
      cases b₂ <;> cases c₂
      · rfl
      · exact absurd h2.symm hu_ne1
      · exact absurd h2 hu_ne1
      · rfl
    exact Prod.ext hb₁ hb₂
  have h4_le : 4 ≤ Nat.card Z := by
    have hle := Nat.card_le_card_of_injective ι hι_inj
    simpa using hle
  omega

end Papers.arxiv_2202_09765
