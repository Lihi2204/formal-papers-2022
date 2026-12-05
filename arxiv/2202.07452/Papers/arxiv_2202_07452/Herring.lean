module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Laskowski, Douglas S. Ulrich, "A
   proof of the Borel completeness of torsion free abelian groups", arXiv:2202.07452,
   https://arxiv.org/abs/2202.07452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2202_07452.Defs

/-!
# Proposition 3.3: Lifting Quotient Permutations on a Tagged $\mathbb{F}_2$-Vector Space

This module formalizes Proposition 3.3 (, `main.tex:348-462`) of Michael C.
Laskowski and Douglas S. Ulrich, *A proof of the Borel completeness of torsion free abelian groups*
(`arXiv:2202.07452v1`):

- **The class $K_0$ and its disjoint amalgamation (`main.tex:368-389`)**: Finite tagged
  $\mathbb{F}_2$-structures (`FinTaggedF2Structure`) on coordinate subspaces
  $V_I \le \mathbb{N} \to_0 \mathrm{ZMod}\; 2$ with distinguished basis
  $X^A = \{\mathrm{Finsupp.single}\; i\; 1 : i \in I_A\} = V_{I_A} \setminus \bigcup_n U_n^A$, and
  disjoint amalgamation (`K0_disjoint_amalgamation`).
- **The class $K$ and its strong disjoint amalgamation (`main.tex:403-416`)**: Expansions
  $A = (A_0, E^A) \in K$ (`FinTaggedF2EqStructure`) of $A_0 \in K_0$ by an equivalence relation
  $E^A$ on $X^{A_0}$, and strong disjoint amalgamation (`K_strong_disjoint_amalgamation`).
- **The $K$-limit (`herringGroup`, `herringSetoid`), Claim 1, Claim 2, and Proposition 3.3
  (`main.tex:418-462`)**: Construction of `herringGroup : TaggedAbelianGroup (ℕ →₀ ZMod 2)` with
  basis $X = \mathrm{herringGroup.complementUnion}$ (`herringBasis`), proof that $X / E$ is
  infinite (`herring_claim1_quotient_infinite`), back-and-forth proof that every
  $h \in \mathrm{Sym}(X / E)$ lifts to $\mathrm{Aut}(M)$ (`herring_claim2_liftsToAut`), and
  Proposition 3.3 (`proposition_3_3_herring`).
-/

public noncomputable section

namespace Papers.arxiv_2202_07452

open Function Set

/-! ### 1. Coordinate subspaces and canonical $\mathbb{F}_2$-basis -/

/-- The $i$-th canonical $\mathbb{F}_2$-basis vector $e_i = \mathrm{Finsupp.single}\; i\; 1$. -/
def basisVector (i : ℕ) : ℕ →₀ ZMod 2 := Finsupp.single i 1

@[simp]
theorem basisVector_ne_zero (i : ℕ) : basisVector i ≠ 0 :=
  Finsupp.single_ne_zero.mpr (by decide)

@[simp]
theorem support_basisVector (i : ℕ) : (basisVector i).support = {i} :=
  Finsupp.support_single i (by decide)

theorem basisVector_injective : Function.Injective basisVector := fun i j h ↦ by
  have hs : (basisVector i).support = (basisVector j).support := congrArg Finsupp.support h
  rwa [support_basisVector, support_basisVector, Finset.singleton_inj] at hs

/-- Extraction of the coordinate index $i$ from $e_i$:
$\mathrm{basisIndex}(v) = \sup(v.\mathrm{support})$. -/
def basisIndex (v : ℕ →₀ ZMod 2) : ℕ := v.support.sup id

@[simp]
theorem basisIndex_basisVector (i : ℕ) : basisIndex (basisVector i) = i := by simp [basisIndex]

/-- The distinguished basis $X_I = \{e_i : i \in I\}$ of the coordinate subspace $V_I$. -/
def coordBasisSet (I : Finset ℕ) : Set (ℕ →₀ ZMod 2) := basisVector '' (I : Set ℕ)

@[simp]
theorem mem_coordBasisSet_iff {I : Finset ℕ} {v : ℕ →₀ ZMod 2} :
    v ∈ coordBasisSet I ↔ ∃ i ∈ I, basisVector i = v := by simp [coordBasisSet]

theorem basisVector_mem_coordBasisSet_iff {I : Finset ℕ} {i : ℕ} :
    basisVector i ∈ coordBasisSet I ↔ i ∈ I := by
  simp [coordBasisSet, basisVector_injective.eq_iff]

theorem zero_notMem_coordBasisSet (I : Finset ℕ) : (0 : ℕ →₀ ZMod 2) ∉ coordBasisSet I := by
  rintro ⟨i, _, hi⟩; exact basisVector_ne_zero i hi

theorem coordBasisSet_mono {I J : Finset ℕ} (hIJ : I ⊆ J) :
    coordBasisSet I ⊆ coordBasisSet J := by
  rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hIJ hi, rfl⟩

private theorem zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c <;> [contradiction; rfl]

private theorem zmod2_add_self (c : ZMod 2) : c + c = 0 := by fin_cases c <;> rfl

private theorem zmod2_neg_eq_self (c : ZMod 2) : -c = c := by fin_cases c <;> rfl

private theorem f2_add_self (v : ℕ →₀ ZMod 2) : v + v = 0 := by ext i; exact zmod2_add_self (v i)

private theorem f2_neg_eq_self (v : ℕ →₀ ZMod 2) : -v = v := by ext i; exact zmod2_neg_eq_self (v i)

theorem eq_sum_support_basisVector (v : ℕ →₀ ZMod 2) : v.support.sum basisVector = v := by
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hi)]; rfl

/-- The finite set of all vectors in $\mathbb{N} \to_0 \mathrm{ZMod}\; 2$ supported in $I$. -/
def coordFinset (I : Finset ℕ) : Finset (ℕ →₀ ZMod 2) :=
  I.powerset.image (fun S ↦ S.sum basisVector)

@[simp]
theorem support_sum_basisVector (S : Finset ℕ) : (S.sum basisVector).support = S := by
  classical
  ext i; rw [Finsupp.mem_support_iff]
  have happly : (S.sum basisVector) i = ∑ j ∈ S, basisVector j i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  rw [happly]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single i]
    · simp [basisVector, hi]
    · intro j _ hji; simp [basisVector, Finsupp.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact (h hi).elim
  · rw [Finset.sum_eq_zero]
    · simp [hi]
    · intro j hj
      have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [basisVector, Finsupp.single_eq_of_ne (Ne.symm hne)]

@[simp]
theorem mem_coordFinset_iff {I : Finset ℕ} {v : ℕ →₀ ZMod 2} :
    v ∈ coordFinset I ↔ v.support ⊆ I := by
  rw [coordFinset, Finset.mem_image]
  refine ⟨?_, fun hv ↦ ⟨v.support, Finset.mem_powerset.mpr hv, eq_sum_support_basisVector v⟩⟩
  rintro ⟨S, hS, rfl⟩; rw [support_sum_basisVector]; exact Finset.mem_powerset.mp hS

/-- The coordinate subgroup $V_I = \{v : v.\mathrm{support} \subseteq I\}$. -/
def coordSubgroup (I : Finset ℕ) : AddSubgroup (ℕ →₀ ZMod 2) where
  carrier := {v | v.support ⊆ I}
  zero_mem' := by simp
  add_mem' {u v} hu hv := Finsupp.support_add.trans (Finset.union_subset hu hv)
  neg_mem' {v} hv := by change (-v).support ⊆ I; rwa [Finsupp.support_neg]

@[simp]
theorem mem_coordSubgroup_iff {I : Finset ℕ} {v : ℕ →₀ ZMod 2} :
    v ∈ coordSubgroup I ↔ v.support ⊆ I := by rfl

/-- The $1$-dimensional subgroup $\{0, a\} \le \mathbb{N} \to_0 \mathrm{ZMod}\; 2$. -/
def spanSingletonSubgroup (a : ℕ →₀ ZMod 2) : AddSubgroup (ℕ →₀ ZMod 2) where
  carrier := {v | v = 0 ∨ v = a}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro u v (hu | hu) (hv | hv)
    · rw [hu, hv, add_zero]; exact Or.inl rfl
    · rw [hu, hv, zero_add]; exact Or.inr rfl
    · rw [hu, hv, add_zero]; exact Or.inr rfl
    · rw [hu, hv, f2_add_self]; exact Or.inl rfl
  neg_mem' := by intro v hv; rwa [f2_neg_eq_self]

@[simp]
theorem mem_spanSingletonSubgroup_iff {a v : ℕ →₀ ZMod 2} :
    v ∈ spanSingletonSubgroup a ↔ v = 0 ∨ v = a := by rfl

theorem domCongr_basisVector (e : Equiv.Perm ℕ) (i : ℕ) :
    Finsupp.domCongr e (basisVector i) = basisVector (e i) := by simp [basisVector]

theorem domCongr_symm_apply (e : Equiv.Perm ℕ) (v : ℕ →₀ ZMod 2) :
    Finsupp.domCongr e.symm (Finsupp.domCongr e v) = v := by ext i; simp

theorem domCongr_apply_symm (e : Equiv.Perm ℕ) (v : ℕ →₀ ZMod 2) :
    Finsupp.domCongr e (Finsupp.domCongr e.symm v) = v := by ext i; simp

theorem support_domCongr (e : Equiv.Perm ℕ) (v : ℕ →₀ ZMod 2) :
    (Finsupp.domCongr e v).support = v.support.map e.toEmbedding := by
  ext j
  simp only [Finsupp.mem_support_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    Finsupp.domCongr_apply]
  refine ⟨fun h ↦ ⟨e.symm j, h, e.apply_symm_apply j⟩, ?_⟩
  rintro ⟨i, hi, rfl⟩; simpa using hi

theorem domCongr_eq_of_eqOn {e₁ e₂ : Equiv.Perm ℕ} {v : ℕ →₀ ZMod 2}
    (h : ∀ i ∈ v.support, e₁ i = e₂ i) :
    Finsupp.domCongr e₁ v = Finsupp.domCongr e₂ v := by
  conv_lhs => rw [← eq_sum_support_basisVector v]
  conv_rhs => rw [← eq_sum_support_basisVector v]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [domCongr_basisVector, domCongr_basisVector, h i hi]

/-! ### 2. The class $K_0$ (`FinTaggedF2Structure`) and its disjoint amalgamation -/

/-- **Class $K_0$ (`main.tex:368-377`)**: A finite $L_X$-structure $A \in K_0$ on $V_{I_A}$ with
basis $X^A = \{e_i : i \in I_A\} = V_{I_A} \setminus \bigcup_{n \in \mathbb{N}} U_n^A$. -/
structure FinTaggedF2Structure where
  /-- Finite coordinate set $I_A \subset \mathbb{N}$ indexing $X^A = \{e_i : i \in I_A\}$. -/
  coords : Finset ℕ
  /-- Distinguished subgroups $U_n^A \le V_{I_A}$ ($n \in \mathbb{N}$). -/
  subgroups : ℕ → AddSubgroup (ℕ →₀ ZMod 2)
  /-- Finite set of active predicate indices outside which $U_n^A = \{0\}$. -/
  activeIndices : Finset ℕ
  /-- Every $U_n^A$ is contained in $V_{I_A}$. -/
  subgroups_support_subset : ∀ (n : ℕ) ⦃v : ℕ →₀ ZMod 2⦄, v ∈ subgroups n → v.support ⊆ coords
  /-- Outside `activeIndices`, $U_n^A = \bot$. -/
  subgroups_eq_bot_of_notMem : ∀ n : ℕ, n ∉ activeIndices → subgroups n = ⊥
  /-- $X^A = V_{I_A} \setminus \bigcup_{n \in \mathbb{N}} U_n^A$. -/
  mem_coordBasisSet_iff :
    ∀ ⦃v : ℕ →₀ ZMod 2⦄, v.support ⊆ coords → (v ∈ coordBasisSet coords ↔ ∀ n : ℕ, v ∉ subgroups n)

namespace FinTaggedF2Structure

/-- The $L_X$-substructure relation $A \subseteq B$ on $K_0$ (`main.tex:378`). -/
def IsSubstructure (A B : FinTaggedF2Structure) : Prop :=
  A.coords ⊆ B.coords ∧
    ∀ (n : ℕ) ⦃v : ℕ →₀ ZMod 2⦄, v.support ⊆ A.coords → (v ∈ B.subgroups n ↔ v ∈ A.subgroups n)

@[simp]
theorem isSubstructure_iff {A B : FinTaggedF2Structure} :
    A.IsSubstructure B ↔
      A.coords ⊆ B.coords ∧
        ∀ (n : ℕ) ⦃v : ℕ →₀ ZMod 2⦄, v.support ⊆ A.coords →
          (v ∈ B.subgroups n ↔ v ∈ A.subgroups n) := by rfl

theorem isSubstructure_refl (A : FinTaggedF2Structure) : A.IsSubstructure A :=
  ⟨Finset.Subset.refl _, fun _ _ _ ↦ Iff.rfl⟩

theorem isSubstructure_trans {A B C : FinTaggedF2Structure}
    (hAB : A.IsSubstructure B) (hBC : B.IsSubstructure C) : A.IsSubstructure C :=
  ⟨hAB.1.trans hBC.1, fun n _ hv ↦ (hBC.2 n (hv.trans hAB.1)).trans (hAB.2 n hv)⟩

/-- Restriction $A|_J \in K_0$ of $A \in K_0$ to $J \subseteq I_A$. -/
def restrict (A : FinTaggedF2Structure) (J : Finset ℕ) (hJ : J ⊆ A.coords) :
    FinTaggedF2Structure where
  coords := J
  subgroups n := A.subgroups n ⊓ coordSubgroup J
  activeIndices := A.activeIndices
  subgroups_support_subset _ _ hv := hv.2
  subgroups_eq_bot_of_notMem n hn := by rw [A.subgroups_eq_bot_of_notMem n hn, bot_inf_eq]
  mem_coordBasisSet_iff {v} hv := by
    have hbasis : v ∈ coordBasisSet J ↔ v ∈ coordBasisSet A.coords := by
      refine ⟨fun h ↦ coordBasisSet_mono hJ h, fun h ↦ ?_⟩
      rcases Papers.arxiv_2202_07452.mem_coordBasisSet_iff.mp h with ⟨i, _, rfl⟩
      rw [support_basisVector, Finset.singleton_subset_iff] at hv
      exact Papers.arxiv_2202_07452.mem_coordBasisSet_iff.mpr ⟨i, hv, rfl⟩
    rw [hbasis, A.mem_coordBasisSet_iff (hv.trans hJ)]
    refine forall_congr' fun n ↦ not_congr ?_
    rw [AddSubgroup.mem_inf, mem_coordSubgroup_iff]; exact ⟨fun h ↦ ⟨h, hv⟩, fun h ↦ h.1⟩

theorem restrict_isSubstructure (A : FinTaggedF2Structure) (J : Finset ℕ) (hJ : J ⊆ A.coords) :
    (A.restrict J hJ).IsSubstructure A := by
  refine ⟨hJ, fun n v hv ↦ ?_⟩
  change v ∈ A.subgroups n ↔ v ∈ A.subgroups n ⊓ coordSubgroup J
  rw [AddSubgroup.mem_inf, mem_coordSubgroup_iff]; exact ⟨fun h ↦ ⟨h, hv⟩, fun h ↦ h.1⟩

/-- Relabeling $e(A) \in K_0$ of $A \in K_0$ along $e \in \mathrm{Sym}(\mathbb{N})$. -/
def relabel (A : FinTaggedF2Structure) (e : Equiv.Perm ℕ) : FinTaggedF2Structure where
  coords := A.coords.map e.toEmbedding
  subgroups n := (A.subgroups n).comap (Finsupp.domCongr e.symm).toAddMonoidHom
  activeIndices := A.activeIndices
  subgroups_support_subset n v hv := by
    have hsupp : (Finsupp.domCongr e.symm v).support ⊆ A.coords := A.subgroups_support_subset n hv
    rw [support_domCongr] at hsupp
    intro j hj; rw [Finset.mem_map]
    exact ⟨e.symm j, hsupp (Finset.mem_map_of_mem _ hj), e.apply_symm_apply j⟩
  subgroups_eq_bot_of_notMem n hn := by
    ext v
    rw [AddSubgroup.mem_comap, A.subgroups_eq_bot_of_notMem n hn, AddSubgroup.mem_bot,
      AddSubgroup.mem_bot]
    exact map_eq_zero_iff (Finsupp.domCongr e.symm) (Finsupp.domCongr e.symm).injective
  mem_coordBasisSet_iff {v} hv := by
    have hv_symm : (Finsupp.domCongr e.symm v).support ⊆ A.coords := by
      rw [support_domCongr]; rintro i hi
      rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      rcases Finset.mem_map.mp (hv hj) with ⟨k, hk, hke⟩
      have hkj : k = e.symm j := e.injective (by simpa using hke)
      simpa [← hkj] using hk
    have hbasis : v ∈ coordBasisSet (A.coords.map e.toEmbedding) ↔
        Finsupp.domCongr e.symm v ∈ coordBasisSet A.coords := by
      simp only [Papers.arxiv_2202_07452.mem_coordBasisSet_iff, Finset.mem_map,
        Equiv.coe_toEmbedding]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, by rw [domCongr_basisVector, e.symm_apply_apply]⟩
      · rintro ⟨i, hi, heq⟩
        refine ⟨e i, ⟨i, hi, rfl⟩, ?_⟩
        have h2 := congrArg (Finsupp.domCongr e) heq
        rwa [domCongr_basisVector, domCongr_apply_symm] at h2
    rw [hbasis, A.mem_coordBasisSet_iff hv_symm]; rfl

/-- The trivial structure in $K_0$ on $I = \emptyset$. -/
def empty : FinTaggedF2Structure where
  coords := ∅
  subgroups _ := ⊥
  activeIndices := ∅
  subgroups_support_subset _ _ hv := by rw [AddSubgroup.mem_bot.mp hv]; simp
  subgroups_eq_bot_of_notMem _ _ := rfl
  mem_coordBasisSet_iff {v} hv := by
    have hv0 : v = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hv); subst hv0; simp

/-- The $1$-dimensional structure in $K_0$ on $I = \{s\}$ with $X = \{e_s\}$ and $U_n = \{0\}$. -/
def singleton (s : ℕ) : FinTaggedF2Structure where
  coords := {s}
  subgroups _ := ⊥
  activeIndices := ∅
  subgroups_support_subset _ _ hv := by rw [AddSubgroup.mem_bot.mp hv]; simp
  subgroups_eq_bot_of_notMem _ _ := rfl
  mem_coordBasisSet_iff {v} hv := by
    rcases Finset.subset_singleton_iff.mp hv with h0 | hs
    · have hv0 : v = 0 := Finsupp.support_eq_empty.mp h0; subst hv0; simp
    · have hveq : v = basisVector s := by
        rw [← eq_sum_support_basisVector v, hs, Finset.sum_singleton]
      subst hveq; simp

theorem empty_isSubstructure (A : FinTaggedF2Structure) : empty.IsSubstructure A := by
  refine ⟨Finset.empty_subset _, fun n v hv ↦ ?_⟩
  have hv0 : v = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hv)
  subst hv0; simp [empty, (A.subgroups n).zero_mem]

/-- In a disjoint amalgamation setup, $U_n^B \sqcup U_n^C$ intersects $V_{I_B}$ in $U_n^B$. -/
theorem sup_subgroups_mem_left {A B C : FinTaggedF2Structure}
    (hAB : A.IsSubstructure B) (hAC : A.IsSubstructure C)
    (hDisj : B.coords ∩ C.coords = A.coords) (n : ℕ) {v : ℕ →₀ ZMod 2}
    (hvB : v.support ⊆ B.coords) :
    v ∈ B.subgroups n ⊔ C.subgroups n ↔ v ∈ B.subgroups n := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ AddSubgroup.mem_sup_left hv⟩
  rcases AddSubgroup.mem_sup.mp hv with ⟨uB, huB, uC, huC, rfl⟩
  have huB_supp : uB.support ⊆ B.coords := B.subgroups_support_subset n huB
  have huC_B : uC.support ⊆ B.coords := by
    have heq : uC = (uB + uC) + uB := by rw [add_comm uB uC, add_assoc, f2_add_self, add_zero]
    rw [heq]; exact Finsupp.support_add.trans (Finset.union_subset hvB huB_supp)
  have huC_A : uC.support ⊆ A.coords := by
    rw [← hDisj, Finset.subset_inter_iff]; exact ⟨huC_B, C.subgroups_support_subset n huC⟩
  exact (B.subgroups n).add_mem huB ((hAB.2 n huC_A).mpr ((hAC.2 n huC_A).mp huC))

/-- Symmetrically, $U_n^B \sqcup U_n^C$ intersects $V_{I_C}$ in $U_n^C$. -/
theorem sup_subgroups_mem_right {A B C : FinTaggedF2Structure}
    (hAB : A.IsSubstructure B) (hAC : A.IsSubstructure C)
    (hDisj : B.coords ∩ C.coords = A.coords) (n : ℕ) {v : ℕ →₀ ZMod 2}
    (hvC : v.support ⊆ C.coords) :
    v ∈ B.subgroups n ⊔ C.subgroups n ↔ v ∈ C.subgroups n := by
  rw [sup_comm]; exact sup_subgroups_mem_left hAC hAB (by rw [Finset.inter_comm, hDisj]) n hvC

/-- The list of non-basis vectors in $V_{I_B \cup I_C}$ supported neither in $I_B$ nor in $I_C$. -/
def amalgamDiffList (B C : FinTaggedF2Structure) : List (ℕ →₀ ZMod 2) :=
  ((coordFinset (B.coords ∪ C.coords)).filter
    (fun a ↦ ¬(a.support ⊆ B.coords) ∧ ¬(a.support ⊆ C.coords))).toList

theorem mem_amalgamDiffList_iff {B C : FinTaggedF2Structure} {a : ℕ →₀ ZMod 2} :
    a ∈ amalgamDiffList B C ↔
      a.support ⊆ B.coords ∪ C.coords ∧ ¬(a.support ⊆ B.coords) ∧ ¬(a.support ⊆ C.coords) := by
  simp [amalgamDiffList]

/-- The base index $\max(\mathrm{act}_B \cup \mathrm{act}_C) + 1$. -/
def amalgamBase (B C : FinTaggedF2Structure) : ℕ :=
  (B.activeIndices ∪ C.activeIndices).sup id + 1

theorem notMem_active_of_amalgamBase_le {B C : FinTaggedF2Structure} {n : ℕ}
    (hn : amalgamBase B C ≤ n) : n ∉ B.activeIndices ∪ C.activeIndices := by
  dsimp [amalgamBase] at hn; intro hmem
  have hle : n ≤ (B.activeIndices ∪ C.activeIndices).sup id := Finset.le_sup (f := id) hmem
  omega

/-- Subgroups $U_n^D$ of the disjoint amalgam $D$ of $B$ and $C$ over $A$ (`main.tex:382-388`). -/
def amalgamSubgroups (B C : FinTaggedF2Structure) (n : ℕ) : AddSubgroup (ℕ →₀ ZMod 2) :=
  if n ∈ B.activeIndices ∪ C.activeIndices then
    B.subgroups n ⊔ C.subgroups n
  else if h : amalgamBase B C ≤ n ∧ n - amalgamBase B C < (amalgamDiffList B C).length then
    spanSingletonSubgroup ((amalgamDiffList B C)[n - amalgamBase B C]'h.2)
  else ⊥

/-- Explicit disjoint amalgam $D \in K_0$ of $B, C \in K_0$ over $A \in K_0$
(`main.tex:378-389`). -/
def amalgam (A B C : FinTaggedF2Structure)
    (hAB : A.IsSubstructure B) (hAC : A.IsSubstructure C)
    (hDisj : B.coords ∩ C.coords = A.coords) : FinTaggedF2Structure where
  coords := B.coords ∪ C.coords
  subgroups := amalgamSubgroups B C
  activeIndices :=
    (B.activeIndices ∪ C.activeIndices) ∪
      (Finset.range (amalgamDiffList B C).length).image (fun k ↦ amalgamBase B C + k)
  subgroups_support_subset n v hv := by
    dsimp [amalgamSubgroups] at hv; split_ifs at hv with hact hdiff
    · rcases AddSubgroup.mem_sup.mp hv with ⟨uB, huB, uC, huC, rfl⟩
      exact Finsupp.support_add.trans (Finset.union_subset
        ((B.subgroups_support_subset n huB).trans Finset.subset_union_left)
        ((C.subgroups_support_subset n huC).trans Finset.subset_union_right))
    · rcases mem_spanSingletonSubgroup_iff.mp hv with rfl | rfl
      · simp
      · exact (mem_amalgamDiffList_iff.mp (List.getElem_mem hdiff.2)).1
    · rw [AddSubgroup.mem_bot.mp hv]; simp
  subgroups_eq_bot_of_notMem n hn := by
    rw [Finset.mem_union, not_or] at hn; dsimp [amalgamSubgroups]; split_ifs with hact hdiff
    · exact (hn.1 hact).elim
    · exfalso; apply hn.2; rw [Finset.mem_image]
      exact ⟨n - amalgamBase B C, Finset.mem_range.mpr hdiff.2, by omega⟩
    · rfl
  mem_coordBasisSet_iff {v} hv := by
    constructor
    · intro hvX n
      rcases Papers.arxiv_2202_07452.mem_coordBasisSet_iff.mp hvX with ⟨i, hi, rfl⟩
      dsimp [amalgamSubgroups]; split_ifs with hact hdiff
      · rcases Finset.mem_union.mp hi with hiB | hiC
        · have hsuppB : (basisVector i).support ⊆ B.coords := by
            rw [support_basisVector, Finset.singleton_subset_iff]; exact hiB
          rw [sup_subgroups_mem_left hAB hAC hDisj n hsuppB]
          exact (B.mem_coordBasisSet_iff hsuppB).mp
            (Papers.arxiv_2202_07452.mem_coordBasisSet_iff.mpr ⟨i, hiB, rfl⟩) n
        · have hsuppC : (basisVector i).support ⊆ C.coords := by
            rw [support_basisVector, Finset.singleton_subset_iff]; exact hiC
          rw [sup_subgroups_mem_right hAB hAC hDisj n hsuppC]
          exact (C.mem_coordBasisSet_iff hsuppC).mp
            (Papers.arxiv_2202_07452.mem_coordBasisSet_iff.mpr ⟨i, hiC, rfl⟩) n
      · rw [mem_spanSingletonSubgroup_iff, not_or]
        refine ⟨basisVector_ne_zero i, fun heq ↦ ?_⟩
        have hmem : basisVector i ∈ amalgamDiffList B C := heq ▸ List.getElem_mem hdiff.2
        rcases mem_amalgamDiffList_iff.mp hmem with ⟨_, hnotB, hnotC⟩
        rcases Finset.mem_union.mp hi with hiB | hiC
        · apply hnotB; rw [support_basisVector, Finset.singleton_subset_iff]; exact hiB
        · apply hnotC; rw [support_basisVector, Finset.singleton_subset_iff]; exact hiC
      · rw [AddSubgroup.mem_bot]; exact basisVector_ne_zero i
    · intro hall
      by_cases hvB : v.support ⊆ B.coords
      · refine coordBasisSet_mono Finset.subset_union_left
          ((B.mem_coordBasisSet_iff hvB).mpr fun n hnB ↦ hall n ?_)
        by_cases hact : n ∈ B.activeIndices ∪ C.activeIndices
        · dsimp [amalgamSubgroups]; split_ifs; exact AddSubgroup.mem_sup_left hnB
        · have hnotB : n ∉ B.activeIndices := fun h ↦ hact (Finset.mem_union_left _ h)
          have hv0 : v = 0 := by
            rwa [B.subgroups_eq_bot_of_notMem n hnotB, AddSubgroup.mem_bot] at hnB
          subst hv0; exact (amalgamSubgroups B C n).zero_mem
      · by_cases hvC : v.support ⊆ C.coords
        · refine coordBasisSet_mono Finset.subset_union_right
            ((C.mem_coordBasisSet_iff hvC).mpr fun n hnC ↦ hall n ?_)
          by_cases hact : n ∈ B.activeIndices ∪ C.activeIndices
          · dsimp [amalgamSubgroups]; split_ifs; exact AddSubgroup.mem_sup_right hnC
          · have hnotC : n ∉ C.activeIndices := fun h ↦ hact (Finset.mem_union_right _ h)
            have hv0 : v = 0 := by
              rwa [C.subgroups_eq_bot_of_notMem n hnotC, AddSubgroup.mem_bot] at hnC
            subst hv0; exact (amalgamSubgroups B C n).zero_mem
        · rcases List.mem_iff_getElem.mp (mem_amalgamDiffList_iff.mpr ⟨hv, hvB, hvC⟩) with
            ⟨k, hk, hvk⟩
          exfalso; apply hall (amalgamBase B C + k)
          dsimp [amalgamSubgroups]
          have hnot_act : amalgamBase B C + k ∉ B.activeIndices ∪ C.activeIndices :=
            notMem_active_of_amalgamBase_le (by omega)
          have hcond : amalgamBase B C ≤ amalgamBase B C + k ∧
              amalgamBase B C + k - amalgamBase B C < (amalgamDiffList B C).length :=
            ⟨by omega, by omega⟩
          split_ifs; rw [mem_spanSingletonSubgroup_iff]; right
          have hsub : amalgamBase B C + k - amalgamBase B C = k := by omega
          simpa [hsub] using hvk.symm

theorem isSubstructure_amalgam_left {A B C : FinTaggedF2Structure}
    (hAB : A.IsSubstructure B) (hAC : A.IsSubstructure C)
    (hDisj : B.coords ∩ C.coords = A.coords) :
    B.IsSubstructure (amalgam A B C hAB hAC hDisj) := by
  refine ⟨Finset.subset_union_left, fun n v hvB ↦ ?_⟩
  change v ∈ amalgamSubgroups B C n ↔ v ∈ B.subgroups n
  dsimp [amalgamSubgroups]; split_ifs with hact hdiff
  · exact sup_subgroups_mem_left hAB hAC hDisj n hvB
  · have hnotB : n ∉ B.activeIndices := fun h ↦ hact (Finset.mem_union_left _ h)
    rw [B.subgroups_eq_bot_of_notMem n hnotB, AddSubgroup.mem_bot, mem_spanSingletonSubgroup_iff]
    refine ⟨?_, Or.inl⟩
    rintro (rfl | rfl) <;>
      [rfl; exact ((mem_amalgamDiffList_iff.mp (List.getElem_mem hdiff.2)).2.1 hvB).elim]
  · rw [B.subgroups_eq_bot_of_notMem n (fun h ↦ hact (Finset.mem_union_left _ h))]

theorem isSubstructure_amalgam_right {A B C : FinTaggedF2Structure}
    (hAB : A.IsSubstructure B) (hAC : A.IsSubstructure C)
    (hDisj : B.coords ∩ C.coords = A.coords) :
    C.IsSubstructure (amalgam A B C hAB hAC hDisj) := by
  refine ⟨Finset.subset_union_right, fun n v hvC ↦ ?_⟩
  change v ∈ amalgamSubgroups B C n ↔ v ∈ C.subgroups n
  dsimp [amalgamSubgroups]; split_ifs with hact hdiff
  · exact sup_subgroups_mem_right hAB hAC hDisj n hvC
  · have hnotC : n ∉ C.activeIndices := fun h ↦ hact (Finset.mem_union_right _ h)
    rw [C.subgroups_eq_bot_of_notMem n hnotC, AddSubgroup.mem_bot, mem_spanSingletonSubgroup_iff]
    refine ⟨?_, Or.inl⟩
    rintro (rfl | rfl) <;>
      [rfl; exact ((mem_amalgamDiffList_iff.mp (List.getElem_mem hdiff.2)).2.2 hvC).elim]
  · rw [C.subgroups_eq_bot_of_notMem n (fun h ↦ hact (Finset.mem_union_right _ h))]

end FinTaggedF2Structure

/-- **Disjoint amalgamation for $K_0$ (`main.tex:378-389`)**: Given $A, B, C \in K_0$ with
$A \subseteq B$, $A \subseteq C$, and $I_B \cap I_C = I_A$, there exists $D \in K_0$ with
$I_D = I_B \cup I_C$ (so $X^D = X^B \cup X^C$), $B \subseteq D$, and $C \subseteq D$. -/
theorem K0_disjoint_amalgamation {A B C : FinTaggedF2Structure}
    (hAB : A.IsSubstructure B) (hAC : A.IsSubstructure C)
    (hDisj : B.coords ∩ C.coords = A.coords) :
    ∃ D : FinTaggedF2Structure,
      D.coords = B.coords ∪ C.coords ∧ B.IsSubstructure D ∧ C.IsSubstructure D :=
  ⟨FinTaggedF2Structure.amalgam A B C hAB hAC hDisj, rfl,
    FinTaggedF2Structure.isSubstructure_amalgam_left hAB hAC hDisj,
    FinTaggedF2Structure.isSubstructure_amalgam_right hAB hAC hDisj⟩

/-! ### 3. The class $K$ (`FinTaggedF2EqStructure`) and its strong disjoint amalgamation -/

/-- **Class $K$ (`main.tex:403-408`)**: A finite $L_{XE}$-structure $A = (A_0, E^A) \in K$
consisting of $A_0 \in K_0$ together with an equivalence relation $E^A$ on $X^{A_0}$. -/
structure FinTaggedF2EqStructure extends FinTaggedF2Structure where
  /-- Coordinate equivalence relation representing $E^A$ on $X^{A_0} = \{e_i : i \in I_{A_0}\}$. -/
  coordRel : ℕ → ℕ → Prop
  /-- `coordRel` is an equivalence relation. -/
  coordRel_iseqv : Equivalence coordRel

namespace FinTaggedF2EqStructure

/-- Induced `Setoid` $E^A$ on the basis $X^A = \mathrm{coordBasisSet}\; A.\mathrm{coords}$. -/
def basisSetoid (A : FinTaggedF2EqStructure) : Setoid (coordBasisSet A.coords) where
  r x y := A.coordRel (basisIndex x.1) (basisIndex y.1)
  iseqv :=
    ⟨fun x ↦ A.coordRel_iseqv.refl (basisIndex x.1),
      fun h ↦ A.coordRel_iseqv.symm h,
      fun h₁ h₂ ↦ A.coordRel_iseqv.trans h₁ h₂⟩

/-- The $L_{XE}$-substructure relation $A \subseteq B$ on $K$ (`main.tex:414`). -/
def IsSubstructure (A B : FinTaggedF2EqStructure) : Prop :=
  A.toFinTaggedF2Structure.IsSubstructure B.toFinTaggedF2Structure ∧
    ∀ ⦃i j : ℕ⦄, i ∈ A.coords → j ∈ A.coords → (B.coordRel i j ↔ A.coordRel i j)

@[simp]
theorem isSubstructure_iff {A B : FinTaggedF2EqStructure} :
    A.IsSubstructure B ↔
      A.toFinTaggedF2Structure.IsSubstructure B.toFinTaggedF2Structure ∧
        ∀ ⦃i j : ℕ⦄, i ∈ A.coords → j ∈ A.coords → (B.coordRel i j ↔ A.coordRel i j) := by rfl

theorem isSubstructure_refl (A : FinTaggedF2EqStructure) : A.IsSubstructure A :=
  ⟨A.toFinTaggedF2Structure.isSubstructure_refl, fun _ _ _ _ ↦ Iff.rfl⟩

theorem isSubstructure_trans {A B C : FinTaggedF2EqStructure}
    (hAB : A.IsSubstructure B) (hBC : B.IsSubstructure C) : A.IsSubstructure C :=
  ⟨FinTaggedF2Structure.isSubstructure_trans hAB.1 hBC.1,
    fun _ _ hi hj ↦ (hBC.2 (hAB.1.1 hi) (hAB.1.1 hj)).trans (hAB.2 hi hj)⟩

end FinTaggedF2EqStructure

/-- **Strong disjoint amalgamation for $K$ (`main.tex:414-416`)**: For all $A, B, C \in K$ with
$A \subseteq B$ and $A \subseteq C$, if $D_0 \in K_0$ amalgamates $B_0$ and $C_0$ with
$I_{D_0} = I_{B_0} \cup I_{C_0}$ ($X^{D_0} = X^{B_0} \cup X^{C_0}$), then for **any** equivalence
relation $E^*$ extending $E^B$ on $X^B$ and $E^C$ on $X^C$, $D = (D_0, E^*) \in K$ satisfies
$B \subseteq D$ and $C \subseteq D$. -/
theorem K_strong_disjoint_amalgamation {A B C : FinTaggedF2EqStructure}
    (_hAB : A.IsSubstructure B) (_hAC : A.IsSubstructure C)
    (D₀ : FinTaggedF2Structure) (hCoords : D₀.coords = B.coords ∪ C.coords)
    (hBD₀ : B.toFinTaggedF2Structure.IsSubstructure D₀)
    (hCD₀ : C.toFinTaggedF2Structure.IsSubstructure D₀)
    (E_star : ℕ → ℕ → Prop) (hEqv : Equivalence E_star)
    (hExtB : ∀ ⦃i j : ℕ⦄, i ∈ B.coords → j ∈ B.coords → (E_star i j ↔ B.coordRel i j))
    (hExtC : ∀ ⦃i j : ℕ⦄, i ∈ C.coords → j ∈ C.coords → (E_star i j ↔ C.coordRel i j)) :
    let D : FinTaggedF2EqStructure :=
      { toFinTaggedF2Structure := D₀, coordRel := E_star, coordRel_iseqv := hEqv }
    D.coords = B.coords ∪ C.coords ∧ B.IsSubstructure D ∧ C.IsSubstructure D :=
  ⟨hCoords, ⟨hBD₀, hExtB⟩, ⟨hCD₀, hExtC⟩⟩

/-! ### 4. The $K$-limit (`herringGroup`, `herringSetoid`), Claim 1, Claim 2, and Proposition 3.3 -/

/-- Coordinate permutation generated by a finite list of transpositions. -/
private def permOfSwaps : List (ℕ × ℕ) → Equiv.Perm ℕ
  | [] => Equiv.refl ℕ
  | (a, b) :: L => (permOfSwaps L).trans (Equiv.swap a b)

private theorem permOfSwaps_append (L₁ L₂ : List (ℕ × ℕ)) :
    permOfSwaps (L₁ ++ L₂) = (permOfSwaps L₂).trans (permOfSwaps L₁) := by
  induction L₁ with
  | nil => rfl
  | cons p L₁ ih => rcases p with ⟨a, b⟩; ext x; simp [permOfSwaps, ih]

private theorem permOfSwaps_reverse (L : List (ℕ × ℕ)) :
    permOfSwaps L.reverse = (permOfSwaps L).symm := by
  induction L with
  | nil => rfl
  | cons p L ih => rcases p with ⟨a, b⟩; ext x; simp [permOfSwaps, permOfSwaps_append, ih]

namespace FinTaggedF2EqStructure

/-- Trivial structure in $K$ on $I = \emptyset$. -/
def empty : FinTaggedF2EqStructure where
  toFinTaggedF2Structure := FinTaggedF2Structure.empty
  coordRel := Eq
  coordRel_iseqv := eq_equivalence

private theorem freshDisj (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) :
    M.coords ∩ (FinTaggedF2Structure.singleton s).coords = FinTaggedF2Structure.empty.coords := by
  rw [hs]; ext i
  simp only [FinTaggedF2Structure.singleton, FinTaggedF2Structure.empty, Finset.mem_inter,
    Finset.mem_range, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  omega

/-- Coordinate equivalence relation placing the new index $s$ in a singleton equivalence class. -/
def freshRel (R : ℕ → ℕ → Prop) (s i j : ℕ) : Prop :=
  (i = s ∧ j = s) ∨ (i ≠ s ∧ j ≠ s ∧ R i j)

theorem freshRel_iseqv {R : ℕ → ℕ → Prop} (hR : Equivalence R) (s : ℕ) :
    Equivalence (freshRel R s) where
  refl i := by by_cases h : i = s <;> [exact Or.inl ⟨h, h⟩; exact Or.inr ⟨h, h, hR.refl i⟩]
  symm := by
    rintro x y (⟨hx, hy⟩ | ⟨hx, hy, h⟩) <;>
      [exact Or.inl ⟨hy, hx⟩; exact Or.inr ⟨hy, hx, hR.symm h⟩]
  trans := by
    rintro x y z (⟨hx, hy⟩ | ⟨hx, hy, h₁⟩) (⟨hy', hz⟩ | ⟨hy', hz, h₂⟩)
    · exact Or.inl ⟨hx, hz⟩
    · exact (hy' hy).elim
    · exact (hy hy').elim
    · exact Or.inr ⟨hx, hz, hR.trans h₁ h₂⟩

/-- Extension of $M \in K$ (with $I_M = \{0, \dots, s - 1\}$) to $\{0, \dots, s\}$ placing $e_s$
in a brand new equivalence class. -/
def extendFresh (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) : FinTaggedF2EqStructure where
  toFinTaggedF2Structure :=
    FinTaggedF2Structure.amalgam FinTaggedF2Structure.empty M.toFinTaggedF2Structure
      (FinTaggedF2Structure.singleton s)
      (FinTaggedF2Structure.empty_isSubstructure _)
      (FinTaggedF2Structure.empty_isSubstructure _)
      (freshDisj M s hs)
  coordRel := freshRel M.coordRel s
  coordRel_iseqv := freshRel_iseqv M.coordRel_iseqv s

theorem extendFresh_coords (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) :
    (M.extendFresh s hs).coords = Finset.range (s + 1) := by
  change M.coords ∪ {s} = Finset.range (s + 1)
  rw [hs, Finset.range_add_one, Finset.union_comm]; rfl

theorem isSubstructure_extendFresh (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) : M.IsSubstructure (M.extendFresh s hs) := by
  refine ⟨FinTaggedF2Structure.isSubstructure_amalgam_left
    (FinTaggedF2Structure.empty_isSubstructure _)
    (FinTaggedF2Structure.empty_isSubstructure _)
    (freshDisj M s hs), fun i j hi hj ↦ ?_⟩
  rw [hs, Finset.mem_range] at hi hj
  have his : i ≠ s := by omega
  have hjs : j ≠ s := by omega
  change freshRel M.coordRel s i j ↔ M.coordRel i j
  dsimp [freshRel]
  exact ⟨fun h ↦ (h.resolve_left fun h1 ↦ his h1.1).2.2, fun h ↦ Or.inr ⟨his, hjs, h⟩⟩

theorem not_coordRel_extendFresh_of_lt (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) {i : ℕ} (hi : i < s) :
    ¬(M.extendFresh s hs).coordRel i s := by
  change ¬freshRel M.coordRel s i s
  rintro (⟨his, _⟩ | ⟨_, hss, _⟩) <;> [omega; exact hss rfl]

end FinTaggedF2EqStructure

/-- Validity predicate at stage $s$ for a 1-point amalgamation task `(I_A, L, i₀, y₀)` on
$M \in K$. -/
private structure IsValidStep (M : FinTaggedF2EqStructure) (I_A : Finset ℕ)
    (L : List (ℕ × ℕ)) (i₀ y₀ : ℕ) : Prop where
  hIA : I_A ⊆ M.coords
  hi₀ : i₀ ∈ M.coords
  hi₀_not : i₀ ∉ I_A
  hIB : I_A.map (permOfSwaps L).toEmbedding ⊆ M.coords
  hy₀ : y₀ ∈ M.coords
  hSub : ∀ (n : ℕ) ⦃v : ℕ →₀ ZMod 2⦄, v.support ⊆ I_A →
    (Finsupp.domCongr (permOfSwaps L) v ∈ M.subgroups n ↔ v ∈ M.subgroups n)

private def stepSwaps (L : List (ℕ × ℕ)) (i₀ s : ℕ) : List (ℕ × ℕ) :=
  (permOfSwaps L i₀, s) :: L

private theorem permOfSwaps_stepSwaps_i₀ (L : List (ℕ × ℕ)) (i₀ s : ℕ) :
    permOfSwaps (stepSwaps L i₀ s) i₀ = s :=
  Equiv.swap_apply_left (permOfSwaps L i₀) s

private theorem permOfSwaps_stepSwaps_of_mem {M : FinTaggedF2EqStructure} {s : ℕ}
    (hs : M.coords = Finset.range s) {I_A : Finset ℕ} {L : List (ℕ × ℕ)} {i₀ y₀ : ℕ}
    (hv : IsValidStep M I_A L i₀ y₀) {a : ℕ} (ha : a ∈ I_A) :
    permOfSwaps (stepSwaps L i₀ s) a = permOfSwaps L a := by
  have hne1 : permOfSwaps L a ≠ permOfSwaps L i₀ :=
    (permOfSwaps L).injective.ne (fun h ↦ hv.hi₀_not (h ▸ ha))
  have hmemB : permOfSwaps L a ∈ M.coords := hv.hIB (Finset.mem_map_of_mem _ ha)
  rw [hs, Finset.mem_range] at hmemB
  exact Equiv.swap_apply_of_ne_of_ne hne1 (by omega)

private theorem map_insert_stepSwaps {M : FinTaggedF2EqStructure} {s : ℕ}
    (hs : M.coords = Finset.range s) {I_A : Finset ℕ} {L : List (ℕ × ℕ)} {i₀ y₀ : ℕ}
    (hv : IsValidStep M I_A L i₀ y₀) :
    (insert i₀ I_A).map (permOfSwaps (stepSwaps L i₀ s)).toEmbedding =
      insert s (I_A.map (permOfSwaps L).toEmbedding) := by
  ext j; simp only [Finset.mem_map, Finset.mem_insert, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨a, rfl | ha, hja⟩
    · left; rw [← hja, permOfSwaps_stepSwaps_i₀]
    · right; refine ⟨a, ha, ?_⟩; rw [← hja, permOfSwaps_stepSwaps_of_mem hs hv ha]
  · rintro (hjs | ⟨a, ha, hja⟩)
    · refine ⟨i₀, Or.inl rfl, ?_⟩; rw [hjs, permOfSwaps_stepSwaps_i₀]
    · refine ⟨a, Or.inr ha, ?_⟩; rw [← hja, permOfSwaps_stepSwaps_of_mem hs hv ha]

/-- Coordinate equivalence relation placing the new index $s$ in the equivalence class of $y_0$. -/
private def onePointRel (R : ℕ → ℕ → Prop) (s y₀ i j : ℕ) : Prop :=
  R (if i = s then y₀ else i) (if j = s then y₀ else j)

private theorem onePointRel_iseqv {R : ℕ → ℕ → Prop} (hR : Equivalence R) (s y₀ : ℕ) :
    Equivalence (onePointRel R s y₀) :=
  ⟨fun _ ↦ hR.refl _, fun h ↦ hR.symm h, fun h₁ h₂ ↦ hR.trans h₁ h₂⟩

private theorem step_substructure_relabel {M : FinTaggedF2EqStructure} {s : ℕ}
    (hs : M.coords = Finset.range s) {I_A : Finset ℕ} {L : List (ℕ × ℕ)} {i₀ y₀ : ℕ}
    (hv : IsValidStep M I_A L i₀ y₀) :
    (M.toFinTaggedF2Structure.restrict (I_A.map (permOfSwaps L).toEmbedding) hv.hIB).IsSubstructure
      ((M.toFinTaggedF2Structure.restrict (insert i₀ I_A)
        (Finset.insert_subset_iff.mpr ⟨hv.hi₀, hv.hIA⟩)).relabel
        (permOfSwaps (stepSwaps L i₀ s))) := by
  let e := permOfSwaps L
  let e' := permOfSwaps (stepSwaps L i₀ s)
  refine ⟨?_, fun n w hw ↦ ?_⟩
  · change I_A.map e.toEmbedding ⊆ (insert i₀ I_A).map e'.toEmbedding
    rw [map_insert_stepSwaps hs hv]; exact Finset.subset_insert _ _
  · have hw_B : w.support ⊆ I_A.map e.toEmbedding := hw
    change Finsupp.domCongr e'.symm w ∈ M.subgroups n ⊓ coordSubgroup (insert i₀ I_A) ↔
      w ∈ M.subgroups n ⊓ coordSubgroup (I_A.map e.toEmbedding)
    have hw_supp : (Finsupp.domCongr e'.symm w).support ⊆ I_A := by
      rw [support_domCongr]; rintro i hi
      rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      rcases Finset.mem_map.mp (hw_B hj) with ⟨a, ha, rfl⟩
      have ha_eq : e'.symm (e a) = a := by
        rw [← permOfSwaps_stepSwaps_of_mem hs hv ha, e'.symm_apply_apply]
      change e'.symm (e a) ∈ I_A; rwa [ha_eq]
    have hdom_eq : Finsupp.domCongr e (Finsupp.domCongr e'.symm w) = w := by
      have h1 : Finsupp.domCongr e (Finsupp.domCongr e'.symm w) =
          Finsupp.domCongr e' (Finsupp.domCongr e'.symm w) :=
        domCongr_eq_of_eqOn fun a ha ↦ (permOfSwaps_stepSwaps_of_mem hs hv (hw_supp ha)).symm
      rw [h1, domCongr_apply_symm]
    rw [AddSubgroup.mem_inf, AddSubgroup.mem_inf, mem_coordSubgroup_iff, mem_coordSubgroup_iff]
    have hsubA' : (Finsupp.domCongr e'.symm w).support ⊆ insert i₀ I_A :=
      hw_supp.trans (Finset.subset_insert _ _)
    rw [and_iff_left hsubA', and_iff_left hw_B, ← hv.hSub n hw_supp, hdom_eq]

private theorem step_coords_disj {M : FinTaggedF2EqStructure} {s : ℕ}
    (hs : M.coords = Finset.range s) {I_A : Finset ℕ} {L : List (ℕ × ℕ)} {i₀ y₀ : ℕ}
    (hv : IsValidStep M I_A L i₀ y₀) :
    M.coords ∩
      ((M.toFinTaggedF2Structure.restrict (insert i₀ I_A)
        (Finset.insert_subset_iff.mpr ⟨hv.hi₀, hv.hIA⟩)).relabel
        (permOfSwaps (stepSwaps L i₀ s))).coords =
      (M.toFinTaggedF2Structure.restrict (I_A.map (permOfSwaps L).toEmbedding) hv.hIB).coords := by
  change M.coords ∩ (insert i₀ I_A).map (permOfSwaps (stepSwaps L i₀ s)).toEmbedding =
    I_A.map (permOfSwaps L).toEmbedding
  rw [map_insert_stepSwaps hs hv]; ext j; simp only [Finset.mem_inter, Finset.mem_insert]
  refine ⟨?_, fun hjB ↦ ⟨hv.hIB hjB, Or.inr hjB⟩⟩
  rintro ⟨hjM, rfl | hjB⟩ <;> [ (rw [hs, Finset.mem_range] at hjM; omega); exact hjB ]

/-- Amalgamated 1-point extension of $M \in K$ executing a valid task `(I_A, L, i₀, y₀)` at
stage $s$. -/
private def extendOnePoint (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) (I_A : Finset ℕ) (L : List (ℕ × ℕ)) (i₀ y₀ : ℕ)
    (hv : IsValidStep M I_A L i₀ y₀) : FinTaggedF2EqStructure where
  toFinTaggedF2Structure :=
    FinTaggedF2Structure.amalgam
      (M.toFinTaggedF2Structure.restrict (I_A.map (permOfSwaps L).toEmbedding) hv.hIB)
      M.toFinTaggedF2Structure
      ((M.toFinTaggedF2Structure.restrict (insert i₀ I_A)
        (Finset.insert_subset_iff.mpr ⟨hv.hi₀, hv.hIA⟩)).relabel
        (permOfSwaps (stepSwaps L i₀ s)))
      (FinTaggedF2Structure.restrict_isSubstructure _ _ _)
      (step_substructure_relabel hs hv)
      (step_coords_disj hs hv)
  coordRel := onePointRel M.coordRel s y₀
  coordRel_iseqv := onePointRel_iseqv M.coordRel_iseqv s y₀

private theorem extendOnePoint_coords (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) (I_A : Finset ℕ) (L : List (ℕ × ℕ)) (i₀ y₀ : ℕ)
    (hv : IsValidStep M I_A L i₀ y₀) :
    (extendOnePoint M s hs I_A L i₀ y₀ hv).coords = Finset.range (s + 1) := by
  change M.coords ∪ (insert i₀ I_A).map (permOfSwaps (stepSwaps L i₀ s)).toEmbedding =
    Finset.range (s + 1)
  rw [map_insert_stepSwaps hs hv]
  have hIB : I_A.map (permOfSwaps L).toEmbedding ⊆ Finset.range s := hs ▸ hv.hIB
  rw [hs]; ext j; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
  refine ⟨?_, fun hj ↦ by_cases (fun hjs : j = s ↦ Or.inr (Or.inl hjs)) (fun _ ↦ Or.inl (by omega))⟩
  rintro (hj | rfl | hj) <;> [omega; omega; (have := Finset.mem_range.mp (hIB hj); omega)]

private theorem isSubstructure_extendOnePoint (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) (I_A : Finset ℕ) (L : List (ℕ × ℕ)) (i₀ y₀ : ℕ)
    (hv : IsValidStep M I_A L i₀ y₀) :
    M.IsSubstructure (extendOnePoint M s hs I_A L i₀ y₀ hv) := by
  refine ⟨FinTaggedF2Structure.isSubstructure_amalgam_left
    (FinTaggedF2Structure.restrict_isSubstructure _ _ _)
    (step_substructure_relabel hs hv)
    (step_coords_disj hs hv), fun i j hi hj ↦ ?_⟩
  rw [hs, Finset.mem_range] at hi hj
  have his : i ≠ s := by omega
  have hjs : j ≠ s := by omega
  change onePointRel M.coordRel s y₀ i j ↔ M.coordRel i j
  simp [onePointRel, his, hjs]

private theorem extendOnePoint_subgroups (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) (I_A : Finset ℕ) (L : List (ℕ × ℕ)) (i₀ y₀ : ℕ)
    (hv : IsValidStep M I_A L i₀ y₀) (n : ℕ) {v : ℕ →₀ ZMod 2}
    (hv_supp : v.support ⊆ insert i₀ I_A) :
    Finsupp.domCongr (permOfSwaps (stepSwaps L i₀ s)) v ∈
      (extendOnePoint M s hs I_A L i₀ y₀ hv).subgroups n ↔
      v ∈ (extendOnePoint M s hs I_A L i₀ y₀ hv).subgroups n := by
  let e' := permOfSwaps (stepSwaps L i₀ s)
  let A'₀ := M.toFinTaggedF2Structure.restrict (insert i₀ I_A)
    (Finset.insert_subset_iff.mpr ⟨hv.hi₀, hv.hIA⟩)
  let C₀ := A'₀.relabel e'
  let D := extendOnePoint M s hs I_A L i₀ y₀ hv
  have hCD : C₀.IsSubstructure D.toFinTaggedF2Structure :=
    FinTaggedF2Structure.isSubstructure_amalgam_right
      (FinTaggedF2Structure.restrict_isSubstructure _ _ _)
      (step_substructure_relabel hs hv) (step_coords_disj hs hv)
  have hA'D : A'₀.IsSubstructure D.toFinTaggedF2Structure :=
    FinTaggedF2Structure.isSubstructure_trans
      (FinTaggedF2Structure.restrict_isSubstructure _ _ _)
      (isSubstructure_extendOnePoint M s hs I_A L i₀ y₀ hv).1
  have hsupp_e' : (Finsupp.domCongr e' v).support ⊆ C₀.coords := by
    rw [support_domCongr]; exact Finset.map_subset_map.mpr hv_supp
  have h2 : Finsupp.domCongr e' v ∈ C₀.subgroups n ↔ v ∈ A'₀.subgroups n := by
    change Finsupp.domCongr e'.symm (Finsupp.domCongr e' v) ∈ A'₀.subgroups n ↔
      v ∈ A'₀.subgroups n
    rw [domCongr_symm_apply]
  exact (hCD.2 n hsupp_e').trans (h2.trans (hA'D.2 n hv_supp).symm)

private theorem extendOnePoint_coordRel_new (M : FinTaggedF2EqStructure) (s : ℕ)
    (hs : M.coords = Finset.range s) (I_A : Finset ℕ) (L : List (ℕ × ℕ)) (i₀ y₀ : ℕ)
    (hv : IsValidStep M I_A L i₀ y₀) :
    (extendOnePoint M s hs I_A L i₀ y₀ hv).coordRel
      (permOfSwaps (stepSwaps L i₀ s) i₀) y₀ := by
  rw [permOfSwaps_stepSwaps_i₀]
  have hy₀ : y₀ < s := Finset.mem_range.mp (hs ▸ hv.hy₀)
  have hys : y₀ ≠ s := by omega
  change onePointRel M.coordRel s y₀ s y₀
  simp [onePointRel, hys, M.coordRel_iseqv.refl y₀]

/-! #### 4.2. Inductive chain `herringChain` and the $K$-limit `herringGroup` -/

private abbrev TaskCode : Type := Finset ℕ × List (ℕ × ℕ) × ℕ × ℕ × ℕ

private def decodeTask : ℕ → TaskCode := Classical.choose (exists_surjective_nat TaskCode)

private theorem surjective_decodeTask : Function.Surjective decodeTask :=
  Classical.choose_spec (exists_surjective_nat TaskCode)

private theorem exists_decodeTask_ge (I_A : Finset ℕ) (L : List (ℕ × ℕ)) (i₀ y₀ N : ℕ) :
    ∃ k ≥ N, ∃ rep : ℕ, decodeTask k = (I_A, L, i₀, y₀, rep) := by
  let rep := (Finset.range N).sup (fun k ↦ (decodeTask k).2.2.2.2) + 1
  rcases surjective_decodeTask (I_A, L, i₀, y₀, rep) with ⟨k, hk⟩
  refine ⟨k, ?_, rep, hk⟩
  by_contra hlt
  have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_le hlt)
  have hle : (decodeTask k).2.2.2.2 ≤ (Finset.range N).sup (fun m ↦ (decodeTask m).2.2.2.2) :=
    Finset.le_sup (f := fun m ↦ (decodeTask m).2.2.2.2) hmem
  have heq : (decodeTask k).2.2.2.2 = rep := congrArg (fun t ↦ t.2.2.2.2) hk
  omega

private def herringStepVal (s : ℕ) (M : FinTaggedF2EqStructure)
    (hs : M.coords = Finset.range s) (t : TaskCode) : FinTaggedF2EqStructure :=
  if s % 2 = 0 then
    M.extendFresh s hs
  else
    @dite _ (IsValidStep M t.1 t.2.1 t.2.2.1 t.2.2.2.1) (Classical.propDecidable _)
      (fun hv ↦ extendOnePoint M s hs t.1 t.2.1 t.2.2.1 t.2.2.2.1 hv)
      (fun _ ↦ M.extendFresh s hs)

private theorem herringStepVal_coords (s : ℕ) (M : FinTaggedF2EqStructure)
    (hs : M.coords = Finset.range s) (t : TaskCode) :
    (herringStepVal s M hs t).coords = Finset.range (s + 1) := by
  dsimp [herringStepVal]; split_ifs with h1 hv
  · exact M.extendFresh_coords s hs
  · exact extendOnePoint_coords M s hs _ _ _ _ hv
  · exact M.extendFresh_coords s hs

private theorem isSubstructure_herringStepVal (s : ℕ) (M : FinTaggedF2EqStructure)
    (hs : M.coords = Finset.range s) (t : TaskCode) :
    M.IsSubstructure (herringStepVal s M hs t) := by
  dsimp [herringStepVal]; split_ifs with h1 hv
  · exact M.isSubstructure_extendFresh s hs
  · exact isSubstructure_extendOnePoint M s hs _ _ _ _ hv
  · exact M.isSubstructure_extendFresh s hs

private def herringChainAux :
    ∀ s : ℕ, { M : FinTaggedF2EqStructure // M.coords = Finset.range s }
  | 0 => ⟨FinTaggedF2EqStructure.empty, rfl⟩
  | s + 1 =>
    ⟨herringStepVal s (herringChainAux s).1 (herringChainAux s).2 (decodeTask (s / 2)),
      herringStepVal_coords s (herringChainAux s).1 (herringChainAux s).2 (decodeTask (s / 2))⟩

/-- The $s$-th finite $L_{XE}$-structure $M_s \in K$ on coordinates $\{0, \dots, s - 1\}$. -/
def herringChain (s : ℕ) : FinTaggedF2EqStructure := (herringChainAux s).1

theorem herringChain_coords (s : ℕ) : (herringChain s).coords = Finset.range s :=
  (herringChainAux s).2

private theorem herringChain_succ (s : ℕ) :
    herringChain (s + 1) =
      herringStepVal s (herringChain s) (herringChain_coords s) (decodeTask (s / 2)) := rfl

theorem herringChain_isSubstructure_succ (s : ℕ) :
    (herringChain s).IsSubstructure (herringChain (s + 1)) :=
  isSubstructure_herringStepVal s (herringChain s) (herringChain_coords s) (decodeTask (s / 2))

theorem herringChain_mono {s t : ℕ} (hst : s ≤ t) :
    (herringChain s).IsSubstructure (herringChain t) := by
  induction hst with
  | refl => exact (herringChain s).isSubstructure_refl
  | @step m _ ih =>
    exact FinTaggedF2EqStructure.isSubstructure_trans ih (herringChain_isSubstructure_succ m)

private def vecStage (v : ℕ →₀ ZMod 2) : ℕ := v.support.sup id + 1

private theorem support_subset_vecStage (v : ℕ →₀ ZMod 2) :
    v.support ⊆ (herringChain (vecStage v)).coords := by
  rw [herringChain_coords]; intro i hi; rw [Finset.mem_range]
  have hle : i ≤ v.support.sup id := Finset.le_sup (f := id) hi
  dsimp [vecStage]; omega

private theorem mem_herringChain_subgroups_iff {s : ℕ} {v : ℕ →₀ ZMod 2}
    (hv : v.support ⊆ (herringChain s).coords) (n : ℕ) :
    v ∈ (herringChain (vecStage v)).subgroups n ↔ v ∈ (herringChain s).subgroups n := by
  have h1 := (herringChain_mono (le_max_left s (vecStage v))).1.2 n hv
  have h2 := (herringChain_mono (le_max_right s (vecStage v))).1.2 n (support_subset_vecStage v)
  exact h2.symm.trans h1

/-- **The $L$-reduct $M$ of the $K$-limit $M^*$ (`main.tex:418-420`)**: The tagged abelian group
on universe $\bigoplus_\omega \mathbb{F}_2$ (`ℕ →₀ ZMod 2`) obtained as the directed union of
`herringChain`. -/
def herringGroup : TaggedAbelianGroup (ℕ →₀ ZMod 2) where
  subgroups n :=
    { carrier := {v | v ∈ (herringChain (vecStage v)).subgroups n}
      zero_mem' := ((herringChain (vecStage 0)).subgroups n).zero_mem
      add_mem' := fun {u v} hu hv ↦ by
        let s := max (vecStage u) (vecStage v)
        have hu_supp : u.support ⊆ (herringChain s).coords :=
          (support_subset_vecStage u).trans
            (herringChain_mono (le_max_left (vecStage u) (vecStage v))).1.1
        have hv_supp : v.support ⊆ (herringChain s).coords :=
          (support_subset_vecStage v).trans
            (herringChain_mono (le_max_right (vecStage u) (vecStage v))).1.1
        have huv_supp : (u + v).support ⊆ (herringChain s).coords :=
          Finsupp.support_add.trans (Finset.union_subset hu_supp hv_supp)
        have hu_s := (mem_herringChain_subgroups_iff hu_supp n).mp hu
        have hv_s := (mem_herringChain_subgroups_iff hv_supp n).mp hv
        exact (mem_herringChain_subgroups_iff huv_supp n).mpr
          (((herringChain s).subgroups n).add_mem hu_s hv_s)
      neg_mem' := fun {v} hv ↦ by
        change -v ∈ (herringChain (vecStage (-v))).subgroups n; rwa [f2_neg_eq_self] }

theorem mem_herringGroup_subgroups_iff {s : ℕ} {v : ℕ →₀ ZMod 2}
    (hv : v.support ⊆ (herringChain s).coords) (n : ℕ) :
    v ∈ herringGroup.subgroups n ↔ v ∈ (herringChain s).subgroups n :=
  mem_herringChain_subgroups_iff hv n

theorem mem_herringGroup_complementUnion_iff {v : ℕ →₀ ZMod 2} :
    v ∈ herringGroup.complementUnion ↔ ∃ i : ℕ, basisVector i = v := by
  rw [TaggedAbelianGroup.mem_complementUnion_iff]
  have hv_supp : v.support ⊆ (herringChain (vecStage v)).coords := support_subset_vecStage v
  have h1 : (∀ n : ℕ, v ∉ herringGroup.subgroups n) ↔
      (∀ n : ℕ, v ∉ (herringChain (vecStage v)).subgroups n) :=
    forall_congr' fun n ↦ not_congr (mem_herringGroup_subgroups_iff hv_supp n)
  rw [h1, ← (herringChain (vecStage v)).mem_coordBasisSet_iff hv_supp, mem_coordBasisSet_iff]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_, hi⟩⟩
  subst hi
  have h2 := support_subset_vecStage (basisVector i)
  rwa [support_basisVector, Finset.singleton_subset_iff] at h2

/-- Equivalence $\mathbb{N} \simeq X$ between coordinate indices and
$X = \mathrm{herringGroup.complementUnion}$. -/
def herringBasisEquiv : ℕ ≃ herringGroup.complementUnion where
  toFun i := ⟨basisVector i, mem_herringGroup_complementUnion_iff.mpr ⟨i, rfl⟩⟩
  invFun x := basisIndex x.1
  left_inv i := basisIndex_basisVector i
  right_inv x := by
    ext1; rcases mem_herringGroup_complementUnion_iff.mp x.2 with ⟨i, hi⟩
    dsimp; rw [← hi, basisIndex_basisVector]

/-- **Proposition 3.3(1) (`main.tex:350`)**: $X := M \setminus \bigcup \{U_n^M : n \in \omega\}$
(`herringGroup.complementUnion`) is a basis for $(\mathbb{N} \to_0 \mathrm{ZMod}\; 2, +, 0)$. -/
def herringBasis : Module.Basis herringGroup.complementUnion (ZMod 2) (ℕ →₀ ZMod 2) :=
  Module.Basis.ofRepr (Finsupp.domLCongr herringBasisEquiv)

@[simp]
theorem herringBasis_apply (x : herringGroup.complementUnion) : herringBasis x = x.1 := by
  change (Finsupp.domLCongr herringBasisEquiv).symm (Finsupp.single x 1) = x.1
  have h : (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) herringBasisEquiv).symm
      (Finsupp.single x 1) = Finsupp.single (herringBasisEquiv.symm x) 1 := by simp
  rw [h]; exact congrArg Subtype.val (herringBasisEquiv.apply_symm_apply x)

/-- Limit coordinate equivalence relation $E^{M^*}$ on $\mathbb{N}$. -/
def herringCoordRel (i j : ℕ) : Prop := (herringChain (max i j + 1)).coordRel i j

theorem herringCoordRel_iff {s i j : ℕ} (hi : i < s) (hj : j < s) :
    herringCoordRel i j ↔ (herringChain s).coordRel i j := by
  have hi_s : i ∈ (herringChain s).coords := by rw [herringChain_coords, Finset.mem_range]; exact hi
  have hj_s : j ∈ (herringChain s).coords := by rw [herringChain_coords, Finset.mem_range]; exact hj
  have hi_m : i ∈ (herringChain (max i j + 1)).coords := by
    rw [herringChain_coords, Finset.mem_range]; omega
  have hj_m : j ∈ (herringChain (max i j + 1)).coords := by
    rw [herringChain_coords, Finset.mem_range]; omega
  have h1 := (herringChain_mono (le_max_left s (max i j + 1))).2 hi_s hj_s
  have h2 := (herringChain_mono (le_max_right s (max i j + 1))).2 hi_m hj_m
  exact h2.symm.trans h1

theorem herringCoordRel_iseqv : Equivalence herringCoordRel where
  refl i := (herringChain (max i i + 1)).coordRel_iseqv.refl i
  symm {i j} h := by
    rw [herringCoordRel_iff (s := max i j + 1) (by omega) (by omega)] at h ⊢
    exact (herringChain (max i j + 1)).coordRel_iseqv.symm h
  trans {i j k} h₁ h₂ := by
    let s := max (max i j) k + 1
    rw [herringCoordRel_iff (s := s) (by omega) (by omega)] at h₁ h₂ ⊢
    exact (herringChain s).coordRel_iseqv.trans h₁ h₂

/-- The limit equivalence relation $E = E^{M^*}$ on $X = \mathrm{herringGroup.complementUnion}$
(`main.tex:418-420`). -/
def herringSetoid : Setoid herringGroup.complementUnion where
  r x y := herringCoordRel (basisIndex x.1) (basisIndex y.1)
  iseqv :=
    ⟨fun _ ↦ herringCoordRel_iseqv.refl _,
      fun h ↦ herringCoordRel_iseqv.symm h,
      fun h₁ h₂ ↦ herringCoordRel_iseqv.trans h₁ h₂⟩

private theorem not_herringCoordRel_two_mul {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    ¬herringCoordRel (2 * k₁) (2 * k₂) := by
  intro hrel
  let s := 2 * k₂
  have hrel_s : (herringChain (s + 1)).coordRel (2 * k₁) s :=
    (herringCoordRel_iff (s := s + 1) (by omega) (by omega)).mp hrel
  have heven : s % 2 = 0 := Nat.mul_mod_right 2 k₂
  have hstep : herringChain (s + 1) =
      (herringChain s).extendFresh s (herringChain_coords s) := by
    rw [herringChain_succ]; dsimp [herringStepVal]; split_ifs; rfl
  rw [hstep] at hrel_s
  exact (herringChain s).not_coordRel_extendFresh_of_lt s (herringChain_coords s)
    (by omega) hrel_s

/-- **Claim 1 (`main.tex:423-429`)**: The quotient $X / E$ (`Quotient herringSetoid`) is
infinite. -/
theorem herring_claim1_quotient_infinite : Infinite (Quotient herringSetoid) := by
  refine Infinite.of_injective
    (fun k : ℕ ↦ Quotient.mk herringSetoid (herringBasisEquiv (2 * k))) ?_
  intro k₁ k₂ heq
  have hr : herringSetoid.r (herringBasisEquiv (2 * k₁)) (herringBasisEquiv (2 * k₂)) :=
    Quotient.exact heq
  change herringCoordRel (basisIndex (basisVector (2 * k₁)))
    (basisIndex (basisVector (2 * k₂))) at hr
  rw [basisIndex_basisVector, basisIndex_basisVector] at hr
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (not_herringCoordRel_two_mul hlt hr).elim
  · rfl
  · exact (not_herringCoordRel_two_mul hgt (herringCoordRel_iseqv.symm hr)).elim

/-! #### 4.3. Claim 2 (`herring_claim2_liftsToAut`) and Proposition 3.3 -/

private def herringClass (i : ℕ) : Quotient herringSetoid :=
  Quotient.mk herringSetoid (herringBasisEquiv i)

private theorem herringClass_eq_iff {i j : ℕ} :
    herringClass i = herringClass j ↔ herringCoordRel i j := by
  rw [herringClass, herringClass, Quotient.eq]
  change herringCoordRel (basisIndex (basisVector i)) (basisIndex (basisVector j)) ↔ _
  rw [basisIndex_basisVector, basisIndex_basisVector]

/-- Finite partial $L_{XE}$-automorphism state in the back-and-forth system $\mathcal{F}_h$ of
Claim 2 (`main.tex:435-438`). -/
private structure BackForthState (h : Equiv.Perm (Quotient herringSetoid)) where
  dom : Finset ℕ
  swaps : List (ℕ × ℕ)
  sub_iff : ∀ (n : ℕ) ⦃v : ℕ →₀ ZMod 2⦄, v.support ⊆ dom →
    (Finsupp.domCongr (permOfSwaps swaps) v ∈ herringGroup.subgroups n ↔
      v ∈ herringGroup.subgroups n)
  quot_eq : ∀ i ∈ dom, herringClass (permOfSwaps swaps i) = h (herringClass i)

private def emptyState (h : Equiv.Perm (Quotient herringSetoid)) : BackForthState h where
  dom := ∅
  swaps := []
  sub_iff n v hv := by
    have hv0 : v = 0 := Finsupp.support_eq_empty.mp (Finset.subset_empty.mp hv)
    subst hv0; simp
  quot_eq i hi := (Finset.notMem_empty i hi).elim

private def symmState {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) : BackForthState h.symm where
  dom := S.dom.map (permOfSwaps S.swaps).toEmbedding
  swaps := S.swaps.reverse
  sub_iff n w hw := by
    rw [permOfSwaps_reverse]
    let e := permOfSwaps S.swaps
    have hv_supp : (Finsupp.domCongr e.symm w).support ⊆ S.dom := by
      rw [support_domCongr]; rintro i hi
      rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      rcases Finset.mem_map.mp (hw hj) with ⟨a, ha, rfl⟩
      change e.symm (e a) ∈ S.dom; rwa [e.symm_apply_apply]
    have h1 := (S.sub_iff n hv_supp).symm
    rwa [domCongr_apply_symm] at h1
  quot_eq j hj := by
    rw [permOfSwaps_reverse]
    rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    change herringClass ((permOfSwaps S.swaps).symm (permOfSwaps S.swaps i)) =
      h.symm (herringClass (permOfSwaps S.swaps i))
    rw [Equiv.symm_apply_apply, S.quot_eq i hi, Equiv.symm_apply_apply]

private def forthTarget {h : Equiv.Perm (Quotient herringSetoid)} (i₀ : ℕ) : ℕ :=
  basisIndex (Classical.choose (Quotient.exists_rep (h (herringClass i₀)))).1

private theorem herringClass_forthTarget {h : Equiv.Perm (Quotient herringSetoid)} (i₀ : ℕ) :
    herringClass (forthTarget (h := h) i₀) = h (herringClass i₀) := by
  let y := Classical.choose (Quotient.exists_rep (h (herringClass i₀)))
  have hy : Quotient.mk herringSetoid y = h (herringClass i₀) :=
    Classical.choose_spec (Quotient.exists_rep (h (herringClass i₀)))
  change Quotient.mk herringSetoid (herringBasisEquiv (herringBasisEquiv.symm y)) = _
  rw [herringBasisEquiv.apply_symm_apply, hy]

private def forthStageBound {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (i₀ : ℕ) : ℕ :=
  max (max (S.dom.sup id) ((S.dom.map (permOfSwaps S.swaps).toEmbedding).sup id))
    (max i₀ (forthTarget (h := h) i₀)) + 1

private def forthTaskIndex {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (i₀ : ℕ) : ℕ :=
  Classical.choose
    (exists_decodeTask_ge S.dom S.swaps i₀ (forthTarget (h := h) i₀) (forthStageBound S i₀))

private theorem forthTaskIndex_spec {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (i₀ : ℕ) :
    forthTaskIndex S i₀ ≥ forthStageBound S i₀ ∧
      ∃ rep : ℕ, decodeTask (forthTaskIndex S i₀) =
        (S.dom, S.swaps, i₀, forthTarget (h := h) i₀, rep) :=
  Classical.choose_spec
    (exists_decodeTask_ge S.dom S.swaps i₀ (forthTarget (h := h) i₀) (forthStageBound S i₀))

private theorem isValidStep_forth {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (i₀ : ℕ) (hi₀ : i₀ ∉ S.dom) :
    let s := 2 * forthTaskIndex S i₀ + 1
    IsValidStep (herringChain s) S.dom S.swaps i₀ (forthTarget (h := h) i₀) := by
  intro s
  have hge : forthStageBound S i₀ ≤ forthTaskIndex S i₀ := (forthTaskIndex_spec S i₀).1
  have hN : forthStageBound S i₀ ≤ s := by omega
  dsimp [forthStageBound] at hN
  have hIA : S.dom ⊆ (herringChain s).coords := by
    rw [herringChain_coords]; intro a ha; rw [Finset.mem_range]
    have : a ≤ S.dom.sup id := Finset.le_sup (f := id) ha
    omega
  have hi₀_mem : i₀ ∈ (herringChain s).coords := by
    rw [herringChain_coords, Finset.mem_range]; omega
  have hIB : S.dom.map (permOfSwaps S.swaps).toEmbedding ⊆ (herringChain s).coords := by
    rw [herringChain_coords]; intro b hb; rw [Finset.mem_range]
    have : b ≤ (S.dom.map (permOfSwaps S.swaps).toEmbedding).sup id := Finset.le_sup (f := id) hb
    omega
  have hy₀_mem : forthTarget (h := h) i₀ ∈ (herringChain s).coords := by
    rw [herringChain_coords, Finset.mem_range]; omega
  refine ⟨hIA, hi₀_mem, hi₀, hIB, hy₀_mem, fun n v hv ↦ ?_⟩
  have hv_s : v.support ⊆ (herringChain s).coords := hv.trans hIA
  have hev_s : (Finsupp.domCongr (permOfSwaps S.swaps) v).support ⊆ (herringChain s).coords := by
    rw [support_domCongr]; exact (Finset.map_subset_map.mpr hv).trans hIB
  rw [← mem_herringGroup_subgroups_iff hev_s n, ← mem_herringGroup_subgroups_iff hv_s n]
  exact S.sub_iff n hv

private theorem herringChain_forth_eq {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (i₀ : ℕ) (hi₀ : i₀ ∉ S.dom) :
    let s := 2 * forthTaskIndex S i₀ + 1
    herringChain (s + 1) =
      extendOnePoint (herringChain s) s (herringChain_coords s) S.dom S.swaps i₀
        (forthTarget (h := h) i₀) (isValidStep_forth S i₀ hi₀) := by
  intro s
  have hodd : s % 2 ≠ 0 := by omega
  have hdiv : s / 2 = forthTaskIndex S i₀ := by omega
  rcases (forthTaskIndex_spec S i₀).2 with ⟨rep, hdec⟩
  rw [herringChain_succ, hdiv, hdec]
  have hv := isValidStep_forth S i₀ hi₀
  dsimp [herringStepVal]; split_ifs with h1 <;> [exact (hodd h1).elim; rfl]

/-- Forth step of Claim 2 (`main.tex:441-459`): extending $S \in \mathcal{F}_h$ to $i_0$. -/
private def forthStep {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (i₀ : ℕ) : BackForthState h :=
  if hi₀ : i₀ ∈ S.dom then S
  else
    let k := forthTaskIndex S i₀
    let s := 2 * k + 1
    let y₀ := forthTarget (h := h) i₀
    let hv : IsValidStep (herringChain s) S.dom S.swaps i₀ y₀ := isValidStep_forth S i₀ hi₀
    have hstep : herringChain (s + 1) =
        extendOnePoint (herringChain s) s (herringChain_coords s) S.dom S.swaps i₀ y₀ hv :=
      herringChain_forth_eq S i₀ hi₀
    { dom := insert i₀ S.dom
      swaps := stepSwaps S.swaps i₀ s
      sub_iff := fun n v hv_supp ↦ by
        have h1 : v.support ⊆ (herringChain (s + 1)).coords := by
          rw [herringChain_coords]
          have hsub : insert i₀ S.dom ⊆ (herringChain s).coords :=
            Finset.insert_subset_iff.mpr ⟨hv.hi₀, hv.hIA⟩
          have hsub' : (herringChain s).coords ⊆ Finset.range (s + 1) := by
            rw [herringChain_coords]; exact Finset.range_mono (by omega)
          exact hv_supp.trans (hsub.trans hsub')
        have h2 : (Finsupp.domCongr (permOfSwaps (stepSwaps S.swaps i₀ s)) v).support ⊆
            (herringChain (s + 1)).coords := by
          rw [support_domCongr]
          refine (Finset.map_subset_map.mpr hv_supp).trans ?_
          rw [map_insert_stepSwaps (herringChain_coords s) hv, herringChain_coords,
            Finset.insert_subset_iff]
          refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have hIB := hv.hIB
          rw [herringChain_coords] at hIB
          exact hIB.trans (Finset.range_mono (by omega))
        rw [mem_herringGroup_subgroups_iff h2 n, mem_herringGroup_subgroups_iff h1 n, hstep]
        exact extendOnePoint_subgroups (herringChain s) s (herringChain_coords s)
          S.dom S.swaps i₀ y₀ hv n hv_supp
      quot_eq := fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with h_eq | ha_dom
        · rw [h_eq]
          have hrel_step : (herringChain (s + 1)).coordRel
              (permOfSwaps (stepSwaps S.swaps i₀ s) i₀) y₀ := by
            rw [hstep]
            exact extendOnePoint_coordRel_new (herringChain s) s (herringChain_coords s)
              S.dom S.swaps i₀ y₀ hv
          have hes : permOfSwaps (stepSwaps S.swaps i₀ s) i₀ < s + 1 := by
            rw [permOfSwaps_stepSwaps_i₀]; omega
          have hy₀_lt : y₀ < s + 1 := by
            have hy := hv.hy₀; rw [herringChain_coords, Finset.mem_range] at hy; omega
          have hrel : herringCoordRel (permOfSwaps (stepSwaps S.swaps i₀ s) i₀) y₀ :=
            (herringCoordRel_iff hes hy₀_lt).mpr hrel_step
          rw [herringClass_eq_iff.mpr hrel, herringClass_forthTarget]
        · rw [permOfSwaps_stepSwaps_of_mem (herringChain_coords s) hv ha_dom]
          exact S.quot_eq a ha_dom }

private theorem subset_dom_forthStep {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (i₀ : ℕ) : S.dom ⊆ (forthStep S i₀).dom := by
  dsimp [forthStep]; split_ifs <;> [exact Finset.Subset.refl _; exact Finset.subset_insert _ _]

private theorem mem_dom_forthStep {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (i₀ : ℕ) : i₀ ∈ (forthStep S i₀).dom := by
  dsimp [forthStep]; split_ifs with hi₀ <;> [exact hi₀; exact Finset.mem_insert_self _ _]

private theorem permOfSwaps_forthStep_of_mem {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (i₀ : ℕ) {a : ℕ} (ha : a ∈ S.dom) :
    permOfSwaps (forthStep S i₀).swaps a = permOfSwaps S.swaps a := by
  dsimp [forthStep]; split_ifs with hi₀
  · rfl
  · exact permOfSwaps_stepSwaps_of_mem (herringChain_coords _) (isValidStep_forth S i₀ hi₀) ha

/-- Back step of Claim 2: extending $S \in \mathcal{F}_h$ so its image includes $j_0 \in \mathbb{N}$
by applying `forthStep` to `symmState S`. -/
private def backStep {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (j₀ : ℕ) : BackForthState h :=
  symmState (forthStep (symmState S) j₀)

private theorem subset_dom_backStep {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (j₀ : ℕ) : S.dom ⊆ (backStep S j₀).dom := by
  intro a ha
  let T := forthStep (symmState S) j₀
  change a ∈ T.dom.map (permOfSwaps T.swaps).toEmbedding
  have hb_symm : permOfSwaps S.swaps a ∈ (symmState S).dom := Finset.mem_map_of_mem _ ha
  have hb_T : permOfSwaps S.swaps a ∈ T.dom := subset_dom_forthStep (symmState S) j₀ hb_symm
  rw [Finset.mem_map]
  refine ⟨permOfSwaps S.swaps a, hb_T, ?_⟩
  change permOfSwaps T.swaps (permOfSwaps S.swaps a) = a
  rw [permOfSwaps_forthStep_of_mem (symmState S) j₀ hb_symm]
  change permOfSwaps S.swaps.reverse (permOfSwaps S.swaps a) = a
  rw [permOfSwaps_reverse, Equiv.symm_apply_apply]

private theorem permOfSwaps_backStep_of_mem {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (j₀ : ℕ) {a : ℕ} (ha : a ∈ S.dom) :
    permOfSwaps (backStep S j₀).swaps a = permOfSwaps S.swaps a := by
  let T := forthStep (symmState S) j₀
  change permOfSwaps T.swaps.reverse a = permOfSwaps S.swaps a
  rw [permOfSwaps_reverse]
  have hb_symm : permOfSwaps S.swaps a ∈ (symmState S).dom := Finset.mem_map_of_mem _ ha
  have heq : permOfSwaps T.swaps (permOfSwaps S.swaps a) = a := by
    rw [permOfSwaps_forthStep_of_mem (symmState S) j₀ hb_symm]
    change permOfSwaps S.swaps.reverse (permOfSwaps S.swaps a) = a
    rw [permOfSwaps_reverse, Equiv.symm_apply_apply]
  exact (Equiv.symm_apply_eq (permOfSwaps T.swaps)).mpr heq.symm

private theorem exists_mem_dom_backStep {h : Equiv.Perm (Quotient herringSetoid)}
    (S : BackForthState h) (j₀ : ℕ) :
    ∃ i ∈ (backStep S j₀).dom, permOfSwaps (backStep S j₀).swaps i = j₀ := by
  let T := forthStep (symmState S) j₀
  have hj₀ : j₀ ∈ T.dom := mem_dom_forthStep (symmState S) j₀
  refine ⟨permOfSwaps T.swaps j₀, Finset.mem_map_of_mem _ hj₀, ?_⟩
  change permOfSwaps T.swaps.reverse (permOfSwaps T.swaps j₀) = j₀
  rw [permOfSwaps_reverse, Equiv.symm_apply_apply]

private def bfSeq (h : Equiv.Perm (Quotient herringSetoid)) : ℕ → BackForthState h
  | 0 => emptyState h
  | m + 1 => backStep (forthStep (bfSeq h m) m) m

private theorem bfSeq_dom_subset_succ (h : Equiv.Perm (Quotient herringSetoid)) (m : ℕ) :
    (bfSeq h m).dom ⊆ (bfSeq h (m + 1)).dom :=
  (subset_dom_forthStep (bfSeq h m) m).trans (subset_dom_backStep _ m)

private theorem bfSeq_dom_mono {h : Equiv.Perm (Quotient herringSetoid)} {m t : ℕ}
    (hmt : m ≤ t) : (bfSeq h m).dom ⊆ (bfSeq h t).dom := by
  induction hmt with
  | refl => exact Finset.Subset.refl _
  | @step k _ ih => exact ih.trans (bfSeq_dom_subset_succ h k)

private theorem mem_bfSeq_dom (h : Equiv.Perm (Quotient herringSetoid)) (i : ℕ) :
    i ∈ (bfSeq h (i + 1)).dom :=
  subset_dom_backStep (forthStep (bfSeq h i) i) i (mem_dom_forthStep (bfSeq h i) i)

private theorem permOfSwaps_bfSeq_succ {h : Equiv.Perm (Quotient herringSetoid)}
    (m : ℕ) {a : ℕ} (ha : a ∈ (bfSeq h m).dom) :
    permOfSwaps (bfSeq h (m + 1)).swaps a = permOfSwaps (bfSeq h m).swaps a := by
  change permOfSwaps (backStep (forthStep (bfSeq h m) m) m).swaps a = _
  rw [permOfSwaps_backStep_of_mem _ m (subset_dom_forthStep (bfSeq h m) m ha),
    permOfSwaps_forthStep_of_mem (bfSeq h m) m ha]

private theorem permOfSwaps_bfSeq_eq {h : Equiv.Perm (Quotient herringSetoid)}
    {m t : ℕ} (hmt : m ≤ t) {a : ℕ} (ha : a ∈ (bfSeq h m).dom) :
    permOfSwaps (bfSeq h t).swaps a = permOfSwaps (bfSeq h m).swaps a := by
  induction hmt with
  | refl => rfl
  | @step k hmk ih => rw [permOfSwaps_bfSeq_succ k (bfSeq_dom_mono hmk ha), ih]

private def liftCoordFun (h : Equiv.Perm (Quotient herringSetoid)) (i : ℕ) : ℕ :=
  permOfSwaps (bfSeq h (i + 1)).swaps i

private theorem liftCoordFun_eq_of_mem {h : Equiv.Perm (Quotient herringSetoid)}
    {m i : ℕ} (hi : i ∈ (bfSeq h m).dom) :
    liftCoordFun h i = permOfSwaps (bfSeq h m).swaps i := by
  have h1 := permOfSwaps_bfSeq_eq (le_max_left (i + 1) m) (mem_bfSeq_dom h i)
  have h2 := permOfSwaps_bfSeq_eq (le_max_right (i + 1) m) hi
  exact h1.symm.trans h2

private theorem bijective_liftCoordFun (h : Equiv.Perm (Quotient herringSetoid)) :
    Function.Bijective (liftCoordFun h) := by
  refine ⟨fun i₁ i₂ heq ↦ ?_, fun j ↦ ?_⟩
  · let t := max (i₁ + 1) (i₂ + 1)
    have h₁ : i₁ ∈ (bfSeq h t).dom :=
      bfSeq_dom_mono (le_max_left (i₁ + 1) (i₂ + 1)) (mem_bfSeq_dom h i₁)
    have h₂ : i₂ ∈ (bfSeq h t).dom :=
      bfSeq_dom_mono (le_max_right (i₁ + 1) (i₂ + 1)) (mem_bfSeq_dom h i₂)
    rw [liftCoordFun_eq_of_mem h₁, liftCoordFun_eq_of_mem h₂] at heq
    exact (permOfSwaps (bfSeq h t).swaps).injective heq
  · rcases exists_mem_dom_backStep (forthStep (bfSeq h j) j) j with ⟨i, hi, hij⟩
    change i ∈ (bfSeq h (j + 1)).dom at hi
    change permOfSwaps (bfSeq h (j + 1)).swaps i = j at hij
    exact ⟨i, (liftCoordFun_eq_of_mem hi).trans hij⟩

private def liftCoordPerm (h : Equiv.Perm (Quotient herringSetoid)) : Equiv.Perm ℕ :=
  Equiv.ofBijective (liftCoordFun h) (bijective_liftCoordFun h)

@[simp]
private theorem liftCoordPerm_apply (h : Equiv.Perm (Quotient herringSetoid)) (i : ℕ) :
    liftCoordPerm h i = liftCoordFun h i := rfl

private theorem liftCoordPerm_domCongr_mem_iff (h : Equiv.Perm (Quotient herringSetoid))
    (n : ℕ) (v : ℕ →₀ ZMod 2) :
    Finsupp.domCongr (liftCoordPerm h) v ∈ herringGroup.subgroups n ↔
      v ∈ herringGroup.subgroups n := by
  let m := v.support.sup id + 1
  have hv_dom : v.support ⊆ (bfSeq h m).dom := fun i hi ↦
    bfSeq_dom_mono (Nat.succ_le_succ (Finset.le_sup (f := id) hi)) (mem_bfSeq_dom h i)
  have hdom_eq : Finsupp.domCongr (liftCoordPerm h) v =
      Finsupp.domCongr (permOfSwaps (bfSeq h m).swaps) v :=
    domCongr_eq_of_eqOn fun i hi ↦
      (liftCoordPerm_apply h i).trans (liftCoordFun_eq_of_mem (hv_dom hi))
  rw [hdom_eq]; exact (bfSeq h m).sub_iff n hv_dom

private def liftAut (h : Equiv.Perm (Quotient herringSetoid)) : herringGroup.Aut where
  toAddEquiv := Finsupp.domCongr (liftCoordPerm h)
  map_mem_iff' := liftCoordPerm_domCongr_mem_iff h

@[simp]
private theorem liftAut_basisVector (h : Equiv.Perm (Quotient herringSetoid)) (i : ℕ) :
    liftAut h (basisVector i) = basisVector (liftCoordFun h i) := by
  change Finsupp.domCongr (liftCoordPerm h) (basisVector i) = _
  rw [domCongr_basisVector, liftCoordPerm_apply]

/-- **Claim 2 (`main.tex:432-461`)**: Every permutation $h \in \mathrm{Sym}(X / E)$ lifts to an
automorphism of `herringGroup`. -/
theorem herring_claim2_liftsToAut (h : Equiv.Perm (Quotient herringSetoid)) :
    herringGroup.LiftsToAut herringSetoid h := by
  rw [TaggedAbelianGroup.liftsToAut_iff]
  refine ⟨liftAut h, fun v ↦ (liftAut h).map_mem_complementUnion_iff v, fun x ↦ ?_⟩
  rcases mem_herringGroup_complementUnion_iff.mp x.2 with ⟨i, hi⟩
  have hx : x = herringBasisEquiv i := Subtype.ext hi.symm
  have hσx : (⟨liftAut h x.1, ((liftAut h).map_mem_complementUnion_iff x.1).2 x.2⟩ :
      herringGroup.complementUnion) = herringBasisEquiv (liftCoordFun h i) := by
    apply Subtype.ext
    change liftAut h x.1 = basisVector (liftCoordFun h i)
    rw [← hi, liftAut_basisVector]
  rw [hσx, hx]
  exact (bfSeq h (i + 1)).quot_eq i (mem_bfSeq_dom h i)

/-- **Proposition 3.3 (, `main.tex:348-353`)**: There exists a tagged abelian
group $M$ on universe $\bigoplus_\omega \mathbb{F}_2$ (`ℕ →₀ ZMod 2`) such that:
1. $X := M \setminus \bigcup \{U_n^M : n \in \omega\}$ (`M.complementUnion`) is a basis for the
   $\mathbb{F}_2$-vector space $(\mathbb{N} \to_0 \mathrm{ZMod}\; 2, +, 0)$, and
2. there is an equivalence relation $E$ on $X$ with infinitely many classes such that every
   $h \in \mathrm{Sym}(X / E)$ lifts to some $\sigma \in \mathrm{Aut}(M)$. -/
theorem proposition_3_3_herring :
    ∃ (M : TaggedAbelianGroup (ℕ →₀ ZMod 2))
      (B : Module.Basis M.complementUnion (ZMod 2) (ℕ →₀ ZMod 2))
      (E : Setoid M.complementUnion),
      (∀ x : M.complementUnion, B x = x.1) ∧
      Infinite (Quotient E) ∧
      ∀ h : Equiv.Perm (Quotient E), M.LiftsToAut E h :=
  ⟨herringGroup, herringBasis, herringSetoid, herringBasis_apply,
    herring_claim1_quotient_infinite, herring_claim2_liftsToAut⟩

end Papers.arxiv_2202_07452
