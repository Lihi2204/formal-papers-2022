module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kariane Calta and Lauren L. Rose, "Determinantal Conditions for Modules of Generalized Splines",
   arXiv:2208.13062 (v1), https://arxiv.org/abs/2208.13062 (DOI: 10.1142/s0219498824502360).
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.RingTheory.Coherent.Semihereditary
public import Papers.arxiv_2208_13062.Defs

/-!
# Flow-Up Class Bases for Submodules and Generalized Spline Modules

Formalization of Section 3 of Kariane Calta and Lauren L. Rose, *Determinantal Conditions for
Modules of Generalized Splines* (arXiv:2208.13062), together with its generalization to Bézout
domains via coherent ring theory:

1. **Nonemptiness of flow-up classes**: over an integral domain, every flow-up class of a
   generalized spline module with nonzero edge labels is nonempty
   (`Papers.arxiv_2208_13062.zeroFlowUpClass_splineModule_nonempty`,
   `Papers.arxiv_2208_13062.flowUpClass_splineModule_nonempty`).
2. **Leading-term reduction and minimal flow-up bases**: subtracting a scalar multiple of a minimal
   element of $\mathcal{F}_i$ pushes any element of $\mathcal{F}_i$ into a higher flow-up class or
   to zero (`Papers.arxiv_2208_13062.exists_sub_smul_mem_higher_flowUpClass`). Consequently, any
   family of minimal elements forms a flow-up class basis
   (`Papers.arxiv_2208_13062.isFlowUpBasis_of_isMinimalFlowUp`), and any submodule of $R^n$ with
   principal leading-term ideals admits a flow-up basis over its nonempty classes
   (`Papers.arxiv_2208_13062.hasFlowUpBasis_of_isPrincipal_leadingTermIdeal`,
   `Papers.arxiv_2208_13062.exists_generalFlowUpBasis_of_isPrincipal`,
   `Papers.arxiv_2208_13062.exists_generalFlowUpBasis_of_isPrincipalIdealRing`).
3. **Generalized spline modules over PIDs and Bézout domains**: over a principal ideal domain, every
   generalized spline module is free and, when all edge labels are nonzero, admits a flow-up class
   basis (`Papers.arxiv_2208_13062.isFlowUpBasis_splineModule_of_isMinimalFlowUp`,
   `Papers.arxiv_2208_13062.hasFlowUpBasis_splineModule_of_isPrincipalIdealRing`,
   `Papers.arxiv_2208_13062.moduleFree_splineModule_of_isPrincipalIdealRing`). Over any coherent
   ring, generalized spline modules and their leading-term ideals are finitely generated
   (`Papers.arxiv_2208_13062.splineModule_fg_of_isCoherentRing`,
   `Papers.arxiv_2208_13062.leadingTermIdeal_fg_of_isCoherentRing`), whence over any Bézout domain
   every generalized spline module is free and, when all edge labels are nonzero, admits a flow-up
   class basis (`Papers.arxiv_2208_13062.hasFlowUpBasis_splineModule_of_isBezout`,
   `Papers.arxiv_2208_13062.moduleFree_splineModule_of_isBezout`).

## Main declarations

* `Papers.arxiv_2208_13062.zeroFlowUpClass_splineModule_nonempty`,
  `Papers.arxiv_2208_13062.flowUpClass_splineModule_nonempty`: nonemptiness of flow-up classes of
  generalized spline modules.
* `Papers.arxiv_2208_13062.exists_sub_smul_mem_higher_flowUpClass`: leading-term elimination step.
* `Papers.arxiv_2208_13062.hasFlowUpBasis_iff_exists_set`,
  `Papers.arxiv_2208_13062.isFlowUpBasis_of_isMinimalFlowUp`,
  `Papers.arxiv_2208_13062.hasFlowUpBasis_of_isPrincipal_leadingTermIdeal`,
  `Papers.arxiv_2208_13062.exists_generalFlowUpBasis_of_isPrincipal`,
  `Papers.arxiv_2208_13062.exists_generalFlowUpBasis_of_isPrincipalIdealRing`: existence and
  characterization of flow-up bases for submodules of $R^n$.
* `Papers.arxiv_2208_13062.isFlowUpBasis_splineModule_of_isMinimalFlowUp`,
  `Papers.arxiv_2208_13062.hasFlowUpBasis_splineModule_of_isPrincipalIdealRing`,
  `Papers.arxiv_2208_13062.moduleFree_splineModule_of_isPrincipalIdealRing`,
  `Papers.arxiv_2208_13062.exists_basis_splineModule_of_isPrincipalIdealRing`: freeness and
  flow-up class bases for generalized spline modules over PIDs.
* `Papers.arxiv_2208_13062.splineModule_fg_of_isCoherentRing`,
  `Papers.arxiv_2208_13062.leadingTermIdeal_fg_of_isCoherentRing`,
  `Papers.arxiv_2208_13062.hasFlowUpBasis_splineModule_of_isBezout`,
  `Papers.arxiv_2208_13062.moduleFree_splineModule_of_isBezout`: coherence, finite generation, and
  flow-up class bases for generalized spline modules over Bézout domains.

## Source correspondence

* Section 2 (Preliminaries):
  - Remark 2.2(3) (`moduleFree_splineModule_of_isPrincipalIdealRing`,
    `exists_basis_splineModule_of_isPrincipalIdealRing`).
  - Definition 2.3(4) (`hasFlowUpBasis_iff_exists_set`).
* Section 3 (Flow-up Class Bases):
  - Lemma 3.1 (`zeroFlowUpClass_splineModule_nonempty`, `flowUpClass_splineModule_nonempty`).
  - Lemma 3.5 (`\label{lem:flowup}` — `exists_sub_smul_mem_higher_flowUpClass`).
  - Theorem 3.6 (`\label{fcbasis}` — `isFlowUpBasis_of_isMinimalFlowUp`,
    `isFlowUpBasis_splineModule_of_isMinimalFlowUp`,
    `hasFlowUpBasis_splineModule_of_isPrincipalIdealRing`,
    `moduleFree_splineModule_of_isPrincipalIdealRing`,
    `exists_basis_splineModule_of_isPrincipalIdealRing`).
  - Remark following Theorem 3.6 (`hasFlowUpBasis_of_isPrincipal_leadingTermIdeal`,
    `exists_generalFlowUpBasis_of_isPrincipal`,
    `exists_generalFlowUpBasis_of_isPrincipalIdealRing`).

## Formalization Notes

* In Lemma 3.1 and Theorem 3.6 (`main.tex`, lines 428–435 and
  469–477), nonemptiness of every flow-up class $\mathcal{F}_i$ requires all edge labels to be
  nonzero (a zero edge label forces the two adjacent vertices to agree, making the flow-up class at
  the larger vertex empty if its only constraints force it equal to an earlier zero vertex). We make
  the nonzero-edge-label hypothesis `(hA : ∀ e : G.edgeSet, A e ≠ 0)` explicit in
  `flowUpClass_splineModule_nonempty`, `hasFlowUpBasis_splineModule_of_isPrincipalIdealRing`, and
  `hasFlowUpBasis_splineModule_of_isBezout`, while `moduleFree_splineModule_of_isPrincipalIdealRing`
  and `moduleFree_splineModule_of_isBezout` hold without any nonzero-label assumption.
-/

@[expose] public section

namespace Papers.arxiv_2208_13062

/-! ### 1. Nonemptiness of flow-up classes for generalized spline modules -/

section NonemptyFlowUp

/-- The zero flow-up class of any generalized spline module is nonempty. -/
theorem zeroFlowUpClass_splineModule_nonempty {R : Type*} [CommRing R] {n : ℕ}
    (G : SimpleGraph (Fin n)) (A : G.edgeSet → R) :
    (zeroFlowUpClass (splineModule G A)).Nonempty :=
  ⟨0, mem_zeroFlowUpClass_iff.mpr rfl⟩

/-- Over an integral domain, every non-zero flow-up class of a generalized spline module on
$\mathrm{Fin}\,n$ with nonzero edge labels is nonempty. -/
theorem flowUpClass_splineModule_nonempty {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (G : SimpleGraph (Fin n)) (A : G.edgeSet → R) (hA : ∀ e : G.edgeSet, A e ≠ 0) (i : Fin n) :
    (flowUpClass (splineModule G A) i).Nonempty := by
  classical
  let inc : Set G.edgeSet := {e : G.edgeSet | i ∈ e.1}
  let val : R := ∏ᶠ e : inc, A e.1
  let f : Fin n → R := fun j ↦ if j = i then val else 0
  have hval_ne : val ≠ 0 := finprod_ne_zero fun e ↦ hA e.1
  have hf_mem : f ∈ splineModule G A := by
    rw [mem_splineModule_iff]
    intro u v huv
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    by_cases hu : u = i
    · have hv : v ≠ i := by
        intro hvi
        exact G.ne_of_adj huv (hu.trans hvi.symm)
      have he_inc : e ∈ inc := by
        change i ∈ s(u, v)
        rw [hu]
        exact Sym2.mem_mk_left i v
      let _ : Fintype inc := Fintype.ofFinite inc
      have hdvd : A e ∣ val := by
        change A e ∣ ∏ᶠ x : inc, A x.1
        rw [finprod_eq_prod_of_fintype]
        exact Finset.dvd_prod_of_mem (fun x : inc ↦ A x.1) (Finset.mem_univ ⟨e, he_inc⟩)
      simpa [f, hu, hv, e] using hdvd
    · by_cases hv : v = i
      · have he_inc : e ∈ inc := by
          change i ∈ s(u, v)
          rw [hv]
          exact Sym2.mem_mk_right u i
        let _ : Fintype inc := Fintype.ofFinite inc
        have hdvd : A e ∣ val := by
          change A e ∣ ∏ᶠ x : inc, A x.1
          rw [finprod_eq_prod_of_fintype]
          exact Finset.dvd_prod_of_mem (fun x : inc ↦ A x.1) (Finset.mem_univ ⟨e, he_inc⟩)
        simpa [f, hu, hv, e] using dvd_neg.mpr hdvd
      · simp [f, hu, hv]
  refine ⟨⟨f, hf_mem⟩, ?_⟩
  rw [mem_flowUpClass_iff]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · simp [f, ne_of_lt hj]
  · simpa [f] using hval_ne

end NonemptyFlowUp

/-! ### 2. Leading-term elimination and flow-up bases of submodules -/

section LeadingTermReduction

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Given $F \in \mathcal{F}_i$ and a minimal element $B$ of $\mathcal{F}_i$, there exists
$r \in R$ such that $F - r \cdot B$ is either zero or lies in a strictly higher flow-up class
$\mathcal{F}_k$ ($k > i$). -/
theorem exists_sub_smul_mem_higher_flowUpClass {M : Submodule R (Fin n → R)} {i : Fin n}
    {F B : M} (hF : F ∈ flowUpClass M i) (hB : IsMinimalFlowUp M i B) :
    ∃ r : R, F - r • B ∈ zeroFlowUpClass M ∨ ∃ k : Fin n, i < k ∧ F - r • B ∈ flowUpClass M k := by
  obtain ⟨r, hr⟩ := hB.dvd_of_mem_flowUpClass hF
  refine ⟨r, ?_⟩
  set J : M := F - r • B
  rcases mem_flowUpClass_or_zero M J with ⟨k, hk⟩ | h0
  · right
    refine ⟨k, ?_, hk⟩
    have hJ_le : ∀ j : Fin n, j ≤ i → (J : Fin n → R) j = 0 := by
      intro j hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · have hFj : (F : Fin n → R) j = 0 := (mem_flowUpClass_iff.mp hF).1 j hlt
        have hBj : (B : Fin n → R) j = 0 := (mem_flowUpClass_iff.mp hB.mem_flowUpClass).1 j hlt
        simp [J, hFj, hBj]
      · simp only [J, AddSubgroupClass.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [hr, mul_comm, sub_self]
    by_contra hnot
    exact (mem_flowUpClass_iff.mp hk).2 (hJ_le k (le_of_not_gt hnot))
  · exact Or.inl h0

/-- Any family selecting one minimal element from every nonempty flow-up class spans the entire
submodule $M \subseteq R^n$. -/
private theorem span_eq_top_of_isMinimalFlowUp_subtype {M : Submodule R (Fin n → R)}
    {B : {i : Fin n // (flowUpClass M i).Nonempty} → M}
    (hB : ∀ i : {i : Fin n // (flowUpClass M i).Nonempty}, IsMinimalFlowUp M i.1 (B i)) :
    Submodule.span R (Set.range B) = ⊤ := by
  have hmem_of_flowUp :
      ∀ (d : ℕ) (i : Fin n) (F : M), n - i.1 = d → F ∈ flowUpClass M i →
        F ∈ Submodule.span R (Set.range B) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i F hd hFi
      let idx : {j : Fin n // (flowUpClass M j).Nonempty} := ⟨i, ⟨F, hFi⟩⟩
      obtain ⟨r, hred⟩ := exists_sub_smul_mem_higher_flowUpClass hFi (hB idx)
      have hJ_mem : F - r • B idx ∈ Submodule.span R (Set.range B) := by
        rcases hred with h0 | ⟨k, hik, hk⟩
        · rw [mem_zeroFlowUpClass_iff.mp h0]
          exact Submodule.zero_mem _
        · have hlt : n - k.1 < d := by
            rw [← hd]
            exact Nat.sub_lt_sub_left i.2 hik
          exact ih (n - k.1) hlt k (F - r • B idx) rfl hk
      have hB_mem : r • B idx ∈ Submodule.span R (Set.range B) :=
        Submodule.smul_mem _ r (Submodule.subset_span ⟨idx, rfl⟩)
      have hF_eq : F = (F - r • B idx) + r • B idx := by
        abel
      rw [hF_eq]
      exact Submodule.add_mem _ hJ_mem hB_mem
  rw [eq_top_iff]
  intro F _
  rcases mem_flowUpClass_or_zero M F with ⟨i, hFi⟩ | h0
  · exact hmem_of_flowUp (n - i.1) i F rfl hFi
  · rw [mem_zeroFlowUpClass_iff.mp h0]
    exact Submodule.zero_mem _

/-- If the $i$-th flow-up class of $M \subseteq R^n$ is nonempty and its leading-term ideal is
principal, then $\mathcal{F}_i$ contains a minimal element. -/
private theorem exists_isMinimalFlowUp_of_isPrincipal {M : Submodule R (Fin n → R)} {i : Fin n}
    (hprinc : (leadingTermIdeal M i).IsPrincipal) (hne : (flowUpClass M i).Nonempty) :
    ∃ B : M, IsMinimalFlowUp M i B := by
  obtain ⟨g, hg⟩ := hprinc
  have hg_mem : g ∈ leadingTermIdeal M i := by
    rw [hg]
    exact Ideal.subset_span (Set.mem_singleton g)
  have hg_ne : g ≠ 0 := by
    intro hg0
    obtain ⟨F, hF⟩ := hne
    have hF_mem : (F : Fin n → R) i ∈ Ideal.span ({0} : Set R) := by
      have hmem : (F : Fin n → R) i ∈ Submodule.span R ({g} : Set R) := by
        rw [← hg]
        exact leadingTerm_mem_leadingTermIdeal hF
      simpa [hg0] using hmem
    rw [Ideal.span_singleton_zero, Ideal.mem_bot] at hF_mem
    exact (mem_flowUpClass_iff.mp hF).2 hF_mem
  rcases mem_leadingTermIdeal_iff_eq_zero_or_exists_mem_flowUpClass.mp hg_mem with
      h0 | ⟨B, hB, hBi⟩
  · exact absurd h0 hg_ne
  · refine ⟨B, ?_⟩
    rw [isMinimalFlowUp_iff]
    exact ⟨hB, by simpa [hBi] using hg.symm⟩

end LeadingTermReduction

/-- A submodule $M \subseteq R^n$ has a flow-up class basis if and only if there exists a subset
$S \subseteq M$ that is linearly independent over $R$, spans $M$, and contains a unique element
from each non-zero flow-up class $\mathcal{F}_i$. -/
theorem hasFlowUpBasis_iff_exists_set {R : Type*} [CommRing R] {n : ℕ}
    {M : Submodule R (Fin n → R)} :
    HasFlowUpBasis M ↔
      ∃ S : Set M, LinearIndependent R ((↑) : S → M) ∧ Submodule.span R S = ⊤ ∧
        ∀ i : Fin n, ∃! x : M, x ∈ S ∧ x ∈ flowUpClass M i := by
  rcases subsingleton_or_nontrivial R with _ | _
  · cases n with
    | zero =>
      constructor
      · intro _
        refine ⟨∅, linearIndependent_empty_type, ?_, fun i ↦ i.elim0⟩
        rw [eq_top_iff]
        intro x _
        have hx0 : x = 0 := by
          ext j
          exact j.elim0
        rw [hx0]
        exact Submodule.zero_mem _
      · intro _
        refine ⟨Fin.elim0, fun i ↦ i.elim0, (Module.isBasisFamily_iff Fin.elim0).mpr ?_⟩
        refine ⟨linearIndependent_empty_type, ?_⟩
        rw [eq_top_iff]
        intro x _
        have hx0 : x = 0 := by
          ext j
          exact j.elim0
        rw [hx0]
        exact Submodule.zero_mem _
    | succ k =>
      constructor
      · rintro ⟨B, hB⟩
        exact absurd (Subsingleton.elim ((B 0 : Fin (k + 1) → R) 0) 0) (hB.mem_flowUpClass 0).2
      · rintro ⟨_, _, _, huniq⟩
        exact absurd (Subsingleton.elim (((huniq 0).choose : Fin (k + 1) → R) 0) 0)
          (huniq 0).choose_spec.1.2.2
  · constructor
    · rintro ⟨B, hB⟩
      refine ⟨Set.range B, ?_, hB.isBasisFamily.span_eq, fun i ↦ ?_⟩
      · have hB_li : LinearIndependent R B := hB.isBasisFamily.linearIndependent
        let e : Fin n ≃ Set.range B := Equiv.ofInjective B hB_li.injective
        have hcoe : ((↑) : Set.range B → M) = B ∘ e.symm :=
          funext fun y ↦ congrArg Subtype.val (e.apply_symm_apply y).symm
        rw [hcoe]
        exact hB_li.comp e.symm e.symm.injective
      · refine ⟨B i, ⟨⟨i, rfl⟩, hB.mem_flowUpClass i⟩, ?_⟩
        rintro x ⟨⟨j, rfl⟩, hxj⟩
        have hji : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_flowUpClass M hne) (hB.mem_flowUpClass j) hxj
        rw [hji]
    · rintro ⟨S, hli, hspan, huniq⟩
      let B : Fin n → M := fun i ↦ (huniq i).choose
      have hrange : Set.range B = S := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          exact (huniq i).choose_spec.1.1
        · intro hx
          obtain ⟨i, hxi, _⟩ := existsUnique_flowUpClass_of_ne_zero (hli.ne_zero ⟨x, hx⟩)
          exact ⟨i, ((huniq i).unique ⟨hx, hxi⟩ (huniq i).choose_spec.1).symm⟩
      have hB_inj : Function.Injective B := by
        intro i j hij
        by_contra hne
        have hi : B i ∈ flowUpClass M i := (huniq i).choose_spec.1.2
        have hj : B i ∈ flowUpClass M j := by
          rw [hij]
          exact (huniq j).choose_spec.1.2
        exact Set.disjoint_left.mp (disjoint_flowUpClass M hne) hi hj
      let e : Fin n → S := fun i ↦ ⟨B i, hrange ▸ ⟨i, rfl⟩⟩
      have he_inj : Function.Injective e := fun i j hij ↦ hB_inj (congrArg Subtype.val hij)
      have hB_li : LinearIndependent R B := hli.comp e he_inj
      have hB_span : Submodule.span R (Set.range B) = ⊤ := by
        rw [hrange]
        exact hspan
      exact ⟨B, fun i ↦ (huniq i).choose_spec.1.2,
        (Module.isBasisFamily_iff B).mpr ⟨hB_li, hB_span⟩⟩

section GeneralFlowUpBasis

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Any family of elements in distinct flow-up classes indexed by a subset of $\mathrm{Fin}\,n$ is
linearly independent over an integral domain. -/
private theorem linearIndependent_of_mem_flowUpClass_subtype {M : Submodule R (Fin n → R)}
    {p : Fin n → Prop} {B : {i : Fin n // p i} → M}
    (hB : ∀ i : {i : Fin n // p i}, B i ∈ flowUpClass M i.1) :
    LinearIndependent R B := by
  classical
  let _ : Fintype {i : Fin n // p i} := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  have hex : ∃ k : ℕ, ∃ hk : k < n, ∃ hp : p ⟨k, hk⟩, c ⟨⟨k, hk⟩, hp⟩ ≠ 0 := by
    obtain ⟨⟨⟨k, hk⟩, hp⟩, hck⟩ := hnot
    exact ⟨k, hk, hp, hck⟩
  let k := Nat.find hex
  obtain ⟨hk, hp, hck⟩ := Nat.find_spec hex
  let i₀ : {i : Fin n // p i} := ⟨⟨k, hk⟩, hp⟩
  have hzero : (∑ j : {i : Fin n // p i}, c j • (B j : Fin n → R)) i₀.1 = 0 := by
    have hval := congrArg (fun x : M ↦ (x : Fin n → R) i₀.1) hc
    simpa [Finset.sum_apply] using hval
  have hsingle : (∑ j : {i : Fin n // p i}, c j • (B j : Fin n → R)) i₀.1 =
      c i₀ * (B i₀ : Fin n → R) i₀.1 := by
    rw [Finset.sum_apply, Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji
      rcases lt_or_gt_of_ne (fun hval ↦ hji (Subtype.ext hval)) with hlt | hgt
      · have hcj : c j = 0 := by
          by_contra hne
          exact Nat.find_min hex hlt ⟨j.1.2, j.2, hne⟩
        simp [hcj]
      · have hBj : (B j : Fin n → R) i₀.1 = 0 := (mem_flowUpClass_iff.mp (hB j)).1 i₀.1 hgt
        simp [hBj]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [hsingle] at hzero
  rcases mul_eq_zero.mp hzero with hci | hBi
  · exact hck hci
  · exact (mem_flowUpClass_iff.mp (hB i₀)).2 hBi

/-- Over an integral domain, if $B : \mathrm{Fin}\,n \to M$ selects a minimal element from every
flow-up class $\mathcal{F}_i$ of $M \subseteq R^n$, then $B$ is a flow-up class basis of $M$. -/
theorem isFlowUpBasis_of_isMinimalFlowUp {M : Submodule R (Fin n → R)} {B : Fin n → M}
    (hB : ∀ i : Fin n, IsMinimalFlowUp M i (B i)) :
    IsFlowUpBasis M B := by
  rw [isFlowUpBasis_iff]
  refine ⟨fun i ↦ (hB i).mem_flowUpClass, ?_⟩
  let e : {i : Fin n // (flowUpClass M i).Nonempty} ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, ⟨B i, (hB i).mem_flowUpClass⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : Module.IsBasisFamily R (B ∘ e) := by
    rw [Module.isBasisFamily_iff]
    refine ⟨linearIndependent_of_mem_flowUpClass_subtype fun i ↦ (hB i.1).mem_flowUpClass,
      span_eq_top_of_isMinimalFlowUp_subtype fun i ↦ hB i.1⟩
  exact (Module.isBasisFamily_comp_equiv_iff e B).mp hsub

/-- Over an integral domain, any submodule $M \subseteq R^n$ whose leading-term ideals are all
principal and whose flow-up classes are all nonempty admits a flow-up class basis. -/
theorem hasFlowUpBasis_of_isPrincipal_leadingTermIdeal (M : Submodule R (Fin n → R))
    (hprinc : ∀ i : Fin n, (leadingTermIdeal M i).IsPrincipal)
    (hne : ∀ i : Fin n, (flowUpClass M i).Nonempty) :
    HasFlowUpBasis M := by
  have hex : ∀ i : Fin n, ∃ B : M, IsMinimalFlowUp M i B :=
    fun i ↦ exists_isMinimalFlowUp_of_isPrincipal (hprinc i) (hne i)
  choose B hB using hex
  exact (isFlowUpBasis_of_isMinimalFlowUp hB).hasFlowUpBasis

/-- Over an integral domain, any submodule $M \subseteq R^n$ whose leading-term ideals are all
principal admits a basis family consisting of one minimal element from each nonempty flow-up class
(in particular, $M$ is free even when some flow-up classes are empty). -/
theorem exists_generalFlowUpBasis_of_isPrincipal (M : Submodule R (Fin n → R))
    (hprinc : ∀ i : Fin n, (leadingTermIdeal M i).IsPrincipal) :
    ∃ B : {i : Fin n // (flowUpClass M i).Nonempty} → M,
      (∀ i, IsMinimalFlowUp M i.1 (B i)) ∧ Module.IsBasisFamily R B := by
  have hex : ∀ i : {i : Fin n // (flowUpClass M i).Nonempty}, ∃ B : M, IsMinimalFlowUp M i.1 B :=
    fun i ↦ exists_isMinimalFlowUp_of_isPrincipal (hprinc i.1) i.2
  choose B hB using hex
  refine ⟨B, hB, ?_⟩
  rw [Module.isBasisFamily_iff]
  exact ⟨linearIndependent_of_mem_flowUpClass_subtype fun i ↦ (hB i).mem_flowUpClass,
    span_eq_top_of_isMinimalFlowUp_subtype hB⟩

/-- Over a principal ideal domain, every submodule $M \subseteq R^n$ admits a basis family
consisting of one minimal element from each nonempty flow-up class. -/
theorem exists_generalFlowUpBasis_of_isPrincipalIdealRing [IsPrincipalIdealRing R]
    (M : Submodule R (Fin n → R)) :
    ∃ B : {i : Fin n // (flowUpClass M i).Nonempty} → M,
      (∀ i, IsMinimalFlowUp M i.1 (B i)) ∧ Module.IsBasisFamily R B :=
  exists_generalFlowUpBasis_of_isPrincipal M fun _ ↦ IsPrincipalIdealRing.principal _

end GeneralFlowUpBasis

/-! ### 3. Flow-up class bases for generalized spline modules over PIDs -/

section PIDFlowUpBasis

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

/-- Over an integral domain, any family of minimal flow-up elements of a generalized spline module
forms a flow-up class basis. -/
theorem isFlowUpBasis_splineModule_of_isMinimalFlowUp (G : SimpleGraph (Fin n))
    (A : G.edgeSet → R) {B : Fin n → splineModule G A}
    (hB : ∀ i : Fin n, IsMinimalFlowUp (splineModule G A) i (B i)) :
    IsFlowUpBasis (splineModule G A) B :=
  isFlowUpBasis_of_isMinimalFlowUp hB

/-- Over a principal ideal domain, every generalized spline module on $\mathrm{Fin}\,n$ with
nonzero edge labels has a flow-up class basis. -/
theorem hasFlowUpBasis_splineModule_of_isPrincipalIdealRing [IsPrincipalIdealRing R]
    (G : SimpleGraph (Fin n)) (A : G.edgeSet → R) (hA : ∀ e : G.edgeSet, A e ≠ 0) :
    HasFlowUpBasis (splineModule G A) :=
  hasFlowUpBasis_of_isPrincipal_leadingTermIdeal (splineModule G A)
    (fun _ ↦ IsPrincipalIdealRing.principal _)
    (fun i ↦ flowUpClass_splineModule_nonempty G A hA i)

/-- Over a principal ideal domain, every generalized spline module on $\mathrm{Fin}\,n$ is a free
$R$-module (without requiring edge labels to be nonzero). -/
theorem moduleFree_splineModule_of_isPrincipalIdealRing [IsPrincipalIdealRing R]
    (G : SimpleGraph (Fin n)) (A : G.edgeSet → R) :
    Module.Free R (splineModule G A) := by
  obtain ⟨_, _, hbasis⟩ :=
    exists_generalFlowUpBasis_of_isPrincipalIdealRing (splineModule G A)
  exact Module.Free.of_basis hbasis.toBasis

/-- Over a principal ideal domain, every generalized spline module on $\mathrm{Fin}\,n$ admits a
finite basis family indexed by $\mathrm{Fin}\,k$ for some $k \in \mathbb{N}$. -/
theorem exists_basis_splineModule_of_isPrincipalIdealRing [IsPrincipalIdealRing R]
    (G : SimpleGraph (Fin n)) (A : G.edgeSet → R) :
    ∃ (k : ℕ) (B : Fin k → splineModule G A), Module.IsBasisFamily R B := by
  classical
  obtain ⟨B, _, hbasis⟩ :=
    exists_generalFlowUpBasis_of_isPrincipalIdealRing (splineModule G A)
  let e := (Fintype.equivFin {i : Fin n // (flowUpClass (splineModule G A) i).Nonempty}).symm
  exact ⟨Fintype.card {i : Fin n // (flowUpClass (splineModule G A) i).Nonempty}, B ∘ e,
    (Module.isBasisFamily_comp_equiv_iff e B).mpr hbasis⟩

end PIDFlowUpBasis

/-! ### 4. Coherence, finite generation, and Bézout domain generalization -/

section CoherentSplineModule

/-- Over any coherent commutative ring, every generalized spline module on $\mathrm{Fin}\,n$ is
finitely generated. -/
theorem splineModule_fg_of_isCoherentRing {R : Type*} [CommRing R] [TauCeti.IsCoherentRing R]
    {n : ℕ} (G : SimpleGraph (Fin n)) (A : G.edgeSet → R) :
    (splineModule G A).FG := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let Q : G.edgeSet → Type _ := fun e ↦ R ⧸ Ideal.span ({A e} : Set R)
  have hQ_coh : ∀ e : G.edgeSet, Module.IsCoherent R (Q e) := fun e ↦ by
    have hfg : (Ideal.span ({A e} : Set R)).FG := Submodule.fg_span_singleton (A e)
    have _ : Module.Finite R (Ideal.span ({A e} : Set R)) := Module.Finite.iff_fg.mpr hfg
    exact Module.IsCoherent.quotient (Ideal.span ({A e} : Set R))
  have _ : Module.IsCoherent R (∀ e : G.edgeSet, Q e) := Module.IsCoherent.pi Q
  let φ : (Fin n → R) →ₗ[R] (∀ e : G.edgeSet, Q e) :=
    { toFun := fun f e ↦
        (Ideal.span ({A e} : Set R)).mkQ (f (Quot.out e.1).1 - f (Quot.out e.1).2)
      map_add' := fun f g ↦ by
        ext e
        have hsub :
            (f + g) (Quot.out e.1).1 - (f + g) (Quot.out e.1).2 =
              (f (Quot.out e.1).1 - f (Quot.out e.1).2) +
                (g (Quot.out e.1).1 - g (Quot.out e.1).2) := by
          simp only [Pi.add_apply]
          ring
        rw [hsub, map_add]
        rfl
      map_smul' := fun r f ↦ by
        ext e
        have hsub :
            (r • f) (Quot.out e.1).1 - (r • f) (Quot.out e.1).2 =
              r • (f (Quot.out e.1).1 - f (Quot.out e.1).2) := by
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [hsub, map_smul]
        rfl }
  have hker : LinearMap.ker φ = splineModule G A := by
    ext f
    rw [LinearMap.mem_ker, mem_splineModule_iff_mem_span_singleton]
    constructor
    · intro hf u v huv
      let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
      have he0 :
          (Ideal.span ({A e} : Set R)).mkQ (f (Quot.out e.1).1 - f (Quot.out e.1).2) = 0 :=
        congrFun hf e
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he0
      have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = s(u, v) := Quot.out_eq e.1
      rw [Sym2.eq_iff] at hout
      rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa [h1, h2] using he0
      · have hneg : -(f (Quot.out e.1).1 - f (Quot.out e.1).2) ∈ Ideal.span {A e} :=
          (Ideal.span {A e}).neg_mem he0
        simpa [h1, h2, neg_sub] using hneg
    · intro hf
      ext e
      change (Ideal.span ({A e} : Set R)).mkQ (f (Quot.out e.1).1 - f (Quot.out e.1).2) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      have hadj : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
        rw [← G.mem_edgeSet]
        have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
        rw [hout]
        exact e.2
      have hmem := hf (Quot.out e.1).1 (Quot.out e.1).2 hadj
      have heeq :
          (⟨s((Quot.out e.1).1, (Quot.out e.1).2), G.mem_edgeSet.mpr hadj⟩ : G.edgeSet) = e :=
        Subtype.ext (Quot.out_eq e.1)
      simpa [heeq] using hmem
  rw [← hker]
  have _ : Module.IsCoherent R (LinearMap.ker φ) := Module.IsCoherent.ker φ
  exact (Submodule.isCoherent_iff_fg).mp inferInstance

end CoherentSplineModule

section CoherentLeadingTermIdeal

/-- Over any coherent commutative ring, every leading-term ideal of a finitely generated submodule
of $R^n$ is finitely generated. -/
theorem leadingTermIdeal_fg_of_isCoherentRing {R : Type*} [CommRing R] [TauCeti.IsCoherentRing R]
    {n : ℕ} {M : Submodule R (Fin n → R)} (hM : M.FG) (i : Fin n) :
    (leadingTermIdeal M i).FG := by
  have _ : Module.IsCoherent R M := Module.IsCoherent.of_fg_submodule hM
  let restr : M →ₗ[R] (Fin i.1 → R) :=
    { toFun := fun F j ↦ (F : Fin n → R) ⟨j.1, lt_trans j.2 i.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_eq : LinearMap.ker restr = nestedFlowUpSubmodule M i := by
    ext F
    rw [LinearMap.mem_ker, mem_nestedFlowUpSubmodule_iff]
    constructor
    · intro hF j hj
      exact congrFun hF ⟨j.1, hj⟩
    · intro hF
      ext j
      exact hF ⟨j.1, lt_trans j.2 i.2⟩ j.2
  have _ : Module.IsCoherent R (LinearMap.ker restr) := Module.IsCoherent.ker restr
  have hnest_fg : (nestedFlowUpSubmodule M i).FG := by
    rw [← hker_eq]
    exact (Submodule.isCoherent_iff_fg).mp inferInstance
  let eval_i : M →ₗ[R] R :=
    { toFun := fun F ↦ (F : Fin n → R) i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap_eq : (nestedFlowUpSubmodule M i).map eval_i = leadingTermIdeal M i := by
    ext r
    rw [Submodule.mem_map, mem_leadingTermIdeal_iff]
    rfl
  rw [← hmap_eq]
  exact hnest_fg.map eval_i

end CoherentLeadingTermIdeal

section BezoutFlowUpBasis

variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] {n : ℕ}

/-- Over a Bézout domain, every generalized spline module on $\mathrm{Fin}\,n$ with nonzero edge
labels admits a flow-up class basis. -/
theorem hasFlowUpBasis_splineModule_of_isBezout (G : SimpleGraph (Fin n))
    (A : G.edgeSet → R) (hA : ∀ e : G.edgeSet, A e ≠ 0) :
    HasFlowUpBasis (splineModule G A) := by
  have _ : TauCeti.IsCoherentRing R := IsBezout.isCoherentRing
  have hfg : (splineModule G A).FG := splineModule_fg_of_isCoherentRing G A
  exact hasFlowUpBasis_of_isPrincipal_leadingTermIdeal (splineModule G A)
    (fun i ↦ IsBezout.isPrincipal_of_FG _ (leadingTermIdeal_fg_of_isCoherentRing hfg i))
    (fun i ↦ flowUpClass_splineModule_nonempty G A hA i)

/-- Over a Bézout domain, every generalized spline module on $\mathrm{Fin}\,n$ is a free $R$-module
(without requiring edge labels to be nonzero). -/
theorem moduleFree_splineModule_of_isBezout (G : SimpleGraph (Fin n)) (A : G.edgeSet → R) :
    Module.Free R (splineModule G A) := by
  have _ : TauCeti.IsCoherentRing R := IsBezout.isCoherentRing
  have hfg : (splineModule G A).FG := splineModule_fg_of_isCoherentRing G A
  obtain ⟨_, _, hbasis⟩ :=
    exists_generalFlowUpBasis_of_isPrincipal (splineModule G A)
      (fun i ↦ IsBezout.isPrincipal_of_FG _ (leadingTermIdeal_fg_of_isCoherentRing hfg i))
  exact Module.Free.of_basis hbasis.toBasis

end BezoutFlowUpBasis

end Papers.arxiv_2208_13062
