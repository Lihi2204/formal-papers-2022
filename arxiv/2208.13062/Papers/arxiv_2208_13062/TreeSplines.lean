module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kariane Calta and Lauren L. Rose, "Determinantal Conditions for Modules of Generalized Splines",
   arXiv:2208.13062 (v1), https://arxiv.org/abs/2208.13062 (DOI: 10.1142/s0219498824502360).
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2208_13062.FlowUpBasis

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Flow-Up Class Bases on Trees over Commutative Rings

Formalization of the Section 5 tree remark in Kariane Calta and Lauren L. Rose, *Determinantal
Conditions for Modules of Generalized Splines* (arXiv:2208.13062), together with its sharp
hypotheses (non-zero-divisor edge labels and rooted-tree parent vertex ordering) and counterexamples
when either hypothesis is omitted:

1. **Rooted-tree flow-up class bases**:
   - `Papers.arxiv_2208_13062.hasFlowUpBasis_splineModule_of_parentOrder`: over any nontrivial
     commutative ring $R$, a graph ordered so every vertex $i > 0$ has a unique smaller neighbor
     admits an explicit flow-up class basis whenever all edge labels are non-zero-divisors
     (`A e ∈ nonZeroDivisors R`).
   - `Papers.arxiv_2208_13062.exists_equiv_parentOrder_of_isTree`,
     `Papers.arxiv_2208_13062.exists_equiv_hasFlowUpBasis_splineModule_of_isTree`: every finite
     nonempty tree admits a vertex permutation satisfying the rooted-tree ordering condition, and
     its relabeled spline module admits a flow-up class basis over any nontrivial commutative ring
     whenever all edge labels are non-zero-divisors.
   - `Papers.arxiv_2208_13062.witness_tree_parentOrder`: non-vacuity witness on the $3$-vertex
     path $0 - 1 - 2$ over $\mathbb{Q}[x, y]$ with edge labels $(x, y)$.
2. **Sharpness counterexamples**:
   - `Papers.arxiv_2208_13062.not_hasFlowUpBasis_zmod4_tree`: over $\mathbb{Z}/4\mathbb{Z}$, the
     $2$-vertex tree $K_2$ with nonzero edge label $2$ admits no flow-up class basis.
   - `Papers.arxiv_2208_13062.not_hasFlowUpBasis_pathThree_nonparentOrder`: over
     $\mathbb{Q}[x, y]$, the $3$-vertex tree $0 - 2 - 1$ ordered as $(0, 1, 2)$ with nonzero edge
     labels $(x, y)$ admits no flow-up class basis without reordering vertices.

## Main declarations

* `Papers.arxiv_2208_13062.hasFlowUpBasis_splineModule_of_parentOrder`,
  `Papers.arxiv_2208_13062.exists_equiv_parentOrder_of_isTree`,
  `Papers.arxiv_2208_13062.exists_equiv_hasFlowUpBasis_splineModule_of_isTree`,
  `Papers.arxiv_2208_13062.witness_tree_parentOrder`: flow-up class bases on trees over arbitrary
  nontrivial commutative rings with non-zero-divisor edge labels, together with a concrete
  non-vacuity witness.
* `Papers.arxiv_2208_13062.not_hasFlowUpBasis_zmod4_tree`,
  `Papers.arxiv_2208_13062.not_hasFlowUpBasis_pathThree_nonparentOrder`: counterexamples
  demonstrating necessity of non-zero-divisor labels and parent vertex ordering.

## Source correspondence

* Section 5 (Spline Modules with no Flow-up Class Bases,
  `main.tex`, line 761):
  - Remark on trees: `hasFlowUpBasis_splineModule_of_parentOrder`,
    `exists_equiv_parentOrder_of_isTree`, `exists_equiv_hasFlowUpBasis_splineModule_of_isTree`,
    `witness_tree_parentOrder`, `not_hasFlowUpBasis_zmod4_tree`,
    `not_hasFlowUpBasis_pathThree_nonparentOrder`.

## Formalization Notes

* In the remark on trees (`main.tex`, line 761), existence of a
  flow-up class basis over an arbitrary commutative ring requires both ordering the tree vertices so
  that every vertex after the root has a unique earlier neighbor
  (`exists_equiv_parentOrder_of_isTree`, `exists_equiv_hasFlowUpBasis_splineModule_of_isTree`) and
  assuming the edge labels are non-zero-divisors: over $\mathbb{Z}/4\mathbb{Z}$ with edge label $2$
  on $K_2$ there is no flow-up basis (`not_hasFlowUpBasis_zmod4_tree`), and for the $3$-vertex path
  ordered as $(0, 1, 2)$ with $2$ adjacent to $0$ and $1$ and edge labels $(x, y)$ over
  $\mathbb{Q}[x, y]$ there is no flow-up basis (`not_hasFlowUpBasis_pathThree_nonparentOrder`).
-/

@[expose] public section

namespace Papers.arxiv_2208_13062

/-! ### 1. Flow-up class bases on trees over commutative rings -/

section TreeFlowUpBasis

/-- A graph $G$ on $\mathrm{Fin}\,n$ ordered so that every vertex $i > 0$ has a unique smaller
neighbor $p(i) < i$ (a rooted-tree ordering) admits a flow-up class basis over any nontrivial
commutative ring $R$ whenever all edge labels are non-zero-divisors. -/
theorem hasFlowUpBasis_splineModule_of_parentOrder {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (G : SimpleGraph (Fin n)) (A : G.edgeSet → R)
    (hparent : ∀ i : Fin n, 0 < i.1 → ∃! j : Fin n, j < i ∧ G.Adj j i)
    (hA : ∀ e : G.edgeSet, A e ∈ nonZeroDivisors R) :
    HasFlowUpBasis (splineModule G A) := by
  classical
  let desc : Fin n → Fin n → Prop := fun i v ↦
    Relation.ReflTransGen (fun x y : Fin n ↦ x < y ∧ G.Adj x y) i v
  have hdesc_le : ∀ {i v : Fin n}, desc i v → i ≤ v := by
    intro i v h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact le_trans ih (le_of_lt hstep.1)
  have hdesc_adj : ∀ {i u v : Fin n}, u < v → G.Adj u v → (desc i v ↔ v = i ∨ desc i u) := by
    intro i u v huv hadj
    have hpos : 0 < v.1 := lt_of_le_of_lt (Nat.zero_le u.1) huv
    obtain ⟨p, ⟨hpu, hpadj⟩, huniq⟩ := hparent v hpos
    have hpu_eq : u = p := huniq u ⟨huv, hadj⟩
    subst hpu_eq
    constructor
    · intro hdv
      rcases Relation.ReflTransGen.cases_tail hdv with rfl | ⟨w, hdw, hstep⟩
      · exact Or.inl rfl
      · have hwu : w = u := huniq w hstep
        exact Or.inr (hwu ▸ hdw)
    · rintro (rfl | hdu)
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail hdu ⟨huv, hadj⟩
  let lead : Fin n → R := fun i ↦
    if hi : 0 < i.1 then
      let j := (hparent i hi).choose
      let hj := (hparent i hi).choose_spec.1.2
      A ⟨s(j, i), G.mem_edgeSet.mpr hj⟩
    else 1
  have hlead_nzd : ∀ i : Fin n, lead i ∈ nonZeroDivisors R := by
    intro i
    by_cases hi : 0 < i.1
    · simp only [lead, hi, dite_true]
      exact hA _
    · simp only [lead, hi, dite_false]
      exact Submonoid.one_mem _
  have hlead_ne : ∀ i : Fin n, lead i ≠ 0 :=
    fun i ↦ nonZeroDivisors.ne_zero (hlead_nzd i)
  let vec : Fin n → (Fin n → R) := fun i v ↦ if desc i v then lead i else 0
  have hvec_mem : ∀ i : Fin n, vec i ∈ splineModule G A := by
    intro i
    rw [mem_splineModule_iff]
    intro u v huv
    suffices hlt : ∀ {x y : Fin n} (hxy : x < y) (hadj : G.Adj x y),
        A ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ ∣ vec i x - vec i y by
      rcases lt_or_gt_of_ne (G.ne_of_adj huv) with hxy | hyx
      · exact hlt hxy huv
      · have hsym := hlt hyx huv.symm
        have heq : (⟨s(u, v), G.mem_edgeSet.mpr huv⟩ : G.edgeSet) =
            ⟨s(v, u), G.mem_edgeSet.mpr huv.symm⟩ := Subtype.ext Sym2.eq_swap
        rw [heq, ← neg_sub (vec i v) (vec i u)]
        exact dvd_neg.mpr hsym
    intro x y hxy hadj
    by_cases hyi : y = i
    · subst hyi
      have hi : 0 < y.1 := lt_of_le_of_lt (Nat.zero_le x.1) hxy
      have huniq := (hparent y hi).choose_spec.2
      have hxp : x = (hparent y hi).choose := huniq x ⟨hxy, hadj⟩
      have hnotx : ¬ desc y x := fun hdx ↦ not_lt_of_ge (hdesc_le hdx) hxy
      have hself : desc y y := Relation.ReflTransGen.refl
      have hlead_eq : lead y = A ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩ := by
        simp only [lead, hi, dite_true]
        refine congrArg A (Subtype.ext ?_)
        change s((hparent y hi).choose, y) = s(x, y)
        rw [hxp]
      simp [vec, hnotx, hself, hlead_eq]
    · have hiff : desc i y ↔ desc i x := by
        rw [hdesc_adj hxy hadj]
        simp [hyi]
      by_cases hdx : desc i x
      · have hdy : desc i y := hiff.mpr hdx
        simp [vec, hdx, hdy]
      · have hdy : ¬ desc i y := mt hiff.mp hdx
        simp [vec, hdx, hdy]
  let B : Fin n → splineModule G A := fun i ↦ ⟨vec i, hvec_mem i⟩
  have hB_flow : ∀ i : Fin n, B i ∈ flowUpClass (splineModule G A) i := by
    intro i
    rw [mem_flowUpClass_iff]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hnot : ¬ desc i j := fun h ↦ not_lt_of_ge (hdesc_le h) hj
      simp [B, vec, hnot]
    · have hself : desc i i := Relation.ReflTransGen.refl
      simpa [B, vec, hself] using hlead_ne i
  have hB_min : ∀ i : Fin n, IsMinimalFlowUp (splineModule G A) i (B i) := by
    intro i
    rw [isMinimalFlowUp_iff]
    refine ⟨hB_flow i, ?_⟩
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      exact leadingTerm_mem_leadingTermIdeal (hB_flow i)
    · intro r hr
      rw [mem_leadingTermIdeal_iff] at hr
      obtain ⟨F, hF, rfl⟩ := hr
      rw [Ideal.mem_span_singleton]
      have hBi : (B i : Fin n → R) i = lead i := by
        have hself : desc i i := Relation.ReflTransGen.refl
        simp [B, vec, hself]
      rw [hBi]
      by_cases hi : 0 < i.1
      · simp only [lead, hi, dite_true]
        let p := (hparent i hi).choose
        have hp_lt : p < i := (hparent i hi).choose_spec.1.1
        have hp_adj : G.Adj p i := (hparent i hi).choose_spec.1.2
        have hFp : (F : Fin n → R) p = 0 := (mem_nestedFlowUpSubmodule_iff.mp hF) p hp_lt
        have hdvd := (mem_splineModule_iff.mp F.2) p i hp_adj
        rw [hFp, zero_sub] at hdvd
        exact dvd_neg.mp hdvd
      · simp only [lead, hi, dite_false]
        exact one_dvd _
  have hB_li : LinearIndependent R B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    have hex : ∃ k : ℕ, ∃ hk : k < n, c ⟨k, hk⟩ ≠ 0 := by
      obtain ⟨⟨k, hk⟩, hck⟩ := hnot
      exact ⟨k, hk, hck⟩
    let k := Nat.find hex
    obtain ⟨hk, hck⟩ := Nat.find_spec hex
    let i₀ : Fin n := ⟨k, hk⟩
    have hzero : (∑ j : Fin n, c j • (B j : Fin n → R)) i₀ = 0 := by
      have hval := congrArg (fun x : splineModule G A ↦ (x : Fin n → R) i₀) hc
      simpa [Finset.sum_apply] using hval
    have hsingle : (∑ j : Fin n, c j • (B j : Fin n → R)) i₀ = c i₀ * lead i₀ := by
      rw [Finset.sum_apply, Finset.sum_eq_single i₀]
      · have hself : desc i₀ i₀ := Relation.ReflTransGen.refl
        simp [B, vec, hself]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · have hcj : c j = 0 := by
            by_contra hne
            exact Nat.find_min hex hlt ⟨j.2, hne⟩
          simp [hcj]
        · have hBj : (B j : Fin n → R) i₀ = 0 :=
            (mem_flowUpClass_iff.mp (hB_flow j)).1 i₀ hgt
          simp [hBj]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    rw [hsingle] at hzero
    exact hck (mem_nonZeroDivisors_iff_right.mp (hlead_nzd i₀) (c i₀) hzero)
  have hB_span : Submodule.span R (Set.range B) = ⊤ := by
    have hmem_of_flowUp :
        ∀ (d : ℕ) (i : Fin n) (F : splineModule G A), n - i.1 = d →
          F ∈ flowUpClass (splineModule G A) i →
          F ∈ Submodule.span R (Set.range B) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i F hd hFi
        obtain ⟨r, hred⟩ := exists_sub_smul_mem_higher_flowUpClass hFi (hB_min i)
        have hJ_mem : F - r • B i ∈ Submodule.span R (Set.range B) := by
          rcases hred with h0 | ⟨k, hik, hk⟩
          · rw [mem_zeroFlowUpClass_iff.mp h0]
            exact Submodule.zero_mem _
          · have hlt : n - k.1 < d := by
              rw [← hd]
              exact Nat.sub_lt_sub_left i.2 hik
            exact ih (n - k.1) hlt k (F - r • B i) rfl hk
        have hB_mem : r • B i ∈ Submodule.span R (Set.range B) :=
          Submodule.smul_mem _ r (Submodule.subset_span ⟨i, rfl⟩)
        have hF_eq : F = (F - r • B i) + r • B i := by abel
        rw [hF_eq]
        exact Submodule.add_mem _ hJ_mem hB_mem
    rw [eq_top_iff]
    intro F _
    rcases mem_flowUpClass_or_zero (splineModule G A) F with ⟨i, hFi⟩ | h0
    · exact hmem_of_flowUp (n - i.1) i F rfl hFi
    · rw [mem_zeroFlowUpClass_iff.mp h0]
      exact Submodule.zero_mem _
  refine ⟨B, ?_⟩
  rw [isFlowUpBasis_iff]
  exact ⟨hB_flow, (Module.isBasisFamily_iff B).mpr ⟨hB_li, hB_span⟩⟩

/-- Every finite nonempty tree $G$ admits a vertex ordering `e : Fin (Fintype.card V) ≃ V` such
that every vertex after the root has a unique smaller neighbor in $G$. -/
theorem exists_equiv_parentOrder_of_isTree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsTree) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V), 0 < i.1 →
        ∃! j : Fin (Fintype.card V), j < i ∧ G.Adj (e j) (e i) := by
  classical
  let r : V := Classical.arbitrary V
  let σ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : V ↪ ℕ ×ₗ Fin (Fintype.card V) :=
    { toFun := fun v ↦ toLex (G.dist r v, σ v)
      inj' := fun u v huv ↦ σ.injective (congrArg Prod.snd (ofLex.injective huv)) }
  let S : Finset (ℕ ×ₗ Fin (Fintype.card V)) := Finset.univ.image key
  have hScard : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ key.injective, Finset.card_univ]
  let iso : Fin (Fintype.card V) ≃o S := S.orderIsoOfFin hScard
  let invV : S → V := fun s ↦ (Finset.mem_image.mp s.2).choose
  have hinvV_key : ∀ s : S, key (invV s) = s.1 :=
    fun s ↦ (Finset.mem_image.mp s.2).choose_spec.2
  let eKey : Fin (Fintype.card V) ≃ V :=
    { toFun := fun i ↦ invV (iso i)
      invFun := fun v ↦ iso.symm ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩
      left_inv := fun i ↦ by
        exact iso.symm_apply_eq.mpr (Subtype.ext (hinvV_key (iso i)))
      right_inv := fun v ↦ by
        apply key.injective
        exact (hinvV_key _).trans (congrArg Subtype.val (iso.apply_symm_apply _)) }
  have heKey_key : ∀ i : Fin (Fintype.card V), key (eKey i) = (iso i).1 :=
    fun i ↦ hinvV_key (iso i)
  have heKey_mono : ∀ {i j : Fin (Fintype.card V)}, i < j ↔ key (eKey i) < key (eKey j) := by
    intro i j
    rw [heKey_key i, heKey_key j]
    exact ⟨fun hij ↦ iso.strictMono hij, fun hij ↦ iso.strictMono.lt_iff_lt.mp hij⟩
  have hroot : eKey 0 = r := by
    by_contra hne
    let j0 : Fin (Fintype.card V) := eKey.symm r
    have hj0_ne : j0 ≠ 0 := fun h0 ↦ hne (by rw [← h0]; exact eKey.apply_symm_apply r)
    have hlt0 : (0 : Fin (Fintype.card V)) < j0 := Fin.pos_iff_ne_zero.mpr hj0_ne
    have hkey_lt : key (eKey 0) < key r := by
      simpa [j0] using heKey_mono.mp hlt0
    have hdist0 : G.dist r (eKey 0) ≤ G.dist r r :=
      (Prod.Lex.lt_iff.mp hkey_lt).elim (fun h ↦ le_of_lt h) (fun h ↦ le_of_eq h.1)
    rw [G.dist_self, Nat.le_zero, hG.connected.dist_eq_zero_iff] at hdist0
    exact hne hdist0.symm
  refine ⟨eKey, fun i hi ↦ ?_⟩
  have hv_ne : eKey i ≠ r := by
    intro hEq
    have hi0 : i = 0 := eKey.injective (hEq.trans hroot.symm)
    rw [hi0] at hi
    exact Nat.lt_irrefl 0 hi
  obtain ⟨p, hp_path, hp_len⟩ := (hG.connected r (eKey i)).exists_path_of_dist
  have hp_not_nil : ¬ p.Nil := by
    intro hnil
    exact hv_ne hnil.eq.symm
  let u0 : V := p.penultimate
  have hu0_adj : G.Adj u0 (eKey i) := p.adj_penultimate hp_not_nil
  have hu0_dist_le : G.dist r u0 ≤ p.dropLast.length := G.dist_le p.dropLast
  have hlen_drop : p.dropLast.length + 1 = G.dist r (eKey i) := by
    rw [p.length_dropLast_add_one hp_not_nil, hp_len]
  have hu0_dist_lt : G.dist r u0 < G.dist r (eKey i) := by omega
  have hu0_key_lt : key u0 < key (eKey i) :=
    Prod.Lex.lt_iff.mpr (Or.inl hu0_dist_lt)
  let j0 : Fin (Fintype.card V) := eKey.symm u0
  have hj0_lt : j0 < i := by
    rw [heKey_mono, eKey.apply_symm_apply]
    exact hu0_key_lt
  have hj0_adj : G.Adj (eKey j0) (eKey i) := by
    simpa [j0] using hu0_adj
  refine ⟨j0, ⟨hj0_lt, hj0_adj⟩, fun j ⟨hj_lt, hj_adj⟩ ↦ ?_⟩
  apply eKey.injective
  rw [eKey.apply_symm_apply]
  have hw_key_lt : key (eKey j) < key (eKey i) := heKey_mono.mp hj_lt
  have hw_dist_le : G.dist r (eKey j) ≤ G.dist r (eKey i) :=
    (Prod.Lex.lt_iff.mp hw_key_lt).elim (fun h ↦ le_of_lt h) (fun h ↦ le_of_eq h.1)
  have hw_dist_ne : G.dist r (eKey j) ≠ G.dist r (eKey i) := hG.dist_ne_of_adj r hj_adj
  have hw_dist_lt : G.dist r (eKey j) < G.dist r (eKey i) := lt_of_le_of_ne hw_dist_le hw_dist_ne
  obtain ⟨q, hq_path, hq_len⟩ := (hG.connected r (eKey j)).exists_path_of_dist
  have hvi_not_mem_q : eKey i ∉ q.support := by
    intro hmem
    have hle := G.dist_le (q.takeUntil (eKey i) hmem)
    have htake : (q.takeUntil (eKey i) hmem).length ≤ q.length :=
      SimpleGraph.Walk.length_takeUntil_le_length q hmem
    omega
  have hq_concat_path : (q.concat hj_adj).IsPath := hq_path.concat hvi_not_mem_q hj_adj
  have hp_eq : p = q.concat hj_adj :=
    (hG.existsUnique_path r (eKey i)).unique hp_path hq_concat_path
  have hpen_eq : p.penultimate = (q.concat hj_adj).penultimate := by
    rw [hp_eq]
  simpa [u0] using hpen_eq.symm

/-- Every finite nonempty tree $G$ admits a vertex ordering `e : Fin (Fintype.card V) ≃ V` such
that the relabeled spline module over any nontrivial commutative ring $R$ admits a flow-up class
basis whenever all edge labels are non-zero-divisors. -/
theorem exists_equiv_hasFlowUpBasis_splineModule_of_isTree {R V : Type*} [CommRing R] [Nontrivial R]
    [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : G.IsTree) (A : G.edgeSet → R)
    (hA : ∀ e : G.edgeSet, A e ∈ nonZeroDivisors R) :
    ∃ e : Fin (Fintype.card V) ≃ V,
      HasFlowUpBasis (splineModule (G.comap e)
        (fun ed ↦ A ((SimpleGraph.Iso.comap e G).mapEdgeSet ed))) := by
  obtain ⟨e, he⟩ := exists_equiv_parentOrder_of_isTree hG
  refine ⟨e, hasFlowUpBasis_splineModule_of_parentOrder (G.comap e) _ ?_ fun ed ↦ hA _⟩
  intro i hi
  simpa [SimpleGraph.comap_adj] using he i hi

/-- Non-vacuity witness for `hasFlowUpBasis_splineModule_of_parentOrder`: the $3$-vertex path
ordered as $(0, 1, 2)$ with $1$ adjacent to $0$ and $2$, and edge labels $x$ on $\{0, 1\}$ and
$y$ on $\{1, 2\}$ over $\mathbb{Q}[x, y]$, satisfies all hypotheses and admits a flow-up class
basis. -/
theorem witness_tree_parentOrder :
    let G : SimpleGraph (Fin 3) :=
      { Adj := fun u v ↦
          (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
    let A : G.edgeSet → MvPolynomial (Fin 2) ℚ := fun e ↦
      if (0 : Fin 3) ∈ e.1 then MvPolynomial.X 0 else MvPolynomial.X 1
    G.IsTree ∧
      (∀ i : Fin 3, 0 < i.1 → ∃! j : Fin 3, j < i ∧ G.Adj j i) ∧
      (∀ e : G.edgeSet, A e ∈ nonZeroDivisors (MvPolynomial (Fin 2) ℚ)) ∧
      HasFlowUpBasis (splineModule G A) := by
  intro G A
  have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have h12 : G.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hG_conn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    suffices h1 : ∀ w : Fin 3, G.Reachable 1 w from (h1 u).symm.trans (h1 v)
    intro w
    fin_cases w
    · exact h01.symm.reachable
    · exact SimpleGraph.Reachable.rfl
    · exact h12.reachable
  have hG_acyc : G.IsAcyclic := by
    intro v c hc
    have hle : c.edges.length ≤ 2 := by
      have hnd : c.edges.Nodup := hc.isTrail.edges_nodup
      have hsub :
          c.edges.toFinset ⊆ ({s((0 : Fin 3), 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
        intro e he
        have hed := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
        rcases e with ⟨u, w⟩
        have hadj : G.Adj u w := hed
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp [Sym2.eq_swap]
        · simp
        · simp [Sym2.eq_swap]
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd] at hcard
      exact hcard.trans Finset.card_le_two
    have h3 : 3 ≤ c.length := hc.three_le_length
    rw [c.length_edges] at hle
    omega
  have hparent : ∀ i : Fin 3, 0 < i.1 → ∃! j : Fin 3, j < i ∧ G.Adj j i := by
    intro i hi
    fin_cases i
    · exact absurd hi (Nat.lt_irrefl 0)
    · refine ⟨0, ⟨by decide, h01⟩, fun j ⟨hj_lt, _⟩ ↦ ?_⟩
      fin_cases j
      · rfl
      · exact absurd hj_lt (lt_irrefl _)
      · exact absurd hj_lt (by decide)
    · refine ⟨1, ⟨by decide, h12⟩, fun j ⟨hj_lt, hj_adj⟩ ↦ ?_⟩
      fin_cases j
      · exact absurd hj_adj (by decide)
      · rfl
      · exact absurd hj_lt (lt_irrefl _)
  have hA_nzd : ∀ e : G.edgeSet, A e ∈ nonZeroDivisors (MvPolynomial (Fin 2) ℚ) := by
    intro e
    refine mem_nonZeroDivisors_iff_ne_zero.mpr ?_
    dsimp only [A]
    split_ifs
    · exact MvPolynomial.X_ne_zero 0
    · exact MvPolynomial.X_ne_zero 1
  exact ⟨⟨hG_conn, hG_acyc⟩, hparent, hA_nzd,
    hasFlowUpBasis_splineModule_of_parentOrder G A hparent hA_nzd⟩

/-! ### 2. Sharpness counterexamples for zero-divisor labels and non-parent orderings -/

/-- Over a ring with zero divisors, nonzero edge labels on a tree need not admit a flow-up class
basis: on the $2$-vertex tree $K_2$ over $\mathbb{Z}/4\mathbb{Z}$ with edge label $2$, the spline
module has no flow-up class basis. -/
theorem not_hasFlowUpBasis_zmod4_tree :
    let G : SimpleGraph (Fin 2) := ⊤
    let A : G.edgeSet → ZMod 4 := fun _ ↦ 2
    G.IsTree ∧ (∀ e : G.edgeSet, A e ≠ 0) ∧ ¬ HasFlowUpBasis (splineModule G A) := by
  intro G A
  have hG_conn : G.Connected := ⟨SimpleGraph.preconnected_top⟩
  have hG_acyc : G.IsAcyclic := by
    intro v c hc
    have h3 : 3 ≤ c.length := hc.three_le_length
    have hnd : c.support.tail.Nodup := hc.support_nodup
    have hlen_sub : c.support.tail.length ≤ Fintype.card (Fin 2) :=
      List.Nodup.length_le_card hnd
    have hsup : c.support.tail.length = c.length := by
      have := c.length_support
      rw [List.length_tail]
      omega
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    omega
  refine ⟨⟨hG_conn, hG_acyc⟩, fun _ ↦ by decide, ?_⟩
  intro hflow
  rw [hasFlowUpBasis_iff] at hflow
  obtain ⟨B, hB⟩ := hflow
  have hB1_flow := hB.mem_flowUpClass 1
  rw [mem_flowUpClass_iff] at hB1_flow
  have hB1_0 : (B 1 : Fin 2 → ZMod 4) 0 = 0 := hB1_flow.1 0 (by decide)
  have h01 : G.Adj 0 1 := by decide
  have hdvd := (mem_splineModule_iff.mp (B 1).2) 0 1 h01
  rw [hB1_0, zero_sub] at hdvd
  obtain ⟨r, hr⟩ := dvd_neg.mp hdvd
  have h2B1 : (2 : ZMod 4) • B 1 = 0 := by
    apply Subtype.ext
    ext i
    fin_cases i
    · simp [hB1_0]
    · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
        Pi.zero_apply]
      change (2 : ZMod 4) * (B 1 : Fin 2 → ZMod 4) 1 = 0
      rw [hr]
      change (2 : ZMod 4) * ((2 : ZMod 4) * r) = 0
      rw [← mul_assoc]
      have h4 : (2 : ZMod 4) * 2 = 0 := by decide
      rw [h4, zero_mul]
  have h2zero : (2 : ZMod 4) = 0 :=
    Fintype.linearIndependent_iff.mp hB.isBasisFamily.linearIndependent (Pi.single 1 2)
      (by simpa using h2B1) 1
  exact absurd h2zero (by decide)

/-- On the $3$-vertex tree ordered as $(0, 1, 2)$ with $2$ adjacent to $0$ and $1$, and edge labels
$x$ on $\{0, 2\}$ and $y$ on $\{2, 1\}$ over $\mathbb{Q}[x, y]$, the spline module has no flow-up
class basis without reordering vertices. -/
theorem not_hasFlowUpBasis_pathThree_nonparentOrder :
    let G : SimpleGraph (Fin 3) :=
      { Adj := fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2)
        symm := ⟨fun _ _ h ↦ by tauto⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩ }
    let A : G.edgeSet → MvPolynomial (Fin 2) ℚ := fun e ↦
      if (0 : Fin 3) ∈ e.1 then MvPolynomial.X 0 else MvPolynomial.X 1
    G.IsTree ∧ (∀ e : G.edgeSet, A e ≠ 0) ∧ ¬ HasFlowUpBasis (splineModule G A) := by
  intro G A
  have h02 : G.Adj 0 2 := Or.inl ⟨rfl, rfl⟩
  have h21 : G.Adj 2 1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hG_conn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    suffices h2 : ∀ w : Fin 3, G.Reachable 2 w from (h2 u).symm.trans (h2 v)
    intro w
    fin_cases w
    · exact h02.symm.reachable
    · exact h21.reachable
    · exact SimpleGraph.Reachable.rfl
  have hG_acyc : G.IsAcyclic := by
    intro v c hc
    have hle : c.edges.length ≤ 2 := by
      have hnd : c.edges.Nodup := hc.isTrail.edges_nodup
      have hsub : c.edges.toFinset ⊆ ({s((0 : Fin 3), 2), s(2, 1)} : Finset (Sym2 (Fin 3))) := by
        intro e he
        have hed := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
        rcases e with ⟨u, w⟩
        have hadj : G.Adj u w := hed
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp [Sym2.eq_swap]
        · simp
        · simp [Sym2.eq_swap]
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hnd] at hcard
      exact hcard.trans Finset.card_le_two
    have h3 : 3 ≤ c.length := hc.three_le_length
    rw [c.length_edges] at hle
    omega
  have hA_ne : ∀ e : G.edgeSet, A e ≠ 0 := by
    intro e
    dsimp only [A]
    split_ifs
    · exact MvPolynomial.X_ne_zero 0
    · exact MvPolynomial.X_ne_zero 1
  refine ⟨⟨hG_conn, hG_acyc⟩, hA_ne, ?_⟩
  intro hflow
  rw [hasFlowUpBasis_iff] at hflow
  obtain ⟨B, hB⟩ := hflow
  have hA02 : A ⟨s(0, 2), G.mem_edgeSet.mpr h02⟩ = MvPolynomial.X 0 := by
    simp [A]
  have hA21 : A ⟨s(2, 1), G.mem_edgeSet.mpr h21⟩ = MvPolynomial.X 1 := by
    simp [A]
  have hA12 : A ⟨s(1, 2), G.mem_edgeSet.mpr h21.symm⟩ = MvPolynomial.X 1 := by
    simp [A]
  have hB1_flow := hB.mem_flowUpClass 1
  rw [mem_flowUpClass_iff] at hB1_flow
  have hB1_0 : (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 0 = 0 := hB1_flow.1 0 (by decide)
  have hB2_flow := hB.mem_flowUpClass 2
  rw [mem_flowUpClass_iff] at hB2_flow
  have hB2_0 : (B 2 : Fin 3 → MvPolynomial (Fin 2) ℚ) 0 = 0 := hB2_flow.1 0 (by decide)
  have hB2_1 : (B 2 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 = 0 := hB2_flow.1 1 (by decide)
  have hB0_0 : (B 0 : Fin 3 → MvPolynomial (Fin 2) ℚ) 0 ≠ 0 :=
    (mem_flowUpClass_iff.mp (hB.mem_flowUpClass 0)).2
  have hx0_mem : (![0, MvPolynomial.X 0, MvPolynomial.X 0] : Fin 3 → MvPolynomial (Fin 2) ℚ) ∈
      splineModule G A := by
    rw [mem_splineModule_iff]
    intro u w huw
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hA02]; simp
    · have he : (⟨s((2 : Fin 3), 0), G.mem_edgeSet.mpr h02.symm⟩ : G.edgeSet) =
          ⟨s(0, 2), G.mem_edgeSet.mpr h02⟩ := Subtype.ext Sym2.eq_swap
      rw [he, hA02]; simp
    · rw [hA21]; simp
    · rw [hA12]; simp
  have hx1_mem : (![0, MvPolynomial.X 1, 0] : Fin 3 → MvPolynomial (Fin 2) ℚ) ∈
      splineModule G A := by
    rw [mem_splineModule_iff]
    intro u w huw
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hA02]; simp
    · have he : (⟨s((2 : Fin 3), 0), G.mem_edgeSet.mpr h02.symm⟩ : G.edgeSet) =
          ⟨s(0, 2), G.mem_edgeSet.mpr h02⟩ := Subtype.ext Sym2.eq_swap
      rw [he, hA02]; simp
    · rw [hA21]; simp
    · rw [hA12]; simp
  have hdvd_lead : ∀ F : splineModule G A, (F : Fin 3 → MvPolynomial (Fin 2) ℚ) 0 = 0 →
      (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 ∣ (F : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 := by
    intro F hF0
    let b := hB.toBasis
    let c := b.repr F
    have hsum : ∑ j : Fin 3, c j • B j = F := by
      simpa [b, hB.toBasis_apply] using b.sum_repr F
    have hc0_mul : c 0 * (B 0 : Fin 3 → MvPolynomial (Fin 2) ℚ) 0 = 0 := by
      have hv0 := congrArg (fun x : splineModule G A ↦ (x : Fin 3 → MvPolynomial (Fin 2) ℚ) 0) hsum
      rw [hF0] at hv0
      simpa [Fin.sum_univ_three, b, hB.toBasis_apply, hB1_0, hB2_0] using hv0
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0_mul).resolve_right hB0_0
    have hv1 := congrArg (fun x : splineModule G A ↦ (x : Fin 3 → MvPolynomial (Fin 2) ℚ) 1) hsum
    have hv1' : c 1 * (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 =
        (F : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 := by
      simpa [Fin.sum_univ_three, b, hB.toBasis_apply, hc0, hB2_1] using hv1
    exact ⟨c 1, by rw [← hv1', mul_comm]⟩
  have hd0 : (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 ∣ MvPolynomial.X 0 :=
    hdvd_lead ⟨_, hx0_mem⟩ rfl
  have hd1 : (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 ∣ MvPolynomial.X 1 :=
    hdvd_lead ⟨_, hx1_mem⟩ rfl
  have hunit : IsUnit ((B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1) := by
    have hp0 : Prime (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) := MvPolynomial.prime_X
    have h0_ndvd_1 :
        ¬ (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ∣ MvPolynomial.X 1 := by
      rintro ⟨q, hq⟩
      have h := congrArg (MvPolynomial.eval ![0, (1 : ℚ)]) hq
      simp at h
    rcases hd0 with ⟨r, hr⟩
    rcases hp0.irreducible.isUnit_or_isUnit hr with hu | hru
    · exact hu
    · exfalso
      obtain ⟨u, rfl⟩ := hru
      have hX_dvd_d : MvPolynomial.X (0 : Fin 2) ∣ (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 :=
        ⟨(u⁻¹ : (MvPolynomial (Fin 2) ℚ)ˣ), by rw [hr, mul_assoc, Units.mul_inv, mul_one]⟩
      exact h0_ndvd_1 (dvd_trans hX_dvd_d hd1)
  have hsp1 := (mem_splineModule_iff.mp (B 1).2) 0 2 h02
  have hsp2 := (mem_splineModule_iff.mp (B 1).2) 2 1 h21
  rw [hA02, hB1_0, zero_sub] at hsp1
  rw [hA21] at hsp2
  have hdvd_b2 : MvPolynomial.X 0 ∣ (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 2 := dvd_neg.mp hsp1
  obtain ⟨p, hp⟩ := hdvd_b2
  obtain ⟨q, hq⟩ := hsp2
  have hb1_eq : (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1 =
      MvPolynomial.X 0 * p - MvPolynomial.X 1 * q := by
    calc
      (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1
          = (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 2 -
              ((B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 2 -
                (B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1) := by ring
      _ = MvPolynomial.X 0 * p - MvPolynomial.X 1 * q := by rw [hq, hp]
  have hev0 : MvPolynomial.eval (0 : Fin 2 → ℚ) ((B 1 : Fin 3 → MvPolynomial (Fin 2) ℚ) 1) = 0 := by
    rw [hb1_eq]
    simp
  obtain ⟨u, hu⟩ := hunit
  have huev : MvPolynomial.eval (0 : Fin 2 → ℚ) (u : MvPolynomial (Fin 2) ℚ) *
      MvPolynomial.eval (0 : Fin 2 → ℚ)
        ((u⁻¹ : (MvPolynomial (Fin 2) ℚ)ˣ) : MvPolynomial (Fin 2) ℚ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [hu, hev0, zero_mul] at huev
  exact zero_ne_one huev

end TreeFlowUpBasis

end Papers.arxiv_2208_13062
