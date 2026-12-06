module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Xian Tian, Mei-Jiao Cheng, Shu-Yu Cui,
   "The generalized reciprocal distance matrix of graphs", arXiv:2204.03787,
   https://arxiv.org/abs/2204.03787. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03787.ClusterSpectra

/-!
# Pendent Vertices and Complete Multipartite $RD_\alpha$-Spectra

This module establishes the generalized reciprocal distance spectral properties of pendent and
quasi-pendent vertex fibers and derives the complete $RD_\alpha$-characteristic polynomial and
spectrum of complete multipartite graphs under standard Lean axioms.

## Main declarations

- **Pendent and quasi-pendent vertices**:
  `IsPendentVertex`, `IsQuasiPendentVertex`, `pendentFinset`, `quasiPendentFinset`,
  `isCluster_pendent_fiber`, `Connected.card_sub_one_le_count_genReciprocalDistSpectrum_zero`,
  `Connected.card_sub_one_le_count_genReciprocalDistSpectrum_half`,
  `Connected.card_pendent_sub_quasiPendent_le_count_genReciprocalDistSpectrum_zero`.
- **Complete multipartite graphs**:
  `connected_completeMultipartiteGraph`, `dist_completeMultipartiteGraph`,
  `reciprocalTransmission_completeMultipartiteGraph`, `multipartiteQuotientMatrix`,
  `isEquitablePartition_multipartiteQuotientMatrix`,
  `genReciprocalDistCharpoly_completeMultipartiteGraph`,
  `genReciprocalDistSpectrum_completeMultipartiteGraph`,
  `card_sub_one_le_count_genReciprocalDistSpectrum_completeMultipartiteGraph`,
  `multipartiteQuotientMatrixFin`, `genReciprocalDistCharpoly_completeMultipartiteGraph_fin`,
  `genReciprocalDistSpectrum_completeMultipartiteGraph_fin`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 2
(Lines 273–296):
- Remark 1 (Lines 273–276):
  `IsPendentVertex`, `IsQuasiPendentVertex`, `pendentFinset`, `quasiPendentFinset`,
  `isCluster_pendent_fiber`, `Connected.card_sub_one_le_count_genReciprocalDistSpectrum_zero`,
  `Connected.card_sub_one_le_count_genReciprocalDistSpectrum_half`,
  `Connected.card_pendent_sub_quasiPendent_le_count_genReciprocalDistSpectrum_zero`.
- Theorem 2.8 (Lines 277–296):
  `multipartiteQuotientMatrix`, `genReciprocalDistCharpoly_completeMultipartiteGraph`,
  `genReciprocalDistSpectrum_completeMultipartiteGraph`,
  `card_sub_one_le_count_genReciprocalDistSpectrum_completeMultipartiteGraph`,
  `genReciprocalDistCharpoly_completeMultipartiteGraph_fin`,
  `genReciprocalDistSpectrum_completeMultipartiteGraph_fin`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_03787

/-! ### 1. Pendent and Quasi-Pendent Vertices -/

section PendentVertices

variable {V : Type*} [Fintype V]

/-- A vertex `v` in a finite simple graph `G` is a *pendent vertex* if `G.degree v = 1`. -/
@[nolint defsWithUnderscore]
def IsPendentVertex (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 1

theorem isPendentVertex_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsPendentVertex G v = (G.degree v = 1) := by rfl

@[simp, grind =] theorem isPendentVertex_iff (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsPendentVertex G v ↔ G.degree v = 1 := by rfl

/-- A vertex `w` in a finite simple graph `G` is a *quasi-pendent vertex* if it is adjacent to at
least one pendent vertex. -/
@[nolint defsWithUnderscore]
def IsQuasiPendentVertex (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) : Prop :=
  ∃ v : V, G.degree v = 1 ∧ G.Adj v w

theorem isQuasiPendentVertex_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    IsQuasiPendentVertex G w = ∃ v : V, G.degree v = 1 ∧ G.Adj v w := by rfl

@[simp, grind =] theorem isQuasiPendentVertex_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V) : IsQuasiPendentVertex G w ↔ ∃ v : V, G.degree v = 1 ∧ G.Adj v w := by rfl

/-- The finset of all pendent vertices of `G`. -/
@[nolint defsWithUnderscore]
def pendentFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ G.degree v = 1

theorem pendentFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    pendentFinset G = Finset.univ.filter fun v ↦ G.degree v = 1 := by rfl

@[simp, grind =] theorem mem_pendentFinset (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ pendentFinset G ↔ G.degree v = 1 := by simp [pendentFinset_def]

/-- The finset of all quasi-pendent vertices of `G`. -/
@[nolint defsWithUnderscore]
def quasiPendentFinset (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun w ↦ ∃ v : V, G.degree v = 1 ∧ G.Adj v w

theorem quasiPendentFinset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    quasiPendentFinset G = Finset.univ.filter fun w ↦ ∃ v : V, G.degree v = 1 ∧ G.Adj v w := by
  rfl

@[simp, grind =] theorem mem_quasiPendentFinset (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) :
    w ∈ quasiPendentFinset G ↔ ∃ v : V, G.degree v = 1 ∧ G.Adj v w := by
  simp [quasiPendentFinset_def]

private lemma neighborFinset_eq_singleton_of_pendent {G : SimpleGraph V}
    [DecidableRel G.Adj] {u w : V} (hu : G.degree u = 1) (hadj : G.Adj u w) :
    G.neighborFinset u = {w} := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree u ▸ hu)
  have hw : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
  rw [hz] at hw ⊢
  rw [Finset.mem_singleton.mp hw]

/-- Any set of at least two pendent vertices sharing a neighbor `w` forms a cluster `(C, {w})`. -/
theorem isCluster_pendent_fiber {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset V} {w : V} (hc : 2 ≤ C.card) (hC : ∀ u ∈ C, G.degree u = 1 ∧ G.Adj u w) :
    IsCluster G C {w} :=
  IsCluster.of_neighborFinset_eq hc fun u hu ↦
    neighborFinset_eq_singleton_of_pendent (hC u hu).1 (hC u hu).2

/-- Specializing the cluster spectrum decomposition at `α = 0` shows that `-1 / 2` has multiplicity
at least `C.card - 1` in the reciprocal distance spectrum of any connected graph `G` with cluster
`(C, S)`. -/
theorem Connected.card_sub_one_le_count_genReciprocalDistSpectrum_zero [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) :
    C.card - 1 ≤ (genReciprocalDistSpectrum 0 G).count (-1 / 2) := by
  obtain ⟨u₀, hu₀⟩ := hCl.nonempty
  have ht : ∀ v ∈ C, reciprocalTransmission G v = reciprocalTransmission G u₀ := fun v hv ↦
    Connected.reciprocalTransmission_eq_of_isModule_isIndepSet hG hCl.isModule hCl.isIndepSet
      hv hu₀
  have h := Connected.genReciprocalDistSpectrum_of_isCluster hG hCl ht 0
  have hval : (0 : ℝ) * reciprocalTransmission G u₀ + (0 - 1) / 2 = -1 / 2 := by ring
  rw [h, hval, Multiset.count_add, Multiset.count_replicate_self]
  omega

/-- Specializing the cluster spectrum decomposition at `α = 1 / 2` shows that `t / 2 - 1 / 4` has
multiplicity at least `C.card - 1` in `genReciprocalDistSpectrum (1 / 2) G`. -/
theorem Connected.card_sub_one_le_count_genReciprocalDistSpectrum_half [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) {t : ℝ} (ht : ∀ v ∈ C, reciprocalTransmission G v = t) :
    C.card - 1 ≤ (genReciprocalDistSpectrum (1 / 2) G).count (t / 2 - 1 / 4) := by
  have h := Connected.genReciprocalDistSpectrum_of_isCluster hG hCl ht (1 / 2)
  have hval : (1 / 2 : ℝ) * t + (1 / 2 - 1) / 2 = t / 2 - 1 / 4 := by ring
  rw [h, hval, Multiset.count_add, Multiset.count_replicate_self]
  omega

private def pendentFiberSubspace (G : SimpleGraph V) [DecidableRel G.Adj] :
    Submodule ℝ (V → ℝ) where
  carrier :=
    {x : V → ℝ |
      (∀ w, w ∉ pendentFinset G → x w = 0) ∧
      ∀ q ∈ quasiPendentFinset G,
        ∑ u ∈ (pendentFinset G).filter (fun u ↦ G.Adj u q), x u = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  add_mem' {x y} hx hy :=
    ⟨fun w hw ↦ by simp [hx.1 w hw, hy.1 w hw],
     fun q hq ↦ by simp only [Pi.add_apply, Finset.sum_add_distrib, hx.2 q hq, hy.2 q hq, add_zero]⟩
  smul_mem' r {x} hx :=
    ⟨fun w hw ↦ by simp [hx.1 w hw],
     fun q hq ↦ by
       simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2 q hq, mul_zero]⟩

private lemma dist_pendent_eq_succ {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {u q z : V} (hu : G.degree u = 1) (hadj : G.Adj u q) (hzu : z ≠ u) :
    G.dist z u = G.dist z q + 1 := by
  have hN : G.neighborFinset u = {q} := neighborFinset_eq_singleton_of_pendent hu hadj
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := (hG z q).exists_walk_length_eq_dist
    have hle := G.dist_le (p.append (SimpleGraph.Walk.cons hadj.symm .nil))
    simpa [SimpleGraph.Walk.length_append, hp] using hle
  · obtain ⟨p, hp⟩ := (hG u z).exists_walk_length_eq_dist
    cases p with
    | nil => exact (hzu rfl).elim
    | @cons _ y _ huy p' =>
      have hyq : y = q := Finset.mem_singleton.mp (hN ▸ (G.mem_neighborFinset u y).mpr huy)
      subst hyq
      have hle := G.dist_le p'
      rw [SimpleGraph.dist_comm (u := z) (v := u), ← hp, SimpleGraph.Walk.length_cons,
        SimpleGraph.dist_comm (u := z) (v := y)]
      exact Nat.add_le_add_right hle 1

private lemma count_roots_charpoly_ge_of_dvd {P : ℝ[X]} (hP : P.Monic) (μ : ℝ) (k : ℕ)
    (hdvd : (Polynomial.X - Polynomial.C μ) ^ k ∣ P) :
    k ≤ P.roots.count μ := by
  have hle := Polynomial.roots.le_of_dvd hP.ne_zero hdvd
  have hcnt := Multiset.count_le_of_le μ hle
  simpa [Polynomial.roots_pow, Polynomial.roots_X_sub_C] using hcnt

/-- In any connected finite simple graph `G` with `p` pendent vertices and `q` quasi-pendent
vertices, `-1 / 2` is an eigenvalue of $RD(G) = RD_0(G)$ with multiplicity at least `p - q`. -/
theorem Connected.card_pendent_sub_quasiPendent_le_count_genReciprocalDistSpectrum_zero
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (pendentFinset G).card - (quasiPendentFinset G).card ≤
      (genReciprocalDistSpectrum 0 G).count (-1 / 2) := by
  let P := pendentFinset G
  let Q := quasiPendentFinset G
  let F : V → Finset V := fun q ↦ P.filter (fun u ↦ G.Adj u q)
  have hF_nonempty : ∀ q ∈ Q, (F q).Nonempty := fun q hq ↦ by
    obtain ⟨v, hv1, hvq⟩ := (mem_quasiPendentFinset G q).mp hq
    exact ⟨v, Finset.mem_filter.mpr ⟨(mem_pendentFinset G v).mpr hv1, hvq⟩⟩
  have hF_disj : (Q : Set V).PairwiseDisjoint F := fun q₁ _ q₂ _ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      obtain ⟨huP, hadj₁⟩ := Finset.mem_filter.mp hu₁
      have hadj₂ := (Finset.mem_filter.mp hu₂).2
      have hN := neighborFinset_eq_singleton_of_pendent ((mem_pendentFinset G u).mp huP) hadj₁
      have hq₂ : q₂ ∈ ({q₁} : Finset V) := hN ▸ (G.mem_neighborFinset u q₂).mpr hadj₂
      exact hne (Finset.mem_singleton.mp hq₂).symm
  have hbiUnion : Q.biUnion F = P := by
    ext u
    simp only [Finset.mem_biUnion, F, Finset.mem_filter]
    refine ⟨fun ⟨_, _, huP, _⟩ ↦ huP, fun huP ↦ ?_⟩
    have hdeg : G.degree u = 1 := (mem_pendentFinset G u).mp huP
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree u ▸ hdeg)
    have hadj : G.Adj u q := (G.mem_neighborFinset u q).mp (hq ▸ Finset.mem_singleton_self q)
    exact ⟨q, (mem_quasiPendentFinset G q).mpr ⟨u, hdeg, hadj⟩, huP, hadj⟩
  have hcard_P : P.card = ∑ q ∈ Q, (F q).card := by
    rw [← hbiUnion, Finset.card_biUnion hF_disj]
  let rep : ∀ q : Q, V := fun q ↦ (hF_nonempty q.1 q.2).choose
  have hrep_mem : ∀ q : Q, rep q ∈ F q.1 := fun q ↦ (hF_nonempty q.1 q.2).choose_spec
  let E : ∀ q : Q, Finset V := fun q ↦ (F q.1).erase (rep q)
  have hfinrank : Module.finrank ℝ (pendentFiberSubspace G) = P.card - Q.card := by
    let uniqQ : ∀ u ∈ P, Q := fun u huP ↦ by
      have huB : u ∈ Q.biUnion F := hbiUnion.symm ▸ huP
      exact ⟨(Finset.mem_biUnion.mp huB).choose,
        (Finset.mem_biUnion.mp huB).choose_spec.1⟩
    have huniqQ_mem : ∀ (u : V) (huP : u ∈ P), u ∈ F (uniqQ u huP).1 := fun u huP ↦
      (Finset.mem_biUnion.mp (hbiUnion.symm ▸ huP)).choose_spec.2
    have huniqQ_eq : ∀ (u : V) (huP : u ∈ P) (q : Q), u ∈ F q.1 → uniqQ u huP = q :=
      fun u huP q huq ↦ Subtype.ext <| by
        by_contra hne
        exact Finset.disjoint_left.mp (hF_disj (uniqQ u huP).2 q.2 hne) (huniqQ_mem u huP) huq
    have h_entry :
        ∀ (y : ∀ q : Q, E q → ℝ) (q' : Q) (u : V) (huP : u ∈ P) (huF : u ∈ F q'.1),
          (let q0 := uniqQ u huP
           if hvE : u ∈ E q0 then y q0 ⟨u, hvE⟩ else -∑ z : E q0, y q0 z) =
          if hvE : u ∈ E q' then y q' ⟨u, hvE⟩ else -∑ z : E q', y q' z := by
      intro y q' u huP huF
      have h_aux : ∀ q₁ q₂ : Q, q₁ = q₂ →
          (if hvE : u ∈ E q₁ then y q₁ ⟨u, hvE⟩ else -∑ z : E q₁, y q₁ z) =
          if hvE : u ∈ E q₂ then y q₂ ⟨u, hvE⟩ else -∑ z : E q₂, y q₂ z := by
        rintro q₁ q₂ rfl; rfl
      exact h_aux (uniqQ u huP) q' (huniqQ_eq u huP q' huF)
    let e : (∀ q : Q, E q → ℝ) ≃ₗ[ℝ] pendentFiberSubspace G :=
      { toFun := fun y ↦
          ⟨fun v ↦
            if hvP : v ∈ P then
              let q := uniqQ v hvP
              if hvE : v ∈ E q then y q ⟨v, hvE⟩ else -∑ z : E q, y q z
            else 0, by
            refine ⟨fun w hw ↦ by
              have hwP : w ∉ P := hw
              simp [hwP], fun q hq ↦ ?_⟩
            let q' : Q := ⟨q, hq⟩
            rw [← Finset.add_sum_erase _ _ (hrep_mem q')]
            have hrepP : rep q' ∈ P := (Finset.mem_filter.mp (hrep_mem q')).1
            have hhead :
                (if hvP : rep q' ∈ P then
                  let q0 := uniqQ (rep q') hvP
                  if hvE : rep q' ∈ E q0 then y q0 ⟨rep q', hvE⟩ else -∑ z : E q0, y q0 z
                else 0) = -∑ z : E q', y q' z := by
              simp only [hrepP, ↓reduceDIte]
              rw [h_entry y q' (rep q') hrepP (hrep_mem q')]
              simp [E]
            have htail :
                ∑ u ∈ E q',
                  (if hvP : u ∈ P then
                    let q0 := uniqQ u hvP
                    if hvE : u ∈ E q0 then y q0 ⟨u, hvE⟩ else -∑ z : E q0, y q0 z
                  else 0) = ∑ z : E q', y q' z := by
              rw [← Finset.sum_attach (E q')]
              refine Finset.sum_congr rfl fun ⟨u, huE⟩ _ ↦ ?_
              have huF : u ∈ F q'.1 := Finset.mem_of_mem_erase huE
              have huP : u ∈ P := (Finset.mem_filter.mp huF).1
              simp only [huP, ↓reduceDIte]
              rw [h_entry y q' u huP huF]
              simp [huE]
            change _ + ∑ u ∈ E q', _ = 0
            rw [hhead, htail, neg_add_cancel]⟩
        map_add' := fun y₁ y₂ ↦ by
          ext v; simp only [Submodule.coe_add, Pi.add_apply]
          split_ifs with hvP hvE
          · rfl
          · simp only [Finset.sum_add_distrib]; ring
          · simp
        map_smul' := fun r y ↦ by
          ext v; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
          split_ifs with hvP hvE
          · rfl
          · simp [Finset.mul_sum]
          · simp
        invFun := fun x q z ↦ x.1 z.1
        left_inv := fun y ↦ funext fun q ↦ funext fun ⟨u, huE⟩ ↦ by
          dsimp only
          have huF : u ∈ F q.1 := Finset.mem_of_mem_erase huE
          have huP : u ∈ P := (Finset.mem_filter.mp huF).1
          simp only [huP, ↓reduceDIte]
          rw [h_entry y q u huP huF]
          simp [huE]
        right_inv := fun ⟨x, hx_out, hx_sum⟩ ↦ by
          ext v; dsimp only
          by_cases hvP : v ∈ P
          · simp only [hvP, ↓reduceDIte]
            by_cases hvE : v ∈ E (uniqQ v hvP)
            · simp [hvE]
            · simp only [hvE, ↓reduceDIte]
              have hvF : v ∈ F (uniqQ v hvP).1 := huniqQ_mem v hvP
              have hv_rep : v = rep (uniqQ v hvP) := by
                by_contra hne
                exact hvE (Finset.mem_erase.mpr ⟨hne, hvF⟩)
              have hsumE : ∑ z : E (uniqQ v hvP), x z.1 = ∑ z ∈ E (uniqQ v hvP), x z :=
                Finset.sum_coe_sort (E (uniqQ v hvP)) x
              rw [hsumE]
              conv_rhs => rw [hv_rep]
              have htot := Finset.add_sum_erase (F (uniqQ v hvP).1) x (hrep_mem (uniqQ v hvP))
              have hzero : ∑ u ∈ F (uniqQ v hvP).1, x u = 0 :=
                hx_sum (uniqQ v hvP).1 (uniqQ v hvP).2
              linarith
          · simp [hvP, hx_out v hvP] }
    rw [← e.finrank_eq, Module.finrank_pi_fintype]
    simp only [Module.finrank_pi, Fintype.card_coe]
    have hsumE : ∑ q : Q, (E q).card = ∑ q ∈ Q, ((F q).card - 1) := by
      rw [← Finset.sum_coe_sort Q]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.card_erase_of_mem (hrep_mem q)
    rw [hsumE]
    have hadd : (∑ q ∈ Q, ((F q).card - 1)) + Q.card = P.card := by
      have hcard_Q : Q.card = ∑ _q ∈ Q, 1 := by simp
      rw [hcard_P, hcard_Q, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q hq ↦
        Nat.sub_add_cancel (Finset.card_pos.mpr (hF_nonempty q hq))
    omega
  have hact : ∀ x ∈ pendentFiberSubspace G,
      (genReciprocalDistMatrix 0 G).mulVecLin x = (-1 / 2 : ℝ) • x := by
    rintro x ⟨hx_out, hx_sum⟩
    ext z
    simp only [genReciprocalDistMatrix_zero, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Pi.smul_apply, smul_eq_mul]
    have hsupp : ∑ v : V, reciprocalDistMatrix G z v * x v =
        ∑ v ∈ P, reciprocalDistMatrix G z v * x v :=
      (Finset.sum_subset (Finset.subset_univ P) fun v _ hv ↦ by rw [hx_out v hv, mul_zero]).symm
    rw [hsupp, ← hbiUnion, Finset.sum_biUnion hF_disj]
    have hfib : ∀ q ∈ Q,
        ∑ u ∈ F q, reciprocalDistMatrix G z u * x u =
          if z ∈ F q then (-1 / 2 : ℝ) * x z else 0 := fun q hq ↦ by
      by_cases hzF : z ∈ F q
      · simp only [hzF, ↓reduceIte]
        obtain ⟨hzP, hzq⟩ := Finset.mem_filter.mp hzF
        rw [← Finset.add_sum_erase _ _ hzF, reciprocalDistMatrix_apply_self, zero_mul, zero_add]
        have h2 : ∑ u ∈ (F q).erase z, reciprocalDistMatrix G z u * x u =
            (2 : ℝ)⁻¹ * ∑ u ∈ (F q).erase z, x u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u huE ↦ ?_
          obtain ⟨huP, huq⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase huE)
          rw [reciprocalDistMatrix_apply,
            dist_pendent_eq_succ hG ((mem_pendentFinset G u).mp huP) huq
              (Finset.ne_of_mem_erase huE).symm,
            G.dist_eq_one_iff_adj.mpr hzq]
          norm_num
        have htot := Finset.add_sum_erase (F q) x hzF
        have hzero : ∑ u ∈ F q, x u = 0 := hx_sum q hq
        rw [h2]; linarith
      · simp only [hzF, ↓reduceIte]
        have hconst : ∑ u ∈ F q, reciprocalDistMatrix G z u * x u =
            ((G.dist z q + 1 : ℕ) : ℝ)⁻¹ * ∑ u ∈ F q, x u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u huF ↦ ?_
          obtain ⟨huP, huq⟩ := Finset.mem_filter.mp huF
          have hzu : z ≠ u := fun h ↦ hzF (h ▸ huF)
          rw [reciprocalDistMatrix_apply,
            dist_pendent_eq_succ hG ((mem_pendentFinset G u).mp huP) huq hzu]
        rw [hconst, hx_sum q hq, mul_zero]
    rw [Finset.sum_congr rfl hfib]
    by_cases hzP : z ∈ P
    · obtain ⟨q₀, hq₀Q, hzq₀⟩ := Finset.mem_biUnion.mp (hbiUnion.symm ▸ hzP)
      rw [Finset.sum_eq_single q₀]
      · simp [hzq₀]
      · intro q hqQ hne
        have hz_not : z ∉ F q := Finset.disjoint_left.mp (hF_disj hq₀Q hqQ hne.symm) hzq₀
        simp [hz_not]
      · intro hnot; exact (hnot hq₀Q).elim
    · rw [hx_out z hzP, mul_zero]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hz_not : z ∉ F q := fun hzF ↦ hzP (Finset.mem_filter.mp hzF).1
      simp [hz_not]
  have hdvd := LinearMap.X_sub_C_pow_finrank_dvd_charpoly_of_forall_mem
    (genReciprocalDistMatrix 0 G).mulVecLin (pendentFiberSubspace G) (-1 / 2) hact
  rw [hfinrank, Matrix.charpoly_mulVecLin, ← genReciprocalDistCharpoly_def] at hdvd
  rw [genReciprocalDistSpectrum_def]
  exact count_roots_charpoly_ge_of_dvd (monic_genReciprocalDistCharpoly 0 G) _ _ hdvd

end PendentVertices

/-! ### 2. Complete Multipartite Graphs -/

section CompleteMultipartite

variable {ι : Type*}

/-- Connectedness of `SimpleGraph.completeMultipartiteGraph V` when `ι` has at least two parts and
every part `V i` is nonempty. -/
theorem connected_completeMultipartiteGraph [Nontrivial ι] (V : ι → Type*) [∀ i, Nonempty (V i)] :
    (SimpleGraph.completeMultipartiteGraph V).Connected := by
  classical
  have hnonempty : Nonempty (Σ i, V i) := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    obtain ⟨x⟩ := ‹∀ i, Nonempty (V i)› i
    exact ⟨⟨i, x⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases hij : u.1 = v.1
  · obtain ⟨j, hj⟩ := exists_ne u.1
    obtain ⟨w⟩ := ‹∀ i, Nonempty (V i)› j
    have huw : (SimpleGraph.completeMultipartiteGraph V).Adj u ⟨j, w⟩ := hj.symm
    have hwv : (SimpleGraph.completeMultipartiteGraph V).Adj ⟨j, w⟩ v := by
      change j ≠ v.1
      exact fun h ↦ hj (h.trans hij.symm)
    exact (SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv .nil)).reachable
  · exact SimpleGraph.Adj.reachable hij

/-- Pairwise distances in a complete multipartite graph with at least two nonempty parts: `0` on
the diagonal, `2` for distinct vertices in the same part, and `1` across distinct parts. -/
theorem dist_completeMultipartiteGraph [DecidableEq ι] [Nontrivial ι] (V : ι → Type*)
    [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] (u v : Σ i, V i) :
    (SimpleGraph.completeMultipartiteGraph V).dist u v =
      if u = v then 0 else if u.1 = v.1 then 2 else 1 := by
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    by_cases hij : u.1 = v.1
    · simp only [hij, ↓reduceIte]
      obtain ⟨j, hj⟩ := exists_ne u.1
      obtain ⟨w⟩ := ‹∀ i, Nonempty (V i)› j
      have huw : (SimpleGraph.completeMultipartiteGraph V).Adj u ⟨j, w⟩ := hj.symm
      have hwv : (SimpleGraph.completeMultipartiteGraph V).Adj ⟨j, w⟩ v := by
        change j ≠ v.1
        exact fun h ↦ hj (h.trans hij.symm)
      have hle : (SimpleGraph.completeMultipartiteGraph V).dist u v ≤ 2 :=
        (SimpleGraph.completeMultipartiteGraph V).dist_le
          (SimpleGraph.Walk.cons huw (SimpleGraph.Walk.cons hwv .nil))
      have hpos : 0 < (SimpleGraph.completeMultipartiteGraph V).dist u v :=
        (connected_completeMultipartiteGraph V).pos_dist_of_ne huv
      have hne1 : (SimpleGraph.completeMultipartiteGraph V).dist u v ≠ 1 := fun h1 ↦
        ((SimpleGraph.completeMultipartiteGraph V).dist_eq_one_iff_adj.mp h1) hij
      omega
    · simp only [hij, ↓reduceIte]
      exact (SimpleGraph.completeMultipartiteGraph V).dist_eq_one_iff_adj.mpr hij

/-- Exact reciprocal transmission of a vertex `u` in `SimpleGraph.completeMultipartiteGraph V`:
`n - n_{u.1} / 2 - 1 / 2`, where `n = Fintype.card (Σ k, V k)` and `n_i = Fintype.card (V i)`. -/
theorem reciprocalTransmission_completeMultipartiteGraph [Fintype ι] [Nontrivial ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (u : Σ i, V i) :
    reciprocalTransmission (SimpleGraph.completeMultipartiteGraph V) u =
      (Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V u.1) : ℝ) / 2 - 1 / 2 := by
  classical
  rcases u with ⟨i, x⟩
  rw [reciprocalTransmission_def, Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hsame :
      ∑ y : V i, reciprocalDistMatrix (SimpleGraph.completeMultipartiteGraph V) ⟨i, x⟩ ⟨i, y⟩ =
        ((Fintype.card (V i) : ℝ) - 1) / 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), reciprocalDistMatrix_apply_self, zero_add]
    have h2 : ∀ y ∈ Finset.univ.erase x,
        reciprocalDistMatrix (SimpleGraph.completeMultipartiteGraph V) ⟨i, x⟩ ⟨i, y⟩ =
          (2 : ℝ)⁻¹ := fun y hy ↦ by
      have hne : (⟨i, x⟩ : Σ k, V k) ≠ ⟨i, y⟩ :=
        fun h ↦ (Finset.mem_erase.mp hy).1.symm (eq_of_heq (Sigma.mk.inj h).2)
      rw [reciprocalDistMatrix_apply, dist_completeMultipartiteGraph]
      simp [hne]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    ring
  have hoff :
      ∑ j ∈ Finset.univ.erase i, ∑ y : V j,
        reciprocalDistMatrix (SimpleGraph.completeMultipartiteGraph V) ⟨i, x⟩ ⟨j, y⟩ =
        (Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) := by
    have hj : ∀ j ∈ Finset.univ.erase i,
        ∑ y : V j,
          reciprocalDistMatrix (SimpleGraph.completeMultipartiteGraph V) ⟨i, x⟩ ⟨j, y⟩ =
          (Fintype.card (V j) : ℝ) := fun j hj ↦ by
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have h1 : ∀ y : V j,
          reciprocalDistMatrix (SimpleGraph.completeMultipartiteGraph V) ⟨i, x⟩ ⟨j, y⟩ = 1 :=
        fun y ↦ reciprocalDistMatrix_apply_of_adj hij
      rw [Finset.sum_congr rfl fun y _ ↦ h1 y, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
    rw [Finset.sum_congr rfl hj]
    have htot : (Fintype.card (Σ k, V k) : ℝ) = ∑ k : ι, (Fintype.card (V k) : ℝ) := by
      simp [Fintype.card_sigma]
    rw [htot, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  rw [hsame, hoff]; ring

/-- The $r \times r$ equitable quotient matrix $T$ of $RD_\alpha(K_{n_1, \dots, n_r})$ with
diagonal entries `α * (n - n_i) + (n_i - 1) / 2` and off-diagonal entries `(1 - α) * n_j`. -/
@[nolint defsWithUnderscore]
noncomputable def multipartiteQuotientMatrix [Fintype ι] [DecidableEq ι] (α : ℝ)
    (V : ι → Type*) [∀ i, Fintype (V i)] :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ)) +
        ((Fintype.card (V i) : ℝ) - 1) / 2
    else
      (1 - α) * (Fintype.card (V j) : ℝ)

theorem multipartiteQuotientMatrix_def [Fintype ι] [DecidableEq ι] (α : ℝ)
    (V : ι → Type*) [∀ i, Fintype (V i)] :
    multipartiteQuotientMatrix α V =
      Matrix.of fun i j ↦
        if i = j then
          α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ)) +
            ((Fintype.card (V i) : ℝ) - 1) / 2
        else
          (1 - α) * (Fintype.card (V j) : ℝ) := by rfl

@[simp, grind =] theorem multipartiteQuotientMatrix_apply_self [Fintype ι] [DecidableEq ι] (α : ℝ)
    (V : ι → Type*) [∀ i, Fintype (V i)] (i : ι) :
    multipartiteQuotientMatrix α V i i =
      α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ)) +
        ((Fintype.card (V i) : ℝ) - 1) / 2 := by
  simp [multipartiteQuotientMatrix_def]

@[simp, grind =] theorem multipartiteQuotientMatrix_apply_ne [Fintype ι] [DecidableEq ι] (α : ℝ)
    (V : ι → Type*) [∀ i, Fintype (V i)] {i j : ι} (hij : i ≠ j) :
    multipartiteQuotientMatrix α V i j = (1 - α) * (Fintype.card (V j) : ℝ) := by
  simp [multipartiteQuotientMatrix_def, hij]

private noncomputable def multipartiteSigmaEquiv (V : ι → Type*) [∀ i, Fintype (V i)] :
    (Σ i : ι, Fin (Fintype.card (V i))) ≃ Σ i : ι, V i :=
  Equiv.sigmaCongrRight fun i ↦ (Fintype.equivFin (V i)).symm

private lemma multipartiteSigmaEquiv_fst (V : ι → Type*) [∀ i, Fintype (V i)]
    (u : Σ i : ι, Fin (Fintype.card (V i))) :
    (multipartiteSigmaEquiv V u).1 = u.1 := rfl

private lemma multipartiteSigmaEquiv_symm_fst (V : ι → Type*) [∀ i, Fintype (V i)]
    (v : Σ i : ι, V i) :
    ((multipartiteSigmaEquiv V).symm v).1 = v.1 := rfl

private def multipartiteInterBlock [DecidableEq ι] (α : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1 - α

private lemma isSymm_multipartiteInterBlock [DecidableEq ι] (α : ℝ) :
    (multipartiteInterBlock (ι := ι) α).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · simp [multipartiteInterBlock, hij, Ne.symm hij]

private lemma reindex_genReciprocalDistMatrix_completeMultipartiteGraph [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (α : ℝ) :
    (genReciprocalDistMatrix α (SimpleGraph.completeMultipartiteGraph V)).reindex
        (multipartiteSigmaEquiv V).symm (multipartiteSigmaEquiv V).symm =
      Matrix.shiftedBlockEquitableMatrix (fun i ↦ Fintype.card (V i))
        (fun i ↦ α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) / 2 - 1 / 2))
        (fun _ ↦ (1 - α) / 2)
        (multipartiteInterBlock α) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.shiftedBlockEquitableMatrix_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hab : a = b
    · subst hab
      simp [multipartiteSigmaEquiv, reciprocalTransmission_completeMultipartiteGraph]
    · have hne : (⟨i, a⟩ : Σ k, Fin (Fintype.card (V k))) ≠ ⟨i, b⟩ :=
        fun h ↦ hab (eq_of_heq (Sigma.mk.inj h).2)
      have hv_ne : (multipartiteSigmaEquiv V ⟨i, a⟩) ≠ (multipartiteSigmaEquiv V ⟨i, b⟩) :=
        (multipartiteSigmaEquiv V).injective.ne hne
      simp only [hne, ↓reduceIte]
      rw [genReciprocalDistMatrix_apply_ne α _ hv_ne, reciprocalDistMatrix_apply,
        dist_completeMultipartiteGraph, ite_eq_right_iff.mpr fun h ↦ (hv_ne h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (by
          rw [multipartiteSigmaEquiv_fst, multipartiteSigmaEquiv_fst])).elim]
      norm_num; ring
  · have hne : (⟨i, a⟩ : Σ k, Fin (Fintype.card (V k))) ≠ ⟨j, b⟩ :=
      fun h ↦ hij (Sigma.mk.inj h).1
    have hv_ne : (multipartiteSigmaEquiv V ⟨i, a⟩) ≠ (multipartiteSigmaEquiv V ⟨j, b⟩) :=
      (multipartiteSigmaEquiv V).injective.ne hne
    simp only [hne, hij, ↓reduceIte, multipartiteInterBlock, Matrix.of_apply]
    rw [genReciprocalDistMatrix_apply_ne α _ hv_ne,
      reciprocalDistMatrix_apply_of_adj (by simpa [multipartiteSigmaEquiv] using hij), mul_one]

private lemma shiftedBlockEquitableQuotient_eq_multipartiteQuotientMatrix
    [Fintype ι] [DecidableEq ι] (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (α : ℝ) :
    Matrix.shiftedBlockEquitableQuotient (fun i ↦ Fintype.card (V i))
        (fun i ↦ α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) / 2 - 1 / 2))
        (fun _ ↦ (1 - α) / 2)
        (multipartiteInterBlock α) =
      multipartiteQuotientMatrix α V := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte,
      multipartiteQuotientMatrix_apply_self, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    ring
  · simp only [Matrix.shiftedBlockEquitableQuotient_apply, hij, ↓reduceIte,
      multipartiteInterBlock, Matrix.of_apply, multipartiteQuotientMatrix_apply_ne α V hij]
    ring

/-- The part projection `Sigma.fst` is an equitable partition of
`genReciprocalDistMatrix α (SimpleGraph.completeMultipartiteGraph V)` with quotient matrix
`multipartiteQuotientMatrix α V`. -/
theorem isEquitablePartition_multipartiteQuotientMatrix [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] (α : ℝ) :
    Matrix.IsEquitablePartition Sigma.fst (multipartiteQuotientMatrix α V)
      (genReciprocalDistMatrix α (SimpleGraph.completeMultipartiteGraph V)) := by
  have heq := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix
    (fun i ↦ Fintype.card (V i))
    (fun i ↦ α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) / 2 - 1 / 2))
    (fun _ ↦ (1 - α) / 2)
    (multipartiteInterBlock α)
  rw [← reindex_genReciprocalDistMatrix_completeMultipartiteGraph V α,
    shiftedBlockEquitableQuotient_eq_multipartiteQuotientMatrix V α] at heq
  rw [Matrix.isEquitablePartition_iff] at heq ⊢
  intro ⟨i, x⟩ b
  have hv := heq ((multipartiteSigmaEquiv V).symm ⟨i, x⟩) b
  rw [multipartiteSigmaEquiv_symm_fst] at hv
  rw [← hv, Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv (multipartiteSigmaEquiv V).symm _ _ fun j ↦ by
    rw [multipartiteSigmaEquiv_symm_fst, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Characteristic polynomial factorization of $RD_\alpha(G)$ for a complete multipartite graph
`SimpleGraph.completeMultipartiteGraph V` with at least two nonempty parts. -/
theorem genReciprocalDistCharpoly_completeMultipartiteGraph [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (α : ℝ) :
    genReciprocalDistCharpoly α (SimpleGraph.completeMultipartiteGraph V) =
      (multipartiteQuotientMatrix α V).charpoly *
        ∏ i : ι,
          (Polynomial.X - Polynomial.C
            (α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) / 2) - 1 / 2)) ^
            (Fintype.card (V i) - 1) := by
  have hp : ∀ i : ι, 1 ≤ Fintype.card (V i) := fun _ ↦ Fintype.card_pos
  rw [genReciprocalDistCharpoly_def,
    ← Matrix.charpoly_reindex (multipartiteSigmaEquiv V).symm
      (genReciprocalDistMatrix α (SimpleGraph.completeMultipartiteGraph V)),
    reindex_genReciprocalDistMatrix_completeMultipartiteGraph V α,
    Matrix.charpoly_shiftedBlockEquitableMatrix _ hp,
    shiftedBlockEquitableQuotient_eq_multipartiteQuotientMatrix V α]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ (Fintype.card (V i) - 1)) ?_
  exact congrArg (Polynomial.X - Polynomial.C ·) (by ring)

/-- The characteristic polynomial of `multipartiteQuotientMatrix α V` splits over `ℝ`. -/
theorem splits_charpoly_multipartiteQuotientMatrix [Fintype ι] [DecidableEq ι] (V : ι → Type*)
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] (α : ℝ) :
    (multipartiteQuotientMatrix α V).charpoly.Splits := by
  have hp : ∀ i : ι, 1 ≤ Fintype.card (V i) := fun _ ↦ Fintype.card_pos
  rw [← shiftedBlockEquitableQuotient_eq_multipartiteQuotientMatrix V α]
  exact Matrix.splits_charpoly_shiftedBlockEquitableQuotient _ hp _ _
    (isSymm_multipartiteInterBlock α)

/-- Exact multiset $RD_\alpha$-spectrum decomposition of a complete multipartite graph
`SimpleGraph.completeMultipartiteGraph V` with at least two nonempty parts. -/
theorem genReciprocalDistSpectrum_completeMultipartiteGraph [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (α : ℝ) :
    genReciprocalDistSpectrum α (SimpleGraph.completeMultipartiteGraph V) =
      (multipartiteQuotientMatrix α V).charpoly.roots +
        ∑ i : ι,
          Multiset.replicate (Fintype.card (V i) - 1)
            (α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) / 2) - 1 / 2) := by
  have hp : ∀ i : ι, 1 ≤ Fintype.card (V i) := fun _ ↦ Fintype.card_pos
  rw [genReciprocalDistSpectrum_def, genReciprocalDistCharpoly_def,
    ← Matrix.charpoly_reindex (multipartiteSigmaEquiv V).symm
      (genReciprocalDistMatrix α (SimpleGraph.completeMultipartiteGraph V)),
    reindex_genReciprocalDistMatrix_completeMultipartiteGraph V α,
    Matrix.roots_charpoly_shiftedBlockEquitableMatrix _ hp,
    shiftedBlockEquitableQuotient_eq_multipartiteQuotientMatrix V α]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  ring

/-- For each part `i : ι` of a complete multipartite graph with at least two nonempty parts,
`α * (n - n_i / 2) - 1 / 2` has multiplicity at least `n_i - 1` in the $RD_\alpha$-spectrum. -/
theorem card_sub_one_le_count_genReciprocalDistSpectrum_completeMultipartiteGraph
    [Fintype ι] [DecidableEq ι] [Nontrivial ι] (V : ι → Type*) [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] (α : ℝ) (i : ι) :
    Fintype.card (V i) - 1 ≤
      (genReciprocalDistSpectrum α (SimpleGraph.completeMultipartiteGraph V)).count
        (α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) / 2) - 1 / 2) := by
  rw [genReciprocalDistSpectrum_completeMultipartiteGraph V α, Multiset.count_add]
  have hle :
      Multiset.replicate (Fintype.card (V i) - 1)
          (α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) / 2) - 1 / 2) ≤
        ∑ j : ι,
          Multiset.replicate (Fintype.card (V j) - 1)
            (α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V j) : ℝ) / 2) - 1 / 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact Multiset.le_add_right _ _
  have hcnt := Multiset.count_le_of_le
    (α * ((Fintype.card (Σ k, V k) : ℝ) - (Fintype.card (V i) : ℝ) / 2) - 1 / 2) hle
  rw [Multiset.count_replicate_self] at hcnt
  omega

/-- Explicit `Fin r`-indexed quotient matrix $T$ of $RD_\alpha(K_{p_1, \dots, p_r})$. -/
@[nolint defsWithUnderscore]
noncomputable def multipartiteQuotientMatrixFin {r : ℕ} (α : ℝ) (p : Fin r → ℕ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      α * (((∑ k : Fin r, p k : ℕ) : ℝ) - (p i : ℝ)) + ((p i : ℝ) - 1) / 2
    else
      (1 - α) * (p j : ℝ)

theorem multipartiteQuotientMatrixFin_def {r : ℕ} (α : ℝ) (p : Fin r → ℕ) :
    multipartiteQuotientMatrixFin α p =
      Matrix.of fun i j ↦
        if i = j then
          α * (((∑ k : Fin r, p k : ℕ) : ℝ) - (p i : ℝ)) + ((p i : ℝ) - 1) / 2
        else
          (1 - α) * (p j : ℝ) := by rfl

@[simp] theorem multipartiteQuotientMatrixFin_eq {r : ℕ} (α : ℝ) (p : Fin r → ℕ) :
    multipartiteQuotientMatrixFin α p = multipartiteQuotientMatrix α (fun i ↦ Fin (p i)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [multipartiteQuotientMatrixFin_def, Fintype.card_sigma]
  · simp [multipartiteQuotientMatrixFin_def, hij]

/-- Characteristic polynomial of $RD_\alpha(K_{p_1, \dots, p_r})$ on `Fin r`-indexed parts (`2 ≤ r`
and `∀ i, 1 ≤ p i`). -/
theorem genReciprocalDistCharpoly_completeMultipartiteGraph_fin {r : ℕ} (hr : 2 ≤ r)
    {p : Fin r → ℕ} (hp : ∀ i, 1 ≤ p i) (α : ℝ) :
    genReciprocalDistCharpoly α (SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p i)) =
      (multipartiteQuotientMatrixFin α p).charpoly *
        ∏ i : Fin r,
          (Polynomial.X - Polynomial.C
            (α * (((∑ k : Fin r, p k : ℕ) : ℝ) - (p i : ℝ) / 2) - 1 / 2)) ^ (p i - 1) := by
  have : Nontrivial (Fin r) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have : ∀ i : Fin r, Nonempty (Fin (p i)) := fun i ↦ ⟨⟨0, hp i⟩⟩
  simpa [Fintype.card_sigma] using
    genReciprocalDistCharpoly_completeMultipartiteGraph (fun i ↦ Fin (p i)) α

/-- Exact multiset $RD_\alpha$-spectrum of $K_{p_1, \dots, p_r}$ on `Fin r`-indexed parts (`2 ≤ r`
and `∀ i, 1 ≤ p i`). -/
theorem genReciprocalDistSpectrum_completeMultipartiteGraph_fin {r : ℕ} (hr : 2 ≤ r)
    {p : Fin r → ℕ} (hp : ∀ i, 1 ≤ p i) (α : ℝ) :
    genReciprocalDistSpectrum α (SimpleGraph.completeMultipartiteGraph fun i ↦ Fin (p i)) =
      (multipartiteQuotientMatrixFin α p).charpoly.roots +
        ∑ i : Fin r,
          Multiset.replicate (p i - 1)
            (α * (((∑ k : Fin r, p k : ℕ) : ℝ) - (p i : ℝ) / 2) - 1 / 2) := by
  have : Nontrivial (Fin r) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have : ∀ i : Fin r, Nonempty (Fin (p i)) := fun i ↦ ⟨⟨0, hp i⟩⟩
  simpa [Fintype.card_sigma] using
    genReciprocalDistSpectrum_completeMultipartiteGraph (fun i ↦ Fin (p i)) α

end CompleteMultipartite

end Papers.arxiv_2204_03787
