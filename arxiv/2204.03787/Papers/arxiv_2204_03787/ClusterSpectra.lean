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

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2204_03787.Spectrum

import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Graph Modules, Vertex Clusters, and Clique-Substituted $RD_\alpha$-Spectra

This module establishes the generalized reciprocal distance spectral theory of graph modules,
vertex clusters, and clique-substituted cluster graphs $G(K_c)$ under standard Lean axioms.

## Main declarations

- **Graph modules and eigenvalue multiplicity bounds**:
  `dist_eq_of_isModule`, `Connected.dist_eq_two_of_isModule_isIndepSet`,
  `Connected.reciprocalTransmission_eq_of_isModule_isIndepSet`,
  `dist_eq_one_of_isClique`, `reciprocalTransmission_eq_of_isModule_isClique`,
  `Connected.card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isIndepSet`,
  `not_mem_genReciprocalDistSpectrum_completeGraph_three_errata`,
  `card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isClique`.
- **Vertex clusters, clique replacement $G(K_c)$, and equitable quotient spectra**:
  `IsCluster`, `clusterCliqueGraph`, `clusterExtRecipDist`, `clusterPartition`,
  `clusterQuotientIndep`, `clusterQuotientClique`,
  `Connected.isEquitablePartition_clusterQuotientIndep`,
  `Connected.isEquitablePartition_clusterQuotientClique`,
  `Connected.genReciprocalDistCharpoly_of_isCluster`,
  `Connected.genReciprocalDistSpectrum_of_isCluster`,
  `Connected.genReciprocalDistCharpoly_clusterCliqueGraph_of_isCluster`,
  `Connected.genReciprocalDistSpectrum_clusterCliqueGraph_of_isCluster`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.03787v1`), Section 2
(Lines 188–271):
- Proposition 2.6(i) (Lines 190–192):
  `Connected.card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isIndepSet`.
- Proposition 2.6(ii) counterexample and sharp repair (Lines 190, 193–194):
  `not_mem_genReciprocalDistSpectrum_completeGraph_three_errata`,
  `card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isClique`.
- Cluster definition and $G(K_c)$ (Lines 196–244):
  `IsCluster`, `clusterCliqueGraph`, `Connected.dist_clusterCliqueGraph_eq_of_not_both_mem`,
  `Connected.reciprocalTransmission_clusterCliqueGraph_of_mem`,
  `Connected.reciprocalTransmission_clusterCliqueGraph_of_notMem`.
- Theorem 2.7(i)–(ii) (Lines 245–271):
  `clusterQuotientIndep`, `clusterQuotientClique`,
  `Connected.genReciprocalDistCharpoly_of_isCluster`,
  `Connected.genReciprocalDistSpectrum_of_isCluster`,
  `Connected.genReciprocalDistCharpoly_clusterCliqueGraph_of_isCluster`,
  `Connected.genReciprocalDistSpectrum_clusterCliqueGraph_of_isCluster`.

## Formalization Notes

- **Proposition 2.6(ii)** (`main.tex`, Lines 190, 193–194):
  For a clique module $C \subseteq V(G)$ of size $c$ whose vertices have reciprocal transmission
  $t = RTr_G(v)$ in $G$, `arXiv:2204.03787v1` states that $\alpha(t + \frac{1}{2}c + \frac{1}{2})
  - 1$ is an eigenvalue of $RD_\alpha(G)$ of multiplicity at least $c - 1$ (conflating $RTr_G(v)$
  with the transmission before inserting the edges of $C$, as in $G(K_c)$ of Theorem 2.7(ii)).
  On $G = K_3$ (`⊤ : SimpleGraph (Fin 3)`) with $C = \{0, 1\}$ ($c = 2$), $t = 2$, and
  `α = 1 / 2`, the claimed value `3 / 4` is not in `σ(RD_{1/2}(K_3)) = {2, 1/2, 1/2}`
  (`not_mem_genReciprocalDistSpectrum_completeGraph_three_errata`). The true eigenvalue of
  multiplicity at least `c - 1` is `α(t + 1) - 1`
  (`card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isClique`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2204_03787

/-! ### 1. Zero-Sum Eigenspaces and Graph Modules -/

private def finsetZeroSumSubspace {V : Type*} (C : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {x : V → ℝ | (∀ w, w ∉ C → x w = 0) ∧ ∑ u ∈ C, x u = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  add_mem' {x y} hx hy :=
    ⟨fun w hw ↦ by simp [hx.1 w hw, hy.1 w hw],
     by simp only [Pi.add_apply, Finset.sum_add_distrib, hx.2, hy.2, add_zero]⟩
  smul_mem' r {x} hx :=
    ⟨fun w hw ↦ by simp [hx.1 w hw],
     by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2, mul_zero]⟩

private lemma finrank_finsetZeroSumSubspace {V : Type*} (C : Finset V) :
    Module.finrank ℝ (finsetZeroSumSubspace C) = C.card - 1 := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · have hbot : finsetZeroSumSubspace (∅ : Finset V) = ⊥ := by
      ext x; simp only [Submodule.mem_bot]
      exact ⟨fun hx ↦ funext fun w ↦ hx.1 w (Finset.notMem_empty w),
        fun hx ↦ by subst hx; exact ⟨fun _ _ ↦ rfl, rfl⟩⟩
    rw [hbot, finrank_bot, Finset.card_empty]
  · let E := C.erase u₀
    let e : (E → ℝ) ≃ₗ[ℝ] finsetZeroSumSubspace C :=
      { toFun := fun y ↦
          ⟨fun v ↦ if hv : v ∈ E then y ⟨v, hv⟩ else if v = u₀ then -∑ z : E, y z else 0, by
            refine ⟨fun w hw ↦ ?_, ?_⟩
            · have hwE : w ∉ E := fun h ↦ hw (Finset.mem_of_mem_erase h)
              have hwu : w ≠ u₀ := fun h ↦ hw (h ▸ hu₀)
              simp [hwE, hwu]
            · rw [← Finset.add_sum_erase _ _ hu₀]
              have hu₀E : u₀ ∉ E := Finset.notMem_erase u₀ C
              simp only [hu₀E, ↓reduceDIte, ↓reduceIte]
              have hsum :
                  ∑ x ∈ E, (if hv : x ∈ E then y ⟨x, hv⟩
                    else if x = u₀ then -∑ z : E, y z else 0) =
                    ∑ z : E, y z := by
                rw [← Finset.sum_attach E]
                exact Finset.sum_congr rfl fun ⟨x, hx⟩ _ ↦ by simp [hx]
              rw [hsum, neg_add_cancel]⟩
        map_add' := fun y₁ y₂ ↦ by
          ext v; simp only [Submodule.coe_add, Pi.add_apply]
          split_ifs with hv hvu
          · rfl
          · simp only [Finset.sum_add_distrib]; ring
          · simp
        map_smul' := fun r y ↦ by
          ext v; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
          split_ifs with hv hvu
          · rfl
          · simp [Finset.mul_sum]
          · simp
        invFun := fun x z ↦ x.1 z.1
        left_inv := fun y ↦ funext fun ⟨z, hz⟩ ↦ by simp [hz]
        right_inv := fun ⟨x, hx_out, hx_sum⟩ ↦ by
          ext v; dsimp only
          split_ifs with hv hvu
          · rfl
          · subst hvu
            have hsumE : ∑ z : E, x z.1 = ∑ z ∈ E, x z := Finset.sum_coe_sort E x
            rw [hsumE]
            have htot := Finset.add_sum_erase C x hu₀
            linarith
          · have hvC : v ∉ C := fun hC ↦ hv (Finset.mem_erase.mpr ⟨hvu, hC⟩)
            exact (hx_out v hvC).symm }
    rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe, Finset.card_erase_of_mem hu₀]

private lemma dvd_charpoly_of_const_block {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (C : Finset V) (d c : ℝ)
    (hd : ∀ u ∈ C, A u u = d)
    (hc : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → A u v = c)
    (hext : ∀ w, w ∉ C → ∀ u ∈ C, ∀ v ∈ C, A w u = A w v) :
    (Polynomial.X - Polynomial.C (d - c)) ^ (C.card - 1) ∣ A.charpoly := by
  have hact : ∀ x ∈ finsetZeroSumSubspace C, A.mulVecLin x = (d - c) • x := by
    rintro x ⟨hx_out, hx_sum⟩
    ext z
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsupp : ∑ v : V, A z v * x v = ∑ v ∈ C, A z v * x v :=
      (Finset.sum_subset (Finset.subset_univ C) fun v _ hv ↦ by rw [hx_out v hv, mul_zero]).symm
    rw [hsupp]
    by_cases hz : z ∈ C
    · rw [← Finset.add_sum_erase _ _ hz, hd z hz]
      have herase : ∑ v ∈ C.erase z, A z v * x v = c * ∑ v ∈ C.erase z, x v := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v hv ↦ by
          rw [hc z hz v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm]
      have herase_sum : ∑ v ∈ C.erase z, x v = -x z := by
        linarith [Finset.add_sum_erase C x hz]
      rw [herase, herase_sum]; ring
    · rw [hx_out z hz, mul_zero]
      rcases C.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
      · simp
      · have hconst : ∑ v ∈ C, A z v * x v = A z u₀ * ∑ v ∈ C, x v := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v hv ↦ by rw [hext z hz v hv u₀ hu₀]
        rw [hconst, hx_sum, mul_zero]
  have hdvd := LinearMap.X_sub_C_pow_finrank_dvd_charpoly_of_forall_mem A.mulVecLin
    (finsetZeroSumSubspace C) (d - c) hact
  rwa [finrank_finsetZeroSumSubspace, Matrix.charpoly_mulVecLin] at hdvd

private lemma count_roots_charpoly_ge_of_dvd {P : ℝ[X]} (hP : P.Monic) (μ : ℝ) (k : ℕ)
    (hdvd : (Polynomial.X - Polynomial.C μ) ^ k ∣ P) :
    k ≤ P.roots.count μ := by
  have hle := Polynomial.roots.le_of_dvd hP.ne_zero hdvd
  have hcnt := Multiset.count_le_of_le μ hle
  simpa [Polynomial.roots_pow, Polynomial.roots_X_sub_C] using hcnt

private lemma exists_walk_le_of_isModule {V : Type*} {G : SimpleGraph V} {M : Set V}
    (hM : G.IsModule M) {w u v : V} (hw : w ∉ M) (hu : u ∈ M) (hv : v ∈ M)
    (p : G.Walk w u) : ∃ q : G.Walk w v, q.length ≤ p.length := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons a b _ hadj p' ih =>
    by_cases hb : b ∈ M
    · exact ⟨SimpleGraph.Walk.cons ((hM.adj_iff hw hb hv).mp hadj) .nil, by simp⟩
    · obtain ⟨q', hq'⟩ := ih hb hu
      exact ⟨SimpleGraph.Walk.cons hadj q', Nat.add_le_add_right hq' 1⟩

section ModuleSpectra

variable {V : Type*}

/-- Every external vertex `w ∉ M` has identical graph distance to all vertices of a module `M`. -/
theorem dist_eq_of_isModule {G : SimpleGraph V} {M : Set V} (hM : G.IsModule M)
    {u v : V} (hu : u ∈ M) (hv : v ∈ M) {w : V} (hw : w ∉ M) :
    G.dist u w = G.dist v w := by
  have hed : G.edist w u = G.edist w v := by
    refine le_antisymm ?_ ?_
    · rw [SimpleGraph.edist_eq_sInf (u := w) (v := v), le_sInf_iff]
      rintro _ ⟨p, rfl⟩
      obtain ⟨q, hq⟩ := exists_walk_le_of_isModule hM hw hv hu p
      exact (SimpleGraph.edist_le q).trans (Nat.cast_le.mpr hq)
    · rw [SimpleGraph.edist_eq_sInf (u := w) (v := u), le_sInf_iff]
      rintro _ ⟨p, rfl⟩
      obtain ⟨q, hq⟩ := exists_walk_le_of_isModule hM hw hu hv p
      exact (SimpleGraph.edist_le q).trans (Nat.cast_le.mpr hq)
  rw [SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := v)]
  exact congrArg ENat.toNat hed

/-- Distinct vertices in an independent module of a connected graph lie at distance `2`. -/
theorem Connected.dist_eq_two_of_isModule_isIndepSet {G : SimpleGraph V} (hG : G.Connected)
    {M : Set V} (hM : G.IsModule M) (hind : G.IsIndepSet M) {u v : V} (hu : u ∈ M) (hv : v ∈ M)
    (huv : u ≠ v) : G.dist u v = 2 := by
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ =>
    have hwM : w ∉ M := fun hw ↦ hind hu hw hadj.ne hadj
    have hwv : G.Adj w v := (hM.adj_iff hwM hu hv).mp hadj.symm
    have hle : G.dist u v ≤ 2 :=
      G.dist_le (SimpleGraph.Walk.cons hadj (SimpleGraph.Walk.cons hwv .nil))
    have hpos : 0 < G.dist u v := hG.pos_dist_of_ne huv
    have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hind hu hv huv (G.dist_eq_one_iff_adj.mp h1)
    omega

/-- Distinct vertices in a clique of a simple graph lie at distance `1`. -/
theorem dist_eq_one_of_isClique {G : SimpleGraph V} {M : Set V} (hcl : G.IsClique M)
    {u v : V} (hu : u ∈ M) (hv : v ∈ M) (huv : u ≠ v) : G.dist u v = 1 :=
  G.dist_eq_one_iff_adj.mpr (hcl hu hv huv)

/-- All vertices in a finite independent module of a connected finite graph share the same
reciprocal transmission. -/
theorem Connected.reciprocalTransmission_eq_of_isModule_isIndepSet [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {C : Finset V}
    (hM : G.IsModule (C : Set V)) (hind : G.IsIndepSet (C : Set V))
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    reciprocalTransmission G u = reciprocalTransmission G v := by
  classical
  have hsum : ∀ x ∈ C,
      reciprocalTransmission G x =
        ((C.card - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ + ∑ w ∈ Cᶜ, reciprocalDistMatrix G x w :=
    fun x hx ↦ by
      rw [reciprocalTransmission_def, ← Finset.sum_add_sum_compl C,
        ← Finset.add_sum_erase _ _ hx, reciprocalDistMatrix_apply_self, zero_add]
      congr 1
      have hC : ∀ z ∈ C.erase x, reciprocalDistMatrix G x z = (2 : ℝ)⁻¹ := fun z hz ↦ by
        rw [reciprocalDistMatrix_apply,
          Connected.dist_eq_two_of_isModule_isIndepSet hG hM hind hx
            (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz).symm,
          Nat.cast_ofNat]
      rw [Finset.sum_congr rfl hC, Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul]
  rw [hsum u hu, hsum v hv]
  refine congrArg (((C.card - 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ + ·) (Finset.sum_congr rfl fun w hw ↦ ?_)
  simp only [reciprocalDistMatrix_apply]
  rw [dist_eq_of_isModule hM hu hv (by simpa using hw)]

/-- All vertices in a finite clique module of a finite graph share the same reciprocal
transmission. -/
theorem reciprocalTransmission_eq_of_isModule_isClique [Fintype V]
    {G : SimpleGraph V} {C : Finset V}
    (hM : G.IsModule (C : Set V)) (hcl : G.IsClique (C : Set V))
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    reciprocalTransmission G u = reciprocalTransmission G v := by
  classical
  have hsum : ∀ x ∈ C,
      reciprocalTransmission G x =
        ((C.card - 1 : ℕ) : ℝ) + ∑ w ∈ Cᶜ, reciprocalDistMatrix G x w := fun x hx ↦ by
    rw [reciprocalTransmission_def, ← Finset.sum_add_sum_compl C,
      ← Finset.add_sum_erase _ _ hx, reciprocalDistMatrix_apply_self, zero_add]
    congr 1
    have hC : ∀ z ∈ C.erase x, reciprocalDistMatrix G x z = 1 := fun z hz ↦
      reciprocalDistMatrix_apply_of_adj
        (hcl hx (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz).symm)
    rw [Finset.sum_congr rfl hC, Finset.sum_const, Finset.card_erase_of_mem hx, nsmul_eq_mul,
      mul_one]
  rw [hsum u hu, hsum v hv]
  refine congrArg (((C.card - 1 : ℕ) : ℝ) + ·) (Finset.sum_congr rfl fun w hw ↦ ?_)
  simp only [reciprocalDistMatrix_apply]
  rw [dist_eq_of_isModule hM hu hv (by simpa using hw)]

/-- If `C` is an independent module of a connected finite graph `G` whose vertices have reciprocal
transmission `t`, then `α * t + (α - 1) / 2` has multiplicity at least `C.card - 1` in the
$RD_\alpha$-spectrum of `G`. -/
theorem Connected.card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isIndepSet
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {C : Finset V}
    (hM : G.IsModule (C : Set V)) (hind : G.IsIndepSet (C : Set V)) {t : ℝ}
    (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    C.card - 1 ≤ (genReciprocalDistSpectrum α G).count (α * t + (α - 1) / 2) := by
  have hdvd :
      (Polynomial.X - Polynomial.C (α * t - (1 - α) / 2)) ^ (C.card - 1) ∣
        genReciprocalDistCharpoly α G := by
    rw [genReciprocalDistCharpoly_def]
    refine dvd_charpoly_of_const_block (genReciprocalDistMatrix α G) C (α * t) ((1 - α) / 2)
      (fun u hu ↦ by rw [genReciprocalDistMatrix_apply_self, ht u hu])
      (fun u hu v hv huv ↦ by
        rw [genReciprocalDistMatrix_apply_ne α G huv, reciprocalDistMatrix_apply,
          Connected.dist_eq_two_of_isModule_isIndepSet hG hM hind hu hv huv, Nat.cast_ofNat]
        ring)
      (fun w hw u hu v hv ↦ ?_)
    have hwu : w ≠ u := fun h ↦ hw (h ▸ hu)
    have hwv : w ≠ v := fun h ↦ hw (h ▸ hv)
    rw [genReciprocalDistMatrix_apply_ne α G hwu, genReciprocalDistMatrix_apply_ne α G hwv,
      reciprocalDistMatrix_apply, reciprocalDistMatrix_apply,
      SimpleGraph.dist_comm (u := w), SimpleGraph.dist_comm (u := w),
      dist_eq_of_isModule hM hu hv hw]
  rw [show α * t + (α - 1) / 2 = α * t - (1 - α) / 2 by ring, genReciprocalDistSpectrum_def]
  exact count_roots_charpoly_ge_of_dvd (monic_genReciprocalDistCharpoly α G) _ _ hdvd

/-- Counterexample on $K_3$ (`⊤ : SimpleGraph (Fin 3)`) with clique module `C = {0, 1}`, `t = 2`,
and `α = 1 / 2`: all hypotheses for a clique module in a connected graph hold, yet the value
`α * (t + C.card / 2 + 1 / 2) - 1 = 3 / 4` does not belong to
`genReciprocalDistSpectrum (1 / 2) ⊤`. -/
theorem not_mem_genReciprocalDistSpectrum_completeGraph_three_errata :
    let G : SimpleGraph (Fin 3) := ⊤
    let C : Finset (Fin 3) := {0, 1}
    let t : ℝ := 2
    let α : ℝ := 1 / 2
    G.Connected ∧
      G.IsModule (C : Set (Fin 3)) ∧
      G.IsClique (C : Set (Fin 3)) ∧
      C.card = 2 ∧
      (∀ v ∈ C, reciprocalTransmission G v = t) ∧
      α * (t + (C.card : ℝ) / 2 + 1 / 2) - 1 ∉ genReciprocalDistSpectrum α G := by
  dsimp only
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  refine ⟨SimpleGraph.connected_top, SimpleGraph.isModule_top _,
    fun u _ v _ huv ↦ by simp [huv], hcard,
    fun v _ ↦ by rw [reciprocalTransmission_top, Fintype.card_fin]; norm_num, ?_⟩
  rw [hcard, genReciprocalDistSpectrum_def,
    Polynomial.mem_roots (monic_genReciprocalDistCharpoly _ _).ne_zero, Polynomial.IsRoot.def,
    genReciprocalDistCharpoly_def, Matrix.eval_charpoly]
  have hval : (1 / 2 : ℝ) * (2 + (2 : ℕ) / 2 + 1 / 2) - 1 = 3 / 4 := by norm_num
  rw [hval]
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.scalar (Fin 3) (3 / 4) - genReciprocalDistMatrix (1 / 2) (⊤ : SimpleGraph (Fin 3))
  have hdiag : ∀ i : Fin 3, N i i = -1 / 4 := fun i ↦ by
    simp [N, reciprocalTransmission_top]; norm_num
  have hoff : ∀ {i j : Fin 3}, i ≠ j → N i j = -1 / 2 := fun {i j} hij ↦ by
    simp [N, SimpleGraph.dist_top, hij]; norm_num
  change N.det ≠ 0
  rw [Matrix.det_fin_three, hdiag 0, hdiag 1, hdiag 2, hoff (by decide : (0 : Fin 3) ≠ 1),
    hoff (by decide : (0 : Fin 3) ≠ 2), hoff (by decide : (1 : Fin 3) ≠ 0),
    hoff (by decide : (1 : Fin 3) ≠ 2), hoff (by decide : (2 : Fin 3) ≠ 0),
    hoff (by decide : (2 : Fin 3) ≠ 1)]
  norm_num

/-- Sharp clique-module eigenvalue multiplicity bound (holding for all finite simple graphs,
without requiring connectedness): if `C` is a clique module of `G` whose vertices have reciprocal
transmission `t`, then `α * (t + 1) - 1` has multiplicity at least `C.card - 1` in the
$RD_\alpha$-spectrum of `G`. -/
theorem card_sub_one_le_count_genReciprocalDistSpectrum_of_isModule_isClique
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Finset V}
    (hM : G.IsModule (C : Set V)) (hcl : G.IsClique (C : Set V)) {t : ℝ}
    (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    C.card - 1 ≤ (genReciprocalDistSpectrum α G).count (α * (t + 1) - 1) := by
  have hdvd :
      (Polynomial.X - Polynomial.C (α * t - (1 - α))) ^ (C.card - 1) ∣
        genReciprocalDistCharpoly α G := by
    rw [genReciprocalDistCharpoly_def]
    refine dvd_charpoly_of_const_block (genReciprocalDistMatrix α G) C (α * t) (1 - α)
      (fun u hu ↦ by rw [genReciprocalDistMatrix_apply_self, ht u hu])
      (fun u hu v hv huv ↦ by
        rw [genReciprocalDistMatrix_apply_ne α G huv,
          reciprocalDistMatrix_apply_of_adj (hcl hu hv huv), mul_one])
      (fun w hw u hu v hv ↦ ?_)
    have hwu : w ≠ u := fun h ↦ hw (h ▸ hu)
    have hwv : w ≠ v := fun h ↦ hw (h ▸ hv)
    rw [genReciprocalDistMatrix_apply_ne α G hwu, genReciprocalDistMatrix_apply_ne α G hwv,
      reciprocalDistMatrix_apply, reciprocalDistMatrix_apply,
      SimpleGraph.dist_comm (u := w), SimpleGraph.dist_comm (u := w),
      dist_eq_of_isModule hM hu hv hw]
  rw [show α * (t + 1) - 1 = α * t - (1 - α) by ring, genReciprocalDistSpectrum_def]
  exact count_roots_charpoly_ge_of_dvd (monic_genReciprocalDistCharpoly α G) _ _ hdvd

end ModuleSpectra

/-! ### 2. Clusters, Clique Replacement $G(K_c)$, and Quotient Matrices -/

section Clusters

variable {V : Type*}

/-- A pair `(C, S)` of finite vertex subsets in a finite simple graph `G` is a *cluster* if
`2 ≤ C.card`, `C` and `S` are disjoint, and every vertex `u ∈ C` has neighbor finset `S`. -/
@[nolint defsWithUnderscore]
def IsCluster [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (C S : Finset V) : Prop :=
  2 ≤ C.card ∧ Disjoint C S ∧ ∀ u ∈ C, G.neighborFinset u = S

theorem isCluster_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (C S : Finset V) :
    IsCluster G C S = (2 ≤ C.card ∧ Disjoint C S ∧ ∀ u ∈ C, G.neighborFinset u = S) := by rfl

@[simp, grind =] theorem isCluster_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C S : Finset V) :
    IsCluster G C S ↔ 2 ≤ C.card ∧ Disjoint C S ∧ ∀ u ∈ C, G.neighborFinset u = S := by rfl

/-- Because simple graphs are loopless, `∀ u ∈ C, G.neighborFinset u = S` automatically implies
`Disjoint C S`. -/
theorem IsCluster.of_neighborFinset_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C S : Finset V} (hc : 2 ≤ C.card) (hN : ∀ u ∈ C, G.neighborFinset u = S) :
    IsCluster G C S :=
  ⟨hc, Finset.disjoint_left.mpr fun u huC huS ↦
    G.notMem_neighborFinset_self u (hN u huC ▸ huS), hN⟩

theorem IsCluster.card_ge_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C S : Finset V} (h : IsCluster G C S) : 2 ≤ C.card := h.1

theorem IsCluster.nonempty [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C S : Finset V} (h : IsCluster G C S) : C.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two h.1)

theorem IsCluster.disjoint [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C S : Finset V} (h : IsCluster G C S) : Disjoint C S := h.2.1

theorem IsCluster.neighborFinset_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C S : Finset V} (h : IsCluster G C S) {u : V} (hu : u ∈ C) :
    G.neighborFinset u = S := h.2.2 u hu

theorem IsCluster.isIndepSet [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C S : Finset V} (h : IsCluster G C S) : G.IsIndepSet (C : Set V) := by
  intro u hu v hv _ hadj
  have hvS : v ∈ S := h.neighborFinset_eq hu ▸ (G.mem_neighborFinset u v).mpr hadj
  exact Finset.disjoint_left.mp h.disjoint hv hvS

theorem IsCluster.isModule [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C S : Finset V} (h : IsCluster G C S) : G.IsModule (C : Set V) := by
  intro x _ u v hu hv
  rw [G.adj_comm x u, G.adj_comm x v, ← G.mem_neighborFinset, ← G.mem_neighborFinset,
    h.neighborFinset_eq hu, h.neighborFinset_eq hv]

/-- The *cluster clique-replacement graph* $G(K_c)$ obtained from `G` by making `C` into a clique.
-/
@[nolint defsWithUnderscore]
def clusterCliqueGraph (G : SimpleGraph V) (C : Finset V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel (fun u v ↦ u ∈ C ∧ v ∈ C)

theorem clusterCliqueGraph_def (G : SimpleGraph V) (C : Finset V) :
    clusterCliqueGraph G C = G ⊔ SimpleGraph.fromRel (fun u v ↦ u ∈ C ∧ v ∈ C) := by rfl

@[simp, grind =] theorem clusterCliqueGraph_adj (G : SimpleGraph V) (C : Finset V) (u v : V) :
    (clusterCliqueGraph G C).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ u ∈ C ∧ v ∈ C) := by
  simp only [clusterCliqueGraph_def, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
  tauto

theorem le_clusterCliqueGraph (G : SimpleGraph V) (C : Finset V) : G ≤ clusterCliqueGraph G C :=
  le_sup_left

theorem isClique_clusterCliqueGraph (G : SimpleGraph V) (C : Finset V) :
    (clusterCliqueGraph G C).IsClique (C : Set V) :=
  fun u hu v hv huv ↦ (clusterCliqueGraph_adj G C u v).mpr (Or.inr ⟨huv, hu, hv⟩)

theorem isModule_clusterCliqueGraph_of_isModule {G : SimpleGraph V} {C : Finset V}
    (hM : G.IsModule (C : Set V)) : (clusterCliqueGraph G C).IsModule (C : Set V) := by
  intro x hx u v hu hv
  simp only [clusterCliqueGraph_adj, show ¬ (x ∈ C ∧ u ∈ C) from fun h ↦ hx h.1,
    show ¬ (x ∈ C ∧ v ∈ C) from fun h ↦ hx h.1, and_false, or_false]
  exact hM hx hu hv

theorem connected_clusterCliqueGraph {G : SimpleGraph V} (hG : G.Connected) (C : Finset V) :
    (clusterCliqueGraph G C).Connected :=
  hG.mono (le_clusterCliqueGraph G C)

private lemma exists_walk_le_of_clusterCliqueGraph_notMem_mem {G : SimpleGraph V} {C : Finset V}
    (hM : G.IsModule (C : Set V)) {u v : V} (hu : u ∉ C) (hv : v ∈ C)
    (p : (clusterCliqueGraph G C).Walk u v) : ∃ q : G.Walk u v, q.length ≤ p.length := by
  induction p with
  | nil => exact (hu hv).elim
  | @cons a b _ hadj p' ih =>
    have hadjG : G.Adj a b :=
      ((clusterCliqueGraph_adj G C a b).mp hadj).resolve_right fun h ↦ hu h.2.1
    by_cases hb : b ∈ C
    · exact ⟨SimpleGraph.Walk.cons ((hM.adj_iff hu hb hv).mp hadjG) .nil, by simp⟩
    · obtain ⟨q', hq'⟩ := ih hb hv
      exact ⟨SimpleGraph.Walk.cons hadjG q', Nat.add_le_add_right hq' 1⟩

private lemma exists_walk_le_of_clusterCliqueGraph_notMem_notMem {G : SimpleGraph V} {C : Finset V}
    (hM : G.IsModule (C : Set V)) {u v : V} (hu : u ∉ C) (hv : v ∉ C)
    (p : (clusterCliqueGraph G C).Walk u v) : ∃ q : G.Walk u v, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons a b _ hadj p' ih =>
    have hadjG : G.Adj a b :=
      ((clusterCliqueGraph_adj G C a b).mp hadj).resolve_right fun h ↦ hu h.2.1
    by_cases hb : b ∈ C
    · obtain ⟨q_rev, hq_rev⟩ :=
        exists_walk_le_of_clusterCliqueGraph_notMem_mem hM hv hb p'.reverse
      rw [SimpleGraph.Walk.length_reverse] at hq_rev
      refine ⟨SimpleGraph.Walk.cons hadjG q_rev.reverse, ?_⟩
      simpa [SimpleGraph.Walk.length_reverse] using Nat.add_le_add_right hq_rev 1
    · obtain ⟨q', hq'⟩ := ih hb hv
      exact ⟨SimpleGraph.Walk.cons hadjG q', Nat.add_le_add_right hq' 1⟩

/-- Replacing a module `C` with a clique preserves distances between any pair of vertices not both
lying in `C`. -/
theorem Connected.dist_clusterCliqueGraph_eq_of_not_both_mem {G : SimpleGraph V} (hG : G.Connected)
    {C : Finset V} (hM : G.IsModule (C : Set V)) {u v : V} (huv : ¬ (u ∈ C ∧ v ∈ C)) :
    (clusterCliqueGraph G C).dist u v = G.dist u v := by
  have hle : (clusterCliqueGraph G C).dist u v ≤ G.dist u v := by
    obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
    have hmap := (clusterCliqueGraph G C).dist_le (p.map (.ofLE (le_clusterCliqueGraph G C)))
    simpa [hp] using hmap
  refine le_antisymm hle ?_
  obtain ⟨p, hp⟩ := (connected_clusterCliqueGraph hG C u v).exists_walk_length_eq_dist
  by_cases hu : u ∈ C
  · have hv : v ∉ C := fun hv ↦ huv ⟨hu, hv⟩
    obtain ⟨q_rev, hq_rev⟩ :=
      exists_walk_le_of_clusterCliqueGraph_notMem_mem hM hv hu p.reverse
    rw [SimpleGraph.Walk.length_reverse, hp] at hq_rev
    rw [SimpleGraph.dist_comm]
    exact (G.dist_le q_rev).trans hq_rev
  · by_cases hv : v ∈ C
    · obtain ⟨q, hq⟩ := exists_walk_le_of_clusterCliqueGraph_notMem_mem hM hu hv p
      exact (G.dist_le q).trans (hp ▸ hq)
    · obtain ⟨q, hq⟩ := exists_walk_le_of_clusterCliqueGraph_notMem_notMem hM hu hv p
      exact (G.dist_le q).trans (hp ▸ hq)

/-- Distinct vertices inside `C` have distance `1` in `clusterCliqueGraph G C`. -/
theorem dist_clusterCliqueGraph_eq_one_of_mem (G : SimpleGraph V) (C : Finset V)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    (clusterCliqueGraph G C).dist u v = 1 :=
  dist_eq_one_of_isClique (isClique_clusterCliqueGraph G C) hu hv huv

/-- Every external vertex `w ∉ C` has the same reciprocal transmission in `clusterCliqueGraph G C`
as in `G`. -/
theorem Connected.reciprocalTransmission_clusterCliqueGraph_of_notMem [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {C : Finset V} (hM : G.IsModule (C : Set V))
    {w : V} (hw : w ∉ C) :
    reciprocalTransmission (clusterCliqueGraph G C) w = reciprocalTransmission G w := by
  rw [reciprocalTransmission_def, reciprocalTransmission_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [reciprocalDistMatrix_apply]
  rw [Connected.dist_clusterCliqueGraph_eq_of_not_both_mem hG hM fun h ↦ hw h.1]

/-- For an independent module `C` in a connected graph `G`, making `C` a clique increases the
reciprocal transmission of each vertex `u ∈ C` by `((C.card : ℝ) - 1) / 2`. -/
theorem Connected.reciprocalTransmission_clusterCliqueGraph_of_mem [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {C : Finset V}
    (hM : G.IsModule (C : Set V)) (hind : G.IsIndepSet (C : Set V)) {u : V} (hu : u ∈ C) :
    reciprocalTransmission (clusterCliqueGraph G C) u =
      reciprocalTransmission G u + ((C.card : ℝ) - 1) / 2 := by
  classical
  have hc1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, hu⟩
  rw [reciprocalTransmission_def, reciprocalTransmission_def,
    ← Finset.sum_add_sum_compl C, ← Finset.sum_add_sum_compl C]
  have hext :
      ∑ w ∈ Cᶜ, reciprocalDistMatrix (clusterCliqueGraph G C) u w =
        ∑ w ∈ Cᶜ, reciprocalDistMatrix G u w :=
    Finset.sum_congr rfl fun w hw ↦ by
      simp only [reciprocalDistMatrix_apply]
      rw [Connected.dist_clusterCliqueGraph_eq_of_not_both_mem hG hM fun h ↦
        (Finset.mem_compl.mp hw) h.2]
  have hC_G : ∑ z ∈ C, reciprocalDistMatrix G u z = ((C.card : ℝ) - 1) / 2 := by
    rw [← Finset.add_sum_erase _ _ hu, reciprocalDistMatrix_apply_self, zero_add]
    have h2 : ∀ z ∈ C.erase u, reciprocalDistMatrix G u z = (2 : ℝ)⁻¹ := fun z hz ↦ by
      rw [reciprocalDistMatrix_apply,
        Connected.dist_eq_two_of_isModule_isIndepSet hG hM hind hu
          (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz).symm, Nat.cast_ofNat]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
      Nat.cast_sub hc1, Nat.cast_one]
    ring
  have hC_K : ∑ z ∈ C, reciprocalDistMatrix (clusterCliqueGraph G C) u z = (C.card : ℝ) - 1 := by
    rw [← Finset.add_sum_erase _ _ hu, reciprocalDistMatrix_apply_self, zero_add]
    have h1 : ∀ z ∈ C.erase u, reciprocalDistMatrix (clusterCliqueGraph G C) u z = 1 :=
      fun z hz ↦ by
        rw [reciprocalDistMatrix_apply, dist_clusterCliqueGraph_eq_one_of_mem G C hu
          (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz).symm, Nat.cast_one, inv_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem hu, nsmul_eq_mul,
      mul_one, Nat.cast_sub hc1, Nat.cast_one]
  rw [hext, hC_G, hC_K]; ring

/-- Average reciprocal distance from `C` to `w`, equal to `(G.dist u w : ℝ)⁻¹` for every `u ∈ C`
whenever `C` is a module and `w ∉ C`. -/
@[nolint defsWithUnderscore]
noncomputable def clusterExtRecipDist (G : SimpleGraph V) (C : Finset V) (w : V) : ℝ :=
  (∑ u ∈ C, reciprocalDistMatrix G u w) / (C.card : ℝ)

theorem clusterExtRecipDist_def (G : SimpleGraph V) (C : Finset V) (w : V) :
    clusterExtRecipDist G C w = (∑ u ∈ C, reciprocalDistMatrix G u w) / (C.card : ℝ) := by rfl

theorem clusterExtRecipDist_eq_of_mem {G : SimpleGraph V} {C : Finset V}
    (hM : G.IsModule (C : Set V)) {u : V} (hu : u ∈ C) {w : V} (hw : w ∉ C) :
    clusterExtRecipDist G C w = reciprocalDistMatrix G u w := by
  have hc_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, hu⟩)
  rw [clusterExtRecipDist_def]
  have hcongr : ∑ z ∈ C, reciprocalDistMatrix G z w =
      ∑ _z ∈ C, reciprocalDistMatrix G u w :=
    Finset.sum_congr rfl fun z hz ↦ by
      simp only [reciprocalDistMatrix_apply]
      rw [dist_eq_of_isModule hM hz hu hw]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc_pos.ne']

/-- Vertex partition collapsing a subset `C` to `Sum.inl ()` and sending each `w ∉ C` to its
singleton cell `Sum.inr ⟨w, hw⟩`. -/
@[nolint defsWithUnderscore]
def clusterPartition [DecidableEq V] (C : Finset V) (v : V) : Unit ⊕ {w : V // w ∉ C} :=
  if hv : v ∈ C then Sum.inl () else Sum.inr ⟨v, hv⟩

theorem clusterPartition_def [DecidableEq V] (C : Finset V) (v : V) :
    clusterPartition C v = if hv : v ∈ C then Sum.inl () else Sum.inr ⟨v, hv⟩ := by rfl

@[simp] theorem clusterPartition_of_mem [DecidableEq V] {C : Finset V} {v : V} (hv : v ∈ C) :
    clusterPartition C v = Sum.inl () := by simp [clusterPartition_def, hv]

@[simp] theorem clusterPartition_of_notMem [DecidableEq V] {C : Finset V} {v : V} (hv : v ∉ C) :
    clusterPartition C v = Sum.inr ⟨v, hv⟩ := by simp [clusterPartition_def, hv]

/-- The $(n - c + 1) \times (n - c + 1)$ equitable quotient matrix $Q_1$ of $RD_\alpha(G)$ with
respect to a cluster `C` of transmission `t`. -/
@[nolint defsWithUnderscore]
noncomputable def clusterQuotientIndep [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) :
    Matrix (Unit ⊕ {w : V // w ∉ C}) (Unit ⊕ {w : V // w ∉ C}) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Unit ↦ α * (t + 1 / 2) - 1 / 2 + (1 / 2) * (C.card : ℝ) * (1 - α))
    (Matrix.of fun _ (w : {w : V // w ∉ C}) ↦ (1 - α) * clusterExtRecipDist G C w.1)
    (Matrix.of fun (w : {w : V // w ∉ C}) _ ↦
      (C.card : ℝ) * ((1 - α) * clusterExtRecipDist G C w.1))
    ((genReciprocalDistMatrix α G).submatrix Subtype.val Subtype.val)

theorem clusterQuotientIndep_def [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) :
    clusterQuotientIndep α G C t =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ α * (t + 1 / 2) - 1 / 2 + (1 / 2) * (C.card : ℝ) * (1 - α))
        (Matrix.of fun _ (w : {w : V // w ∉ C}) ↦ (1 - α) * clusterExtRecipDist G C w.1)
        (Matrix.of fun (w : {w : V // w ∉ C}) _ ↦
          (C.card : ℝ) * ((1 - α) * clusterExtRecipDist G C w.1))
        ((genReciprocalDistMatrix α G).submatrix Subtype.val Subtype.val) := by rfl

@[simp] theorem clusterQuotientIndep_inl_inl [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) (u v : Unit) :
    clusterQuotientIndep α G C t (Sum.inl u) (Sum.inl v) =
      α * (t + 1 / 2) - 1 / 2 + (1 / 2) * (C.card : ℝ) * (1 - α) := by rfl

@[simp] theorem clusterQuotientIndep_inl_inr [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) (u : Unit) (w : {w : V // w ∉ C}) :
    clusterQuotientIndep α G C t (Sum.inl u) (Sum.inr w) =
      (1 - α) * clusterExtRecipDist G C w.1 := by rfl

@[simp] theorem clusterQuotientIndep_inr_inl [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) (w : {w : V // w ∉ C}) (u : Unit) :
    clusterQuotientIndep α G C t (Sum.inr w) (Sum.inl u) =
      (C.card : ℝ) * ((1 - α) * clusterExtRecipDist G C w.1) := by rfl

@[simp] theorem clusterQuotientIndep_inr_inr [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) (w w' : {w : V // w ∉ C}) :
    clusterQuotientIndep α G C t (Sum.inr w) (Sum.inr w') =
      genReciprocalDistMatrix α G w.1 w'.1 := by rfl

/-- The $(n - c + 1) \times (n - c + 1)$ equitable quotient matrix $Q_2$ of $RD_\alpha(G(K_c))$
with respect to a cluster `C` of transmission `t` in `G`. -/
@[nolint defsWithUnderscore]
noncomputable def clusterQuotientClique [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) :
    Matrix (Unit ⊕ {w : V // w ∉ C}) (Unit ⊕ {w : V // w ∉ C}) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun _ _ : Unit ↦ α * (t + 1 / 2) - 1 + (1 / 2) * (C.card : ℝ) * (2 - α))
    (Matrix.of fun _ (w : {w : V // w ∉ C}) ↦ (1 - α) * clusterExtRecipDist G C w.1)
    (Matrix.of fun (w : {w : V // w ∉ C}) _ ↦
      (C.card : ℝ) * ((1 - α) * clusterExtRecipDist G C w.1))
    ((genReciprocalDistMatrix α G).submatrix Subtype.val Subtype.val)

theorem clusterQuotientClique_def [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) :
    clusterQuotientClique α G C t =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ α * (t + 1 / 2) - 1 + (1 / 2) * (C.card : ℝ) * (2 - α))
        (Matrix.of fun _ (w : {w : V // w ∉ C}) ↦ (1 - α) * clusterExtRecipDist G C w.1)
        (Matrix.of fun (w : {w : V // w ∉ C}) _ ↦
          (C.card : ℝ) * ((1 - α) * clusterExtRecipDist G C w.1))
        ((genReciprocalDistMatrix α G).submatrix Subtype.val Subtype.val) := by rfl

@[simp] theorem clusterQuotientClique_inl_inl [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) (u v : Unit) :
    clusterQuotientClique α G C t (Sum.inl u) (Sum.inl v) =
      α * (t + 1 / 2) - 1 + (1 / 2) * (C.card : ℝ) * (2 - α) := by rfl

@[simp] theorem clusterQuotientClique_inl_inr [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) (u : Unit) (w : {w : V // w ∉ C}) :
    clusterQuotientClique α G C t (Sum.inl u) (Sum.inr w) =
      (1 - α) * clusterExtRecipDist G C w.1 := by rfl

@[simp] theorem clusterQuotientClique_inr_inl [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) (w : {w : V // w ∉ C}) (u : Unit) :
    clusterQuotientClique α G C t (Sum.inr w) (Sum.inl u) =
      (C.card : ℝ) * ((1 - α) * clusterExtRecipDist G C w.1) := by rfl

@[simp] theorem clusterQuotientClique_inr_inr [Fintype V] [DecidableEq V]
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) (t : ℝ) (w w' : {w : V // w ∉ C}) :
    clusterQuotientClique α G C t (Sum.inr w) (Sum.inr w') =
      genReciprocalDistMatrix α G w.1 w'.1 := by rfl

private abbrev clusterBlockSizes {V : Type*} (C : Finset V) :
    Unit ⊕ {w : V // w ∉ C} → ℕ
  | Sum.inl _ => C.card
  | Sum.inr _ => 1

private noncomputable def clusterSigmaEquiv [DecidableEq V] (C : Finset V) :
    (Σ i : Unit ⊕ {w : V // w ∉ C}, Fin (clusterBlockSizes C i)) ≃ V where
  toFun
    | ⟨Sum.inl _, k⟩ => (C.equivFin.symm k).1
    | ⟨Sum.inr w, _⟩ => w.1
  invFun v :=
    if hv : v ∈ C then ⟨Sum.inl (), C.equivFin ⟨v, hv⟩⟩
    else ⟨Sum.inr ⟨v, hv⟩, ⟨0, Nat.zero_lt_one⟩⟩
  left_inv
    | ⟨Sum.inl (), k⟩ => by
      have hm : (C.equivFin.symm k).1 ∈ C := (C.equivFin.symm k).2
      simp [hm]
    | ⟨Sum.inr ⟨w, hw⟩, k⟩ => by
      rw [Fin.eq_zero k]
      simp only [hw, ↓reduceDIte]
      rfl
  right_inv v := by
    by_cases hv : v ∈ C <;> simp [hv]

private lemma clusterSigmaEquiv_inl [DecidableEq V] (C : Finset V) (u : Unit) (k : Fin C.card) :
    clusterSigmaEquiv C ⟨Sum.inl u, k⟩ = (C.equivFin.symm k).1 := rfl

private lemma clusterSigmaEquiv_inr [DecidableEq V] (C : Finset V) (w : {w : V // w ∉ C})
    (k : Fin 1) :
    clusterSigmaEquiv C ⟨Sum.inr w, k⟩ = w.1 := rfl

private noncomputable def clusterInterBlock
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) :
    Matrix (Unit ⊕ {w : V // w ∉ C}) (Unit ⊕ {w : V // w ∉ C}) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl _, Sum.inr w => (1 - α) * clusterExtRecipDist G C w.1
    | Sum.inr w, Sum.inl _ => (1 - α) * clusterExtRecipDist G C w.1
    | Sum.inr w, Sum.inr w' => (1 - α) * reciprocalDistMatrix G w.1 w'.1

private lemma isSymm_clusterInterBlock
    (α : ℝ) (G : SimpleGraph V) (C : Finset V) :
    (clusterInterBlock α G C).IsSymm := by
  ext (⟨⟩ | w) (⟨⟩ | w') <;>
    simp [clusterInterBlock, Matrix.transpose_apply, G.dist_comm]

private lemma reindex_genReciprocalDistMatrix_cluster_indep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) {t : ℝ} (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    (genReciprocalDistMatrix α G).reindex (clusterSigmaEquiv C).symm (clusterSigmaEquiv C).symm =
      Matrix.shiftedBlockEquitableMatrix (clusterBlockSizes C)
        (fun | Sum.inl _ => α * t | Sum.inr w => α * reciprocalTransmission G w.1)
        (fun | Sum.inl _ => (1 - α) / 2 | Sum.inr _ => 0)
        (clusterInterBlock α G C) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.shiftedBlockEquitableMatrix_apply]
  rcases i with ⟨⟩ | w <;> rcases j with ⟨⟩ | w'
  · rw [clusterSigmaEquiv_inl, clusterSigmaEquiv_inl]
    by_cases hab : a = b
    · subst hab
      simp [ht _ (C.equivFin.symm a).2]
    · have hne : (⟨Sum.inl (), a⟩ : Σ k, Fin (clusterBlockSizes C k)) ≠ ⟨Sum.inl (), b⟩ :=
        fun h ↦ hab (eq_of_heq (Sigma.mk.inj h).2)
      have hv_ne : (C.equivFin.symm a).1 ≠ (C.equivFin.symm b).1 :=
        fun h ↦ hab (C.equivFin.symm.injective (Subtype.ext h))
      simp only [hne, ↓reduceIte]
      rw [genReciprocalDistMatrix_apply_ne α G hv_ne, reciprocalDistMatrix_apply,
        Connected.dist_eq_two_of_isModule_isIndepSet hG hCl.isModule hCl.isIndepSet
          (C.equivFin.symm a).2 (C.equivFin.symm b).2 hv_ne, Nat.cast_ofNat]
      ring
  · rw [clusterSigmaEquiv_inl, clusterSigmaEquiv_inr]
    have hv_ne : (C.equivFin.symm a).1 ≠ w'.1 := fun h ↦ w'.2 (h ▸ (C.equivFin.symm a).2)
    simp only [Sigma.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, clusterInterBlock,
      Matrix.of_apply]
    rw [genReciprocalDistMatrix_apply_ne α G hv_ne,
      clusterExtRecipDist_eq_of_mem hCl.isModule (C.equivFin.symm a).2 w'.2]
  · rw [clusterSigmaEquiv_inr, clusterSigmaEquiv_inl]
    have hv_ne : w.1 ≠ (C.equivFin.symm b).1 := fun h ↦ w.2 (h ▸ (C.equivFin.symm b).2)
    simp only [Sigma.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, clusterInterBlock,
      Matrix.of_apply]
    rw [genReciprocalDistMatrix_apply_ne α G hv_ne,
      clusterExtRecipDist_eq_of_mem hCl.isModule (C.equivFin.symm b).2 w.2,
      reciprocalDistMatrix_apply, reciprocalDistMatrix_apply, SimpleGraph.dist_comm]
  · rw [clusterSigmaEquiv_inr, clusterSigmaEquiv_inr]
    by_cases hww : w = w'
    · subst hww
      rw [Fin.eq_zero a, Fin.eq_zero b]
      simp
    · have hne : (⟨Sum.inr w, a⟩ : Σ k, Fin (clusterBlockSizes C k)) ≠ ⟨Sum.inr w', b⟩ :=
        fun h ↦ hww (Sum.inr.inj (Sigma.mk.inj h).1)
      have hv_ne : w.1 ≠ w'.1 := fun h ↦ hww (Subtype.ext h)
      simp only [hne, Sum.inr.injEq, hww, ↓reduceIte, clusterInterBlock, Matrix.of_apply]
      rw [genReciprocalDistMatrix_apply_ne α G hv_ne]

private lemma shiftedBlockEquitableQuotient_eq_clusterQuotientIndep [Fintype V] [DecidableEq V]
    {C : Finset V} (hc : 1 ≤ C.card) (α : ℝ) (G : SimpleGraph V) (t : ℝ) :
    Matrix.shiftedBlockEquitableQuotient (clusterBlockSizes C)
        (fun | Sum.inl _ => α * t | Sum.inr w => α * reciprocalTransmission G w.1)
        (fun | Sum.inl _ => (1 - α) / 2 | Sum.inr _ => 0)
        (clusterInterBlock α G C) =
      clusterQuotientIndep α G C t := by
  ext (⟨⟩ | w) (⟨⟩ | w')
  · simp only [Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, clusterBlockSizes,
      clusterQuotientIndep_inl_inl, Nat.cast_sub hc, Nat.cast_one]
    ring
  · simp [Matrix.shiftedBlockEquitableQuotient_apply, clusterBlockSizes, clusterInterBlock]
  · simp [Matrix.shiftedBlockEquitableQuotient_apply, clusterBlockSizes, clusterInterBlock]
  · by_cases hww : w = w'
    · subst hww
      simp [Matrix.shiftedBlockEquitableQuotient_apply, clusterBlockSizes]
    · have hv_ne : w.1 ≠ w'.1 := fun h ↦ hww (Subtype.ext h)
      simp [Matrix.shiftedBlockEquitableQuotient_apply, hww, clusterBlockSizes, clusterInterBlock,
        hv_ne]

private lemma reindex_genReciprocalDistMatrix_cluster_clique [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) {t : ℝ} (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    (genReciprocalDistMatrix α (clusterCliqueGraph G C)).reindex
        (clusterSigmaEquiv C).symm (clusterSigmaEquiv C).symm =
      Matrix.shiftedBlockEquitableMatrix (clusterBlockSizes C)
        (fun
          | Sum.inl _ => α * (t + ((C.card : ℝ) - 1) / 2)
          | Sum.inr w => α * reciprocalTransmission G w.1)
        (fun | Sum.inl _ => 1 - α | Sum.inr _ => 0)
        (clusterInterBlock α G C) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.shiftedBlockEquitableMatrix_apply]
  rcases i with ⟨⟩ | w <;> rcases j with ⟨⟩ | w'
  · rw [clusterSigmaEquiv_inl, clusterSigmaEquiv_inl]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, genReciprocalDistMatrix_apply_self]
      rw [Connected.reciprocalTransmission_clusterCliqueGraph_of_mem hG hCl.isModule
        hCl.isIndepSet (C.equivFin.symm a).2, ht _ (C.equivFin.symm a).2]
    · have hne : (⟨Sum.inl (), a⟩ : Σ k, Fin (clusterBlockSizes C k)) ≠ ⟨Sum.inl (), b⟩ :=
        fun h ↦ hab (eq_of_heq (Sigma.mk.inj h).2)
      have hv_ne : (C.equivFin.symm a).1 ≠ (C.equivFin.symm b).1 :=
        fun h ↦ hab (C.equivFin.symm.injective (Subtype.ext h))
      simp only [hne, ↓reduceIte]
      rw [genReciprocalDistMatrix_apply_ne α _ hv_ne, reciprocalDistMatrix_apply,
        dist_clusterCliqueGraph_eq_one_of_mem G C (C.equivFin.symm a).2 (C.equivFin.symm b).2
          hv_ne, Nat.cast_one, inv_one, mul_one]
  · rw [clusterSigmaEquiv_inl, clusterSigmaEquiv_inr]
    have hv_ne : (C.equivFin.symm a).1 ≠ w'.1 := fun h ↦ w'.2 (h ▸ (C.equivFin.symm a).2)
    simp only [Sigma.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, clusterInterBlock,
      Matrix.of_apply]
    rw [genReciprocalDistMatrix_apply_ne α _ hv_ne, reciprocalDistMatrix_apply,
      Connected.dist_clusterCliqueGraph_eq_of_not_both_mem hG hCl.isModule fun h ↦ w'.2 h.2,
      ← reciprocalDistMatrix_apply,
      clusterExtRecipDist_eq_of_mem hCl.isModule (C.equivFin.symm a).2 w'.2]
  · rw [clusterSigmaEquiv_inr, clusterSigmaEquiv_inl]
    have hv_ne : w.1 ≠ (C.equivFin.symm b).1 := fun h ↦ w.2 (h ▸ (C.equivFin.symm b).2)
    simp only [Sigma.mk.injEq, reduceCtorEq, false_and, ↓reduceIte, clusterInterBlock,
      Matrix.of_apply]
    rw [genReciprocalDistMatrix_apply_ne α _ hv_ne, reciprocalDistMatrix_apply,
      Connected.dist_clusterCliqueGraph_eq_of_not_both_mem hG hCl.isModule fun h ↦ w.2 h.1,
      SimpleGraph.dist_comm, ← reciprocalDistMatrix_apply,
      clusterExtRecipDist_eq_of_mem hCl.isModule (C.equivFin.symm b).2 w.2]
  · rw [clusterSigmaEquiv_inr, clusterSigmaEquiv_inr]
    by_cases hww : w = w'
    · subst hww
      rw [Fin.eq_zero a, Fin.eq_zero b]
      simp only [↓reduceIte, genReciprocalDistMatrix_apply_self]
      rw [Connected.reciprocalTransmission_clusterCliqueGraph_of_notMem hG hCl.isModule w.2]
    · have hne : (⟨Sum.inr w, a⟩ : Σ k, Fin (clusterBlockSizes C k)) ≠ ⟨Sum.inr w', b⟩ :=
        fun h ↦ hww (Sum.inr.inj (Sigma.mk.inj h).1)
      have hv_ne : w.1 ≠ w'.1 := fun h ↦ hww (Subtype.ext h)
      simp only [hne, Sum.inr.injEq, hww, ↓reduceIte, clusterInterBlock, Matrix.of_apply]
      rw [genReciprocalDistMatrix_apply_ne α _ hv_ne, reciprocalDistMatrix_apply,
        Connected.dist_clusterCliqueGraph_eq_of_not_both_mem hG hCl.isModule fun h ↦ w.2 h.1,
        ← reciprocalDistMatrix_apply]

private lemma shiftedBlockEquitableQuotient_eq_clusterQuotientClique [Fintype V] [DecidableEq V]
    {C : Finset V} (hc : 1 ≤ C.card) (α : ℝ) (G : SimpleGraph V) (t : ℝ) :
    Matrix.shiftedBlockEquitableQuotient (clusterBlockSizes C)
        (fun
          | Sum.inl _ => α * (t + ((C.card : ℝ) - 1) / 2)
          | Sum.inr w => α * reciprocalTransmission G w.1)
        (fun | Sum.inl _ => 1 - α | Sum.inr _ => 0)
        (clusterInterBlock α G C) =
      clusterQuotientClique α G C t := by
  ext (⟨⟩ | w) (⟨⟩ | w')
  · simp only [Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, clusterBlockSizes,
      clusterQuotientClique_inl_inl, Nat.cast_sub hc, Nat.cast_one]
    ring
  · simp [Matrix.shiftedBlockEquitableQuotient_apply, clusterBlockSizes, clusterInterBlock]
  · simp [Matrix.shiftedBlockEquitableQuotient_apply, clusterBlockSizes, clusterInterBlock]
  · by_cases hww : w = w'
    · subst hww
      simp [Matrix.shiftedBlockEquitableQuotient_apply, clusterBlockSizes]
    · have hv_ne : w.1 ≠ w'.1 := fun h ↦ hww (Subtype.ext h)
      simp [Matrix.shiftedBlockEquitableQuotient_apply, hww, clusterBlockSizes, clusterInterBlock,
        hv_ne]

/-- The vertex partition `clusterPartition C` is equitable for `genReciprocalDistMatrix α G` with
quotient matrix `clusterQuotientIndep α G C t`. -/
theorem Connected.isEquitablePartition_clusterQuotientIndep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) {t : ℝ} (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    Matrix.IsEquitablePartition (clusterPartition C) (clusterQuotientIndep α G C t)
      (genReciprocalDistMatrix α G) := by
  have hc1 : 1 ≤ C.card := le_trans (by decide) hCl.card_ge_two
  have heq := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix (clusterBlockSizes C)
    (fun | Sum.inl _ => α * t | Sum.inr w => α * reciprocalTransmission G w.1)
    (fun | Sum.inl _ => (1 - α) / 2 | Sum.inr _ => 0)
    (clusterInterBlock α G C)
  rw [← reindex_genReciprocalDistMatrix_cluster_indep hG hCl ht α,
    shiftedBlockEquitableQuotient_eq_clusterQuotientIndep hc1 α G t] at heq
  rw [Matrix.isEquitablePartition_iff] at heq ⊢
  intro v b
  have hpi : ∀ x : V, ((clusterSigmaEquiv C).symm x).1 = clusterPartition C x := fun x ↦ by
    by_cases hx : x ∈ C <;> simp [clusterSigmaEquiv, clusterPartition, hx]
  have hv := heq ((clusterSigmaEquiv C).symm v) b
  rw [hpi v] at hv
  rw [← hv, Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv (clusterSigmaEquiv C).symm _ _ fun j ↦ by simp [hpi j]

/-- The vertex partition `clusterPartition C` is equitable for
`genReciprocalDistMatrix α (clusterCliqueGraph G C)` with quotient matrix
`clusterQuotientClique α G C t`. -/
theorem Connected.isEquitablePartition_clusterQuotientClique [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) {t : ℝ} (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    Matrix.IsEquitablePartition (clusterPartition C) (clusterQuotientClique α G C t)
      (genReciprocalDistMatrix α (clusterCliqueGraph G C)) := by
  have hc1 : 1 ≤ C.card := le_trans (by decide) hCl.card_ge_two
  have heq := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix (clusterBlockSizes C)
    (fun
      | Sum.inl _ => α * (t + ((C.card : ℝ) - 1) / 2)
      | Sum.inr w => α * reciprocalTransmission G w.1)
    (fun | Sum.inl _ => 1 - α | Sum.inr _ => 0)
    (clusterInterBlock α G C)
  rw [← reindex_genReciprocalDistMatrix_cluster_clique hG hCl ht α,
    shiftedBlockEquitableQuotient_eq_clusterQuotientClique hc1 α G t] at heq
  rw [Matrix.isEquitablePartition_iff] at heq ⊢
  intro v b
  have hpi : ∀ x : V, ((clusterSigmaEquiv C).symm x).1 = clusterPartition C x := fun x ↦ by
    by_cases hx : x ∈ C <;> simp [clusterSigmaEquiv, clusterPartition, hx]
  have hv := heq ((clusterSigmaEquiv C).symm v) b
  rw [hpi v] at hv
  rw [← hv, Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv (clusterSigmaEquiv C).symm _ _ fun j ↦ by simp [hpi j]

/-- Characteristic polynomial factorization of $RD_\alpha(G)$ for a connected graph `G` with a
cluster `(C, S)` whose vertices have reciprocal transmission `t`. -/
theorem Connected.genReciprocalDistCharpoly_of_isCluster [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) {t : ℝ} (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    genReciprocalDistCharpoly α G =
      (Polynomial.X - Polynomial.C (α * t + (α - 1) / 2)) ^ (C.card - 1) *
        (clusterQuotientIndep α G C t).charpoly := by
  have hc1 : 1 ≤ C.card := le_trans (by decide) hCl.card_ge_two
  have hp : ∀ i : Unit ⊕ {w : V // w ∉ C}, 1 ≤ clusterBlockSizes C i
    | Sum.inl () => hc1
    | Sum.inr _ => le_rfl
  rw [genReciprocalDistCharpoly_def,
    ← Matrix.charpoly_reindex (clusterSigmaEquiv C).symm (genReciprocalDistMatrix α G),
    reindex_genReciprocalDistMatrix_cluster_indep hG hCl ht α,
    Matrix.charpoly_shiftedBlockEquitableMatrix (clusterBlockSizes C) hp,
    shiftedBlockEquitableQuotient_eq_clusterQuotientIndep hc1 α G t, mul_comm]
  congr 1
  rw [Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton]
  have hrest :
      ∏ x : {w : V // w ∉ C},
          (Polynomial.X - Polynomial.C (α * reciprocalTransmission G x.1 - 0)) ^
            (clusterBlockSizes C (Sum.inr x) - 1) = 1 :=
    Finset.prod_eq_one fun x _ ↦ by simp [clusterBlockSizes]
  rw [hrest, mul_one, clusterBlockSizes,
    show α * t - (1 - α) / 2 = α * t + (α - 1) / 2 by ring]

/-- The characteristic polynomial of `clusterQuotientIndep α G C t` splits over `ℝ`. -/
theorem splits_charpoly_clusterQuotientIndep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) (t α : ℝ) :
    (clusterQuotientIndep α G C t).charpoly.Splits := by
  have hc1 : 1 ≤ C.card := le_trans (by decide) hCl.card_ge_two
  have hp : ∀ i : Unit ⊕ {w : V // w ∉ C}, 1 ≤ clusterBlockSizes C i
    | Sum.inl () => hc1
    | Sum.inr _ => le_rfl
  rw [← shiftedBlockEquitableQuotient_eq_clusterQuotientIndep hc1 α G t]
  exact Matrix.splits_charpoly_shiftedBlockEquitableQuotient (clusterBlockSizes C) hp _ _
    (isSymm_clusterInterBlock α G C)

/-- Exact multiset $RD_\alpha$-spectrum decomposition of a connected graph `G` with a cluster
`(C, S)` whose vertices have reciprocal transmission `t`. -/
theorem Connected.genReciprocalDistSpectrum_of_isCluster [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) {t : ℝ} (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    genReciprocalDistSpectrum α G =
      Multiset.replicate (C.card - 1) (α * t + (α - 1) / 2) +
        (clusterQuotientIndep α G C t).charpoly.roots := by
  have hmon1 :
      ((Polynomial.X - Polynomial.C (α * t + (α - 1) / 2)) ^ (C.card - 1)).Monic :=
    (Polynomial.monic_X_sub_C _).pow _
  have hmon2 : (clusterQuotientIndep α G C t).charpoly.Monic := Matrix.charpoly_monic _
  rw [genReciprocalDistSpectrum_def, Connected.genReciprocalDistCharpoly_of_isCluster hG hCl ht α,
    Polynomial.roots_mul (mul_ne_zero hmon1.ne_zero hmon2.ne_zero), Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- Characteristic polynomial factorization of $RD_\alpha(G(K_c))$ for a connected graph `G` with a
cluster `(C, S)` whose vertices have reciprocal transmission `t` in `G`. -/
theorem Connected.genReciprocalDistCharpoly_clusterCliqueGraph_of_isCluster
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V}
    [DecidableRel G.Adj] (hCl : IsCluster G C S) {t : ℝ}
    (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    genReciprocalDistCharpoly α (clusterCliqueGraph G C) =
      (Polynomial.X - Polynomial.C (α * (t + (C.card : ℝ) / 2 + 1 / 2) - 1)) ^ (C.card - 1) *
        (clusterQuotientClique α G C t).charpoly := by
  have hc1 : 1 ≤ C.card := le_trans (by decide) hCl.card_ge_two
  have hp : ∀ i : Unit ⊕ {w : V // w ∉ C}, 1 ≤ clusterBlockSizes C i
    | Sum.inl () => hc1
    | Sum.inr _ => le_rfl
  rw [genReciprocalDistCharpoly_def,
    ← Matrix.charpoly_reindex (clusterSigmaEquiv C).symm
      (genReciprocalDistMatrix α (clusterCliqueGraph G C)),
    reindex_genReciprocalDistMatrix_cluster_clique hG hCl ht α,
    Matrix.charpoly_shiftedBlockEquitableMatrix (clusterBlockSizes C) hp,
    shiftedBlockEquitableQuotient_eq_clusterQuotientClique hc1 α G t, mul_comm]
  congr 1
  rw [Fintype.prod_sum_type, Finset.univ_unique, Finset.prod_singleton]
  have hrest :
      ∏ x : {w : V // w ∉ C},
          (Polynomial.X - Polynomial.C (α * reciprocalTransmission G x.1 - 0)) ^
            (clusterBlockSizes C (Sum.inr x) - 1) = 1 :=
    Finset.prod_eq_one fun x _ ↦ by simp [clusterBlockSizes]
  rw [hrest, mul_one, clusterBlockSizes,
    show α * (t + ((C.card : ℝ) - 1) / 2) - (1 - α) =
      α * (t + (C.card : ℝ) / 2 + 1 / 2) - 1 by ring]

/-- The characteristic polynomial of `clusterQuotientClique α G C t` splits over `ℝ`. -/
theorem splits_charpoly_clusterQuotientClique [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C S : Finset V} [DecidableRel G.Adj]
    (hCl : IsCluster G C S) (t α : ℝ) :
    (clusterQuotientClique α G C t).charpoly.Splits := by
  have hc1 : 1 ≤ C.card := le_trans (by decide) hCl.card_ge_two
  have hp : ∀ i : Unit ⊕ {w : V // w ∉ C}, 1 ≤ clusterBlockSizes C i
    | Sum.inl () => hc1
    | Sum.inr _ => le_rfl
  rw [← shiftedBlockEquitableQuotient_eq_clusterQuotientClique hc1 α G t]
  exact Matrix.splits_charpoly_shiftedBlockEquitableQuotient (clusterBlockSizes C) hp _ _
    (isSymm_clusterInterBlock α G C)

/-- Exact multiset $RD_\alpha$-spectrum decomposition of $G(K_c)$ for a connected graph `G` with a
cluster `(C, S)` whose vertices have reciprocal transmission `t` in `G`. -/
theorem Connected.genReciprocalDistSpectrum_clusterCliqueGraph_of_isCluster
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected) {C S : Finset V}
    [DecidableRel G.Adj] (hCl : IsCluster G C S) {t : ℝ}
    (ht : ∀ v ∈ C, reciprocalTransmission G v = t) (α : ℝ) :
    genReciprocalDistSpectrum α (clusterCliqueGraph G C) =
      Multiset.replicate (C.card - 1) (α * (t + (C.card : ℝ) / 2 + 1 / 2) - 1) +
        (clusterQuotientClique α G C t).charpoly.roots := by
  have hmon1 :
      ((Polynomial.X - Polynomial.C (α * (t + (C.card : ℝ) / 2 + 1 / 2) - 1)) ^
        (C.card - 1)).Monic := (Polynomial.monic_X_sub_C _).pow _
  have hmon2 : (clusterQuotientClique α G C t).charpoly.Monic := Matrix.charpoly_monic _
  rw [genReciprocalDistSpectrum_def,
    Connected.genReciprocalDistCharpoly_clusterCliqueGraph_of_isCluster hG hCl ht α,
    Polynomial.roots_mul (mul_ne_zero hmon1.ne_zero hmon2.ne_zero), Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

end Clusters

end Papers.arxiv_2204_03787
