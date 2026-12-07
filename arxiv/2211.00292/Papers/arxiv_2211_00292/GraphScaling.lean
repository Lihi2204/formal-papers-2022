module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v2), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2211_00292.Incidence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Graph Compatibility Bounds and Scaling Factors for Complete, Star, and Chain Graphs

Formalizes `k_S⁻² ≤ 4 min(d, |S|)`, Moore-Penrose pseudoinverses and
scaling factors `ρ(Γ)` for complete and star graphs, Laplacian eigenbasis spectral projectors, and
the chain-graph truncated spectral projection bound.
Source: `arXiv:2211.00292v2`, Section 2.2 & Appendix A. Errata: None.
-/

public section
namespace Papers.arxiv_2211_00292
open scoped BigOperators InnerProductSpace Matrix
open Finset Matrix

/-! ### 1. Connected Nullity & Maximum-Degree Compatibility Factor Bound -/
/-- For any connected simple graph `G` on `Fin p`, `kerDim (graphIncMatrix G e) = 1`. -/
theorem kerDim_graphIncMatrix_eq_one_of_connected {p m : ℕ} {G : SimpleGraph (Fin p)}
    [DecidableRel G.Adj] (hG : G.Connected) (e : Fin m ≃ G.edgeFinset) :
    kerDim (graphIncMatrix G e) = 1 := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty; rw [kerDim_graphIncMatrix_eq_card_connectedComponent]
  exact Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk v₀,
    SimpleGraph.ConnectedComponent.ind fun v ↦ SimpleGraph.ConnectedComponent.sound (hG v v₀)⟩
/-- Ordered endpoint decomposition `(e r).1 = s(i, j)` with `i < j` and `G.Adj i j`. -/
theorem exists_eq_sym2_adj {p m : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (e : Fin m ≃ G.edgeFinset) (r : Fin m) :
    ∃ i j : Fin p, i < j ∧ G.Adj i j ∧ (e r).1 = s(i, j) := by
  have hmem := (e r).2; induction h : (e r).1 using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (h ▸ hmem)
  rcases le_total u v with huv | huv
  · exact ⟨u, v, lt_of_le_of_ne huv (G.ne_of_adj hadj), hadj, rfl⟩
  · exact ⟨v, u, lt_of_le_of_ne huv (G.ne_of_adj hadj.symm), hadj.symm, Sym2.eq_swap⟩
/-- **Maximum-degree compatibility factor bound:** `k_S⁻² ≤ 4 min(G.maxDegree, |S|)` (`S ≠ ∅`). -/
theorem inv_compatibilityFactor_graphIncMatrix_sq_le_maxDegree {p m : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset)
    {S : Finset (Fin m)} (hS : S.Nonempty) :
    (compatibilityFactor (graphIncMatrix G e) S)⁻¹ ^ 2 ≤
      4 * (Nat.min G.maxDegree S.card : ℝ) := by
  classical
  obtain ⟨r₀, hr₀⟩ := hS; obtain ⟨i₀, j₀, hij₀, hadj₀, hr₀_eq⟩ := exists_eq_sym2_adj G e r₀
  have hmin_pos : 1 ≤ Nat.min G.maxDegree S.card := Nat.le_min.mpr
    ⟨le_trans (Finset.card_pos.mpr ⟨j₀, (G.mem_neighborFinset i₀ j₀).mpr hadj₀⟩)
      ((G.card_neighborFinset_eq_degree i₀).le.trans (G.degree_le_maxDegree i₀)),
     Finset.card_pos.mpr ⟨r₀, hr₀⟩⟩
  have hc_pos : (0 : ℝ) < Real.sqrt (4 * (Nat.min G.maxDegree S.card : ℝ)) :=
    Real.sqrt_pos.mpr (by positivity)
  let β₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
  have hex : ∃ β : EuclideanSpace ℝ (Fin p),
      EuclideanSpace.l1Norm (vecRestrict S ((graphIncMatrix G e).toEuclideanLin β)) ≠ 0 :=
    ⟨β₀, ne_of_gt <| zero_lt_one.trans_le <| by
      have h1 : |(graphIncMatrix G e).toEuclideanLin β₀ r₀| = 1 := by
        rw [graphIncMatrix_toEuclideanLin_apply G e β₀ hij₀ hr₀_eq]; simp [β₀, (ne_of_lt hij₀).symm]
      rw [l1Norm_vecRestrict, ← h1]
      exact Finset.single_le_sum (fun r _ ↦ abs_nonneg ((graphIncMatrix G e).toEuclideanLin β₀ r))
        hr₀⟩
  let w : Fin p → ℕ := fun v ↦ #{r ∈ S | v ∈ (e r).1}
  have hw_le : ∀ v : Fin p, w v ≤ Nat.min G.maxDegree S.card := fun v ↦ Nat.le_min.mpr
    ⟨(Finset.card_le_card_of_injOn (fun r ↦ (e r).1)
        (fun r hr ↦ G.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp (e r).2,
          (Finset.mem_filter.mp hr).2⟩) fun _ _ _ _ h ↦ e.injective (Subtype.ext h)).trans
      ((G.card_incidenceFinset_eq_degree v).le.trans (G.degree_le_maxDegree v)),
     Finset.card_filter_le S _⟩
  have hw_sum : ∑ v : Fin p, w v = 2 * S.card := by
    simp only [w, Finset.card_filter]; rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ ↦ ?_,
      Finset.sum_const, smul_eq_mul, mul_comm]
    obtain ⟨i, j, hij, _, hr⟩ := exists_eq_sym2_adj G e r
    rw [← Finset.card_filter, show (Finset.univ.filter fun v : Fin p ↦ v ∈ (e r).1) = {i, j} by
      ext v; simp [hr, Sym2.mem_iff], Finset.card_pair (ne_of_lt hij)]
  have hk_ge : (Real.sqrt (4 * (Nat.min G.maxDegree S.card : ℝ)))⁻¹ ≤
      compatibilityFactor (graphIncMatrix G e) S := by
    refine le_compatibilityFactor_of_exists hex fun β ↦ ?_
    have hl1 : EuclideanSpace.l1Norm (vecRestrict S ((graphIncMatrix G e).toEuclideanLin β)) ≤
        ∑ v : Fin p, (w v : ℝ) * |β v| := by
      rw [l1Norm_vecRestrict]
      refine (Finset.sum_le_sum (g := fun r ↦ ∑ v : Fin p, if v ∈ (e r).1 then |β v| else 0)
        fun r _ ↦ ?_).trans (by rw [Finset.sum_comm]; exact (Finset.sum_congr rfl fun v _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]).le)
      obtain ⟨i, j, hij, _, hr⟩ := exists_eq_sym2_adj G e r
      rw [graphIncMatrix_toEuclideanLin_apply G e β hij hr, ← Finset.sum_filter,
        show (Finset.univ.filter fun v : Fin p ↦ v ∈ (e r).1) = {i, j} by
          ext v; simp [hr, Sym2.mem_iff], Finset.sum_pair (ne_of_lt hij)]
      exact (abs_sub (β i) (β j)).trans (by linarith [abs_nonneg (β i), abs_nonneg (β j)])
    have hw_sq : ∑ v : Fin p, (w v : ℝ) ^ 2 ≤ 4 * (Nat.min G.maxDegree S.card : ℝ) * S.card :=
      (Finset.sum_le_sum fun v _ ↦ by
        nlinarith [Nat.cast_le (α := ℝ).mpr (hw_le v), Nat.cast_nonneg (α := ℝ) (w v)]).trans
        ((by rw [← Finset.mul_sum]; norm_cast; rw [hw_sum] :
          ∑ v : Fin p, (Nat.min G.maxDegree S.card : ℝ) * w v =
            Nat.min G.maxDegree S.card * (2 * (S.card : ℝ))).le.trans
          (by linarith [show (0 : ℝ) ≤ (Nat.min G.maxDegree S.card : ℝ) * S.card by positivity]))
    have hβ_sq : Real.sqrt (∑ v : Fin p, |β v| ^ 2) = ‖β‖ := by
      rw [← Real.sqrt_sq (norm_nonneg β), PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
    rw [inv_mul_le_iff₀ hc_pos]
    exact (hl1.trans (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun v : Fin p ↦ (w v : ℝ))
      (|β ·|))).trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hw_sq)
        (Real.sqrt_nonneg _)).trans_eq (by rw [hβ_sq, Real.sqrt_mul (by positivity), mul_assoc]))
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (compatibilityFactor_pos _ _).le)
    (by simpa using inv_anti₀ (inv_pos.mpr hc_pos) hk_ge) 2).trans_eq (Real.sq_sqrt (by positivity))
/-- **Maximum-degree compatibility factor bound with degree upper bound `d`.** -/
theorem inv_compatibilityFactor_graphIncMatrix_sq_le {p m d : ℕ}
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset)
    (hd : G.maxDegree ≤ d) {S : Finset (Fin m)} (hS : S.Nonempty) :
    (compatibilityFactor (graphIncMatrix G e) S)⁻¹ ^ 2 ≤ 4 * (Nat.min d S.card : ℝ) :=
  (inv_compatibilityFactor_graphIncMatrix_sq_le_maxDegree G e hS).trans <|
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr <| Nat.le_min.mpr
      ⟨(Nat.min_le_left _ _).trans hd, Nat.min_le_right _ _⟩) (by positivity)

/-! ### 2. Complete Graph Moore-Penrose Pseudoinverse & Inverse Scaling Factor -/
private lemma graphIncMatrix_mul_ones {p m : ℕ} (G : SimpleGraph (Fin p)) [DecidableRel G.Adj]
    (e : Fin m ≃ G.edgeFinset) {q : ℕ} :
    graphIncMatrix G e * Matrix.of (fun (_ : Fin p) (_ : Fin q) ↦ (1 : ℝ)) = 0 := by
  ext r j; obtain ⟨u, v, huv, _, hr⟩ := exists_eq_sym2_adj G e r
  rw [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_eq_add u v (ne_of_lt huv) fun k ⟨hku, hkv⟩ ↦
    by simp [graphIncMatrix_apply_of_eq_mk G e hr, min_eq_left huv.le, max_eq_right huv.le, hku,
      hkv]]
  simp [graphIncMatrix_apply_of_eq_mk G e hr, min_eq_left huv.le, max_eq_right huv.le,
    (ne_of_lt huv).symm]
/-- **Complete-graph Moore-Penrose pseudoinverse:** `(graphIncMatrix ⊤ e).pinv = (1 / p) • Γᵀ`. -/
theorem pinv_graphIncMatrix_top {p m : ℕ} (hp : 1 ≤ p)
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset) :
    (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e).pinv =
      (1 / (p : ℝ)) • (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e)ᵀ := by
  let Γ := graphIncMatrix (⊤ : SimpleGraph (Fin p)) e
  let J : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun _ _ ↦ 1
  have hΓJ : Γ * J = 0 := graphIncMatrix_mul_ones (⊤ : SimpleGraph (Fin p)) e
  have hJΓt : J * Γᵀ = 0 := by
    simpa [Matrix.transpose_mul, show Jᵀ = J by ext; rfl] using congrArg Matrix.transpose hΓJ
  have hlap : (⊤ : SimpleGraph (Fin p)).lapMatrix ℝ = (p : ℝ) • 1 - J := by
    ext u v; by_cases huv : u = v <;>
      simp [J, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, huv,
        Nat.cast_sub hp]
  have hMΓ : ((1 / (p : ℝ)) • Γᵀ) * Γ = 1 - (1 / (p : ℝ)) • J := by
    rw [Matrix.smul_mul, transpose_mul_graphIncMatrix_eq_lapMatrix, hlap, smul_sub, smul_smul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), one_smul]
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by rw [Matrix.mul_assoc, hMΓ, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hΓJ, smul_zero,
          sub_zero],
     by rw [hMΓ, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, hJΓt, smul_zero,
          smul_zero, sub_zero],
     Matrix.IsHermitian.ext fun i j ↦ by
       simp only [star_trivial, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
         smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
     hMΓ ▸ isHermitian_one.sub (Matrix.IsHermitian.ext fun _ _ ↦ by simp [J])⟩
/-- Every column of `(graphIncMatrix ⊤ e).pinv` has Euclidean norm `√2 / p` (`1 ≤ p`). -/
theorem norm_pinvCol_graphIncMatrix_top {p m : ℕ} (hp : 1 ≤ p)
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset) (j : Fin m) :
    ‖pinvCol (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) j‖ = Real.sqrt 2 / (p : ℝ) := by
  obtain ⟨u, v, huv, _, hj⟩ := exists_eq_sym2_adj (⊤ : SimpleGraph (Fin p)) e j
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_eq_add u v (ne_of_lt huv) fun k ⟨hku, hkv⟩ ↦ by
    simp [pinvCol_apply, pinv_graphIncMatrix_top hp e,
      graphIncMatrix_apply_of_eq_mk (⊤ : SimpleGraph (Fin p)) e hj, min_eq_left huv.le,
      max_eq_right huv.le, hku, hkv]]
  simp [pinvCol_apply, pinv_graphIncMatrix_top hp e,
    graphIncMatrix_apply_of_eq_mk (⊤ : SimpleGraph (Fin p)) e hj, min_eq_left huv.le,
    max_eq_right huv.le, (ne_of_lt huv).symm, div_pow]; ring
/-- **Complete-graph inverse scaling factor:** `invScalingFactor (graphIncMatrix ⊤ e) = √2 / p`. -/
theorem invScalingFactor_graphIncMatrix_top {p m : ℕ} (hp : 2 ≤ p)
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset) :
    invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) = Real.sqrt 2 / (p : ℝ) := by
  have hadj : (⊤ : SimpleGraph (Fin p)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by simp
  have hm : 0 < m := Fintype.card_fin m ▸ Fintype.card_pos_iff.mpr
    ⟨e.symm ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), SimpleGraph.mem_edgeFinset.mpr hadj⟩⟩
  rw [invScalingFactor_def]; split_ifs
  simp only [norm_pinvCol_graphIncMatrix_top (by omega) e]; exact Finset.sup'_const _ _
theorem invScalingFactor_graphIncMatrix_top_bounds {p m : ℕ} (hp : 2 ≤ p)
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset) :
    1 / (p : ℝ) ≤ invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) ∧
      invScalingFactor (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) ≤ 2 / (p : ℝ) := by
  rw [invScalingFactor_graphIncMatrix_top hp e]
  exact ⟨div_le_div_of_nonneg_right (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num))
      (Nat.cast_nonneg p),
    div_le_div_of_nonneg_right ((Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))) (Nat.cast_nonneg p)⟩
theorem kerDim_and_maxDegree_top {p m : ℕ} (hp : 2 ≤ p)
    (e : Fin m ≃ (⊤ : SimpleGraph (Fin p)).edgeFinset) :
    kerDim (graphIncMatrix (⊤ : SimpleGraph (Fin p)) e) = 1 ∧
      (⊤ : SimpleGraph (Fin p)).maxDegree = p - 1 ∧ m = p * (p - 1) / 2 := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  refine ⟨kerDim_graphIncMatrix_eq_one_of_connected SimpleGraph.connected_top e, by simp, ?_⟩
  rw [← Fintype.card_fin m, Fintype.card_congr e, Fintype.card_coe,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right]

/-! ### 3. Star Graph Moore-Penrose Pseudoinverse & Inverse Scaling Factor -/
private lemma exists_star_leaf {p m : ℕ} (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) (j : Fin m) :
    ∃ l : Fin p, l ≠ c ∧ (e j).1 = s(c, l) := by
  obtain ⟨u, v, huv, hadj, heq⟩ := exists_eq_sym2_adj (SimpleGraph.starGraph c) e j
  rcases (SimpleGraph.starGraph_adj.mp hadj).2 with rfl | rfl
  · exact ⟨v, (ne_of_lt huv).symm, heq⟩
  · exact ⟨u, ne_of_lt huv, heq.trans Sym2.eq_swap⟩
private noncomputable def starLeaf {p m : ℕ} (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) (j : Fin m) : Fin p :=
  (exists_star_leaf c e j).choose
private lemma starLeaf_spec {p m : ℕ} (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) (j : Fin m) :
    starLeaf c e j ≠ c ∧ (e j).1 = s(c, starLeaf c e j) := (exists_star_leaf c e j).choose_spec
private lemma starLeaf_equiv_compl {p m : ℕ} (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) :
    ∃ ψ : Fin m ≃ {v : Fin p // v ≠ c}, ∀ j : Fin m, (ψ j).1 = starLeaf c e j := by
  refine ⟨Equiv.ofBijective (fun j ↦ ⟨starLeaf c e j, (starLeaf_spec c e j).1⟩) ⟨fun j₁ j₂ h ↦ ?_,
    fun ⟨v, hvc⟩ ↦ ?_⟩, fun _ ↦ rfl⟩
  · have hv : starLeaf c e j₁ = starLeaf c e j₂ := congrArg Subtype.val h
    exact e.injective (Subtype.ext (by rw [(starLeaf_spec c e j₁).2, (starLeaf_spec c e j₂).2, hv]))
  · let j := e.symm ⟨s(c, v), SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.starGraph_center_adj hvc.symm)⟩
    have hspec := (starLeaf_spec c e j).2
    rw [congrArg Subtype.val (e.apply_symm_apply _), Sym2.eq_iff] at hspec
    exact ⟨j, Subtype.ext <| hspec.elim (fun h ↦ h.2.symm)
      fun h ↦ False.elim ((starLeaf_spec c e j).1 h.1.symm)⟩

/-- Explicit Moore-Penrose pseudoinverse matrix of `graphIncMatrix (SimpleGraph.starGraph c) e`. -/
noncomputable def starGraphPinvMatrix {p m : ℕ} (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) : Matrix (Fin p) (Fin m) ℝ :=
  Matrix.of fun k j ↦ (if c < starLeaf c e j then (1 : ℝ) else -1) *
    (1 / (p : ℝ) - if k = starLeaf c e j then 1 else 0)
/-- **Star-graph Moore-Penrose pseudoinverse:** `Γ† = starGraphPinvMatrix c e` (`1 ≤ p`). -/
theorem pinv_graphIncMatrix_starGraph {p m : ℕ} (hp : 1 ≤ p) (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) :
    (graphIncMatrix (SimpleGraph.starGraph c) e).pinv = starGraphPinvMatrix c e := by
  let Γ := graphIncMatrix (SimpleGraph.starGraph c) e; let M := starGraphPinvMatrix c e
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow : ∀ (r : Fin m) (k : Fin p), Γ r k = (if c < starLeaf c e r then (1 : ℝ) else -1) *
      ((if k = c then 1 else 0) - (if k = starLeaf c e r then 1 else 0)) := fun r k ↦ by
    obtain ⟨hlc, hr⟩ := starLeaf_spec c e r
    dsimp only [Γ]; rw [graphIncMatrix_apply_of_eq_mk (SimpleGraph.starGraph c) e hr]
    rcases lt_or_gt_of_ne hlc.symm with hlt | hgt
    · simp only [hlt, ite_true, min_eq_left hlt.le, max_eq_right hlt.le, one_mul]
      by_cases hkc : k = c; · subst hkc; simp [hlc.symm]
      by_cases hkl : k = starLeaf c e r <;> simp [hkc, hkl, hlc]
    · simp only [not_lt.mpr hgt.le, ite_false, min_eq_right hgt.le, max_eq_left hgt.le]
      by_cases hkl : k = starLeaf c e r; · subst hkl; simp [hlc]
      by_cases hkc : k = c <;> simp [hkl, hkc, hlc.symm]
  have hΓM : Γ * M = 1 := by
    obtain ⟨ψ, hψ⟩ := starLeaf_equiv_compl c e; ext r j; rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨hlr, _⟩ := starLeaf_spec c e r; obtain ⟨hlj, _⟩ := starLeaf_spec c e j
    rw [Fintype.sum_eq_add c (starLeaf c e r) hlr.symm fun k ⟨hkc, hkl⟩ ↦ by simp [hrow r k, hkc,
      hkl]]
    dsimp only [M, starGraphPinvMatrix, Matrix.of_apply]; rw [hrow r c, hrow r (starLeaf c e r)]
    simp only [↓reduceIte, hlr, hlr.symm, hlj.symm, sub_zero, zero_sub]
    by_cases hrj : r = j
    · subst hrj; simp only [↓reduceIte]; split_ifs <;> ring
    · have hne : starLeaf c e r ≠ starLeaf c e j :=
        fun h ↦ hrj (ψ.injective (Subtype.ext (by rw [hψ, hψ]; exact h)))
      simp only [hrj, hne, ↓reduceIte]; ring
  have hMΓ : M * Γ = 1 - (1 / (p : ℝ)) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
    obtain ⟨ψ, hψ⟩ := starLeaf_equiv_compl c e; ext k u; rw [Matrix.mul_apply]
    let a : ℝ := 1 / (p : ℝ); let b : ℝ := if u = c then 1 else 0
    let ik : Fin p → ℝ := (if · = k then 1 else 0); let iu : Fin p → ℝ := (if · = u then 1 else 0)
    have hterm : ∀ j : Fin m, M k j * Γ j u = (a - ik (ψ j).1) * (b - iu (ψ j).1) := fun j ↦ by
      rw [hrow j u]; dsimp only [M, starGraphPinvMatrix, Matrix.of_apply, a, b, ik, iu]
      have hs2 : (if c < starLeaf c e j then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> ring
      rw [hψ j, show (if k = starLeaf c e j then (1 : ℝ) else 0) =
          if starLeaf c e j = k then 1 else 0 by simp [eq_comm],
        show (if u = starLeaf c e j then (1 : ℝ) else 0) =
          if starLeaf c e j = u then 1 else 0 by simp [eq_comm]]
      linear_combination ((1 / (p : ℝ) - if starLeaf c e j = k then 1 else 0) *
        ((if u = c then 1 else 0) - if starLeaf c e j = u then 1 else 0)) * hs2
    simp_rw [hterm]
    rw [Fintype.sum_equiv ψ _ (fun z : {v : Fin p // v ≠ c} ↦ (a - ik z.1) * (b - iu z.1))
      (fun _ ↦ rfl), ← Finset.sum_subtype (Finset.univ.filter fun v : Fin p ↦ v ≠ c) (by simp)
      (fun v ↦ (a - ik v) * (b - iu v)), Finset.sum_filter,
      Finset.sum_congr rfl fun v _ ↦ show (if v ≠ c then (a - ik v) * (b - iu v) else 0) =
        (a - ik v) * (b - iu v) by by_cases hvc : v = c <;> simp [hvc, b, iu, eq_comm]]
    have hexp : ∀ v : Fin p, (a - ik v) * (b - iu v) =
        a * b - a * iu v - b * ik v + (if v = k then iu k else 0) := fun v ↦ by
      have hpr : ik v * iu v = if v = k then iu k else 0 := by
        dsimp [ik, iu]; by_cases hv : v = k <;> simp [hv]
      linear_combination hpr
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [ik, iu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]; dsimp only [a]; field_simp [hp0]
    ring
  exact Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨by rw [hΓM, Matrix.one_mul],
    by rw [Matrix.mul_assoc, hΓM, Matrix.mul_one], hΓM ▸ isHermitian_one,
    hMΓ ▸ isHermitian_one.sub (Matrix.IsHermitian.ext fun _ _ ↦ by simp)⟩
/-- **Star-graph pseudoinverse column norm squared:** `‖s_j‖₂² = 1 - 1 / p` (`1 ≤ p`). -/
theorem norm_sq_pinvCol_graphIncMatrix_starGraph {p m : ℕ} (hp : 1 ≤ p) (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) (j : Fin m) :
    ‖pinvCol (graphIncMatrix (SimpleGraph.starGraph c) e) j‖ ^ 2 = 1 - 1 / (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs, pinvCol_apply, pinv_graphIncMatrix_starGraph hp c e,
    starGraphPinvMatrix, Matrix.of_apply]
  have hs2 : (if c < starLeaf c e j then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> ring
  have hterm : ∀ k : Fin p, ((if c < starLeaf c e j then (1 : ℝ) else -1) *
      (1 / (p : ℝ) - if k = starLeaf c e j then 1 else 0)) ^ 2 =
      1 / (p : ℝ) ^ 2 + if k = starLeaf c e j then 1 - 2 / (p : ℝ) else 0 := fun k ↦ by
    rw [mul_pow, hs2, one_mul]
    by_cases hk : k = starLeaf c e j
    · simp [hk]; ring
    · simp [hk]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; field_simp; ring
/-- **Star-graph inverse scaling factor:** `ρ(Γ) = √(1 - 1 / p)` for `2 ≤ p`. -/
theorem invScalingFactor_graphIncMatrix_starGraph {p m : ℕ} (hp : 2 ≤ p) (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) :
    invScalingFactor (graphIncMatrix (SimpleGraph.starGraph c) e) =
      Real.sqrt (1 - 1 / (p : ℝ)) := by
  obtain ⟨ψ, _⟩ := starLeaf_equiv_compl c e
  have hm : 0 < m := Fintype.card_fin m ▸ if hc0 : (⟨0, by omega⟩ : Fin p) = c then
    Fintype.card_pos_iff.mpr ⟨ψ.symm ⟨⟨1, by omega⟩,
      fun h1 ↦ by have := h1.trans hc0.symm; simp at this⟩⟩
    else Fintype.card_pos_iff.mpr ⟨ψ.symm ⟨⟨0, by omega⟩, hc0⟩⟩
  have hcol : ∀ j : Fin m, ‖pinvCol (graphIncMatrix (SimpleGraph.starGraph c) e) j‖ =
      Real.sqrt (1 - 1 / (p : ℝ)) := fun j ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_pinvCol_graphIncMatrix_starGraph (by omega) c e j]
  rw [invScalingFactor_def]; split_ifs; simp only [hcol]; exact Finset.sup'_const _ _
theorem invScalingFactor_graphIncMatrix_starGraph_bounds {p m : ℕ} (hp : 2 ≤ p) (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) :
    1 / Real.sqrt 2 ≤ invScalingFactor (graphIncMatrix (SimpleGraph.starGraph c) e) ∧
      invScalingFactor (graphIncMatrix (SimpleGraph.starGraph c) e) ≤ 1 := by
  rw [invScalingFactor_graphIncMatrix_starGraph hp c e]
  have hdiv : 1 / (p : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (Nat.ofNat_le_cast.mpr hp)
  have hdiv_nn : 0 ≤ 1 / (p : ℝ) := by positivity
  refine ⟨?_, (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one⟩
  rw [show (1 : ℝ) / Real.sqrt 2 = Real.sqrt (1 / 2) by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]; exact Real.sqrt_le_sqrt (by linarith)
theorem kerDim_and_edgeCount_starGraph {p m : ℕ} (c : Fin p)
    (e : Fin m ≃ (SimpleGraph.starGraph c).edgeFinset) :
    kerDim (graphIncMatrix (SimpleGraph.starGraph c) e) = 1 ∧ m = p - 1 := by
  obtain ⟨ψ, _⟩ := starLeaf_equiv_compl c e
  refine ⟨kerDim_graphIncMatrix_eq_one_of_connected (SimpleGraph.connected_starGraph c) e, ?_⟩
  rw [← Fintype.card_fin m, Fintype.card_congr ψ, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_unique]

/-! ### 4. Spectral Pseudoinverse Engine & Chain Graph Truncated Projection -/
private lemma sum_smul_apply {p : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → EuclideanSpace ℝ (Fin p)) (x : Fin p) :
    (∑ α ∈ s, c α • f α) x = ∑ α ∈ s, c α * f α x :=
  map_sum ({ toFun := fun w : EuclideanSpace ℝ (Fin p) ↦ w x, map_add' := fun _ _ ↦ rfl,
             map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] ℝ) (fun α ↦ c α • f α) s
private lemma toEuclideanLin_mul_apply {l m p : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Orthogonal projection matrix `∑_{α ∈ A} (b α)(b α)ᵀ` onto `span {b α | α ∈ A}`. -/
noncomputable def spectralProj {p : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p))) (A : Finset ι) :
    Matrix (Fin p) (Fin p) ℝ := Matrix.of fun x y ↦ ∑ α ∈ A, b α x * b α y
theorem spectralProj_def {p : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p))) (A : Finset ι) (x y : Fin p) :
    spectralProj b A x y = ∑ α ∈ A, b α x * b α y := by unfold spectralProj; rfl
@[simp] theorem spectralProj_empty {p : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p))) : spectralProj b ∅ = 0 := by
  ext x y; simp [spectralProj_def]
theorem isSymm_spectralProj {p : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p))) (A : Finset ι) :
    (spectralProj b A).IsSymm := Matrix.ext fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
theorem toEuclideanLin_spectralProj_apply {p : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p))) (A : Finset ι)
    (v : EuclideanSpace ℝ (Fin p)) :
    (spectralProj b A).toEuclideanLin v = ∑ α ∈ A, ⟪b α, v⟫_ℝ • b α := by
  ext x; rw [sum_smul_apply]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, spectralProj_def, Finset.sum_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem toEuclideanLin_spectralProj_basis {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p))) (A : Finset ι) (β : ι) :
    (spectralProj b A).toEuclideanLin (b β) = if β ∈ A then b β else 0 := by
  rw [toEuclideanLin_spectralProj_apply, Finset.sum_congr rfl fun α _ ↦ show ⟪b α, b β⟫_ℝ • b α =
    if α = β then b β else 0 by
      rw [orthonormal_iff_ite.mp b.orthonormal α β]; by_cases h : α = β <;> simp [h],
    Finset.sum_ite_eq']

private lemma eq_of_toEuclideanLin_basis_eq {p : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p))) {M N : Matrix (Fin p) (Fin p) ℝ}
    (h : ∀ β : ι, M.toEuclideanLin (b β) = N.toEuclideanLin (b β)) : M = N := by
  ext x y; simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
    congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v x)
      (LinearMap.congr_fun (b.toBasis.ext h) (WithLp.toLp 2 (Pi.single y (1 : ℝ))))
theorem spectralProj_mul_self {p : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p))) (A : Finset ι) :
    spectralProj b A * spectralProj b A = spectralProj b A := by
  classical
  refine eq_of_toEuclideanLin_basis_eq b fun β ↦ ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_spectralProj_basis]; split_ifs <;> simp [*]
theorem rank_spectralProj {p : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p))) (A : Finset ι) :
    (spectralProj b A).rank = A.card := by
  classical
  let eqv := WithLp.linearEquiv 2 ℝ (Fin p → ℝ); let f : A → EuclideanSpace ℝ (Fin p) := (b ·.1)
  have hrange : LinearMap.range (spectralProj b A).toEuclideanLin =
      Submodule.span ℝ (Set.range f) := le_antisymm
    (by rintro _ ⟨v, rfl⟩; rw [toEuclideanLin_spectralProj_apply]
        exact Submodule.sum_mem _ fun α hα ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩))
    (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact ⟨b a.1, by simp [f]⟩))
  have hmap : LinearMap.range (spectralProj b A).mulVecLin =
      Submodule.map eqv.toLinearMap (LinearMap.range (spectralProj b A).toEuclideanLin) := by
    ext x; simp only [LinearMap.mem_range, Submodule.mem_map]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨WithLp.toLp 2 ((spectralProj b A).mulVecLin u), ⟨WithLp.toLp 2 u, rfl⟩,
      hu⟩, fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ ⟨u.ofLp, h⟩⟩
  have hli : LinearIndependent ℝ f :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [Matrix.rank, hmap, LinearEquiv.finrank_map_eq, hrange, finrank_span_eq_card hli,
    Fintype.card_coe]

private lemma toEuclideanLin_eq_zero_of_lam_zero {m p : ℕ} {ι : Type*} [Fintype ι]
    (Γ : Matrix (Fin m) (Fin p) ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p)))
    (lam : ι → ℝ) (heig : ∀ α : ι, (Γᵀ * Γ).toEuclideanLin (b α) = lam α • b α)
    {α : ι} (h0 : lam α = 0) : Γ.toEuclideanLin (b α) = 0 :=
  norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply,
      heig α, h0, zero_smul, inner_zero_right]
theorem kerProj_eq_spectralProj {m p : ℕ} {ι : Type*} [Fintype ι]
    (Γ : Matrix (Fin m) (Fin p) ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p)))
    (lam : ι → ℝ) (heig : ∀ α : ι, (Γᵀ * Γ).toEuclideanLin (b α) = lam α • b α)
    {A : Finset ι} (hA : ∀ α : ι, α ∈ A ↔ lam α = 0) :
    kerProj Γ = spectralProj b A := by
  classical
  have hkerΓt : kerProj Γ * Γᵀ = 0 := by
    have h := congrArg Matrix.transpose (mul_kerProj Γ)
    rwa [Matrix.transpose_mul, transpose_kerProj, Matrix.transpose_zero] at h
  refine eq_of_toEuclideanLin_basis_eq b fun β ↦ ?_
  rw [toEuclideanLin_spectralProj_basis]; by_cases h0 : lam β = 0
  · simp [(hA β).mpr h0,
      toEuclideanLin_kerProj_eq_self_iff.mpr (toEuclideanLin_eq_zero_of_lam_zero Γ b lam heig h0)]
  · simp only [mt (hA β).mp h0, ite_false]
    conv_lhs => rw [show b β = (lam β)⁻¹ • (Γᵀ * Γ).toEuclideanLin (b β) by
      rw [heig β, smul_smul, inv_mul_cancel₀ h0, one_smul]]
    rw [map_smul, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, hkerΓt, Matrix.zero_mul,
      map_zero, LinearMap.zero_apply, smul_zero]

private lemma inner_pinvCol_eigenbasis {m p : ℕ} {ι : Type*} [Fintype ι]
    (Γ : Matrix (Fin m) (Fin p) ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p)))
    (lam : ι → ℝ) (heig : ∀ α : ι, (Γᵀ * Γ).toEuclideanLin (b α) = lam α • b α)
    (α : ι) (j : Fin m) :
    ⟪b α, pinvCol Γ j⟫_ℝ = (lam α)⁻¹ * (Γ.toEuclideanLin (b α) j) := by
  by_cases h0 : lam α = 0
  · rw [← toEuclideanLin_kerProj_eq_self_iff.mpr
      (toEuclideanLin_eq_zero_of_lam_zero Γ b lam heig h0), inner_toEuclideanLin_left,
      transpose_kerProj, kerProj_pinvCol, inner_zero_right, h0, _root_.inv_zero, zero_mul]
  · have hnorm : Γᵀ * Γ * Γ.pinv = Γᵀ := Matrix.conjTranspose_mul_self_mul_pinv Γ
    refine (eq_inv_mul_iff_mul_eq₀ h0).mpr ?_
    calc lam α * ⟪b α, pinvCol Γ j⟫_ℝ = ⟪(Γᵀ * Γ).toEuclideanLin (b α), pinvCol Γ j⟫_ℝ := by
          rw [heig α, real_inner_smul_left]
      _ = ⟪b α, (Γᵀ * Γ * Γ.pinv).toEuclideanLin (WithLp.toLp 2 (Pi.single j (1 : ℝ)))⟫_ℝ := by
          rw [inner_toEuclideanLin_left, show (Γᵀ * Γ)ᵀ = Γᵀ * Γ by simp [Matrix.transpose_mul],
            show pinvCol Γ j = Γ.pinv.toEuclideanLin (WithLp.toLp 2 (Pi.single j 1)) by
              ext; simp [pinvCol_apply, Matrix.toLpLin_apply], ← toEuclideanLin_mul_apply]
      _ = Γ.toEuclideanLin (b α) j := by
          rw [hnorm, ← inner_toEuclideanLin_left]; simp [PiLp.inner_apply]
/-- **Projected pseudoinverse column norm squared in an orthonormal eigenbasis of `Γᵀ * Γ`.** -/
theorem norm_sq_sub_spectralProj_pinvCol {m p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Γ : Matrix (Fin m) (Fin p) ℝ) (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin p)))
    (lam : ι → ℝ) (heig : ∀ α : ι, (Γᵀ * Γ).toEuclideanLin (b α) = lam α • b α)
    (A : Finset ι) (j : Fin m) :
    ‖(1 - spectralProj b A).toEuclideanLin (pinvCol Γ j)‖ ^ 2 =
      ∑ α ∈ Aᶜ, (lam α)⁻¹ ^ 2 * (Γ.toEuclideanLin (b α) j) ^ 2 := by
  rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
  have hcoord : ∀ β : ι, (b.repr ((1 - spectralProj b A).toEuclideanLin (pinvCol Γ j)) β) ^ 2 =
      if β ∉ A then (lam β)⁻¹ ^ 2 * (Γ.toEuclideanLin (b β) j) ^ 2 else 0 := fun β ↦ by
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm, inner_toEuclideanLin_left,
      Matrix.transpose_sub, Matrix.transpose_one, (isSymm_spectralProj b A).eq, map_sub,
      LinearMap.sub_apply, toEuclideanLin_spectralProj_basis,
      show (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin (b β) = b β by ext; simp]
    by_cases hβ : β ∈ A; · simp [hβ]
    simp only [hβ, ite_false, sub_zero, not_false_eq_true, ite_true]
    rw [real_inner_comm, inner_pinvCol_eigenbasis Γ b lam heig β j, mul_pow]
  simp_rw [Real.norm_eq_abs, sq_abs, hcoord, ← Finset.sum_filter]; congr 1; ext β; simp

/-- **Exact squared edge difference of `SimpleGraph.pathLaplacianBasis`.** -/
theorem sq_sub_pathLaplacianBasis_eq {p : ℕ} (i u v : Fin p) (hi : 1 ≤ i.val)
    (huv : v.val = u.val + 1) :
    (SimpleGraph.pathLaplacianBasis p i u - SimpleGraph.pathLaplacianBasis p i v) ^ 2 =
      (2 / (p : ℝ)) * Real.sin (Real.pi * (i : ℝ) * ((u : ℝ) + 1) / (p : ℝ)) ^ 2 *
        SimpleGraph.pathLaplacianEigenvalue p i := by
  rw [SimpleGraph.pathLaplacianBasis_apply, SimpleGraph.pathLaplacianBasis_apply]
  simp only [show i.val ≠ 0 by omega, ite_false]
  let θ : ℝ := Real.pi * (i : ℝ) * ((u : ℝ) + 1) / (p : ℝ)
  let δ : ℝ := Real.pi * (i : ℝ) / (2 * (p : ℝ))
  have hv_cast : (v : ℝ) = (u : ℝ) + 1 := by exact_mod_cast huv
  rw [show Real.pi * (i : ℝ) * (2 * (u : ℝ) + 1) / (2 * (p : ℝ)) = θ - δ by dsimp [θ, δ]; ring,
    show Real.pi * (i : ℝ) * (2 * (v : ℝ) + 1) / (2 * (p : ℝ)) = θ + δ by
      rw [hv_cast]; dsimp [θ, δ]; ring,
    show Real.sqrt (2 / (p : ℝ)) * Real.cos (θ - δ) - Real.sqrt (2 / (p : ℝ)) * Real.cos (θ + δ) =
      Real.sqrt (2 / (p : ℝ)) * (2 * Real.sin θ * Real.sin δ) by
        rw [Real.cos_sub, Real.cos_add]; ring,
    mul_pow, Real.sq_sqrt (by positivity), SimpleGraph.pathLaplacianEigenvalue_def]
  dsimp [θ, δ]; ring
theorem sq_sub_pathLaplacianBasis_le {p : ℕ} (i u v : Fin p)
    (hadj : (SimpleGraph.pathGraph p).Adj u v) :
    (SimpleGraph.pathLaplacianBasis p i u - SimpleGraph.pathLaplacianBasis p i v) ^ 2 ≤
      (2 / (p : ℝ)) * SimpleGraph.pathLaplacianEigenvalue p i := by
  by_cases hi : i.val = 0
  · simp [SimpleGraph.pathLaplacianBasis_apply, hi, SimpleGraph.pathLaplacianEigenvalue_zero]
  · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi
    have hstep : ∀ a b : Fin p, b.val = a.val + 1 →
        (SimpleGraph.pathLaplacianBasis p i a - SimpleGraph.pathLaplacianBasis p i b) ^ 2 ≤
          (2 / (p : ℝ)) * SimpleGraph.pathLaplacianEigenvalue p i := fun a b hab ↦ by
      rw [sq_sub_pathLaplacianBasis_eq i a b hi1 hab]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _)
        (by positivity)) (SimpleGraph.pathLaplacianEigenvalue_nonneg p i)).trans_eq (by ring)
    rcases SimpleGraph.pathGraph_adj.mp hadj with huv | hvu
    · exact hstep u v huv.symm
    · rw [show (SimpleGraph.pathLaplacianBasis p i u - SimpleGraph.pathLaplacianBasis p i v) ^ 2 =
        (SimpleGraph.pathLaplacianBasis p i v - SimpleGraph.pathLaplacianBasis p i u) ^ 2 by ring]
      exact hstep v u hvu.symm
/-- `SimpleGraph.pathLaplacianEigenvalue p i = 0` for `i : Fin p` iff `i.val = 0`. -/
@[simp] theorem pathLaplacianEigenvalue_eq_zero_iff {p : ℕ} (i : Fin p) :
    SimpleGraph.pathLaplacianEigenvalue p i = 0 ↔ i.val = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, SimpleGraph.pathLaplacianEigenvalue_zero]⟩
  by_contra hi
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
  have hlt : Real.pi * (i : ℝ) / (2 * (p : ℝ)) < Real.pi := (div_lt_iff₀ (by positivity)).mpr
    (by nlinarith [Real.pi_pos, show (i : ℝ) < p from Nat.cast_lt.mpr i.isLt])
  rw [SimpleGraph.pathLaplacianEigenvalue_def] at h
  nlinarith [sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt)]

/-- Low-frequency projection `P_{[k]}` onto the first `min(k, p - 1)` nonzero chain modes. -/
noncomputable def chainLowFreqProj (p k : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  spectralProj (SimpleGraph.pathLaplacianBasis p)
    (Finset.univ.filter fun i : Fin p ↦ 1 ≤ i.val ∧ i.val ≤ k)
theorem chainLowFreqProj_def (p k : ℕ) :
    chainLowFreqProj p k = spectralProj (SimpleGraph.pathLaplacianBasis p)
      (Finset.univ.filter fun i : Fin p ↦ 1 ≤ i.val ∧ i.val ≤ k) := by
  unfold chainLowFreqProj; rfl
/-- Combined projector `Q_k = Π + P_{[k]}` onto modes `0 ≤ i ≤ min(k, p - 1)` of `pathGraph p`. -/
noncomputable def chainTruncProj (p k : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  spectralProj (SimpleGraph.pathLaplacianBasis p) (Finset.univ.filter fun i : Fin p ↦ i.val ≤ k)
theorem chainTruncProj_def (p k : ℕ) :
    chainTruncProj p k = spectralProj (SimpleGraph.pathLaplacianBasis p)
      (Finset.univ.filter fun i : Fin p ↦ i.val ≤ k) := by unfold chainTruncProj; rfl
private lemma heig_pathGraph {p m : ℕ} (e : Fin m ≃ (SimpleGraph.pathGraph p).edgeFinset)
    (i : Fin p) : ((graphIncMatrix (SimpleGraph.pathGraph p) e)ᵀ *
      graphIncMatrix (SimpleGraph.pathGraph p) e).toEuclideanLin
      (SimpleGraph.pathLaplacianBasis p i) =
    SimpleGraph.pathLaplacianEigenvalue p i • SimpleGraph.pathLaplacianBasis p i := by
  rw [transpose_mul_graphIncMatrix_eq_lapMatrix]; ext x
  simpa [Matrix.toLpLin_apply] using
    congrFun (SimpleGraph.lapMatrix_mulVec_pathLaplacianBasis p i) x
theorem chainTruncProj_eq_kerProj_add {p m : ℕ}
    (e : Fin m ≃ (SimpleGraph.pathGraph p).edgeFinset) (k : ℕ) :
    chainTruncProj p k =
      kerProj (graphIncMatrix (SimpleGraph.pathGraph p) e) + chainLowFreqProj p k := by
  rw [kerProj_eq_spectralProj _ (SimpleGraph.pathLaplacianBasis p) _ (heig_pathGraph e)
    (A := Finset.univ.filter fun i : Fin p ↦ i.val = 0) (fun i ↦ by simp)]
  ext x y; simp only [chainTruncProj_def, chainLowFreqProj_def, spectralProj_def, Matrix.add_apply]
  rw [← Finset.sum_union (by rw [Finset.disjoint_filter]; intro _ _ h0 ⟨h1, _⟩; omega)]
  congr 1; ext i; simp; omega

theorem isSymm_chainLowFreqProj (p k : ℕ) : (chainLowFreqProj p k).IsSymm := by
  rw [chainLowFreqProj_def]; exact isSymm_spectralProj _ _
theorem chainLowFreqProj_mul_self (p k : ℕ) :
    chainLowFreqProj p k * chainLowFreqProj p k = chainLowFreqProj p k := by
  rw [chainLowFreqProj_def]; exact spectralProj_mul_self _ _
theorem rank_chainLowFreqProj_le (p k : ℕ) : (chainLowFreqProj p k).rank ≤ k := by
  rw [chainLowFreqProj_def, rank_spectralProj]
  exact (Finset.card_le_card_of_injOn (fun i : Fin p ↦ i.val - 1)
    (fun i hi ↦ by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                   exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp; omega)))
    fun i₁ hi₁ i₂ hi₂ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      dsimp at h; exact Fin.ext (by omega)).trans (Finset.card_range k).le
theorem isSymm_chainTruncProj (p k : ℕ) : (chainTruncProj p k).IsSymm := by
  rw [chainTruncProj_def]; exact isSymm_spectralProj _ _
theorem chainTruncProj_mul_self (p k : ℕ) :
    chainTruncProj p k * chainTruncProj p k = chainTruncProj p k := by
  rw [chainTruncProj_def]; exact spectralProj_mul_self _ _
theorem rank_chainTruncProj {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    (chainTruncProj p k).rank = 1 + Nat.min k (p - 1) := by
  rw [chainTruncProj_def, rank_spectralProj, ← Finset.card_range (1 + Nat.min k (p - 1))]
  refine Finset.card_bij (fun (i : Fin p) _ ↦ i.val)
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Nat.min_def] at hi ⊢; have := i.isLt; split_ifs <;> omega) (fun _ _ _ _ h ↦ Fin.ext h)
    fun t ht ↦ ⟨⟨t, by simp only [Finset.mem_range, Nat.min_def] at ht; split_ifs at ht <;> omega⟩,
      by simp only [Finset.mem_range, Nat.min_def, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht ⊢; split_ifs at ht <;> omega, rfl⟩
theorem rank_chainTruncProj_le (p k : ℕ) : (chainTruncProj p k).rank ≤ 1 + k := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [chainTruncProj_def, rank_spectralProj]; exact (Finset.card_le_univ _).trans (by simp)
  · rw [rank_chainTruncProj hp k]; exact Nat.add_le_add_left (Nat.min_le_left _ _) 1
theorem chainTruncProj_eq_one_of_le {p k : ℕ} (hk : p - 1 ≤ k) : chainTruncProj p k = 1 := by
  refine eq_of_toEuclideanLin_basis_eq (SimpleGraph.pathLaplacianBasis p) fun i ↦ ?_
  have hi : i.val ≤ k := by have := i.isLt; omega
  rw [chainTruncProj_def, toEuclideanLin_spectralProj_basis]
  simp only [Finset.mem_filter, Finset.mem_univ, hi, and_self, ite_true]; ext x; simp
theorem projInvScalingFactor_chainTruncProj_eq_zero_of_le {p m k : ℕ}
    (e : Fin m ≃ (SimpleGraph.pathGraph p).edgeFinset) (hk : p - 1 ≤ k) :
    projInvScalingFactor (graphIncMatrix (SimpleGraph.pathGraph p) e) (chainTruncProj p k) = 0 :=
  le_antisymm ((projInvScalingFactor_le_iff le_rfl).mpr fun j ↦ by
    rw [chainTruncProj_eq_one_of_le hk, sub_self, map_zero, LinearMap.zero_apply, norm_zero])
    (projInvScalingFactor_nonneg _ _)
theorem one_sub_chainTruncProj_mul_kerProj {p m : ℕ}
    (e : Fin m ≃ (SimpleGraph.pathGraph p).edgeFinset) (k : ℕ) :
    (1 - chainTruncProj p k) * kerProj (graphIncMatrix (SimpleGraph.pathGraph p) e) = 0 := by
  rw [kerProj_eq_spectralProj _ (SimpleGraph.pathLaplacianBasis p) _ (heig_pathGraph e)
    (A := Finset.univ.filter fun i : Fin p ↦ i.val = 0) (fun i ↦ by simp)]
  refine eq_of_toEuclideanLin_basis_eq (SimpleGraph.pathLaplacianBasis p) fun β ↦ ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_spectralProj_basis]; by_cases h0 : β.val = 0
  · simp only [Finset.mem_filter, Finset.mem_univ, h0, and_self, ite_true, map_sub,
      LinearMap.sub_apply, chainTruncProj_def, toEuclideanLin_spectralProj_basis, Nat.zero_le,
      map_zero]; ext x; simp
  · simp [h0]
@[simp] theorem projInvScalingFactor_chainLowFreqProj_eq {p m : ℕ}
    (e : Fin m ≃ (SimpleGraph.pathGraph p).edgeFinset) (k : ℕ) :
    projInvScalingFactor (graphIncMatrix (SimpleGraph.pathGraph p) e) (chainLowFreqProj p k) =
      projInvScalingFactor (graphIncMatrix (SimpleGraph.pathGraph p) e) (chainTruncProj p k) := by
  let Γ := graphIncMatrix (SimpleGraph.pathGraph p) e
  have hcol : ∀ j : Fin m, (1 - chainTruncProj p k).toEuclideanLin (pinvCol Γ j) =
      (1 - chainLowFreqProj p k).toEuclideanLin (pinvCol Γ j) := fun j ↦ by
    rw [show 1 - chainTruncProj p k = (1 - chainLowFreqProj p k) - kerProj Γ by
      rw [chainTruncProj_eq_kerProj_add e k]; abel, map_sub, LinearMap.sub_apply, kerProj_pinvCol,
      sub_zero]
  exact le_antisymm
    ((projInvScalingFactor_le_iff (projInvScalingFactor_nonneg _ _)).mpr fun j ↦
      (congrArg norm (hcol j).symm).le.trans (norm_sub_proj_pinvCol_le_projInvScalingFactor _ _ j))
    ((projInvScalingFactor_le_iff (projInvScalingFactor_nonneg _ _)).mpr fun j ↦
      (congrArg norm (hcol j)).le.trans (norm_sub_proj_pinvCol_le_projInvScalingFactor _ _ j))

private lemma sin_cos_pos_of_Ioo (x : ℝ) (h0 : 0 < x) (hpi : x < Real.pi / 2) :
    0 < Real.sin x ∧ 0 < Real.cos x :=
  ⟨Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos]),
   Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi⟩⟩
private lemma inv_sin_sq_le_cot_sub {p i : ℕ} (hi2 : 2 ≤ i) (hip : i < p) :
    1 / (2 * (p : ℝ) * Real.sin (Real.pi * (i : ℝ) / (2 * (p : ℝ))) ^ 2) ≤
      (Real.cos (Real.pi * ((i - 1 : ℕ) : ℝ) / (2 * (p : ℝ))) /
          Real.sin (Real.pi * ((i - 1 : ℕ) : ℝ) / (2 * (p : ℝ))) -
        Real.cos (Real.pi * (i : ℝ) / (2 * (p : ℝ))) /
          Real.sin (Real.pi * (i : ℝ) / (2 * (p : ℝ)))) / Real.pi := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  let h : ℝ := Real.pi / (2 * (p : ℝ)); let b : ℝ := Real.pi * (i : ℝ) / (2 * (p : ℝ))
  let a : ℝ := Real.pi * ((i - 1 : ℕ) : ℝ) / (2 * (p : ℝ))
  have hba : b - a = h := by dsimp [a, b, h]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have ha_pos : 0 < a := by have : (0 : ℝ) < (i - 1 : ℕ) := Nat.cast_pos.mpr (by omega); positivity
  have hb_lt : b < Real.pi / 2 := (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    (by nlinarith [Real.pi_pos, show (i : ℝ) < p from Nat.cast_lt.mpr hip])
  have hh_lt : h < Real.pi / 2 := (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
    (by nlinarith [Real.pi_pos, show (3 : ℝ) ≤ p from Nat.ofNat_le_cast.mpr (by omega)])
  obtain ⟨hsina, _⟩ := sin_cos_pos_of_Ioo a ha_pos (by linarith)
  obtain ⟨hsinb, hcosb⟩ := sin_cos_pos_of_Ioo b (by linarith) hb_lt
  obtain ⟨hsinh, hcosh⟩ := sin_cos_pos_of_Ioo h hh_pos hh_lt
  have hsina_le : Real.sin a ≤ Real.sin b * Real.cos h := by
    rw [show a = b - h by linarith, Real.sin_sub]; linarith [mul_pos hcosb hsinh]
  have htan : h * Real.cos h ≤ Real.sin h :=
    (le_div_iff₀ hcosh).mp (Real.tan_eq_sin_div_cos h ▸ Real.le_tan hh_pos.le hh_lt)
  have hprod : h * (Real.sin a * Real.sin b) ≤ Real.sin b ^ 2 * Real.sin h :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsina_le hsinb.le) hh_pos.le).trans
      ((by ring : h * (Real.sin b * Real.cos h * Real.sin b) =
        Real.sin b ^ 2 * (h * Real.cos h)).le.trans (mul_le_mul_of_nonneg_left htan (sq_nonneg _)))
  rw [div_sub_div _ _ hsina.ne' hsinb.ne', show Real.cos a * Real.sin b - Real.sin a * Real.cos b =
    Real.sin h by rw [← hba, Real.sin_sub]; ring, le_div_iff₀ Real.pi_pos]
  exact (show 1 / (2 * (p : ℝ) * Real.sin b ^ 2) * Real.pi = h / Real.sin b ^ 2 by
    dsimp [h]; ring).le.trans ((div_le_div_iff₀ (sq_pos_of_pos hsinb) (mul_pos hsina hsinb)).mpr
      (by linarith))

/-- **Chain-graph truncated projection bound:** `projInvScalingFactor(Γ, Q_k)² ≤ 4p/(π²k)`. -/
theorem projInvScalingFactor_chainTruncProj_sq_le {p m : ℕ} (hp : 2 ≤ p)
    (e : Fin m ≃ (SimpleGraph.pathGraph p).edgeFinset) {k : ℕ} (hk : 1 ≤ k) :
    projInvScalingFactor (graphIncMatrix (SimpleGraph.pathGraph p) e) (chainTruncProj p k) ^ 2 ≤
      4 * (p : ℝ) / (Real.pi ^ 2 * (k : ℝ)) := by
  have hrhs_nn : 0 ≤ 4 * (p : ℝ) / (Real.pi ^ 2 * (k : ℝ)) := by positivity
  by_cases hkp : p - 1 ≤ k
  · rw [projInvScalingFactor_chainTruncProj_eq_zero_of_le e hkp]; simp [hrhs_nn]
  · push Not at hkp
    rw [← Real.le_sqrt (projInvScalingFactor_nonneg _ _) hrhs_nn,
      projInvScalingFactor_le_iff (Real.sqrt_nonneg _)]; intro j
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hrhs_nn, chainTruncProj_def,
      norm_sq_sub_spectralProj_pinvCol _ (SimpleGraph.pathLaplacianBasis p) _ (heig_pathGraph e)]
    obtain ⟨u, v, huv, hadj, hj⟩ := exists_eq_sym2_adj (SimpleGraph.pathGraph p) e j
    let cotFn : ℕ → ℝ := fun t ↦ Real.cos (Real.pi * (t : ℝ) / (2 * (p : ℝ))) /
      Real.sin (Real.pi * (t : ℝ) / (2 * (p : ℝ)))
    have hterm_le : ∀ i ∈ (Finset.univ.filter fun i : Fin p ↦ i.val ≤ k)ᶜ,
        (SimpleGraph.pathLaplacianEigenvalue p i)⁻¹ ^ 2 *
          ((graphIncMatrix (SimpleGraph.pathGraph p) e).toEuclideanLin
            (SimpleGraph.pathLaplacianBasis p i) j) ^ 2 ≤
        (cotFn (i.val - 1) - cotFn i.val) / Real.pi := fun i hi ↦ by
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      rw [graphIncMatrix_toEuclideanLin_apply (SimpleGraph.pathGraph p) e _ huv hj]
      have hsin_ne : Real.sin (Real.pi * (i : ℝ) / (2 * (p : ℝ))) ≠ 0 := fun hs ↦
        (show SimpleGraph.pathLaplacianEigenvalue p i ≠ 0 by simp; omega)
          (by rw [SimpleGraph.pathLaplacianEigenvalue_def, hs]; ring)
      exact (mul_le_mul_of_nonneg_left (sq_sub_pathLaplacianBasis_le i u v hadj)
        (sq_nonneg _)).trans ((show (SimpleGraph.pathLaplacianEigenvalue p i)⁻¹ ^ 2 *
          ((2 / (p : ℝ)) * SimpleGraph.pathLaplacianEigenvalue p i) =
          1 / (2 * (p : ℝ) * Real.sin (Real.pi * (i : ℝ) / (2 * (p : ℝ))) ^ 2) by
            rw [SimpleGraph.pathLaplacianEigenvalue_def]; field_simp [hsin_ne]; ring).le.trans
          (inv_sin_sq_le_cot_sub (by omega) i.isLt))
    have htele : ∀ n : ℕ, k ≤ n →
        ∑ t ∈ Finset.Ico k n, (cotFn t - cotFn (t + 1)) = cotFn k - cotFn n :=
      Nat.le_induction (by simp) fun n hkn ih ↦ by rw [Finset.sum_Ico_succ_top hkn, ih]; ring
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hp1_pos : (0 : ℝ) < (p - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨hsin_p, hcos_p⟩ := sin_cos_pos_of_Ioo (Real.pi * ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ)))
      (by positivity) ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
        (by rw [Nat.cast_sub (by omega), Nat.cast_one]; nlinarith [Real.pi_pos]))
    have hjord : (k : ℝ) / (p : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (2 * (p : ℝ))) := by
      simpa [show 2 / Real.pi * (Real.pi * (k : ℝ) / (2 * (p : ℝ))) = (k : ℝ) / (p : ℝ) by
        field_simp [Real.pi_pos.ne']] using Real.mul_le_sin
        (show (0 : ℝ) ≤ Real.pi * (k : ℝ) / (2 * (p : ℝ)) by positivity)
        ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr
          (by nlinarith [Real.pi_pos, show (k : ℝ) ≤ p from Nat.cast_le.mpr (by omega)]))
    have hcot_k : cotFn k ≤ (p : ℝ) / (k : ℝ) := (div_le_div_of_nonneg_right (Real.cos_le_one _)
      (lt_of_lt_of_le (by positivity) hjord).le).trans
      ((one_div_le_one_div_of_le (by positivity) hjord).trans_eq (one_div_div _ _))
    refine ((Finset.sum_le_sum hterm_le).trans_eq ?_).trans
      ((div_le_div_of_nonneg_right (by linarith [div_nonneg hcos_p.le hsin_p.le] :
        cotFn k - cotFn (p - 1) ≤ (p : ℝ) / k) Real.pi_pos.le).trans ?_)
    · rw [← htele (p - 1) hkp.le, ← Finset.sum_div]; congr 1
      refine Finset.sum_bij (fun (i : Fin p) _ ↦ i.val - 1)
        (fun i hi ↦ by simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le, Finset.mem_Ico] at hi ⊢; have := i.isLt; exact ⟨by omega, by omega⟩)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, not_le] at hi₁ hi₂; exact Fin.ext (by omega))
        (fun t ht ↦ ⟨⟨t + 1, by rw [Finset.mem_Ico] at ht; omega⟩,
          by rw [Finset.mem_Ico] at ht; simp; omega, by simp⟩)
        fun i hi ↦ by simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le] at hi; rw [Nat.sub_add_cancel (by omega)]
    · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) p)
        (Nat.cast_nonneg (α := ℝ) k)) Real.pi_pos.le, Real.pi_le_four]

/-- Every vertex of `SimpleGraph.pathGraph p` has degree at most `2`. -/
theorem degree_pathGraph_le_two (p : ℕ) (v : Fin p) : (SimpleGraph.pathGraph p).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine (Finset.card_le_card (show (SimpleGraph.pathGraph p).neighborFinset v ⊆
      Finset.univ.filter (fun u : Fin p ↦ v.val + 1 = u.val ∨ u.val + 1 = v.val) from fun u hu ↦
        by simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] using hu)).trans
    ((Finset.card_le_card_of_injOn (fun u : Fin p ↦ if u.val < v.val then (0 : Fin 2) else 1)
      (fun _ _ ↦ Finset.mem_univ _) fun u₁ hu₁ u₂ hu₂ h ↦ ?_).trans (by simp))
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
  by_cases h1 : u₁.val < v.val <;> by_cases h2 : u₂.val < v.val <;> simp [h1, h2] at h <;>
    exact Fin.ext (by omega)
/-- The path graph `SimpleGraph.pathGraph p` has `p - 1` edges. -/
@[simp] theorem card_edgeFinset_pathGraph (p : ℕ) :
    #(SimpleGraph.pathGraph p).edgeFinset = p - 1 := by
  rw [← Finset.card_range (p - 1)]; symm
  refine Finset.card_bij (fun i hi ↦ s((⟨i, by rw [Finset.mem_range] at hi; omega⟩ : Fin p),
      ⟨i + 1, by rw [Finset.mem_range] at hi; omega⟩))
    (fun _ _ ↦ SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))
    (fun i₁ _ i₂ _ h ↦ by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · simpa using h1
      · have hv1 : i₁ = i₂ + 1 := by simpa using h1
        have hv2 : i₁ + 1 = i₂ := by simpa using h2
        omega) ?_
  intro z; induction z using Sym2.ind with | _ u v =>
  intro hz; have hu := u.isLt; have hv := v.isLt
  have hadj : (SimpleGraph.pathGraph p).Adj u v := SimpleGraph.mem_edgeFinset.mp hz
  rcases SimpleGraph.pathGraph_adj.mp hadj with huv | hvu
  · exact ⟨u.val, Finset.mem_range.mpr (by omega),
      by simp [show (⟨u.val + 1, _⟩ : Fin p) = v from Fin.ext huv]⟩
  · exact ⟨v.val, Finset.mem_range.mpr (by omega),
      by rw [show (⟨v.val + 1, _⟩ : Fin p) = u from Fin.ext hvu, Sym2.eq_swap]⟩
/-- For `1 ≤ p`, `kerDim = 1`, `maxDegree ≤ 2`, and `m = p - 1` on `SimpleGraph.pathGraph p`. -/
theorem kerDim_maxDegree_edgeCount_pathGraph {p m : ℕ} (hp : 1 ≤ p)
    (e : Fin m ≃ (SimpleGraph.pathGraph p).edgeFinset) :
    kerDim (graphIncMatrix (SimpleGraph.pathGraph p) e) = 1 ∧
      (SimpleGraph.pathGraph p).maxDegree ≤ 2 ∧ m = p - 1 :=
  ⟨kerDim_graphIncMatrix_eq_one_of_connected (SimpleGraph.connected_pathGraph.mpr (by omega)) e,
   SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 (degree_pathGraph_le_two p),
   by rw [← Fintype.card_fin m, Fintype.card_congr e, Fintype.card_coe, card_edgeFinset_pathGraph]⟩
end Papers.arxiv_2211_00292
