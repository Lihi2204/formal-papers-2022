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

public import Papers.arxiv_2211_00292.NonVacuity

/-!
# Joint Intended-Domain Non-Vacuity Witnesses for Grid, Star, Chain, and Elastic Net

Constructs explicit joint intended-domain non-vacuity witnesses on `canonicalGaussianDesignMeasure`
establishing that all hypotheses of the 2D grid, `r`-dimensional grid (`r = 3`), star graph, Chain
Theorem 2, and Elastic Net bounds hold jointly with strictly positive probability lower bounds.

## Source correspondence

- `arXiv:2211.00292v2`, Sections 2.1–2.3 (`theory.tex:5-238`, joint hypothesis satisfiability).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open Finset Matrix MeasureTheory ProbabilityTheory

private noncomputable def fin4ToGrid2x2 : Fin 4 ≃ (Fin 2 × Fin 2) :=
  (@finProdFinEquiv 2 2).symm

private noncomputable def gridGraphFin4 : SimpleGraph (Fin 4) :=
  (Combinatorics.Grid.rectGridGraph 2 2).comap fin4ToGrid2x2

private instance : DecidableRel gridGraphFin4.Adj := by
  unfold gridGraphFin4 SimpleGraph.comap; infer_instance

private noncomputable def gridGraphFin4Iso :
    gridGraphFin4 ≃g Combinatorics.Grid.rectGridGraph 2 2 where
  toEquiv := fin4ToGrid2x2
  map_rel_iff' := Iff.rfl

private lemma fin3ToFin2Equiv_exists : Nonempty (Fin 8 ≃ (Fin 3 → Fin 2)) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp [Fintype.card_fin]

private lemma edgeEquiv_of_iso_box {p r N m : ℕ} {G : SimpleGraph (Fin p)} [DecidableRel G.Adj]
    (φ : G ≃g SimpleGraph.boxPower r (SimpleGraph.pathGraph N))
    (hm : m = r * N ^ (r - 1) * (N - 1)) :
    Nonempty (Fin m ≃ G.edgeFinset) := by
  classical
  have h1 : #(SimpleGraph.boxPower r (SimpleGraph.pathGraph N)).edgeFinset = m := by
    rw [card_edgeFinset_boxPower_pathGraph, hm]
  have h2 : #G.edgeFinset = #(SimpleGraph.boxPower r (SimpleGraph.pathGraph N)).edgeFinset := by
    have h2m : 2 * #G.edgeFinset =
        2 * #(SimpleGraph.boxPower r (SimpleGraph.pathGraph N)).edgeFinset := by
      rw [← G.sum_degrees_eq_twice_card_edges,
        ← (SimpleGraph.boxPower r (SimpleGraph.pathGraph N)).sum_degrees_eq_twice_card_edges]
      refine Fintype.sum_equiv φ.toEquiv _ _ fun u ↦ ?_
      rw [← G.card_neighborSet_eq_degree,
        ← (SimpleGraph.boxPower r (SimpleGraph.pathGraph N)).card_neighborSet_eq_degree]
      exact Fintype.card_congr (φ.mapNeighborSet u)
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h2m
  exact ⟨(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h2, h1])).symm⟩

private lemma edgeEquiv_star4 :
    Nonempty (Fin 3 ≃ (SimpleGraph.starGraph (0 : Fin 4)).edgeFinset) := by
  have hcard_fin : Fintype.card {v : Fin 4 // v ≠ 0} = 3 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let e0 : Fin 3 ≃ {v : Fin 4 // v ≠ 0} := (Fintype.equivFinOfCardEq hcard_fin).symm
  let f : {v : Fin 4 // v ≠ 0} → (SimpleGraph.starGraph (0 : Fin 4)).edgeFinset :=
    fun v ↦ ⟨s(0, v.1), SimpleGraph.mem_edgeFinset.mpr
      (SimpleGraph.starGraph_center_adj v.2.symm)⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    have heq : (s(0, u.1) : Sym2 (Fin 4)) = s(0, v.1) := congrArg Subtype.val huv
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h0, _⟩
    · exact Subtype.ext h
    · exact False.elim (v.2 h0.symm)
  have hf_surj : Function.Surjective f := by
    rintro ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ a b =>
      have hadj : (SimpleGraph.starGraph (0 : Fin 4)).Adj a b :=
        SimpleGraph.mem_edgeFinset.mp hed
      have hne : a ≠ b := hadj.ne
      rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj with ⟨_, rfl | rfl⟩
      · exact ⟨⟨b, fun h ↦ hne h.symm⟩, Subtype.ext rfl⟩
      · exact ⟨⟨a, fun h ↦ hne h⟩, Subtype.ext Sym2.eq_swap⟩
  exact ⟨e0.trans (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)⟩

private lemma edgeEquiv_path4 :
    Nonempty (Fin 3 ≃ (SimpleGraph.pathGraph 4).edgeFinset) := by
  let f : Fin 3 → (SimpleGraph.pathGraph 4).edgeFinset := fun i ↦
    ⟨s(i.castSucc, i.succ), SimpleGraph.mem_edgeFinset.mpr (by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; left; simp)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have heq : (s(i.castSucc, i.succ) : Sym2 (Fin 4)) = s(j.castSucc, j.succ) :=
      congrArg Subtype.val hij
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · ext; simpa using congrArg Fin.val h1
    · exfalso
      have h1v := congrArg Fin.val h1
      have h2v := congrArg Fin.val h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1v h2v
      omega
  have hf_surj : Function.Surjective f := by
    rintro ⟨ed, hed⟩
    induction ed using Sym2.ind with
    | _ a b =>
      have hadj : (SimpleGraph.pathGraph 4).Adj a b := SimpleGraph.mem_edgeFinset.mp hed
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases hadj with hab | hba
      · refine ⟨⟨a.1, by omega⟩, Subtype.ext ?_⟩
        have ha : (⟨a.1, by omega⟩ : Fin 3).castSucc = a := Fin.ext rfl
        have hb : (⟨a.1, by omega⟩ : Fin 3).succ = b :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        change s((⟨a.1, _⟩ : Fin 3).castSucc, (⟨a.1, _⟩ : Fin 3).succ) = s(a, b)
        rw [ha, hb]
      · refine ⟨⟨b.1, by omega⟩, Subtype.ext ?_⟩
        have hb : (⟨b.1, by omega⟩ : Fin 3).castSucc = b := Fin.ext rfl
        have ha : (⟨b.1, by omega⟩ : Fin 3).succ = a :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        change s((⟨b.1, _⟩ : Fin 3).castSucc, (⟨b.1, _⟩ : Fin 3).succ) = s(a, b)
        rw [hb, ha, Sym2.eq_swap]
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩⟩

private lemma log_p_ge_one {p : ℕ} (hp : 4 ≤ p) : 1 ≤ Real.log (p : ℝ) := by
  have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hexp
  rw [one_div, Real.log_inv, Real.log_exp] at h2
  have h4 : Real.log (4 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hp)
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at h4
  push_cast at h4; linarith

private lemma reg_simple_grid_le {p m : ℕ} (hp4 : 4 ≤ p) (hp8 : p ≤ 8) (hm12 : m ≤ 12)
    {lam2 : ℝ} (hlam2 : 0 ≤ lam2) (Γ : Matrix (Fin m) (Fin p) ℝ) :
    let n : ℕ := 10 ^ 16
    let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) + lam2 • (Γᵀ * Γ))
    0 < μ ∧
      8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin p) (Fin p) ℝ) / μ) *
        ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
          24576 * ((m : ℝ) * (Real.log (p : ℝ)) ^ 2 / (n : ℝ))) ≤ (1 : ℝ) ^ 2 := by
  intro n μ
  have hp1 : 1 ≤ p := by omega
  have hmu_ge : (1 / 64 : ℝ) ≤ μ := unit_mu_ge hp1 hlam2
  have hmu_pos : 0 < μ := lt_of_lt_of_le (by positivity) hmu_ge
  refine ⟨hmu_pos, ?_⟩
  rw [gammaMax_one hp1]
  have hinv_mu : 1 / μ ≤ 64 :=
    (one_div_le_one_div_of_le (by norm_num) hmu_ge).trans_eq (by norm_num)
  have hlog : Real.log (p : ℝ) ≤ 8 :=
    (log_le_self_of_pos hp1).trans (by exact_mod_cast hp8)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
  have h1 : 8192 * ((1 : ℝ) ^ 2 * 1 / μ) * ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
      24576 * ((m : ℝ) * (Real.log (p : ℝ)) ^ 2 / (n : ℝ))) ≤
      8192 * 64 * (17 / (n : ℝ) + 24576 * ((m : ℝ) * 64 / (n : ℝ))) := by
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hlog_sq : Real.log (p : ℝ) ^ 2 ≤ 64 := by nlinarith
    have hmu_eq : (1 : ℝ) ^ 2 * 1 / μ = 1 / μ := by ring
    rw [hmu_eq]
    gcongr; norm_num
  refine h1.trans ?_
  have hm_r : (m : ℝ) ≤ 12 := by exact_mod_cast hm12
  calc 8192 * 64 * (17 / (n : ℝ) + 24576 * ((m : ℝ) * 64 / (n : ℝ)))
      ≤ 8192 * 64 * (17 / (n : ℝ) + 24576 * (12 * 64 / (n : ℝ))) := by gcongr
    _ ≤ 1 ^ 2 := by dsimp only [n]; norm_num

private lemma reg_rdim3_le {lam2 : ℝ} (hlam2 : 0 ≤ lam2)
    (Γ : Matrix (Fin 12) (Fin 8) ℝ) :
    let n : ℕ := 10 ^ 16
    let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) + lam2 • (Γᵀ * Γ))
    0 < μ ∧
      8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 8) (Fin 8) ℝ) / μ) *
        ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
          1024 * ((3 : ℝ) ^ 2 * 4 ^ (3 - 1)) *
            ((12 : ℝ) * Real.log (8 : ℝ) / (n : ℝ))) ≤ (1 : ℝ) ^ 2 := by
  intro n μ
  have hmu_ge : (1 / 64 : ℝ) ≤ μ := unit_mu_ge (p := 8) (by norm_num) hlam2
  have hmu_pos : 0 < μ := lt_of_lt_of_le (by positivity) hmu_ge
  refine ⟨hmu_pos, ?_⟩
  rw [gammaMax_one (by norm_num)]
  have hinv_mu : 1 / μ ≤ 64 :=
    (one_div_le_one_div_of_le (by norm_num) hmu_ge).trans_eq (by norm_num)
  have hlog : Real.log (8 : ℝ) ≤ 8 := by simpa using log_le_self_of_pos (p := 8) (by norm_num)
  have hlog_nn : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  calc 8192 * ((1 : ℝ) ^ 2 * 1 / μ) * ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
        1024 * ((3 : ℝ) ^ 2 * 4 ^ (3 - 1)) * ((12 : ℝ) * Real.log (8 : ℝ) / (n : ℝ)))
      ≤ 8192 * 64 * (17 / (n : ℝ) + 1024 * 144 * (12 * 8 / (n : ℝ))) := by
        have hpow : (3 : ℝ) ^ 2 * (4 : ℝ) ^ (3 - 1) = 144 := by norm_num
        have hmu_eq : (1 : ℝ) ^ 2 * 1 / μ = 1 / μ := by ring
        rw [hmu_eq, hpow]
        gcongr
        norm_num
    _ ≤ (1 : ℝ) ^ 2 := by dsimp only [n]; norm_num

/-- **Joint intended-domain non-vacuity for 2D grid, 3D (`r = 3`) grid, Star graph, Chain
Theorem 2, and Elastic Net:** for each graph family there exists an explicit non-trivial
`canonicalGaussianDesignMeasure` model satisfying ALL hypotheses of the corresponding oracle
theorem (`hModel`, `hlam1`, `hlam2_ub`, `hmu_pos`, `hReg`, `c = 1/64`) with strictly positive
probability lower bound. -/
theorem exists_joint_nonvacuity_grid_star_chain_en :
    (∃ (n m p : ℕ) (P : Measure (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)))
      (βStar : EuclideanSpace ℝ (Fin p)) (G : SimpleGraph (Fin p)) (_ : DecidableRel G.Adj)
      (_φ : G ≃g Combinatorics.Grid.rectGridGraph 2 2) (e : Fin m ≃ G.edgeFinset) (lam1 lam2 : ℝ),
      let Γ := graphIncMatrix G e
      let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) + lam2 • (Γᵀ * Γ))
      p = 4 ∧ m = 4 ∧
      IsGaussianDesignModel P Prod.fst Prod.snd (fun ω ↦ ω.1.toEuclideanLin βStar + ω.2) βStar
        (1 : Matrix (Fin p) (Fin p) ℝ) 1 ∧
      10 ≤ n ∧ Γ.toEuclideanLin βStar ≠ 0 ∧
      lam1 = 32 * 1 * invScalingFactor Γ * Real.sqrt (1 * Real.log (p : ℝ) / (n : ℝ)) ∧
      lam2 = lam1 / (8 * linftyNorm (Γ.toEuclideanLin βStar)) ∧
      8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1 ∧ 0 < μ ∧
      8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin p) (Fin p) ℝ) / μ) *
        ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
          24576 * ((m : ℝ) * (Real.log (p : ℝ)) ^ 2 / (n : ℝ))) ≤ (1 : ℝ) ^ 2 ∧
      0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) -
        Real.exp (-(4 : ℝ) ^ 2 / 2)) ∧
    (∃ (n : ℕ) (P : Measure (Matrix (Fin n) (Fin 8) ℝ × EuclideanSpace ℝ (Fin n)))
      (βStar : EuclideanSpace ℝ (Fin 8)) (G : SimpleGraph (Fin 8)) (_ : DecidableRel G.Adj)
      (_φ : G ≃g SimpleGraph.boxPower 3 (SimpleGraph.pathGraph 2))
      (e : Fin 12 ≃ G.edgeFinset) (lam1 lam2 : ℝ),
      let Γ := graphIncMatrix G e
      let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) + lam2 • (Γᵀ * Γ))
      IsGaussianDesignModel P Prod.fst Prod.snd (fun ω ↦ ω.1.toEuclideanLin βStar + ω.2) βStar
        (1 : Matrix (Fin 8) (Fin 8) ℝ) 1 ∧
      10 ≤ n ∧ Γ.toEuclideanLin βStar ≠ 0 ∧
      lam1 = 32 * 1 * invScalingFactor Γ * Real.sqrt (1 * Real.log (8 : ℝ) / (n : ℝ)) ∧
      lam2 = lam1 / (8 * linftyNorm (Γ.toEuclideanLin βStar)) ∧
      8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1 ∧ 0 < μ ∧
      8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 8) (Fin 8) ℝ) / μ) *
        ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
          1024 * ((3 : ℝ) ^ 2 * 4 ^ (3 - 1)) *
            ((12 : ℝ) * Real.log (8 : ℝ) / (n : ℝ))) ≤ (1 : ℝ) ^ 2 ∧
      0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (12 : ℝ) -
        Real.exp (-(4 : ℝ) ^ 2 / 2)) ∧
    (∃ (n : ℕ) (P : Measure (Matrix (Fin n) (Fin 4) ℝ × EuclideanSpace ℝ (Fin n)))
      (βStar : EuclideanSpace ℝ (Fin 4))
      (e : Fin 3 ≃ (SimpleGraph.starGraph (0 : Fin 4)).edgeFinset) (lam1 lam2 : ℝ),
      let Γ := graphIncMatrix (SimpleGraph.starGraph (0 : Fin 4)) e
      let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + lam2 • (Γᵀ * Γ))
      IsGaussianDesignModel P Prod.fst Prod.snd (fun ω ↦ ω.1.toEuclideanLin βStar + ω.2) βStar
        (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 ∧
      10 ≤ n ∧ Γ.toEuclideanLin βStar ≠ 0 ∧
      lam1 = 32 * 1 * invScalingFactor Γ * Real.sqrt (1 * Real.log (4 : ℝ) / (n : ℝ)) ∧
      lam2 = lam1 / (8 * linftyNorm (Γ.toEuclideanLin βStar)) ∧
      8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1 ∧ 0 < μ ∧
      8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) / μ) *
        ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
          1024 * ((3 : ℝ) ^ 2 * Real.log (4 : ℝ) / (n : ℝ))) ≤ (1 : ℝ) ^ 2 ∧
      0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (3 : ℝ) -
        Real.exp (-(4 : ℝ) ^ 2 / 2)) ∧
    (∃ (n : ℕ) (P : Measure (Matrix (Fin n) (Fin 4) ℝ × EuclideanSpace ℝ (Fin n)))
      (βStar : EuclideanSpace ℝ (Fin 4))
      (e : Fin 3 ≃ (SimpleGraph.pathGraph 4).edgeFinset),
      let Γ := graphIncMatrix (SimpleGraph.pathGraph 4) e
      let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
      let lam1 : ℝ := (64 / Real.pi) * 1 * Real.sqrt ((4 : ℝ) / ((Nat.max 1 (Nat.ceil
        (((4 : ℝ) * Real.log (4 : ℝ) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) ^ 2 * μ ^ 2 * (n : ℝ) /
          ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ))) ^ (1 / 3 : ℝ))) : ℕ) : ℝ)) *
        Real.sqrt (gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) * Real.log (4 : ℝ) / (n : ℝ))
      IsGaussianDesignModel P Prod.fst Prod.snd (fun ω ↦ ω.1.toEuclideanLin βStar + ω.2) βStar
        (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 ∧
      10 ≤ n ∧ Γ.toEuclideanLin βStar ≠ 0 ∧ 0 < μ ∧
      8 * (0 : ℝ) * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1 ∧
      8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) / μ) *
          ((2 + (4 : ℝ) ^ 2) / (n : ℝ)) +
        (8192 + 65536 / Real.pi) *
          ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) *
            EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
          (((4 : ℝ) * Real.log (4 : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) ≤ (1 : ℝ) ^ 2 ∧
      0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / ((4 - 1 : ℕ) : ℝ) -
        Real.exp (-(4 : ℝ) ^ 2 / 2)) ∧
    (∃ (n : ℕ) (P : Measure (Matrix (Fin n) (Fin 4) ℝ × EuclideanSpace ℝ (Fin n)))
      (βStar : EuclideanSpace ℝ (Fin 4)),
      let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
      IsGaussianDesignModel P Prod.fst Prod.snd (fun ω ↦ ω.1.toEuclideanLin βStar + ω.2) βStar
        (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 ∧
      10 ≤ n ∧ βStar ≠ 0 ∧ EuclideanSpace.l0Norm βStar ≤ 1 ∧ 0 < μ ∧
      8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) / μ) *
        ((4 : ℝ) ^ 2 / (n : ℝ) + 1024 * (1 : ℝ) * Real.log (4 : ℝ) / (n : ℝ)) ≤ (1 : ℝ) ^ 2 ∧
      0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (4 : ℝ) -
        Real.exp (-(4 : ℝ) ^ 2 / 2)) := by
  classical
  let n : ℕ := 10 ^ 16
  have hn10 : 10 ≤ n := by dsimp only [n]; norm_num
  have htail4 : 0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (4 : ℝ) -
      Real.exp (-(4 : ℝ) ^ 2 / 2) :=
    probReal_tail_pos_of_inv_le (by norm_num) le_rfl (thm1_const_ratio_lt (by dsimp [n]; norm_num))
  have htail12 : 0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (12 : ℝ) -
      Real.exp (-(4 : ℝ) ^ 2 / 2) := by linarith
  have htail3 : 0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (3 : ℝ) -
      Real.exp (-(4 : ℝ) ^ 2 / 2) := by
    have he := exp_neg_le_inv_add_one (show 0 ≤ (n : ℝ) * thm1Const2 by
      exact mul_nonneg (Nat.cast_nonneg _) thm1Const2_pos.le)
    rw [show -((n : ℝ) * thm1Const2) = -(n : ℝ) * thm1Const2 by ring] at he
    have h1 : thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) < 1 / 100 := by
      have hmul := mul_le_mul_of_nonneg_left he thm1Const1_pos.le
      rw [mul_one_div] at hmul
      refine hmul.trans_lt ?_
      have hc1 := thm1Const1_le_202
      have hc2 := one_div_64_le_thm1Const2
      have hden : (n : ℝ) * (1 / 64 : ℝ) + 1 ≤ (n : ℝ) * thm1Const2 + 1 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      have hnum : thm1Const1 < (1 / 100 : ℝ) * ((n : ℝ) * thm1Const2 + 1) := by
        dsimp only [n] at hden ⊢; linarith
      exact (div_lt_iff₀ (by have : 0 ≤ thm1Const2 := thm1Const2_pos.le; positivity)).mpr hnum
    have h3 : Real.exp (-(4 : ℝ) ^ 2 / 2) ≤ 1 / 9 := by
      have h9 := exp_neg_le_inv_add_one (show 0 ≤ (4 : ℝ) ^ 2 / 2 by positivity)
      rw [show -(4 : ℝ) ^ 2 / 2 = -((4 : ℝ) ^ 2 / 2) by ring]
      exact h9.trans (one_div_le_one_div_of_le (by norm_num) (by norm_num))
    linarith
  obtain ⟨ψ3⟩ := fin3ToFin2Equiv_exists
  let G3 : SimpleGraph (Fin 8) := (SimpleGraph.boxPower 3 (SimpleGraph.pathGraph 2)).comap ψ3
  let φ3 : G3 ≃g SimpleGraph.boxPower 3 (SimpleGraph.pathGraph 2) :=
    { toEquiv := ψ3, map_rel_iff' := Iff.rfl }
  obtain ⟨e2d⟩ := edgeEquiv_of_iso_box (gridGraphFin4Iso.trans (rectGridGraphIsoBoxPower 2))
    (show (4 : ℕ) = 2 * 2 ^ (2 - 1) * (2 - 1) by norm_num)
  obtain ⟨e3d⟩ := edgeEquiv_of_iso_box φ3
    (show (12 : ℕ) = 3 * 2 ^ (3 - 1) * (2 - 1) by norm_num)
  obtain ⟨estar⟩ := edgeEquiv_star4
  obtain ⟨echain⟩ := edgeEquiv_path4
  obtain ⟨β4, hβ4_fn⟩ := first_two_coord_jump_vec (p := 4) (by norm_num)
  obtain ⟨β8, hβ8_fn⟩ := first_two_coord_jump_vec (p := 8) (by norm_num)
  have iso_conn : ∀ {V₁ V₂ : Type} [Nonempty V₁] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
      (_φ : G₁ ≃g G₂), G₂.Connected → G₁.Connected := fun φ hG2 ↦
    ⟨fun u v ↦ by
      obtain ⟨w⟩ := hG2 (φ u) (φ v)
      exact ⟨(w.map φ.symm.toHom).copy (φ.left_inv u) (φ.left_inv v)⟩⟩
  have hconn2d : gridGraphFin4.Connected :=
    iso_conn (gridGraphFin4Iso.trans (rectGridGraphIsoBoxPower 2))
      (SimpleGraph.boxPower_connected ((SimpleGraph.connected_pathGraph).mpr (by norm_num)))
  have hconn3d : G3.Connected :=
    iso_conn φ3
      (SimpleGraph.boxPower_connected ((SimpleGraph.connected_pathGraph).mpr (by norm_num)))
  have hconnStar : (SimpleGraph.starGraph (0 : Fin 4)).Connected :=
    SimpleGraph.connected_starGraph 0
  have hconnChain : (SimpleGraph.pathGraph 4).Connected :=
    SimpleGraph.connected_pathGraph.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hΓβ_ne, _⟩ := hβ4_fn 4 e2d hconn2d
    let Γ := graphIncMatrix gridGraphFin4 e2d
    let lam1 := 32 * 1 * invScalingFactor Γ * Real.sqrt (1 * Real.log (4 : ℝ) / (n : ℝ))
    let lam2 := lam1 / (8 * linftyNorm (Γ.toEuclideanLin β4))
    have hinf_pos : 0 < linftyNorm (Γ.toEuclideanLin β4) :=
      lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm (mt linftyNorm_eq_zero_iff.mp hΓβ_ne))
    have hlam1_nn : 0 ≤ lam1 :=
      mul_nonneg (mul_nonneg (by norm_num) (invScalingFactor_nonneg Γ)) (Real.sqrt_nonneg _)
    have hlam2_nn : 0 ≤ lam2 := div_nonneg hlam1_nn (mul_nonneg (by norm_num) hinf_pos.le)
    have hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin β4) ≤ lam1 := by
      dsimp only [lam2]; rw [show 8 * (lam1 / (8 * linftyNorm (Γ.toEuclideanLin β4))) *
        linftyNorm (Γ.toEuclideanLin β4) = lam1 by field_simp [hinf_pos.ne']]
    obtain ⟨hmu_pos, hreg⟩ :=
      reg_simple_grid_le (by norm_num) (by norm_num) (by norm_num) hlam2_nn Γ
    exact ⟨n, 4, 4, canonicalGaussianDesignMeasure n 4 1 1, β4, gridGraphFin4,
      inferInstance, gridGraphFin4Iso, e2d, lam1, lam2, rfl, rfl,
      isGaussianDesignModel_canonical β4 Matrix.PosSemidef.one zero_le_one,
      hn10, hΓβ_ne, rfl, rfl, hlam2_ub, hmu_pos, hreg, htail4⟩
  · obtain ⟨hΓβ_ne, _⟩ := hβ8_fn 12 e3d hconn3d
    let Γ := graphIncMatrix G3 e3d
    let lam1 := 32 * 1 * invScalingFactor Γ * Real.sqrt (1 * Real.log (8 : ℝ) / (n : ℝ))
    let lam2 := lam1 / (8 * linftyNorm (Γ.toEuclideanLin β8))
    have hinf_pos : 0 < linftyNorm (Γ.toEuclideanLin β8) :=
      lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm (mt linftyNorm_eq_zero_iff.mp hΓβ_ne))
    have hlam1_nn : 0 ≤ lam1 :=
      mul_nonneg (mul_nonneg (by norm_num) (invScalingFactor_nonneg Γ)) (Real.sqrt_nonneg _)
    have hlam2_nn : 0 ≤ lam2 := div_nonneg hlam1_nn (mul_nonneg (by norm_num) hinf_pos.le)
    have hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin β8) ≤ lam1 := by
      dsimp only [lam2]; rw [show 8 * (lam1 / (8 * linftyNorm (Γ.toEuclideanLin β8))) *
        linftyNorm (Γ.toEuclideanLin β8) = lam1 by field_simp [hinf_pos.ne']]
    obtain ⟨hmu_pos, hreg⟩ := reg_rdim3_le hlam2_nn Γ
    exact ⟨n, canonicalGaussianDesignMeasure n 8 1 1, β8, G3, inferInstance, φ3, e3d, lam1, lam2,
      isGaussianDesignModel_canonical β8 Matrix.PosSemidef.one zero_le_one,
      hn10, hΓβ_ne, rfl, rfl, hlam2_ub, hmu_pos, hreg, htail12⟩
  · obtain ⟨hΓβ_ne, _⟩ := hβ4_fn 3 estar hconnStar
    let Γ := graphIncMatrix (SimpleGraph.starGraph (0 : Fin 4)) estar
    let lam1 := 32 * 1 * invScalingFactor Γ * Real.sqrt (1 * Real.log (4 : ℝ) / (n : ℝ))
    let lam2 := lam1 / (8 * linftyNorm (Γ.toEuclideanLin β4))
    have hinf_pos : 0 < linftyNorm (Γ.toEuclideanLin β4) :=
      lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm (mt linftyNorm_eq_zero_iff.mp hΓβ_ne))
    have hlam1_nn : 0 ≤ lam1 :=
      mul_nonneg (mul_nonneg (by norm_num) (invScalingFactor_nonneg Γ)) (Real.sqrt_nonneg _)
    have hlam2_nn : 0 ≤ lam2 := div_nonneg hlam1_nn (mul_nonneg (by norm_num) hinf_pos.le)
    have hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin β4) ≤ lam1 := by
      dsimp only [lam2]; rw [show 8 * (lam1 / (8 * linftyNorm (Γ.toEuclideanLin β4))) *
        linftyNorm (Γ.toEuclideanLin β4) = lam1 by field_simp [hinf_pos.ne']]
    obtain ⟨hmu_pos, hreg⟩ :=
      reg_simple_grid_le (by norm_num) (by norm_num) (by norm_num) hlam2_nn Γ
    have hreg_star : 8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) /
        gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + lam2 • (Γᵀ * Γ))) *
        ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
          1024 * ((3 : ℝ) ^ 2 * Real.log (4 : ℝ) / (n : ℝ))) ≤ (1 : ℝ) ^ 2 := by
      refine le_trans ?_ hreg
      have hlog1 : 1 ≤ Real.log (4 : ℝ) := log_p_ge_one (by norm_num)
      have hlog_sq : Real.log (4 : ℝ) ≤ Real.log (4 : ℝ) ^ 2 := by nlinarith
      have hterm : 1024 * ((3 : ℝ) ^ 2 * Real.log (4 : ℝ) / (n : ℝ)) ≤
          24576 * ((3 : ℝ) * Real.log (4 : ℝ) ^ 2 / (n : ℝ)) := by
        calc 1024 * ((3 : ℝ) ^ 2 * Real.log (4 : ℝ) / (n : ℝ))
            = 9216 * (Real.log (4 : ℝ) / (n : ℝ)) := by ring
          _ ≤ 73728 * (Real.log (4 : ℝ) ^ 2 / (n : ℝ)) := by gcongr; norm_num
          _ = 24576 * ((3 : ℝ) * Real.log (4 : ℝ) ^ 2 / (n : ℝ)) := by ring
      have hgm_nn : 0 ≤ gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) :=
        gammaMax_nonneg_of_posSemidef Matrix.PosSemidef.one
      have hfac_nn : 0 ≤ 8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) /
          gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + lam2 • (Γᵀ * Γ))) :=
        mul_nonneg (by norm_num) (div_nonneg (mul_nonneg (by positivity) hgm_nn) hmu_pos.le)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hterm) hfac_nn
    exact ⟨n, canonicalGaussianDesignMeasure n 4 1 1, β4, estar, lam1, lam2,
      isGaussianDesignModel_canonical β4 Matrix.PosSemidef.one zero_le_one,
      hn10, hΓβ_ne, rfl, rfl, hlam2_ub, hmu_pos, hreg_star, htail3⟩
  · obtain ⟨hΓβ_ne, hlinf_eq⟩ := hβ4_fn 3 echain hconnChain
    let Γ := graphIncMatrix (SimpleGraph.pathGraph 4) echain
    have hlinf_le : linftyNorm (Γ.toEuclideanLin β4) ≤ 1 := hlinf_eq.le
    let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    have hmu_ge : (1 / 64 : ℝ) ≤ μ := by
      have h0 := unit_mu_ge (p := 4) (by norm_num) (Γ := Γ) (lam2 := 0) le_rfl
      simpa only [zero_smul, add_zero] using h0
    have hmu_pos : 0 < μ := lt_of_lt_of_le (by positivity) hmu_ge
    have hg4 : gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := gammaMax_one (by norm_num)
    have hlam1_nn : 0 ≤ (64 / Real.pi) * 1 * Real.sqrt ((4 : ℝ) / ((Nat.max 1 (Nat.ceil
        (((4 : ℝ) * Real.log (4 : ℝ) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin β4) ^ 2 * μ ^ 2 * (n : ℝ) /
          ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ))) ^ (1 / 3 : ℝ))) : ℕ) : ℝ)) *
        Real.sqrt (gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) * Real.log (4 : ℝ) / (n : ℝ)) := by
      have hgm := gammaMax_nonneg_of_posSemidef (Matrix.PosSemidef.one (n := Fin 4))
      positivity
    have hL_le : EuclideanSpace.l1Norm (Γ.toEuclideanLin β4) ≤ 3 := by
      rw [EuclideanSpace.l1Norm_def]
      calc ∑ r : Fin 3, |Γ.toEuclideanLin β4 r|
          ≤ ∑ _r : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦
            (abs_apply_le_linftyNorm (Γ.toEuclideanLin β4) r).trans hlinf_le
        _ = 3 := by simp
    have hlog4_le : Real.log (4 : ℝ) ≤ 4 := by simpa using log_le_self_of_pos (p := 4) (by norm_num)
    have hinv_mu13 : 1 / μ ^ (1 / 3 : ℝ) ≤ 4 := by
      have h1 : (1 / 64 : ℝ) ^ (1 / 3 : ℝ) ≤ μ ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hmu_ge (by norm_num)
      have h64 : (1 / 64 : ℝ) ^ (1 / 3 : ℝ) = (1 / 4 : ℝ) := by
        rw [show (1 / 64 : ℝ) = (1 / 4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      rw [h64] at h1
      exact (one_div_le_one_div_of_le (by norm_num) h1).trans_eq (by norm_num)
    have ht1 : 8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) / μ) *
        ((2 + (4 : ℝ) ^ 2) / (n : ℝ)) ≤ 1 / 2 := by
      rw [hg4]
      have hinv_mu : 1 / μ ≤ 64 :=
        (one_div_le_one_div_of_le (by norm_num) hmu_ge).trans_eq (by norm_num)
      calc 8192 * ((1 : ℝ) ^ 2 * 1 / μ) * ((2 + (4 : ℝ) ^ 2) / (n : ℝ))
          ≤ 8192 * 64 * (18 / (n : ℝ)) := by
            have hmu_eq : (1 : ℝ) ^ 2 * 1 / μ = 1 / μ := by ring
            rw [hmu_eq]; gcongr; norm_num
        _ ≤ 1 / 2 := by dsimp only [n]; norm_num
    have ht2 : (8192 + 65536 / Real.pi) *
        ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin β4)) ^ (2 / 3 : ℝ) / μ ^ (1 / 3 : ℝ) *
        (((4 : ℝ) * Real.log (4 : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ)) ≤ 1 / 2 := by
      rw [hg4]
      have hpi : (8192 + 65536 / Real.pi) ≤ 8192 + 65536 := by
        have := Real.two_le_pi
        have h1 : 65536 / Real.pi ≤ 65536 / 1 := div_le_div_of_nonneg_left (by norm_num)
          (by norm_num) (by linarith)
        linarith
      have hL_nn : 0 ≤ EuclideanSpace.l1Norm (Γ.toEuclideanLin β4) :=
        EuclideanSpace.l1Norm_nonneg _
      have hL23 : ((1 : ℝ) ^ 2 * 1 *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin β4)) ^ (2 / 3 : ℝ) ≤ 4 := by
        have hle8 : (1 : ℝ) ^ 2 * 1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β4) ≤ 8 := by
          linarith
        refine (Real.rpow_le_rpow (by positivity) hle8 (by norm_num)).trans_eq ?_
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      have hlog4_nn : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
      have hpl13 : ((4 : ℝ) * Real.log (4 : ℝ)) ^ (1 / 3 : ℝ) ≤ 3 := by
        have hle27 : (4 : ℝ) * Real.log (4 : ℝ) ≤ 27 := by linarith
        refine (Real.rpow_le_rpow (by positivity) hle27 (by norm_num)).trans_eq ?_
        rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      have hn23 : (10 : ℝ) ^ 10 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
        have h10 : (10 : ℝ) ^ (15 : ℕ) ≤ (n : ℝ) := by dsimp only [n]; norm_num
        have hpow : (10 : ℝ) ^ 10 = ((10 : ℝ) ^ (15 : ℕ)) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast ((10 : ℝ)) 15, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [hpow]
        exact Real.rpow_le_rpow (by positivity) h10 (by norm_num)
      have hbase_nn : 0 ≤ ((1 : ℝ) ^ 2 * 1 *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin β4)) ^ (2 / 3 : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      calc (8192 + 65536 / Real.pi) *
            ((1 : ℝ) ^ 2 * 1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β4)) ^ (2 / 3 : ℝ) /
              μ ^ (1 / 3 : ℝ) *
            (((4 : ℝ) * Real.log (4 : ℝ)) ^ (1 / 3 : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ))
          = (8192 + 65536 / Real.pi) *
              ((1 : ℝ) ^ 2 * 1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β4)) ^ (2 / 3 : ℝ) *
              (1 / μ ^ (1 / 3 : ℝ)) * (((4 : ℝ) * Real.log (4 : ℝ)) ^ (1 / 3 : ℝ) /
              (n : ℝ) ^ (2 / 3 : ℝ)) := by ring
        _ ≤ (8192 + 65536) * 4 * 4 * (3 / (10 ^ 10 : ℝ)) := by gcongr
        _ ≤ 1 / 2 := by norm_num
    refine ⟨n, canonicalGaussianDesignMeasure n 4 1 1, β4, echain,
      isGaussianDesignModel_canonical β4 Matrix.PosSemidef.one zero_le_one, hn10, hΓβ_ne, hmu_pos,
      ?_, by linarith, by simpa using htail3⟩
    simpa only [zero_mul, mul_zero] using hlam1_nn
  · let βStar : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 fun i : Fin 4 ↦ if i = 0 then (1 : ℝ) else 0
    have hβ_ne : βStar ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h0
      simp [βStar] at this
    have hl0 : EuclideanSpace.l0Norm βStar ≤ 1 := by
      let S : Finset (Fin 4) := Finset.univ.filter fun j ↦ βStar j ≠ 0
      have hsub : S ⊆ {0} := by
        intro i hi
        have hne0 : βStar i ≠ 0 := (Finset.mem_filter.mp hi).2
        by_contra hne
        exact hne0 (by simp [βStar, Finset.mem_singleton.not.mp hne])
      rw [EuclideanSpace.l0Norm_def]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))
    have hmu_ge : (1 / 64 : ℝ) ≤ μ := by
      have h0 := unit_mu_ge (p := 4) (by norm_num) (Γ := (1 : Matrix (Fin 4) (Fin 4) ℝ))
        (lam2 := 0) le_rfl
      simpa only [zero_smul, add_zero] using h0
    have hmu_pos : 0 < μ := lt_of_lt_of_le (by positivity) hmu_ge
    have hg4 : gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := gammaMax_one (by norm_num)
    have hinv_mu : 1 / μ ≤ 64 :=
      (one_div_le_one_div_of_le (by norm_num) hmu_ge).trans_eq (by norm_num)
    have hlog4_le : Real.log (4 : ℝ) ≤ 4 := by simpa using log_le_self_of_pos (p := 4) (by norm_num)
    have hreg : 8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) / μ) *
        ((4 : ℝ) ^ 2 / (n : ℝ) + 1024 * (1 : ℝ) * Real.log (4 : ℝ) / (n : ℝ)) ≤ (1 : ℝ) ^ 2 := by
      rw [hg4]
      calc 8192 * ((1 : ℝ) ^ 2 * 1 / μ) * ((4 : ℝ) ^ 2 / (n : ℝ) +
            1024 * (1 : ℝ) * Real.log (4 : ℝ) / (n : ℝ))
          ≤ 8192 * 64 * (16 / (n : ℝ) + 1024 * 1 * 4 / (n : ℝ)) := by
            have hmu_eq : (1 : ℝ) ^ 2 * 1 / μ = 1 / μ := by ring
            rw [hmu_eq]; gcongr; norm_num
        _ ≤ 1 ^ 2 := by dsimp only [n]; norm_num
    exact ⟨n, canonicalGaussianDesignMeasure n 4 1 1, βStar,
      isGaussianDesignModel_canonical βStar Matrix.PosSemidef.one zero_le_one,
      hn10, hβ_ne, hl0, hmu_pos, hreg, htail4⟩

end Papers.arxiv_2211_00292
end
