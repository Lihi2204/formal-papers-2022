module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiziana Calamoneri, Angelo Monti, Fabrizio
   Petroni, "All Graphs with at most 8 nodes are 2-interval-PCGs", arXiv:2202.13844 (v4),
   https://arxiv.org/abs/2202.13844, DOI: https://doi.org/10.46298/fi.12237. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13844.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer Edge Weights and Interval Endpoints for Multi-Interval PCGs

This module formalizes Lemma 2 (, `13664-ARX.tex:235-238`) of `arXiv:2202.13844v4`
under standard Lean axioms, proving by rational perturbation and common-denominator scaling that any
$k$-interval-PCG representation on a finite tree `(T, w)` admits non-negative natural-number and
integer edge weights and interval endpoints on the **exact same witness tree structure `T` and leaf
bijection `σ`**.

## Main declarations

- `Papers.arxiv_2202_13844.walkWeight_const_mul`,
  `Papers.arxiv_2202_13844.treeDist_const_mul`,
  `Papers.arxiv_2202_13844.IsMultiIntervalPCGOf.const_mul`
- `Papers.arxiv_2202_13844.exists_nat_weights_of_isMultiIntervalPCGOf`
- `Papers.arxiv_2202_13844.exists_int_weights_of_isMultiIntervalPCGOf`
- `Papers.arxiv_2202_13844.le_int_sameTree`
- `Papers.arxiv_2202_13844.le_int` (Lemma 2, , `13664-ARX.tex:235-238`)
-/

public section

namespace Papers.arxiv_2202_13844

open SimpleGraph

section IntegerWeights

variable {V W : Type*} {T : SimpleGraph W}

/-- Scaling every edge weight by a constant `c : ℝ` scales the weight of every walk by `c`. -/
theorem walkWeight_const_mul (c : ℝ) (w : Sym2 W → ℝ) {u v : W} (p : T.Walk u v) :
    walkWeight (fun e ↦ c * w e) p = c * walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkWeight_cons, walkWeight_cons, ih]
    ring

/-- Scaling every edge weight by a constant `c : ℝ` scales every tree distance by `c`. -/
theorem treeDist_const_mul (hT : T.IsTree) (c : ℝ) (w : Sym2 W → ℝ) (u v : W) :
    treeDist hT (fun e ↦ c * w e) u v = c * treeDist hT w u v := by
  rw [treeDist_def, treeDist_def, walkWeight_const_mul]

/-- Scaling all edge weights and interval endpoints by a positive real constant `c > 0` preserves
`IsMultiIntervalPCGOf`. -/
theorem IsMultiIntervalPCGOf.const_mul {k : ℕ} {G : SimpleGraph V}
    {hT : T.IsTree} {w : Sym2 W → ℝ} {a b : Fin k → ℝ} {σ : V ≃ T.leafSet}
    (h : IsMultiIntervalPCGOf k G hT w a b σ) {c : ℝ} (hc : 0 < c) :
    IsMultiIntervalPCGOf k G hT (fun e ↦ c * w e) (fun i ↦ c * a i) (fun i ↦ c * b i) σ := by
  rw [isMultiIntervalPCGOf_iff] at h ⊢
  rcases h with ⟨hnt, hw, hab, hdisj, hadj⟩
  refine ⟨hnt, fun e ↦ mul_nonneg hc.le (hw e), fun i ↦ ⟨mul_nonneg hc.le (hab i).1,
    mul_le_mul_of_nonneg_left (hab i).2 hc.le⟩, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_iff]
    rintro x ⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩
    have hdisj' := Set.disjoint_iff.mp (hdisj hij)
    apply hdisj' (a := x / c)
    refine ⟨⟨(le_div_iff₀' hc).mpr ha₁, (div_le_iff₀' hc).mpr hb₁⟩,
      ⟨(le_div_iff₀' hc).mpr ha₂, (div_le_iff₀' hc).mpr hb₂⟩⟩
  · intro u v huv
    rw [hadj huv]
    refine exists_congr fun i ↦ ?_
    simp only [Set.mem_Icc, treeDist_const_mul, mul_le_mul_iff_right₀ hc]

private lemma list_sum_map_le {α : Type*} (L : List α) (f g : α → ℝ)
    (hfg : ∀ x, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg x) ih

private lemma list_sum_map_le_add_length_mul {α : Type*} (L : List α) (f g : α → ℝ) (ε : ℝ)
    (hfg : ∀ x, g x ≤ f x + ε) :
    (L.map g).sum ≤ (L.map f).sum + (L.length : ℝ) * ε := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hx := hfg x
    linarith

private lemma lt_or_lt_of_disjoint_Icc {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂)) :
    b₁ < a₂ ∨ b₂ < a₁ := by
  by_contra! h
  rcases h with ⟨h12, h21⟩
  have hmem : max a₁ a₂ ∈ Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂ :=
    ⟨⟨le_max_left _ _, max_le h₁ h12⟩, ⟨le_max_right _ _, max_le h21 h₂⟩⟩
  exact Set.disjoint_iff.mp hdisj hmem

private theorem exists_rat_weights_of_isMultiIntervalPCGOf [Finite W] {k : ℕ}
    {G : SimpleGraph V} {hT : T.IsTree} {w : Sym2 W → ℝ} {a b : Fin k → ℝ}
    {σ : V ≃ T.leafSet} (h : IsMultiIntervalPCGOf k G hT w a b σ) :
    ∃ (q : Sym2 W → ℚ) (qa qb : Fin k → ℚ),
      (∀ e : Sym2 W, 0 ≤ q e) ∧
      (∀ i : Fin k, 0 ≤ qa i ∧ qa i ≤ qb i) ∧
      IsMultiIntervalPCGOf k G hT (fun e ↦ (q e : ℝ))
        (fun i ↦ (qa i : ℝ)) (fun i ↦ (qb i : ℝ)) σ := by
  classical
  cases nonempty_fintype W
  rw [isMultiIntervalPCGOf_iff] at h
  rcases h with ⟨hnt, hw, hab, hdisj, hadj⟩
  let d : W → W → ℝ := treeDist hT w
  let S₁ : Finset ℝ :=
    (Finset.univ.filter (fun p : Fin k × Fin k ↦ b p.1 < a p.2)).image
      (fun p ↦ a p.2 - b p.1)
  let S₂ : Finset ℝ :=
    (Finset.univ.filter (fun p : (W × W) × Fin k ↦ d p.1.1 p.1.2 < a p.2)).image
      (fun p ↦ a p.2 - d p.1.1 p.1.2)
  let S₃ : Finset ℝ :=
    (Finset.univ.filter (fun p : (W × W) × Fin k ↦ b p.2 < d p.1.1 p.1.2)).image
      (fun p ↦ d p.1.1 p.1.2 - b p.2)
  let gaps : Finset ℝ := insert 1 (S₁ ∪ S₂ ∪ S₃)
  have hgaps_ne : gaps.Nonempty := Finset.insert_nonempty 1 _
  let δ : ℝ := gaps.min' hgaps_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro g hg
    simp only [gaps, S₁, S₂, S₃, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rcases hg with rfl | ((⟨⟨i, j⟩, hij, rfl⟩ | ⟨⟨⟨x, y⟩, i⟩, hxy, rfl⟩) | ⟨⟨⟨x, y⟩, i⟩, hxy, rfl⟩)
    · norm_num
    · linarith
    · linarith
    · linarith
  have hδ_ab : ∀ i j : Fin k, b i < a j → δ ≤ a j - b i := by
    intro i j hij
    apply Finset.min'_le
    simp only [gaps, S₁, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl (Or.inl ⟨(i, j), hij, rfl⟩))
  have hδ_da : ∀ (x y : W) (i : Fin k), d x y < a i → δ ≤ a i - d x y := by
    intro x y i hxy
    apply Finset.min'_le
    simp only [gaps, S₂, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl (Or.inr ⟨((x, y), i), hxy, rfl⟩))
  have hδ_bd : ∀ (x y : W) (i : Fin k), b i < d x y → δ ≤ d x y - b i := by
    intro x y i hxy
    apply Finset.min'_le
    simp only [gaps, S₃, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨((x, y), i), hxy, rfl⟩)
  let M : ℕ := Fintype.card (Sym2 W) + 1
  have hM_pos : 0 < (M : ℝ) := by exact_mod_cast Nat.succ_pos _
  let ε : ℝ := δ / (4 * (M : ℝ))
  have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos (by norm_num) hM_pos)
  have hq_ex : ∀ e : Sym2 W, ∃ qe : ℚ, w e < (qe : ℝ) ∧ (qe : ℝ) < w e + ε :=
    fun e ↦ exists_rat_btwn (lt_add_of_pos_right (w e) hε_pos)
  choose q hq_gt hq_lt using hq_ex
  have hq_nonneg : ∀ e : Sym2 W, 0 ≤ q e := fun e ↦ by
    exact_mod_cast (hw e).trans (hq_gt e).le
  have hqa_ex : ∀ i : Fin k,
      ∃ qai : ℚ, 0 ≤ qai ∧ a i - δ / 4 < (qai : ℝ) ∧ (qai : ℝ) ≤ a i := by
    intro i
    by_cases hai : a i = 0
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · simp only [hai, Rat.cast_zero]
        linarith
      · simp [hai]
    · have hai_pos : 0 < a i := lt_of_le_of_ne (hab i).1 (Ne.symm hai)
      have hmax_lt : max 0 (a i - δ / 4) < a i := max_lt hai_pos (by linarith)
      rcases exists_rat_btwn hmax_lt with ⟨qai, hqai_gt, hqai_lt⟩
      have hqai_nonneg : 0 ≤ qai := by
        exact_mod_cast (le_max_left 0 (a i - δ / 4)).trans hqai_gt.le
      refine ⟨qai, hqai_nonneg, (le_max_right 0 (a i - δ / 4)).trans_lt hqai_gt, hqai_lt.le⟩
  choose qa hqa_nonneg hqa_gt hqa_le using hqa_ex
  have hqb_ex : ∀ i : Fin k, ∃ qbi : ℚ, b i + δ / 4 < (qbi : ℝ) ∧ (qbi : ℝ) < b i + δ / 2 :=
    fun i ↦ exists_rat_btwn (by linarith)
  choose qb hqb_gt hqb_lt using hqb_ex
  have hqab : ∀ i : Fin k, 0 ≤ qa i ∧ qa i ≤ qb i := fun i ↦ by
    refine ⟨hqa_nonneg i, ?_⟩
    have hle : (qa i : ℝ) ≤ (qb i : ℝ) := by
      have := hqa_le i
      have := (hab i).2
      have := hqb_gt i
      linarith
    exact_mod_cast hle
  have hdist_bounds : ∀ x y : W,
      d x y ≤ treeDist hT (fun e ↦ (q e : ℝ)) x y ∧
      treeDist hT (fun e ↦ (q e : ℝ)) x y < d x y + δ / 4 := by
    intro x y
    let p := hT.uniquePath x y
    have hlow : d x y ≤ treeDist hT (fun e ↦ (q e : ℝ)) x y := by
      dsimp [d]
      rw [treeDist_def, treeDist_def, walkWeight_def, walkWeight_def]
      exact list_sum_map_le p.edges w (fun e ↦ (q e : ℝ)) (fun e ↦ (hq_gt e).le)
    have hup₁ : treeDist hT (fun e ↦ (q e : ℝ)) x y ≤
        d x y + (p.edges.length : ℝ) * ε := by
      dsimp [d]
      rw [treeDist_def, treeDist_def, walkWeight_def, walkWeight_def]
      exact list_sum_map_le_add_length_mul p.edges w (fun e ↦ (q e : ℝ)) ε (fun e ↦ (hq_lt e).le)
    have hnodup : p.edges.Nodup := (hT.uniquePath_isPath x y).isTrail.edges_nodup
    have hlen_lt : p.edges.length < M :=
      Nat.lt_succ_of_le (List.Nodup.length_le_card hnodup)
    have hlen_cast : (p.edges.length : ℝ) < (M : ℝ) := by exact_mod_cast hlen_lt
    have hmul_lt : (p.edges.length : ℝ) * ε < (M : ℝ) * ε :=
      mul_lt_mul_of_pos_right hlen_cast hε_pos
    have hMε : (M : ℝ) * ε = δ / 4 := by
      dsimp [ε]
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      field_simp
    exact ⟨hlow, by linarith⟩
  refine ⟨q, qa, qb, hq_nonneg, hqab, ?_⟩
  rw [isMultiIntervalPCGOf_iff]
  refine ⟨hnt,
    fun e ↦ by exact_mod_cast hq_nonneg e,
    fun i ↦ ⟨by exact_mod_cast (hqab i).1, by exact_mod_cast (hqab i).2⟩, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hxa, hxb⟩, ⟨hya, hyb⟩⟩
    rcases lt_or_lt_of_disjoint_Icc (hab i).2 (hab j).2 (hdisj hij) with hlt | hlt
    · have hgap := hδ_ab i j hlt
      have := hqb_lt i
      have := hqa_gt j
      linarith
    · have hgap := hδ_ab j i hlt
      have := hqb_lt j
      have := hqa_gt i
      linarith
  · intro u v huv
    rw [hadj huv]
    refine exists_congr fun i ↦ ?_
    simp only [Set.mem_Icc]
    have ⟨hd_le, hd_lt⟩ := hdist_bounds (σ u).1 (σ v).1
    constructor
    · rintro ⟨ha, hb⟩
      have := hqa_le i
      have := hqb_gt i
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hqa_d, hqb_d⟩
      constructor
      · by_contra! hlt
        have hgap := hδ_da (σ u).1 (σ v).1 i hlt
        have := hqa_gt i
        linarith
      · by_contra! hlt
        have hgap := hδ_bd (σ u).1 (σ v).1 i hlt
        have := hqb_lt i
        linarith

private def scaleRatNat (D : ℕ) (r : ℚ) : ℕ :=
  r.num.toNat * (D / r.den)

private lemma cast_scaleRatNat {D : ℕ} {r : ℚ} (hr : 0 ≤ r) (hdiv : r.den ∣ D) :
    ((scaleRatNat D r : ℕ) : ℝ) = (D : ℝ) * (r : ℝ) := by
  dsimp [scaleRatNat]
  have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have hnum : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
    have h1 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg hnum_nonneg
    exact_mod_cast h1
  have hD : ((D / r.den : ℕ) : ℝ) * (r.den : ℝ) = (D : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hdiv
  have hden_ne : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  rw [Nat.cast_mul, hnum, Rat.cast_def, ← hD]
  field_simp

/-- **Lemma 2 (natural-number weights on a fixed witness tree, `13664-ARX.tex:235-238`)**:
If `G` is represented as a $k$-interval-PCG on a finite tree `T` with leaf bijection `σ`, then
there exist natural-number edge weights `w_nat : Sym2 W → ℕ` and natural-number interval endpoints
`a_nat b_nat : Fin k → ℕ` on the **exact same tree `T` and exact same leaf bijection `σ`**
witnessing `IsMultiIntervalPCGOf`. -/
theorem exists_nat_weights_of_isMultiIntervalPCGOf [Finite W] {k : ℕ}
    {G : SimpleGraph V} {hT : T.IsTree} {w : Sym2 W → ℝ} {a b : Fin k → ℝ}
    {σ : V ≃ T.leafSet} (h : IsMultiIntervalPCGOf k G hT w a b σ) :
    ∃ (w_nat : Sym2 W → ℕ) (a_nat b_nat : Fin k → ℕ),
      (∀ i : Fin k, a_nat i ≤ b_nat i) ∧
      IsMultiIntervalPCGOf k G hT (fun e ↦ (w_nat e : ℝ))
        (fun i ↦ (a_nat i : ℝ)) (fun i ↦ (b_nat i : ℝ)) σ := by
  classical
  cases nonempty_fintype W
  rcases exists_rat_weights_of_isMultiIntervalPCGOf h with ⟨q, qa, qb, hq, hqab, hrat⟩
  let D₁ : ℕ := ∏ e : Sym2 W, (q e).den
  let D₂ : ℕ := ∏ i : Fin k, (qa i).den
  let D₃ : ℕ := ∏ i : Fin k, (qb i).den
  let D : ℕ := D₁ * D₂ * D₃
  have hD₁_pos : 0 < D₁ := Finset.prod_pos fun e _ ↦ (q e).pos
  have hD₂_pos : 0 < D₂ := Finset.prod_pos fun i _ ↦ (qa i).pos
  have hD₃_pos : 0 < D₃ := Finset.prod_pos fun i _ ↦ (qb i).pos
  have hD_pos : 0 < (D : ℝ) := by
    exact_mod_cast mul_pos (mul_pos hD₁_pos hD₂_pos) hD₃_pos
  have hdvd_q : ∀ e : Sym2 W, (q e).den ∣ D := fun e ↦
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _) _
  have hdvd_qa : ∀ i : Fin k, (qa i).den ∣ D := fun i ↦
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _) _
  have hdvd_qb : ∀ i : Fin k, (qb i).den ∣ D := fun i ↦
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  let w_nat : Sym2 W → ℕ := fun e ↦ scaleRatNat D (q e)
  let a_nat : Fin k → ℕ := fun i ↦ scaleRatNat D (qa i)
  let b_nat : Fin k → ℕ := fun i ↦ scaleRatNat D (qb i)
  have hscaled := hrat.const_mul hD_pos
  have hw_eq : (fun e ↦ (w_nat e : ℝ)) = (fun e ↦ (D : ℝ) * (q e : ℝ)) := by
    funext e
    exact cast_scaleRatNat (hq e) (hdvd_q e)
  have ha_eq : (fun i ↦ (a_nat i : ℝ)) = (fun i ↦ (D : ℝ) * (qa i : ℝ)) := by
    funext i
    exact cast_scaleRatNat (hqab i).1 (hdvd_qa i)
  have hb_eq : (fun i ↦ (b_nat i : ℝ)) = (fun i ↦ (D : ℝ) * (qb i : ℝ)) := by
    funext i
    exact cast_scaleRatNat ((hqab i).1.trans (hqab i).2) (hdvd_qb i)
  rw [← hw_eq, ← ha_eq, ← hb_eq] at hscaled
  have hab_nat : ∀ i : Fin k, a_nat i ≤ b_nat i := fun i ↦ by
    have hle : (a_nat i : ℝ) ≤ (b_nat i : ℝ) :=
      ((isMultiIntervalPCGOf_iff.mp hscaled).2.2.1 i).2
    exact_mod_cast hle
  exact ⟨w_nat, a_nat, b_nat, hab_nat, hscaled⟩

/-- **Lemma 2 (integer weights on a fixed witness tree, `13664-ARX.tex:235-238`)**:
If `G` is represented as a $k$-interval-PCG on a finite tree `T` with leaf bijection `σ`, then
there exist non-negative integer edge weights `w_int : Sym2 W → ℤ` and non-negative integer
interval endpoints `a_int b_int : Fin k → ℤ` on the **exact same tree `T` and exact same leaf
bijection `σ`** witnessing `IsMultiIntervalPCGOf`. -/
theorem exists_int_weights_of_isMultiIntervalPCGOf [Finite W] {k : ℕ}
    {G : SimpleGraph V} {hT : T.IsTree} {w : Sym2 W → ℝ} {a b : Fin k → ℝ}
    {σ : V ≃ T.leafSet} (h : IsMultiIntervalPCGOf k G hT w a b σ) :
    ∃ (w_int : Sym2 W → ℤ) (a_int b_int : Fin k → ℤ),
      (∀ e : Sym2 W, 0 ≤ w_int e) ∧
      (∀ i : Fin k, 0 ≤ a_int i ∧ a_int i ≤ b_int i) ∧
      IsMultiIntervalPCGOf k G hT (fun e ↦ (w_int e : ℝ))
        (fun i ↦ (a_int i : ℝ)) (fun i ↦ (b_int i : ℝ)) σ := by
  rcases exists_nat_weights_of_isMultiIntervalPCGOf h with ⟨w_nat, a_nat, b_nat, hab, hnat⟩
  refine ⟨fun e ↦ (w_nat e : ℤ), fun i ↦ (a_nat i : ℤ), fun i ↦ (b_nat i : ℤ),
    fun e ↦ Nat.cast_nonneg _, fun i ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hab i)⟩, ?_⟩
  simpa using hnat

/-- **Lemma 2 (fixed tree structure, 2-interval case, `13664-ARX.tex:235-238`)**:
Any 2-interval-PCG representation of `G` on a finite tree `(T, hT)` with leaf bijection `σ`
admits non-negative integer edge weights and two disjoint intervals with integer endpoints on the
**exact same tree structure `T` and leaf bijection `σ`**. -/
theorem le_int_sameTree [Finite W] {G : SimpleGraph V}
    {hT : T.IsTree} {w : Sym2 W → ℝ} {a b : Fin 2 → ℝ}
    {σ : V ≃ T.leafSet} (h : IsMultiIntervalPCGOf 2 G hT w a b σ) :
    ∃ (w_int : Sym2 W → ℤ) (a_int b_int : Fin 2 → ℤ),
      (∀ e : Sym2 W, 0 ≤ w_int e) ∧
      (∀ i : Fin 2, 0 ≤ a_int i ∧ a_int i ≤ b_int i) ∧
      IsMultiIntervalPCGOf 2 G hT (fun e ↦ (w_int e : ℝ))
        (fun i ↦ (a_int i : ℝ)) (fun i ↦ (b_int i : ℝ)) σ :=
  exists_int_weights_of_isMultiIntervalPCGOf h

/-- **Lemma 2 (, `13664-ARX.tex:235-238`)**:
Let `G` be a $2$-interval-PCG; then there exists an edge-weighted tree `(T, w_int)` with integer
values and two disjoint intervals with integer extremes witnessing `G`. -/
theorem le_int (G : SimpleGraph V) (hG : IsMultiIntervalPCG 2 G) :
    ∃ (W : Type) (_ : Fintype W) (T : SimpleGraph W) (hT : T.IsTree)
      (w_int : Sym2 W → ℤ) (a_int b_int : Fin 2 → ℤ) (σ : V ≃ T.leafSet),
      (∀ e : Sym2 W, 0 ≤ w_int e) ∧
      (∀ i : Fin 2, 0 ≤ a_int i ∧ a_int i ≤ b_int i) ∧
      IsMultiIntervalPCGOf 2 G hT (fun e ↦ (w_int e : ℝ))
        (fun i ↦ (a_int i : ℝ)) (fun i ↦ (b_int i : ℝ)) σ := by
  rw [isMultiIntervalPCG_iff] at hG
  rcases hG with ⟨W, hFW, T, hT, w, a, b, σ, h⟩
  rcases le_int_sameTree h with ⟨w_int, a_int, b_int, hw, hab, hint⟩
  exact ⟨W, hFW, T, hT, w_int, a_int, b_int, σ, hw, hab, hint⟩

end IntegerWeights

end Papers.arxiv_2202_13844
