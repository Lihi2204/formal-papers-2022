module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Musavvir Ali and Ehtesham Akhter, "$X$-convexity and Applications of Quasi-$X$-Convex Functions",
arXiv:2208.06589 (dated 2022-08-13), https://arxiv.org/abs/2208.06589.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated and formalized in
Lean 4, with errata notes; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2208_06589.Examples
public import Papers.arxiv_2208_06589.Multiobjective

/-!
# Multiobjective Counterexamples and Joint-Satisfiability Witnesses (`arXiv:2208.06589v1`)

Formalizes the simultaneous `p = 2` counterexample refuting the unguarded Section 5 local-to-global
multiobjective efficiency theorems (Theorems 5.3–5.7) and the non-degenerate joint-satisfiability
witnesses for the repaired theorems in Musavvir Ali and Ehtesham Akhter, *"$X$-convexity and
Applications of Quasi-$X$-Convex Functions"* (`arXiv:2208.06589v1`, dated 2022-08-13), in
`namespace Papers.arxiv_2208_06589` under standard Lean axioms.

## Main declarations

- **Simultaneous Erratum 8 counterexample**: `Papers.arxiv_2208_06589.erratum8Map`,
  `Papers.arxiv_2208_06589.erratum8Fun`, `Papers.arxiv_2208_06589.isXConvexSet_erratum8`,
  `Papers.arxiv_2208_06589.isQuasiXConvexFunOn_erratum8`,
  `Papers.arxiv_2208_06589.isStrictlyQuasiXConvexFunOn_erratum8`,
  `Papers.arxiv_2208_06589.isSemistrictlyQuasiXConvexFunOn_erratum8`,
  `Papers.arxiv_2208_06589.isLocalMinOn_weightedObj_erratum8`,
  `Papers.arxiv_2208_06589.isLocallyEfficient_erratum8`,
  `Papers.arxiv_2208_06589.isLocallyWeaklyEfficient_erratum8`,
  `Papers.arxiv_2208_06589.not_isWeaklyEfficient_erratum8`,
  `Papers.arxiv_2208_06589.not_isEfficient_erratum8`, and
  `Papers.arxiv_2208_06589.erratum8_simultaneous_counterexample`.
- **Joint-satisfiability witnesses**:
  - `Papers.arxiv_2208_06589.thm53_thm56_thm57_reachability_witness` (nonconvex
    `[1, 2] ∪ [3, ∞)` with `g t = t + 3`, `g 3 ≠ 3`, and `N = (2, 7)`),
  - `Papers.arxiv_2208_06589.thm54_thm55_nontrivial_witness` (competing quadratic objectives
    `x ↦ (x ^ 2, (1 - x) ^ 2)` on `[0, 1]` with `g = id`, `μ = (1, 1)`, `r = 1 / 2`),
  - `Papers.arxiv_2208_06589.thm53_to_thm57_norm_lt_nontrivial_witness` (uniform norm-bound
    specialization on `[0, 1]` with `ν = 2`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.06589v1`, dated 2022-08-13),
Section 5, Theorems 5.3–5.7 (lines 426–464).
-/

public section

namespace Papers.arxiv_2208_06589

open Set Filter Topology

/-! ### Simultaneous Erratum 8 counterexample for literal Theorems 5.3–5.7 -/

section Erratum8Counterexample

/-- Translation map `t ↦ t + 2` on `ℝ` used in the simultaneous counterexample for literal
Theorems 5.3–5.7. -/
def erratum8Map : ℝ → ℝ := fun t ↦ t + 2

theorem erratum8Map_def : erratum8Map = fun t ↦ t + 2 := (rfl)

@[simp, grind =]
theorem erratum8Map_apply (t : ℝ) : erratum8Map t = t + 2 := (rfl)

/-- Bi-objective function `x ↦ (φ₀ x, φ₁ x)` on `ℝ` with identical components equal to
`(x - 1 / 2) ^ 2` on `(-∞, 1]` and `-x` on `(1, ∞)`. -/
noncomputable def erratum8Fun : ℝ → Fin 2 → ℝ :=
  fun x _ ↦ if x ≤ 1 then (x - 1 / 2) ^ 2 else -x

theorem erratum8Fun_def :
    erratum8Fun = fun x _ ↦ if x ≤ 1 then (x - 1 / 2) ^ 2 else -x := (rfl)

@[simp, grind =]
theorem erratum8Fun_apply (x : ℝ) (i : Fin 2) :
    erratum8Fun x i = if x ≤ 1 then (x - 1 / 2) ^ 2 else -x := (rfl)

/-- `[0, ∞)` is $X$-convex with respect to `erratum8Map` (`t ↦ t + 2`). -/
theorem isXConvexSet_erratum8 : IsXConvexSet erratum8Map (Ici (0 : ℝ)) := by
  rw [isXConvexSet_iff, isXConvexClosedOn_iff]
  refine ⟨⟨0, le_rfl⟩, fun r hr t ht δ hδ ↦ ?_⟩
  have hr0 : 0 ≤ r := mem_Ici.mp hr
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hcomb : 0 ≤ δ * r + (1 - δ) * t := add_nonneg (mul_nonneg hδ.1 hr0) (mul_nonneg h1δ ht0)
  rw [mem_Ici, erratum8Map_apply, smul_eq_mul]
  linarith

private lemma erratum8Fun_xConvex_lt (i : Fin 2) {r t δ : ℝ} (hr : r ∈ Ici (0 : ℝ))
    (ht : t ∈ Ici (0 : ℝ)) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    erratum8Fun (δ • (r - t) + erratum8Map t) i < max (erratum8Fun r i) (erratum8Fun t i) := by
  have hr0 : 0 ≤ r := mem_Ici.mp hr
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hcomb : 0 ≤ δ * r + (1 - δ) * t := add_nonneg (mul_nonneg hδ.1 hr0) (mul_nonneg h1δ ht0)
  have hz_eq : δ • (r - t) + erratum8Map t = δ * r + (1 - δ) * t + 2 := by
    rw [erratum8Map_apply, smul_eq_mul]
    ring
  have hnotle : ¬ (δ • (r - t) + erratum8Map t ≤ 1) := by linarith
  have hneg_le : ∀ x : ℝ, -x ≤ erratum8Fun x i := fun x ↦ by
    rw [erratum8Fun_apply]
    split_ifs with hx
    · have hid : (x - 1 / 2) ^ 2 = x ^ 2 - x + 1 / 4 := by ring
      have hsq : 0 ≤ x ^ 2 := sq_nonneg x
      linarith
    · exact le_rfl
  have hlt_max : -(δ * r + (1 - δ) * t + 2) < max (-r) (-t) := by
    rw [lt_max_iff]
    rcases le_total r t with hrt | htr
    · left; nlinarith [hδ.1, h1δ]
    · right; nlinarith [hδ.1, h1δ]
  rw [erratum8Fun_apply, hz_eq]
  split_ifs
  · linarith
  · exact hlt_max.trans_le (max_le_max (hneg_le r) (hneg_le t))

/-- Every coordinate `x ↦ erratum8Fun x i` is quasi-$X$-convex on `[0, ∞)` w.r.t.
`erratum8Map`. -/
theorem isQuasiXConvexFunOn_erratum8 (i : Fin 2) :
    IsQuasiXConvexFunOn (Ici (0 : ℝ)) erratum8Map (fun x ↦ erratum8Fun x i) :=
  isQuasiXConvexFunOn_iff.mpr
    ⟨isXConvexSet_erratum8, fun _ hr _ ht _ hδ ↦ (erratum8Fun_xConvex_lt i hr ht hδ).le⟩

/-- Every coordinate `x ↦ erratum8Fun x i` is strictly quasi-$X$-convex on `[0, ∞)` w.r.t.
`erratum8Map`. -/
theorem isStrictlyQuasiXConvexFunOn_erratum8 (i : Fin 2) :
    IsStrictlyQuasiXConvexFunOn (Ici (0 : ℝ)) erratum8Map (fun x ↦ erratum8Fun x i) :=
  isStrictlyQuasiXConvexFunOn_iff.mpr ⟨isXConvexSet_erratum8,
    fun _ hr _ ht _ _ hδ ↦ erratum8Fun_xConvex_lt i hr ht ⟨hδ.1.le, hδ.2.le⟩⟩

/-- Every coordinate `x ↦ erratum8Fun x i` is semi-strictly quasi-$X$-convex on `[0, ∞)` w.r.t.
`erratum8Map`. -/
theorem isSemistrictlyQuasiXConvexFunOn_erratum8 (i : Fin 2) :
    IsSemistrictlyQuasiXConvexFunOn (Ici (0 : ℝ)) erratum8Map (fun x ↦ erratum8Fun x i) :=
  isSemistrictlyQuasiXConvexFunOn_iff.mpr ⟨isXConvexSet_erratum8,
    fun _ hr _ ht _ _ hδ ↦ erratum8Fun_xConvex_lt i hr ht ⟨hδ.1.le, hδ.2.le⟩⟩

/-- `r = 1 / 2` is a local minimizer of the weighted sum `weightedObj ![1, 1] erratum8Fun` on
`[0, ∞)`. -/
theorem isLocalMinOn_weightedObj_erratum8 :
    IsLocalMinOn (Multiobjective.weightedObj (![1, 1] : Fin 2 → ℝ) erratum8Fun)
      (Ici (0 : ℝ)) (1 / 2) := by
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio 1, Iio_mem_nhds (by norm_num), fun y ⟨hyIio, _⟩ ↦ ?_⟩
  have hy1 : y ≤ 1 := (mem_Iio.mp hyIio).le
  change Multiobjective.weightedObj (![1, 1] : Fin 2 → ℝ) erratum8Fun (1 / 2) ≤
    Multiobjective.weightedObj (![1, 1] : Fin 2 → ℝ) erratum8Fun y
  simp only [Multiobjective.weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    erratum8Fun_apply]
  split_ifs <;> nlinarith

/-- `r = 1 / 2` is locally Pareto efficient for `erratum8Fun` on `[0, ∞)`. -/
theorem isLocallyEfficient_erratum8 :
    Multiobjective.IsLocallyEfficient (Ici (0 : ℝ)) erratum8Fun (1 / 2) :=
  Multiobjective.isLocallyEfficient_of_isLocalMinOn_weightedObj
    (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) isLocalMinOn_weightedObj_erratum8

/-- `r = 1 / 2` is locally weakly Pareto efficient for `erratum8Fun` on `[0, ∞)`. -/
theorem isLocallyWeaklyEfficient_erratum8 :
    Multiobjective.IsLocallyWeaklyEfficient (Ici (0 : ℝ)) erratum8Fun (1 / 2) :=
  isLocallyEfficient_erratum8.isLocallyWeaklyEfficient

/-- `r = 1 / 2` fails global weak Pareto efficiency for `erratum8Fun` on `[0, ∞)` (dominated
by `x = 2`). -/
theorem not_isWeaklyEfficient_erratum8 :
    ¬ Multiobjective.IsWeaklyEfficient (Ici (0 : ℝ)) erratum8Fun (1 / 2) := by
  intro hW
  refine hW.not_stronglyDominates (by norm_num : (2 : ℝ) ∈ Ici 0) fun i ↦ ?_
  rw [erratum8Fun_apply, erratum8Fun_apply]
  split_ifs <;> linarith

/-- `r = 1 / 2` fails global Pareto efficiency for `erratum8Fun` on `[0, ∞)`. -/
theorem not_isEfficient_erratum8 :
    ¬ Multiobjective.IsEfficient (Ici (0 : ℝ)) erratum8Fun (1 / 2) :=
  fun hE ↦ not_isWeaklyEfficient_erratum8 hE.isWeaklyEfficient

/-- Simultaneous `p = 2` counterexample refuting the unguarded local-to-global multiobjective
efficiency claims in Theorems 5.3–5.7 (`M = [0, ∞)`, `g t = t + 2`, `μ = (1, 1)`, `r = 1 / 2`).
-/
theorem erratum8_simultaneous_counterexample :
    let M : Set ℝ := Ici 0
    let μ : Fin 2 → ℝ := ![1, 1]
    let r : ℝ := 1 / 2
    IsXConvexSet erratum8Map M ∧
      (∀ i, IsQuasiXConvexFunOn M erratum8Map (fun x ↦ erratum8Fun x i)) ∧
      (∀ i, IsStrictlyQuasiXConvexFunOn M erratum8Map (fun x ↦ erratum8Fun x i)) ∧
      (∀ i, IsSemistrictlyQuasiXConvexFunOn M erratum8Map (fun x ↦ erratum8Fun x i)) ∧
      Multiobjective.IsLocallyEfficient M erratum8Fun r ∧
      Multiobjective.IsLocallyWeaklyEfficient M erratum8Fun r ∧
      (∀ i, 0 ≤ μ i) ∧ 0 < μ 0 ∧ r ∈ M ∧
      IsLocalMinOn (Multiobjective.weightedObj μ erratum8Fun) M r ∧
      ¬ Multiobjective.IsWeaklyEfficient M erratum8Fun r ∧
      ¬ Multiobjective.IsEfficient M erratum8Fun r :=
  ⟨isXConvexSet_erratum8, isQuasiXConvexFunOn_erratum8,
    isStrictlyQuasiXConvexFunOn_erratum8, isSemistrictlyQuasiXConvexFunOn_erratum8,
    isLocallyEfficient_erratum8, isLocallyWeaklyEfficient_erratum8,
    fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num,
    isLocalMinOn_weightedObj_erratum8, not_isWeaklyEfficient_erratum8,
    not_isEfficient_erratum8⟩

end Erratum8Counterexample

/-! ### Joint-satisfiability witnesses for repaired Theorems 5.3–5.7 -/

section JointSatisfiabilityWitnesses

private lemma isXConvexFunOn_reachabilityObj (i : Fin 2) :
    IsXConvexFunOn example32Set example32Map
      (fun x ↦ (![if x < 3 then (1 : ℝ) else 0, if x < 3 then 2 else 0] : Fin 2 → ℝ) i) := by
  refine isXConvexFunOn_iff.mpr ⟨isXConvexSet_example32Set, fun s hs t ht δ hδ ↦ ?_⟩
  rw [mem_example32Set_iff] at hs ht
  have hs1 : 1 ≤ s := by rcases hs with ⟨h1, _⟩ | h3 <;> linarith
  have ht1 : 1 ≤ t := by rcases ht with ⟨h1, _⟩ | h3 <;> linarith
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hlin : 1 ≤ δ * s + (1 - δ) * t := by nlinarith [hδ.1]
  have hnotlt : ¬ δ • (s - t) + example32Map t < 3 := by
    rw [example32Map_apply, smul_eq_mul]
    linarith
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    split_ifs <;> first | exact absurd ‹_› hnotlt | nlinarith [hδ.1, h1δ]
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs <;> first | exact absurd ‹_› hnotlt | nlinarith [hδ.1, h1δ]

private lemma eq_at_three_of_mem_example32Set_inter {y : ℝ}
    (hy : y ∈ example32Set ∩ Ioo (2 : ℝ) 7) :
    (![if y < 3 then (1 : ℝ) else 0, if y < 3 then 2 else 0] : Fin 2 → ℝ) =
      ![if (3 : ℝ) < 3 then (1 : ℝ) else 0, if (3 : ℝ) < 3 then 2 else 0] := by
  rcases mem_example32Set_iff.mp hy.1 with ⟨_, hy2⟩ | hy3
  · exfalso; linarith [(mem_Ioo.mp hy.2).1]
  · have : ¬ y < 3 := not_lt_of_ge hy3
    split_ifs <;> first | linarith | rfl

/-- Non-collapsing (`example32Map 3 ≠ 3`), nonconvex joint-satisfiability witness for repaired
Theorems 5.3, 5.6, and 5.7 on `example32Set = [1, 2] ∪ [3, ∞)` with `example32Map t = t + 3` and
neighborhood `N = (2, 7)`. -/
theorem thm53_thm56_thm57_reachability_witness :
    let φ : ℝ → Fin 2 → ℝ := fun x ↦ ![if x < 3 then 1 else 0, if x < 3 then 2 else 0]
    let N : Set ℝ := Ioo 2 7
    let μ : Fin 2 → ℝ := ![1, 1]
    let r : ℝ := 3
    ¬ Convex ℝ example32Set ∧
      IsXConvexSet example32Map example32Set ∧
      (∀ i, IsQuasiXConvexFunOn example32Set example32Map (fun x ↦ φ x i)) ∧
      (∀ i, IsSemistrictlyQuasiXConvexFunOn example32Set example32Map (fun x ↦ φ x i)) ∧
      r ∈ example32Set ∧ N ∈ 𝓝 r ∧
      Multiobjective.IsEfficient (example32Set ∩ N) φ r ∧
      Multiobjective.IsWeaklyEfficient (example32Set ∩ N) φ r ∧
      IsMinOn (Multiobjective.weightedObj μ φ) (example32Set ∩ N) r ∧
      Multiobjective.IsLocallyEfficient example32Set φ r ∧
      Multiobjective.IsLocallyWeaklyEfficient example32Set φ r ∧
      (∀ i, 0 ≤ μ i) ∧ 0 < μ 0 ∧
      (∀ s ∈ example32Set, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + example32Map r ∈ N) ∧
      example32Map r ≠ r ∧
      Multiobjective.IsEfficient example32Set φ r ∧
      Multiobjective.IsWeaklyEfficient example32Set φ r := by
  intro φ N μ r
  have hq : ∀ i, IsQuasiXConvexFunOn example32Set example32Map (fun x ↦ φ x i) :=
    fun i ↦ (isXConvexFunOn_reachabilityObj i).isQuasiXConvexFunOn
  have hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn example32Set example32Map (fun x ↦ φ x i) :=
    fun i ↦ (isXConvexFunOn_reachabilityObj i).isSemistrictlyQuasiXConvexFunOn
  have hr : r ∈ example32Set := mem_example32Set_iff.mpr (Or.inr le_rfl)
  have hN : N ∈ 𝓝 r := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hrN : r ∈ example32Set ∩ N := ⟨hr, mem_of_mem_nhds hN⟩
  have hE_inter : Multiobjective.IsEfficient (example32Set ∩ N) φ r :=
    Multiobjective.isEfficient_iff_eq_of_le.mpr
      ⟨hrN, fun y hy _ ↦ eq_at_three_of_mem_example32Set_inter hy⟩
  have hW_inter : Multiobjective.IsWeaklyEfficient (example32Set ∩ N) φ r :=
    hE_inter.isWeaklyEfficient
  have hmin_inter : IsMinOn (Multiobjective.weightedObj μ φ) (example32Set ∩ N) r := by
    intro y hy
    change Multiobjective.weightedObj μ φ r ≤ Multiobjective.weightedObj μ φ y
    rcases mem_example32Set_iff.mp hy.1 with ⟨_, hy2⟩ | hy3
    · exfalso; linarith [(mem_Ioo.mp hy.2).1]
    · simp only [Multiobjective.weightedObj_fin_two, μ, φ, r, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]
      split_ifs <;> linarith
  have hlocE : Multiobjective.IsLocallyEfficient example32Set φ r := ⟨hr, N, hN, hE_inter⟩
  have hlocW : Multiobjective.IsLocallyWeaklyEfficient example32Set φ r := ⟨hr, N, hN, hW_inter⟩
  have hμ : ∀ i, 0 ≤ μ i := fun i ↦ by dsimp only [μ]; fin_cases i <;> norm_num
  have hμ0 : 0 < μ 0 := by dsimp only [μ]; norm_num
  have hreach : ∀ s ∈ example32Set, ∃ δ ∈ Ioo (0 : ℝ) 1, δ • (s - r) + example32Map r ∈ N :=
    fun s _ ↦ exists_Ioo_xConvex_mem_of_mem_interior
      (by rw [isOpen_Ioo.interior_eq, example32Map_apply]; norm_num) s
  have hne : example32Map r ≠ r := by rw [example32Map_apply]; norm_num
  have hEff : Multiobjective.IsEfficient example32Set φ r :=
    thm53_globalEfficient_of_reach isXConvexSet_example32Set hq hsq hE_inter hreach
  have hWEff : Multiobjective.IsWeaklyEfficient example32Set φ r :=
    thm57_globalWeaklyEfficient_of_localMin_weightedObj_reach hsq hμ 0 hμ0 hr hmin_inter hreach
  exact ⟨not_convex_example32Set, isXConvexSet_example32Set, hq, hsq, hr, hN, hE_inter,
    hW_inter, hmin_inter, hlocE, hlocW, hμ, hμ0, hreach, hne, hEff, hWEff⟩

private lemma isXConvexFunOn_competingQuad (i : Fin 2) :
    IsXConvexFunOn (Icc (0 : ℝ) 1) id (fun x ↦ (![x ^ 2, (1 - x) ^ 2] : Fin 2 → ℝ) i) := by
  have hM : IsXConvexSet id (Icc (0 : ℝ) 1) :=
    isXConvexSet_id_of_convex (convex_Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩
  refine isXConvexFunOn_iff.mpr ⟨hM, fun s _ t _ δ hδ ↦ ?_⟩
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ.2
  have hsq : 0 ≤ δ * (1 - δ) * (s - t) ^ 2 := by positivity [hδ.1]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, id_eq, smul_eq_mul]
    have hid : δ * s ^ 2 + (1 - δ) * t ^ 2 - (δ * (s - t) + t) ^ 2 =
        δ * (1 - δ) * (s - t) ^ 2 := by ring
    linarith
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, id_eq, smul_eq_mul]
    have hid : δ * (1 - s) ^ 2 + (1 - δ) * (1 - t) ^ 2 - (1 - (δ * (s - t) + t)) ^ 2 =
        δ * (1 - δ) * (s - t) ^ 2 := by ring
    linarith

private lemma isStrictlyXConvexFunOn_competingQuad (i : Fin 2) :
    IsStrictlyXConvexFunOn (Icc (0 : ℝ) 1) id
      (fun x ↦ (![x ^ 2, (1 - x) ^ 2] : Fin 2 → ℝ) i) := by
  have hM : IsXConvexSet id (Icc (0 : ℝ) 1) :=
    isXConvexSet_id_of_convex (convex_Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩
  refine isStrictlyXConvexFunOn_iff.mpr ⟨hM, fun s _ t _ hne δ hδ ↦ ?_⟩
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hst : 0 < (s - t) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hsq : 0 < δ * (1 - δ) * (s - t) ^ 2 := by positivity [hδ.1]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, id_eq, smul_eq_mul]
    have hid : δ * s ^ 2 + (1 - δ) * t ^ 2 - (δ * (s - t) + t) ^ 2 =
        δ * (1 - δ) * (s - t) ^ 2 := by ring
    linarith
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, id_eq, smul_eq_mul]
    have hid : δ * (1 - s) ^ 2 + (1 - δ) * (1 - t) ^ 2 - (1 - (δ * (s - t) + t)) ^ 2 =
        δ * (1 - δ) * (s - t) ^ 2 := by ring
    linarith

private lemma isLocalMinOn_weightedObj_competingQuad :
    IsLocalMinOn
      (Multiobjective.weightedObj (![1, 1] : Fin 2 → ℝ) (fun x ↦ ![x ^ 2, (1 - x) ^ 2]))
      (Icc (0 : ℝ) 1) (1 / 2) := by
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨univ, univ_mem, fun y _ ↦ ?_⟩
  change Multiobjective.weightedObj (![1, 1] : Fin 2 → ℝ) (fun x ↦ ![x ^ 2, (1 - x) ^ 2]) (1 / 2) ≤
    Multiobjective.weightedObj (![1, 1] : Fin 2 → ℝ) (fun x ↦ ![x ^ 2, (1 - x) ^ 2]) y
  simp only [Multiobjective.weightedObj_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hid : (1 : ℝ) * y ^ 2 + 1 * (1 - y) ^ 2 -
      (1 * (1 / 2 : ℝ) ^ 2 + 1 * (1 - 1 / 2) ^ 2) = 2 * (y - 1 / 2) ^ 2 := by ring
  have hsq : 0 ≤ 2 * (y - 1 / 2) ^ 2 := by positivity
  linarith

private lemma norm_lt_two_Icc :
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ δ ∈ Icc (0 : ℝ) 1,
      ‖δ • (s - t) + id t - t‖ < (2 : ℝ) := by
  intro s hs t ht δ hδ
  simp only [id_eq, add_sub_cancel_right, smul_eq_mul, Real.norm_eq_abs]
  exact abs_lt.mpr ⟨by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ.1, hδ.2],
    by nlinarith [hs.1, hs.2, ht.1, ht.2, hδ.1, hδ.2]⟩

/-- Non-degenerate competing-objective witness for repaired Theorems 5.4 and 5.5 on `[0, 1]`
with `g = id`, `φ x = (x ^ 2, (1 - x) ^ 2)`, `μ = (1, 1)`, and `r = 1 / 2`. -/
theorem thm54_thm55_nontrivial_witness :
    let M : Set ℝ := Icc (0 : ℝ) 1
    let φ : ℝ → Fin 2 → ℝ := fun x ↦ ![x ^ 2, (1 - x) ^ 2]
    let μ : Fin 2 → ℝ := ![1, 1]
    let r : ℝ := 1 / 2
    M.Nontrivial ∧ IsXConvexSet id M ∧
      (∀ i, IsQuasiXConvexFunOn M id (fun x ↦ φ x i)) ∧
      IsStrictlyQuasiXConvexFunOn M id (fun x ↦ φ x 0) ∧
      (∀ i, 0 ≤ μ i) ∧ 0 < μ 0 ∧ r ∈ M ∧
      IsLocalMinOn (Multiobjective.weightedObj μ φ) M r ∧
      Multiobjective.IsLocallyEfficient M φ r ∧
      Multiobjective.IsEfficient M φ r := by
  intro M φ μ r
  have hM_nontriv : M.Nontrivial :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩
  have hM_xc : IsXConvexSet id M :=
    isXConvexSet_id_of_convex (convex_Icc (0 : ℝ) 1) ⟨0, le_rfl, zero_le_one⟩
  have hq : ∀ i, IsQuasiXConvexFunOn M id (fun x ↦ φ x i) :=
    fun i ↦ (isXConvexFunOn_competingQuad i).isQuasiXConvexFunOn
  have hst0 : IsStrictlyQuasiXConvexFunOn M id (fun x ↦ φ x 0) :=
    (isStrictlyXConvexFunOn_competingQuad 0).isStrictlyQuasiXConvexFunOn
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by dsimp only [μ]; fin_cases i <;> norm_num
  have hμ_pos : ∀ i, 0 < μ i := fun i ↦ by dsimp only [μ]; fin_cases i <;> norm_num
  have hr : r ∈ M := ⟨by norm_num, by norm_num⟩
  have hlocMin : IsLocalMinOn (Multiobjective.weightedObj μ φ) M r :=
    isLocalMinOn_weightedObj_competingQuad
  have hlocE : Multiobjective.IsLocallyEfficient M φ r :=
    Multiobjective.isLocallyEfficient_of_isLocalMinOn_weightedObj hr hμ_pos hlocMin
  have hEff : Multiobjective.IsEfficient M φ r :=
    thm54_globalEfficient_of_localMin_weightedObj_eq_self
      hq 0 hst0 hμ_nn (hμ_pos 0) rfl hr hlocMin
  exact ⟨hM_nontriv, hM_xc, hq, hst0, hμ_nn, hμ_pos 0, hr, hlocMin, hlocE, hEff⟩

/-- Non-degenerate competing-objective witness for all five uniform-norm Theorems 5.3–5.7 on
`M = [0, 1]` with `g = id`, `ν = 2`, `φ x = (x ^ 2, (1 - x) ^ 2)`, `μ = (1, 1)`, and
`r = 1 / 2`. -/
theorem thm53_to_thm57_norm_lt_nontrivial_witness :
    let M : Set ℝ := Icc (0 : ℝ) 1
    let g : ℝ → ℝ := id
    let ν : ℝ := 2
    let φ : ℝ → Fin 2 → ℝ := fun x ↦ ![x ^ 2, (1 - x) ^ 2]
    let μ : Fin 2 → ℝ := ![1, 1]
    let r : ℝ := 1 / 2
    M.Nontrivial ∧ (0 : ℝ) < ν ∧ IsXConvexSet g M ∧
      (∀ s ∈ M, ∀ t ∈ M, ∀ δ ∈ Icc (0 : ℝ) 1, ‖δ • (s - t) + g t - t‖ < ν) ∧
      (∀ i, IsQuasiXConvexFunOn M g (fun x ↦ φ x i)) ∧
      IsStrictlyQuasiXConvexFunOn M g (fun x ↦ φ x 0) ∧
      (∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i)) ∧
      (∀ i, 0 ≤ μ i) ∧ 0 < μ 0 ∧ r ∈ M ∧
      IsLocalMinOn (Multiobjective.weightedObj μ φ) M r ∧
      Multiobjective.IsLocallyEfficient M φ r ∧
      Multiobjective.IsLocallyWeaklyEfficient M φ r ∧
      Multiobjective.IsEfficient M φ r ∧
      Multiobjective.IsWeaklyEfficient M φ r := by
  intro M g ν φ μ r
  obtain ⟨hM_nontriv, hM_xc, hq, hst0, hμ_nn, hμ0, hr, hlocMin, hlocE, -⟩ :=
    thm54_thm55_nontrivial_witness
  have hsq : ∀ i, IsSemistrictlyQuasiXConvexFunOn M g (fun x ↦ φ x i) :=
    fun i ↦ (isXConvexFunOn_competingQuad i).isSemistrictlyQuasiXConvexFunOn
  have hlocW : Multiobjective.IsLocallyWeaklyEfficient M φ r :=
    hlocE.isLocallyWeaklyEfficient
  have hEff : Multiobjective.IsEfficient M φ r :=
    thm53_globalEfficient_of_norm_lt hM_xc norm_lt_two_Icc hq hsq hlocE
  have hWEff : Multiobjective.IsWeaklyEfficient M φ r :=
    thm57_globalWeaklyEfficient_of_localMin_weightedObj_norm_lt
      norm_lt_two_Icc hsq hμ_nn 0 hμ0 hr hlocMin
  exact ⟨hM_nontriv, by norm_num, hM_xc, norm_lt_two_Icc, hq, hst0, hsq,
    hμ_nn, hμ0, hr, hlocMin, hlocE, hlocW, hEff, hWEff⟩

end JointSatisfiabilityWitnesses

end Papers.arxiv_2208_06589
