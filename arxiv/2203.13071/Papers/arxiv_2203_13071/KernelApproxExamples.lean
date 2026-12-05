module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James Guthrie, "Inner and Outer Approximations of Star-Convex Semialgebraic Sets",
arXiv:2203.13071 (v1), https://arxiv.org/abs/2203.13071.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_13071.KernelApprox

/-!
# Section 5.3 & Lemma 5 Counterexample: Kernel Operations and Corner Discrepancy

This module formalizes:
- **Section 5.3, Lemma 6 (`\label{lem:kernel_relation}`) & Appendix C**:
  $\mathrm{ker}(\mathcal{A} \cap \mathcal{B}) \supseteq
  \mathrm{ker}(\mathcal{A}) \cap \mathrm{ker}(\mathcal{B})$,
  $\mathrm{ker}(\mathcal{A} \cup \mathcal{B}) \supseteq
  \mathrm{ker}(\mathcal{A}) \cap \mathrm{ker}(\mathcal{B})$,
  and the two explicit witness constructions in $\mathbb{R}^n$ ($n \ge 1$) showing
  that $\mathrm{ker}(\mathcal{A} \cap \mathcal{B})$ and
  $\mathrm{ker}(\mathcal{A} \cup \mathcal{B})$ are incomparable in general.
- **Unrepaired Lemma 5 (`\label{lem:kernel_gradient_condition}`) counterexample**:
  `Papers.arxiv_2203_13071.cornerCounterexamplePolys` defines a compact basic closed
  semialgebraic set $\mathcal{X} \subset \mathbb{R}^2$ with $0 \in \mathrm{int}(\mathcal{X})$
  and $\nabla g_i(q) \neq 0$ at every $q \in \partial \mathcal{X}_i$ ($i \in \{0, 1\}$), for
  which $0 \in \mathrm{tangentKernel}(g)$ while $0 \notin \mathrm{ker}(\mathcal{X})$
  (`Papers.arxiv_2203_13071.tangentKernel_not_subset_starKernel_of_corner_boundary`).
- **Intended-domain `FindSupportFeasible` / `FindSupportBoundedFeasible` witnesses**: explicit
  certificates that the unit disk in $\mathbb{R}^2$ satisfies `FindSupportFeasible` and
  `FindSupportBoundedFeasible` at $d = 0$ (`unitDisk_findSupportFeasible_witness`,
  `unitDisk_findSupportBounded_witness`) together with `findSupportBounded_sSup_mono`.

## Main declarations

- `Papers.arxiv_2203_13071.kernel_inter_supset`, `Papers.arxiv_2203_13071.kernel_union_supset`,
  `Papers.arxiv_2203_13071.kernel_incomparable_union_gt_inter`,
  `Papers.arxiv_2203_13071.kernel_incomparable_inter_gt_union`.
- `Papers.arxiv_2203_13071.cornerCounterexamplePolys`,
  `Papers.arxiv_2203_13071.tangentKernel_not_subset_starKernel_of_corner_boundary`.
- `Papers.arxiv_2203_13071.unitDisk_findSupportFeasible_witness`,
  `Papers.arxiv_2203_13071.unitDisk_findSupportBounded_witness`.

## Source correspondence

Corresponds to `ms.tex`:
- Section 5, Lemma 5 (`\label{lem:kernel_gradient_condition}`) & Appendix D (counterexample
  without ruling out multiple active constraints at a boundary exit point; see
  `README.md#formalization-notes`): `Papers.arxiv_2203_13071.cornerCounterexamplePolys`,
  `Papers.arxiv_2203_13071.tangentKernel_not_subset_starKernel_of_corner_boundary`.
- Section 5.3, Lemma 6 (`\label{lem:kernel_relation}`, Eqs. `(16)`–`(17)`) & Appendix C:
  `Papers.arxiv_2203_13071.kernel_inter_supset`, `Papers.arxiv_2203_13071.kernel_union_supset`,
  `Papers.arxiv_2203_13071.kernel_incomparable_union_gt_inter`,
  `Papers.arxiv_2203_13071.kernel_incomparable_inter_gt_union`.
-/

@[expose] public section

open MvPolynomial Set
open scoped Pointwise Topology

namespace Papers.arxiv_2203_13071

/-! ### Section 5.3: Kernels of Unions and Intersections (Lemma 6 & Appendix C) -/

section KernelOperations

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The star kernel of an intersection contains the intersection of the star kernels:
`Convex.starKernel A ∩ Convex.starKernel B ⊆ Convex.starKernel (A ∩ B)`. -/
theorem kernel_inter_supset (A B : Set E) :
    Convex.starKernel A ∩ Convex.starKernel B ⊆ Convex.starKernel (A ∩ B) :=
  Convex.starKernel_inter_subset A B

/-- The star kernel of a union contains the intersection of the star kernels:
`Convex.starKernel A ∩ Convex.starKernel B ⊆ Convex.starKernel (A ∪ B)`. -/
theorem kernel_union_supset (A B : Set E) :
    Convex.starKernel A ∩ Convex.starKernel B ⊆ Convex.starKernel (A ∪ B) :=
  Convex.starKernel_union_subset A B

/-- There exist sets `A, B ⊆ ℝ^n` (`0 < n`) with `(A \ B).Nonempty`, `(B \ A).Nonempty`, and
`Convex ℝ (A ∪ B)`, such that `Convex.starKernel (A ∩ B) ⊂ Convex.starKernel (A ∪ B)` strictly. -/
theorem kernel_incomparable_union_gt_inter {n : ℕ} (hn : 0 < n) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin n)),
      (A \ B).Nonempty ∧ (B \ A).Nonempty ∧
      Convex ℝ (A ∪ B) ∧
      Convex.starKernel (A ∩ B) ⊂ Convex.starKernel (A ∪ B) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | x.ofLp i₀ ∈ Icc (-1 : ℝ) 0}
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | x.ofLp i₀ ∈ Icc (0 : ℝ) 1}
  have hAuB_eq : A ∪ B = {x | x.ofLp i₀ ∈ Icc (-1 : ℝ) 1} := by
    ext x
    simp only [A, B, mem_union, Set.mem_ofPred_eq, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · intro ⟨h1, h2⟩
      rcases le_total (x.ofLp i₀) 0 with hx | hx
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨hx, h2⟩
  have hAuB_conv : Convex ℝ (A ∪ B) := by
    rw [hAuB_eq]
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨A, B, ?_, ?_, hAuB_conv, ?_⟩
  · refine ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then (-1 : ℝ) else 0), ?_⟩
    simp [A, B]
  · refine ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0), ?_⟩
    simp [A, B]
  · have hAuB_ne : (A ∪ B).Nonempty := ⟨0, Or.inl (by simp [A])⟩
    have hAnB_ne : (A ∩ B).Nonempty := ⟨0, by simp [A, B]⟩
    rw [Convex.starKernel_eq_self hAuB_conv hAuB_ne]
    refine ⟨(Convex.starKernel_subset hAnB_ne).trans
      (inter_subset_left.trans subset_union_left), ?_⟩
    intro hsub
    have h1_mem : WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0) ∈ A ∪ B :=
      Or.inr (by simp [B])
    have h1_ker := hsub h1_mem
    have h1_inA : (WithLp.toLp 2 fun i ↦ if i = i₀ then (1 : ℝ) else 0) ∈ A :=
      (Convex.starKernel_subset hAnB_ne h1_ker).1
    have hle0 : (1 : ℝ) ≤ 0 := by simpa [A] using h1_inA
    linarith

/-- There exist sets `A, B ⊆ ℝ^n` (`0 < n`) with `A` compact, non-star-convex, and having
nonempty interior, and `B ⊂ A` nonempty and convex, such that
`Convex.starKernel (A ∪ B) ⊂ Convex.starKernel (A ∩ B)` strictly. -/
theorem kernel_incomparable_inter_gt_union {n : ℕ} (hn : 0 < n) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact A ∧ (interior A).Nonempty ∧ ¬ Convex.IsStarConvex A ∧
      B.Nonempty ∧ Convex ℝ B ∧ B ⊂ A ∧
      Convex.starKernel (A ∪ B) ⊂ Convex.starKernel (A ∩ B) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let A₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x.ofLp i₀ ∈ Icc (-2 : ℝ) (-1) ∧ ∀ i ≠ i₀, x.ofLp i ∈ Icc (-1 : ℝ) 1}
  let A₂ : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x.ofLp i₀ ∈ Icc (1 : ℝ) 2 ∧ ∀ i ≠ i₀, x.ofLp i ∈ Icc (-1 : ℝ) 1}
  let A : Set (EuclideanSpace ℝ (Fin n)) := A₁ ∪ A₂
  let B : Set (EuclideanSpace ℝ (Fin n)) := A₂
  have hA₁_cpt : IsCompact A₁ := by
    have heq : A₁ = (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        Set.pi univ (fun i : Fin n ↦ if i = i₀ then Icc (-2 : ℝ) (-1) else Icc (-1 : ℝ) 1) := by
      ext x
      simp only [A₁, Set.mem_ofPred_eq, mem_image, mem_univ_pi]
      constructor
      · rintro ⟨h0, hoth⟩
        refine ⟨x.ofLp, fun i ↦ ?_, rfl⟩
        split_ifs with hi
        · subst hi; exact h0
        · exact hoth i hi
      · rintro ⟨v, hv, rfl⟩
        refine ⟨?_, fun i hi ↦ ?_⟩
        · simpa using hv i₀
        · simpa [hi] using hv i
    rw [heq]
    exact (isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hA₂_cpt : IsCompact A₂ := by
    have heq : A₂ = (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        Set.pi univ (fun i : Fin n ↦ if i = i₀ then Icc (1 : ℝ) 2 else Icc (-1 : ℝ) 1) := by
      ext x
      simp only [A₂, Set.mem_ofPred_eq, mem_image, mem_univ_pi]
      constructor
      · rintro ⟨h0, hoth⟩
        refine ⟨x.ofLp, fun i ↦ ?_, rfl⟩
        split_ifs with hi
        · subst hi; exact h0
        · exact hoth i hi
      · rintro ⟨v, hv, rfl⟩
        refine ⟨?_, fun i hi ↦ ?_⟩
        · simpa using hv i₀
        · simpa [hi] using hv i
    rw [heq]
    exact (isCompact_univ_pi fun i ↦ by split_ifs <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  have hB_conv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    simp only [B, A₂, Set.mem_ofPred_eq, mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    exact ⟨⟨by nlinarith, by nlinarith⟩, fun i hi ↦ ⟨by nlinarith [hx.2 i hi, hy.2 i hi],
      by nlinarith [hx.2 i hi, hy.2 i hi]⟩⟩
  have hB_ne : B.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then (3 / 2 : ℝ) else 0), ?_⟩
    simp only [B, A₂, Set.mem_ofPred_eq, mem_Icc]
    exact ⟨⟨by norm_num, by norm_num⟩, fun i hi ↦ by simp [hi]⟩
  have hA_int : (interior A).Nonempty := by
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | x.ofLp i₀ ∈ Ioo (1 : ℝ) 2 ∧ ∀ i ≠ i₀, x.ofLp i ∈ Ioo (-1 : ℝ) 1}
    have hU_open : IsOpen U := by
      have heq : U = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) ⁻¹'
          (if i = i₀ then Ioo (1 : ℝ) 2 else Ioo (-1 : ℝ) 1) := by
        ext x
        simp only [U, Set.mem_ofPred_eq, mem_iInter, mem_preimage]
        constructor
        · rintro ⟨h0, hoth⟩ i
          split_ifs with hi
          · subst hi; exact h0
          · exact hoth i hi
        · intro hall
          exact ⟨by simpa using hall i₀, fun i hi ↦ by simpa [hi] using hall i⟩
      rw [heq]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous
      have hiso : IsOpen (if i = i₀ then Ioo (1 : ℝ) 2 else Ioo (-1 : ℝ) 1) := by
        split_ifs <;> exact isOpen_Ioo
      exact hiso.preimage hcont
    have hU_sub : U ⊆ A := fun x hx ↦ Or.inr ⟨Ioo_subset_Icc_self hx.1,
      fun i hi ↦ Ioo_subset_Icc_self (hx.2 i hi)⟩
    refine ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then (3 / 2 : ℝ) else 0), mem_interior.mpr
      ⟨U, hU_sub, hU_open, ?_⟩⟩
    simp only [U, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num⟩, fun i hi ↦ by simp [hi]⟩
  have hkerA_empty : Convex.starKernel A = ∅ := by
    ext x
    simp only [Convex.mem_starKernel_iff, mem_empty_iff_false, iff_false]
    intro hx
    let qneg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = i₀ then (-1 : ℝ) else 0)
    let qpos : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0)
    have hqneg : qneg ∈ A := Or.inl ⟨⟨by norm_num [qneg], by norm_num [qneg]⟩,
      fun i hi ↦ by simp [qneg, hi]⟩
    have hqpos : qpos ∈ A := Or.inr ⟨⟨by norm_num [qpos], by norm_num [qpos]⟩,
      fun i hi ↦ by simp [qpos, hi]⟩
    have hxm : x ∈ A := hx.mem ⟨qpos, hqpos⟩
    rcases hxm with ⟨hx1, _⟩ | ⟨hx1, _⟩
    · have hden : (0 : ℝ) < 1 - x.ofLp i₀ := by linarith [hx1.2]
      have hneg_nn : 0 ≤ -x.ofLp i₀ / (1 - x.ofLp i₀) :=
        div_nonneg (by linarith [hx1.2]) hden.le
      have hsum1 : 1 / (1 - x.ofLp i₀) + (-x.ofLp i₀ / (1 - x.ofLp i₀)) = 1 := by
        rw [← add_div, ← sub_eq_add_neg, div_self hden.ne']
      have hcomb := hx hqpos (div_nonneg zero_le_one hden.le) hneg_nn hsum1
      have hcoord : (1 / (1 - x.ofLp i₀)) • x + (-x.ofLp i₀ / (1 - x.ofLp i₀)) • qpos ∈ A :=
        hcomb
      have hi0 : ((1 / (1 - x.ofLp i₀)) • x +
          (-x.ofLp i₀ / (1 - x.ofLp i₀)) • qpos).ofLp i₀ = 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qpos, ↓reduceIte]
        field_simp [hden.ne']
        ring
      rcases hcoord with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hi0] at h1; linarith [h1.1, h1.2]
      · rw [hi0] at h1; linarith [h1.1, h1.2]
    · have hden : (0 : ℝ) < x.ofLp i₀ + 1 := by linarith [hx1.1]
      have hcomb := hx hqneg (div_nonneg zero_le_one hden.le)
        (div_nonneg (by linarith [hx1.1]) hden.le) (by
          rw [← add_div, add_comm (1 : ℝ), div_self hden.ne'])
      have hcoord : (1 / (x.ofLp i₀ + 1)) • x + (x.ofLp i₀ / (x.ofLp i₀ + 1)) • qneg ∈ A :=
        hcomb
      have hi0 : ((1 / (x.ofLp i₀ + 1)) • x +
          (x.ofLp i₀ / (x.ofLp i₀ + 1)) • qneg).ofLp i₀ = 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, qneg, ↓reduceIte]
        field_simp [hden.ne']
        ring
      rcases hcoord with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hi0] at h1; linarith [h1.1, h1.2]
      · rw [hi0] at h1; linarith [h1.1, h1.2]
  have hBA : B ⊂ A := by
    refine ⟨subset_union_right, fun hsub ↦ ?_⟩
    have hqneg : WithLp.toLp 2 (fun i ↦ if i = i₀ then (-1 : ℝ) else 0) ∈ A :=
      Or.inl ⟨⟨by norm_num, by norm_num⟩, fun i hi ↦ by simp [hi]⟩
    have hmem := hsub hqneg
    have hge1 : (1 : ℝ) ≤ -1 := by simpa [B, A₂] using hmem.1.1
    linarith
  refine ⟨A, B, hA₁_cpt.union hA₂_cpt, hA_int, ?_, hB_ne, hB_conv, hBA, ?_⟩
  · rintro ⟨x, hx⟩
    have hmem : x ∈ Convex.starKernel A := Convex.mem_starKernel_iff.mpr hx
    rw [hkerA_empty] at hmem
    exact hmem
  · rw [union_eq_left.mpr subset_union_right, inter_eq_right.mpr subset_union_right,
      hkerA_empty, Convex.starKernel_eq_self hB_conv hB_ne]
    exact ⟨empty_subset B, fun h ↦ by obtain ⟨x, hx⟩ := hB_ne; exact h hx⟩

end KernelOperations

/-! ### Erratum Counterexample for Unrepaired Lemma 5 -/

section Lemma5Counterexample

/-- Polynomial family in `ℝ²` with intersecting active faces at `(2, 0)` and non-vanishing
active gradients: `g₀(x, y) = 1 + y + (x - 2)²(x² - 1)` and
`g₁(x, y) = 1 - y + (x - 2)²(x² - 1)`. -/
noncomputable def cornerCounterexamplePolys : Fin 2 → MvPolynomial (Fin 2) ℝ
  | ⟨0, _⟩ => 1 + X 1 + (X 0 - 2) ^ 2 * (X 0 ^ 2 - 1)
  | ⟨1, _⟩ => 1 - X 1 + (X 0 - 2) ^ 2 * (X 0 ^ 2 - 1)

/-- Counterexample showing `tangentKernel g ⊆ Convex.starKernel (semialgebraicSet g)` fails
when active boundary faces meet at a corner: for `g = cornerCounterexamplePolys` in `ℝ²`,
`semialgebraicSet g` is compact with `0 ∈ interior (semialgebraicSet g)` and non-vanishing
active gradients `polyGrad (g i) q ≠ 0` on every `q ∈ activeBoundary g i`, yet
`0 ∈ tangentKernel g` while `0 ∉ Convex.starKernel (semialgebraicSet g)`. -/
theorem tangentKernel_not_subset_starKernel_of_corner_boundary :
    IsCompact (semialgebraicSet cornerCounterexamplePolys) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (semialgebraicSet cornerCounterexamplePolys) ∧
    (∀ (i : Fin 2) (q : EuclideanSpace ℝ (Fin 2)),
      q ∈ activeBoundary cornerCounterexamplePolys i →
        polyGrad (cornerCounterexamplePolys i) q ≠ 0) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ tangentKernel cornerCounterexamplePolys ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      Convex.starKernel (semialgebraicSet cornerCounterexamplePolys) := by
  let g := cornerCounterexamplePolys
  let Xset := semialgebraicSet g
  have hg0_eval : ∀ q : EuclideanSpace ℝ (Fin 2),
      evalPoly (g 0) q = 1 + q.ofLp 1 + (q.ofLp 0 - 2) ^ 2 * (q.ofLp 0 ^ 2 - 1) := by
    intro q
    simp [g, cornerCounterexamplePolys, evalPoly_def]
  have hg1_eval : ∀ q : EuclideanSpace ℝ (Fin 2),
      evalPoly (g 1) q = 1 - q.ofLp 1 + (q.ofLp 0 - 2) ^ 2 * (q.ofLp 0 ^ 2 - 1) := by
    intro q
    simp [g, cornerCounterexamplePolys, evalPoly_def]
  have hx_bounds_of_mem : ∀ q ∈ Xset,
      q.ofLp 0 ∈ Icc (-1 : ℝ) 2 ∧ q.ofLp 1 ∈ Icc (-9 : ℝ) 9 := by
    intro q hq
    have h0 : evalPoly (g 0) q ≤ 1 := hq 0
    have h1 : evalPoly (g 1) q ≤ 1 := hq 1
    rw [hg0_eval] at h0
    rw [hg1_eval] at h1
    set x : ℝ := q.ofLp 0
    have hprod_le : (x - 2) ^ 2 * (x ^ 2 - 1) ≤ 0 := by linarith
    have hx_bounds : x ∈ Icc (-1 : ℝ) 2 := by
      have hfac : (x - 2) ^ 2 * (x ^ 2 - 1) = (x - 2) ^ 2 * ((x - 1) * (x + 1)) := by ring
      rw [hfac] at hprod_le
      constructor <;> by_contra hbad <;> push Not at hbad
      · have hsq_pos : 0 < (x - 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
        have hmul_pos : 0 < (x - 1) * (x + 1) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        nlinarith
      · have hsq_pos : 0 < (x - 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
        have hmul_pos : 0 < (x - 1) * (x + 1) := mul_pos (by linarith) (by linarith)
        nlinarith
    have h_abs_f : -((x - 2) ^ 2 * (x ^ 2 - 1)) ≤ 9 := by
      rcases le_total 1 x with hx_ge1 | hx_le1
      · have hpos : 0 ≤ (x - 2) ^ 2 * (x ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by nlinarith)
        linarith
      · have hsq1 : (x - 2) ^ 2 ≤ 9 := by nlinarith [hx_bounds.1]
        have hsq2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx_bounds.1]
        have heq : -(x - 2) ^ 2 * (x ^ 2 - 1) = (x - 2) ^ 2 * (1 - x ^ 2) := by ring
        nlinarith
    refine ⟨hx_bounds, by linarith, by linarith⟩
  have hX_compact : IsCompact Xset := by
    have hsub : Xset ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10 := by
      intro q hq
      obtain ⟨hx0, hx1⟩ := hx_bounds_of_mem q hq
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 2, ‖q.ofLp i‖ ^ 2 ≤ 10 ^ 2 := by
        rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have h0 : q.ofLp 0 ^ 2 ≤ 4 := by nlinarith [hx0.1, hx0.2]
        have h1 : q.ofLp 1 ^ 2 ≤ 81 := by nlinarith [hx1.1, hx1.2]
        linarith
      calc √(∑ i : Fin 2, ‖q.ofLp i‖ ^ 2) ≤ √(10 ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 10 := Real.sqrt_sq (by norm_num)
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 10).of_isClosed_subset
      (isClosed_semialgebraicSet g) hsub
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Xset := by
    have hopen : IsOpen (⋂ i : Fin 2, (evalPoly (g i)) ⁻¹' Iio 1) :=
      isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (continuous_evalPoly (g i))
    have hsub : (⋂ i : Fin 2, (evalPoly (g i)) ⁻¹' Iio 1) ⊆ Xset := by
      intro y hy i
      simp only [mem_iInter, mem_preimage, mem_Iio] at hy
      exact (hy i).le
    refine mem_interior.mpr ⟨_, hsub, hopen, ?_⟩
    simp only [mem_iInter, mem_preimage, mem_Iio]
    intro i
    fin_cases i
    · change evalPoly (g 0) 0 < 1
      rw [hg0_eval]; norm_num
    · change evalPoly (g 1) 0 < 1
      rw [hg1_eval]; norm_num
  have hpd1_poly : MvPolynomial.pderiv (1 : Fin 2)
      ((X (0 : Fin 2) - 2) ^ 2 * (X 0 ^ 2 - 1) : MvPolynomial (Fin 2) ℝ) = 0 := by
    have hA : MvPolynomial.pderiv (1 : Fin 2) (X (0 : Fin 2) - 2 : MvPolynomial (Fin 2) ℝ) = 0 := by
      rw [map_sub, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        show (2 : MvPolynomial (Fin 2) ℝ) = C 2 from (map_ofNat C 2).symm, MvPolynomial.pderiv_C,
        sub_zero]
    have hB : MvPolynomial.pderiv (1 : Fin 2) (X (0 : Fin 2) ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
        0 := by
      rw [map_sub, pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne
        (by decide : (0 : Fin 2) ≠ 1), zero_mul, mul_zero, add_zero, MvPolynomial.pderiv_one,
        sub_zero]
    rw [MvPolynomial.pderiv_mul, pow_two, MvPolynomial.pderiv_mul, hA, hB]
    simp
  have hgrad_ne : ∀ (i : Fin 2) (q : EuclideanSpace ℝ (Fin 2)),
      q ∈ activeBoundary g i → polyGrad (g i) q ≠ 0 := by
    intro i q _ hzero
    have hy : (polyGrad (g i) q).ofLp 1 = 0 := congrArg (fun v ↦ v.ofLp 1) hzero
    rw [polyGrad_apply] at hy
    fin_cases i
    · have hy0 : evalPoly (MvPolynomial.pderiv (1 : Fin 2) (g 0)) q = 0 := hy
      have hp1 : MvPolynomial.pderiv (1 : Fin 2) (g 0) = 1 := by
        simp only [g, cornerCounterexamplePolys]
        rw [map_add, map_add, MvPolynomial.pderiv_one, MvPolynomial.pderiv_X_self, hpd1_poly,
          zero_add, add_zero]
      rw [hp1, evalPoly_one] at hy0
      norm_num at hy0
    · have hy1 : evalPoly (MvPolynomial.pderiv (1 : Fin 2) (g 1)) q = 0 := hy
      have hp1 : MvPolynomial.pderiv (1 : Fin 2) (g 1) = -1 := by
        simp only [g, cornerCounterexamplePolys]
        rw [map_add, map_sub, MvPolynomial.pderiv_one, MvPolynomial.pderiv_X_self, hpd1_poly,
          zero_sub, add_zero]
      rw [hp1, evalPoly_neg, evalPoly_one] at hy1
      norm_num at hy1
  have h0_tangent : (0 : EuclideanSpace ℝ (Fin 2)) ∈ tangentKernel g := by
    intro i q hq
    rw [zero_sub, inner_polyGrad]
    have hq_mem : q ∈ Xset := activeBoundary_subset_semialgebraicSet g i hq
    have hq_eq : evalPoly (g i) q = 1 := hq.1
    have hq_le : evalPoly (g 0) q ≤ 1 ∧ evalPoly (g 1) q ≤ 1 := ⟨hq_mem 0, hq_mem 1⟩
    set x : ℝ := q.ofLp 0
    set y : ℝ := q.ofLp 1
    have hprod_le : (x - 2) ^ 2 * (x ^ 2 - 1) ≤ 0 := by
      have h0 := hq_le.1; have h1 := hq_le.2
      rw [hg0_eval] at h0; rw [hg1_eval] at h1
      linarith
    have hx_case : x = 2 ∨ x ∈ Icc (-1 : ℝ) 1 := by
      have hx0 := (hx_bounds_of_mem q hq_mem).1
      rcases eq_or_ne x 2 with hx2 | hne2
      · exact Or.inl hx2
      · right
        refine ⟨hx0.1, ?_⟩
        by_contra hgt1
        push Not at hgt1
        have hpos : 0 < (x - 2) ^ 2 * (x ^ 2 - 1) :=
          mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne2)) (by nlinarith)
        linarith
    have hc2 : (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 := map_ofNat C 2
    have hc3 : (C (3 : ℝ) : MvPolynomial (Fin 2) ℝ) = 3 := map_ofNat C 3
    have hc4 : (C (4 : ℝ) : MvPolynomial (Fin 2) ℝ) = 4 := map_ofNat C 4
    have hc6 : (C (6 : ℝ) : MvPolynomial (Fin 2) ℝ) = 6 := map_ofNat C 6
    have hc12 : (C (12 : ℝ) : MvPolynomial (Fin 2) ℝ) = 12 := map_ofNat C 12
    have hp0_common : evalPoly (MvPolynomial.pderiv (0 : Fin 2)
        ((X (0 : Fin 2) - 2) ^ 2 * (X 0 ^ 2 - 1) : MvPolynomial (Fin 2) ℝ)) q =
        4 * x ^ 3 - 12 * x ^ 2 + 6 * x + 4 := by
      have heq_p : ((X (0 : Fin 2) - 2) ^ 2 * (X 0 ^ 2 - 1) : MvPolynomial (Fin 2) ℝ) =
          X 0 ^ 4 - C 4 * X 0 ^ 3 + C 3 * X 0 ^ 2 + C 4 * X 0 - C 4 := by
        rw [hc4, hc3]; ring
      have hderiv : MvPolynomial.pderiv (0 : Fin 2)
          ((X (0 : Fin 2) - 2) ^ 2 * (X 0 ^ 2 - 1) : MvPolynomial (Fin 2) ℝ) =
          C 4 * X 0 ^ 3 - C 12 * X 0 ^ 2 + C 6 * X 0 + C 4 := by
        rw [heq_p, map_sub, map_add, map_add, map_sub, MvPolynomial.pderiv_C, sub_zero]
        have hd1 : MvPolynomial.pderiv (0 : Fin 2) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) = 1 :=
          MvPolynomial.pderiv_X_self 0
        have hd2 : MvPolynomial.pderiv (0 : Fin 2) (X (0 : Fin 2) ^ 2 :
            MvPolynomial (Fin 2) ℝ) = C 2 * X 0 := by
          rw [pow_two, MvPolynomial.pderiv_mul, hd1, hc2]; ring
        have hd3 : MvPolynomial.pderiv (0 : Fin 2) (X (0 : Fin 2) ^ 3 :
            MvPolynomial (Fin 2) ℝ) = C 3 * X 0 ^ 2 := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, MvPolynomial.pderiv_mul, hd2, hd1,
            hc2, hc3]
          ring
        have hd4 : MvPolynomial.pderiv (0 : Fin 2) (X (0 : Fin 2) ^ 4 :
            MvPolynomial (Fin 2) ℝ) = C 4 * X 0 ^ 3 := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, MvPolynomial.pderiv_mul, hd3, hd1,
            hc3, hc4]
          ring
        rw [hd4]
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, hd3]
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, hd2]
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, hd1]
        rw [hc2, hc3, hc4, hc6, hc12]
        ring
      rw [hderiv]
      simp only [evalPoly_add, evalPoly_sub, evalPoly_mul, evalPoly_C, evalPoly_pow, evalPoly_X]
      change 4 * x ^ 3 - 12 * x ^ 2 + 6 * x + 4 = _
      ring
    fin_cases i
    · have hq0 : evalPoly (g 0) q = 1 := hq_eq
      have hy_eq : y = -((x - 2) ^ 2 * (x ^ 2 - 1)) := by
        rw [hg0_eval] at hq0
        linarith
      have hp0 : evalPoly (MvPolynomial.pderiv (0 : Fin 2) (g 0)) q =
          4 * x ^ 3 - 12 * x ^ 2 + 6 * x + 4 := by
        have hsum : MvPolynomial.pderiv (0 : Fin 2) (g 0) =
            MvPolynomial.pderiv (0 : Fin 2) ((X (0 : Fin 2) - 2) ^ 2 * (X 0 ^ 2 - 1)) := by
          simp [g, cornerCounterexamplePolys,
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        rw [hsum, hp0_common]
      have hp1 : evalPoly (MvPolynomial.pderiv (1 : Fin 2) (g 0)) q = 1 := by
        have hsum : MvPolynomial.pderiv (1 : Fin 2) (g 0) = 1 := by
          simp only [g, cornerCounterexamplePolys]
          rw [map_add, map_add, MvPolynomial.pderiv_one, MvPolynomial.pderiv_X_self, hpd1_poly,
            zero_add, add_zero]
        rw [hsum, evalPoly_one]
      change ∑ k : Fin 2, evalPoly (MvPolynomial.pderiv k (g 0)) q * (-q).ofLp k ≤ 0
      rw [Fin.sum_univ_two, hp0, hp1]
      simp only [PiLp.neg_apply]
      change (4 * x ^ 3 - 12 * x ^ 2 + 6 * x + 4) * (-x) + 1 * (-y) ≤ 0
      rw [hy_eq]
      have hpoly : (4 * x ^ 3 - 12 * x ^ 2 + 6 * x + 4) * (-x) +
          1 * -(-((x - 2) ^ 2 * (x ^ 2 - 1))) =
          -4 * x ^ 2 * (x - 1) ^ 2 + (x ^ 4 + x ^ 2 - 4) := by ring
      rw [hpoly]
      rcases hx_case with hx2 | hx_Icc
      · rw [hx2]; norm_num
      · have h1 : -4 * x ^ 2 * (x - 1) ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg (x * (x - 1))]
        have h2 : x ^ 4 + x ^ 2 - 4 ≤ -2 := by
          have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx_Icc.1, hx_Icc.2]
          nlinarith
        linarith
    · have hq1 : evalPoly (g 1) q = 1 := hq_eq
      have hy_eq : y = (x - 2) ^ 2 * (x ^ 2 - 1) := by
        rw [hg1_eval] at hq1
        linarith
      have hp0 : evalPoly (MvPolynomial.pderiv (0 : Fin 2) (g 1)) q =
          4 * x ^ 3 - 12 * x ^ 2 + 6 * x + 4 := by
        have hsum : MvPolynomial.pderiv (0 : Fin 2) (g 1) =
            MvPolynomial.pderiv (0 : Fin 2) ((X (0 : Fin 2) - 2) ^ 2 * (X 0 ^ 2 - 1)) := by
          simp [g, cornerCounterexamplePolys,
            MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        rw [hsum, hp0_common]
      have hp1 : evalPoly (MvPolynomial.pderiv (1 : Fin 2) (g 1)) q = -1 := by
        have hsum : MvPolynomial.pderiv (1 : Fin 2) (g 1) = -1 := by
          simp only [g, cornerCounterexamplePolys]
          rw [map_add, map_sub, MvPolynomial.pderiv_one, MvPolynomial.pderiv_X_self, hpd1_poly,
            zero_sub, add_zero]
        rw [hsum, evalPoly_neg, evalPoly_one]
      change ∑ k : Fin 2, evalPoly (MvPolynomial.pderiv k (g 1)) q * (-q).ofLp k ≤ 0
      rw [Fin.sum_univ_two, hp0, hp1]
      simp only [PiLp.neg_apply]
      change (4 * x ^ 3 - 12 * x ^ 2 + 6 * x + 4) * (-x) + (-1) * (-y) ≤ 0
      rw [hy_eq]
      have hpoly : (4 * x ^ 3 - 12 * x ^ 2 + 6 * x + 4) * (-x) +
          (-1) * -((x - 2) ^ 2 * (x ^ 2 - 1)) =
          -4 * x ^ 2 * (x - 1) ^ 2 + (x ^ 4 + x ^ 2 - 4) := by ring
      rw [hpoly]
      rcases hx_case with hx2 | hx_Icc
      · rw [hx2]; norm_num
      · have h1 : -4 * x ^ 2 * (x - 1) ^ 2 ≤ 0 := by
          nlinarith [sq_nonneg (x * (x - 1))]
        have h2 : x ^ 4 + x ^ 2 - 4 ≤ -2 := by
          have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx_Icc.1, hx_Icc.2]
          nlinarith
        linarith
  have h0_not_ker : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Convex.starKernel Xset := by
    intro h0k
    let q2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    have hq2_mem : q2 ∈ Xset := by
      intro i
      fin_cases i
      · change evalPoly (g 0) q2 ≤ 1
        rw [hg0_eval]; norm_num [q2]
      · change evalPoly (g 1) q2 ≤ 1
        rw [hg1_eval]; norm_num [q2]
    have hmid := (Convex.mem_starKernel_iff_forall_Icc.mp h0k) q2 hq2_mem (1 / 4 : ℝ)
      ⟨by norm_num, by norm_num⟩
    have h0_val := hmid 0
    rw [hg0_eval] at h0_val
    simp [q2] at h0_val
    norm_num at h0_val
  exact ⟨hX_compact, h0_int, hgrad_ne, h0_tangent, h0_not_ker⟩

end Lemma5Counterexample

/-! ### Intended-Domain `FindSupportFeasible` Witness -/

section FindSupportWitness

/-- Concrete intended-domain witness for `FindSupportFeasible`: on the unit disk
`𝒳 = {x ∈ ℝ² | x₀² + x₁² ≤ 1}` (`m = 1`, `g₀ = X₀² + X₁²`), both the origin and the non-origin
interior point `x_k = (1/2, 0)` are feasible for `FindSupport`, using the free equality
multiplier `lam 0 0 = -1`:
`-∇ g₀(x)ᵀ(x_k - x) - (-1)(1 - (x₀² + x₁²)) = (x₀ - 1/2)² + x₁² + (√3 / 2)² ∈ Σ[x]`. -/
theorem unitDisk_findSupportFeasible_witness :
    let g : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2
    let xk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    FindSupportFeasible g xk := by
  intro g xk
  refine ⟨fun _ _ ↦ -1, fun i j hji ↦ absurd (Subsingleton.elim j i) hji, fun i ↦ ?_⟩
  fin_cases i
  have hid : tangentPoly (g 0) xk - ∑ j : Fin 1, (-1 : MvPolynomial (Fin 2) ℝ) * (1 - g j) =
      (X 0 - C (1 / 2 : ℝ)) ^ 2 + X 1 ^ 2 + C (Real.sqrt (3 / 4)) ^ 2 := by
    simp only [g, xk, tangentPoly_def, Fin.sum_univ_two, Fin.sum_univ_one]
    have hc2 : (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 := map_ofNat C 2
    have h0 : MvPolynomial.pderiv (0 : Fin 2) (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
        C 2 * X 0 := by
      rw [map_add, pow_two, pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        hc2]
      ring
    have h1 : MvPolynomial.pderiv (1 : Fin 2) (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
        C 2 * X 1 := by
      rw [map_add, pow_two, pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        hc2]
      ring
    rw [h0, h1]
    have hsq : (C (Real.sqrt (3 / 4 : ℝ)) : MvPolynomial (Fin 2) ℝ) ^ 2 = C (3 / 4 : ℝ) := by
      rw [← map_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero,
      sub_zero]
    have hhalf : X (0 : Fin 2) * C (1 / 2 : ℝ) * 2 = X 0 := by
      have h1 : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2 = 1 := by
        rw [← hc2, ← map_mul]; norm_num
      calc X (0 : Fin 2) * C (1 / 2 : ℝ) * 2 = X 0 * (C (1 / 2 : ℝ) * 2) := by ring
        _ = X 0 := by rw [h1, mul_one]
    have hfour : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) ^ 2 + C (3 / 4 : ℝ) = 1 := by
      rw [← map_pow, ← map_add]
      norm_num
    have hlhs : (C (2 : ℝ) * X 0 * (X 0 - C (1 / 2 : ℝ)) + C 2 * X 1 * X 1) -
          (-1 : MvPolynomial (Fin 2) ℝ) * (1 - (X 0 ^ 2 + X 1 ^ 2)) =
        1 - X 0 + X 0 ^ 2 + X 1 ^ 2 := by
      have hid1 : (C (2 : ℝ) * X 0 * (X 0 - C (1 / 2 : ℝ)) + C 2 * X 1 * X 1) -
            (-1 : MvPolynomial (Fin 2) ℝ) * (1 - (X 0 ^ 2 + X 1 ^ 2)) =
          1 - X 0 * C (1 / 2 : ℝ) * 2 + X 0 ^ 2 + X 1 ^ 2 := by
        rw [hc2]; ring
      rw [hid1, hhalf]
    have hrhs : (X (0 : Fin 2) - C (1 / 2 : ℝ)) ^ 2 + X 1 ^ 2 + C (3 / 4 : ℝ) =
        1 - X 0 + X 0 ^ 2 + X 1 ^ 2 := by
      have hid2 : (X (0 : Fin 2) - C (1 / 2 : ℝ)) ^ 2 + X 1 ^ 2 + C (3 / 4 : ℝ) =
          (C (1 / 2 : ℝ) ^ 2 + C (3 / 4 : ℝ)) - X 0 * C (1 / 2 : ℝ) * 2 +
            X 0 ^ 2 + X 1 ^ 2 := by
        ring
      rw [hid2, hfour, hhalf]
    exact hlhs.trans hrhs.symm
  rw [hid, pow_two, pow_two, pow_two]
  exact IsSumSq.add (IsSumSq.add (IsSumSq.mul_self _) (IsSumSq.mul_self _)) (IsSumSq.mul_self _)

/-- Concrete intended-domain witness for `FindSupportBoundedFeasible` and
`findSupportBounded_sSup_mono`: on the unit disk (`g₀ = X₀² + X₁²`), `x_k = (1/2, 0)` is feasible
at multiplier half-degree `d = 0`, and for direction `c = (1, 0)` and `d₁ = 0 ≤ 1 = d₂` both the
nonemptiness and `BddAbove` hypotheses of `findSupportBounded_sSup_mono` hold. -/
theorem unitDisk_findSupportBounded_witness :
    let g : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ X 0 ^ 2 + X 1 ^ 2
    let xk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    FindSupportBoundedFeasible g 0 xk ∧
      sSup ((fun x ↦ inner ℝ c x) ''
        {x : EuclideanSpace ℝ (Fin 2) | FindSupportBoundedFeasible g 0 x}) ≤
      sSup ((fun x ↦ inner ℝ c x) ''
        {x : EuclideanSpace ℝ (Fin 2) | FindSupportBoundedFeasible g 1 x}) := by
  intro g xk c
  have hfeas0 : FindSupportBoundedFeasible g 0 xk := by
    refine ⟨fun _ _ ↦ -1, fun i ↦ ?_, fun i j hji ↦ absurd (Subsingleton.elim j i) hji, ?_⟩
    · rw [show (-1 : MvPolynomial (Fin 2) ℝ) = C (-1 : ℝ) by simp, MvPolynomial.totalDegree_C]
    · intro i
      fin_cases i
      have hid : tangentPoly (g 0) xk - ∑ j : Fin 1, (-1 : MvPolynomial (Fin 2) ℝ) * (1 - g j) =
          (X 0 - C (1 / 2 : ℝ)) ^ 2 + X 1 ^ 2 + C (Real.sqrt (3 / 4)) ^ 2 := by
        simp only [g, xk, tangentPoly_def, Fin.sum_univ_two, Fin.sum_univ_one]
        have hc2 : (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 := map_ofNat C 2
        have h0 : MvPolynomial.pderiv (0 : Fin 2)
            (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = C 2 * X 0 := by
          rw [map_add, pow_two, pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
            hc2]
          ring
        have h1 : MvPolynomial.pderiv (1 : Fin 2)
            (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = C 2 * X 1 := by
          rw [map_add, pow_two, pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
            hc2]
          ring
        rw [h0, h1]
        have hsq : (C (Real.sqrt (3 / 4 : ℝ)) : MvPolynomial (Fin 2) ℝ) ^ 2 = C (3 / 4 : ℝ) := by
          rw [← map_pow, Real.sq_sqrt (by norm_num)]
        rw [hsq]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_zero,
          sub_zero]
        have hhalf : X (0 : Fin 2) * C (1 / 2 : ℝ) * 2 = X 0 := by
          have h1' : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2 = 1 := by
            rw [← hc2, ← map_mul]; norm_num
          calc X (0 : Fin 2) * C (1 / 2 : ℝ) * 2 = X 0 * (C (1 / 2 : ℝ) * 2) := by ring
            _ = X 0 := by rw [h1', mul_one]
        have hfour : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) ^ 2 + C (3 / 4 : ℝ) = 1 := by
          rw [← map_pow, ← map_add]; norm_num
        have hlhs : (C (2 : ℝ) * X 0 * (X 0 - C (1 / 2 : ℝ)) + C 2 * X 1 * X 1) -
              (-1 : MvPolynomial (Fin 2) ℝ) * (1 - (X 0 ^ 2 + X 1 ^ 2)) =
            1 - X 0 + X 0 ^ 2 + X 1 ^ 2 := by
          have hid1 : (C (2 : ℝ) * X 0 * (X 0 - C (1 / 2 : ℝ)) + C 2 * X 1 * X 1) -
                (-1 : MvPolynomial (Fin 2) ℝ) * (1 - (X 0 ^ 2 + X 1 ^ 2)) =
              1 - X 0 * C (1 / 2 : ℝ) * 2 + X 0 ^ 2 + X 1 ^ 2 := by
            rw [hc2]; ring
          rw [hid1, hhalf]
        have hrhs : (X (0 : Fin 2) - C (1 / 2 : ℝ)) ^ 2 + X 1 ^ 2 + C (3 / 4 : ℝ) =
            1 - X 0 + X 0 ^ 2 + X 1 ^ 2 := by
          have hid2 : (X (0 : Fin 2) - C (1 / 2 : ℝ)) ^ 2 + X 1 ^ 2 + C (3 / 4 : ℝ) =
              (C (1 / 2 : ℝ) ^ 2 + C (3 / 4 : ℝ)) - X 0 * C (1 / 2 : ℝ) * 2 +
                X 0 ^ 2 + X 1 ^ 2 := by
            ring
          rw [hid2, hfour, hhalf]
        exact hlhs.trans hrhs.symm
      rw [hid, pow_two, pow_two, pow_two]
      exact IsSumSq.add (IsSumSq.add (IsSumSq.mul_self _) (IsSumSq.mul_self _))
        (IsSumSq.mul_self _)
  refine ⟨hfeas0, findSupportBounded_sSup_mono c (by decide : (0 : ℕ) ≤ 1) ⟨xk, hfeas0⟩ ?_⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have htan : x ∈ tangentKernel g := hx.toFindSupportFeasible.mem_tangentKernel
  have hq : WithLp.toLp 2 ![1, 0] ∈ activeBoundary g 0 := by
    refine ⟨?_, fun j ↦ ?_⟩
    · simp [g]
    · fin_cases j; simp [g]
  have hineq : inner ℝ (polyGrad (g 0) (WithLp.toLp 2 ![1, 0]))
      (x - WithLp.toLp 2 ![1, 0]) ≤ 0 := htan 0 (WithLp.toLp 2 ![1, 0]) hq
  have hc2 : (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 := map_ofNat C 2
  have h0 : MvPolynomial.pderiv (0 : Fin 2)
      (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = C 2 * X 0 := by
    rw [map_add, pow_two, pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), hc2]
    ring
  have h1 : MvPolynomial.pderiv (1 : Fin 2)
      (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = C 2 * X 1 := by
    rw [map_add, pow_two, pow_two, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), hc2]
    ring
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hineq
  simp only [polyGrad_apply, g, h0, h1, evalPoly_mul, evalPoly_C, evalPoly_X, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero] at hineq
  change (x.ofLp 0 - 1) * (2 * 1) + (x.ofLp 1 - 0) * 0 ≤ 0 at hineq
  dsimp only
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  change x.ofLp 0 * 1 + x.ofLp 1 * 0 ≤ 1
  linarith

end FindSupportWitness

end Papers.arxiv_2203_13071
