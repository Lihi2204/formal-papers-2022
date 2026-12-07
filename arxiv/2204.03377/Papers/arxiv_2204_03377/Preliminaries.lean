module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Miller,
   "The $\mathcal{R}$-height of semigroups and their bi-ideals", arXiv:2204.03377 (v2),
   https://arxiv.org/abs/2204.03377v2. Original paper copyright (c) 2022 Craig Miller, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.GroupTheory.Semigroup.RHeight

/-!
# $\mathcal{R}$-Height Preliminaries and Elementary Chain Lemmas

This module formalizes Section 2 (`sec:preliminaries`) of Craig Miller,
*"The $\mathcal{R}$-height of semigroups and their bi-ideals"* (`arXiv:2204.03377v2`), establishing
the elementary results on chains of $\mathcal{R}$-classes, minimal ideals, kernels, and bi-ideals:

1. **Strict $\mathcal{R}$-order helpers**: transitivity and subsemigroup inheritance
   for the strict preorder $a <_S b$.
2. **Existence of extremal $\mathcal{R}$-classes and kernel**: for any nonempty semigroup $S$
   with finite $\mathcal{R}$-height, $S$ has a maximal $\mathcal{R}$-class, a minimal
   $\mathcal{R}$-class, and a kernel $K(S)$ (`exists_max_min_greenRPoset_and_isKernel`).
3. **Semigroups of $\mathcal{R}$-height $1$**: $\HR(S) = 1$ holds if and only if $S$ is the union of
   its minimal right ideals (`rHeight_eq_one_iff_eq_sUnion_minimalRightIdeals`).
4. **Bi-ideal strict chains anchored in the kernel**: any bi-ideal $B$ with $\HR(B) \ge n \ge 1$ in
   a semigroup $S$ with finite $\mathcal{R}$-height admits a strict chain
   $b_1 <_B b_2 <_B \dots <_B b_n$ with $b_1 \in K(S)$
   (`biIdeal_exists_strictMono_fin_head_mem_kernel`).
5. **Local-right-identity and completely simple kernel inheritance**: equivalence of $\le_B$ and
   $<_B$ with $\le_S$ and $<_S$ on elements with local right identities and on $B \cap K(S)$ when
   $K(S)$ is completely simple (`biIdeal_greenRLE_and_greenRLT_iff_of_lri`,
   `biIdeal_greenRLE_and_greenRLT_iff_of_kernel_cs`).

## Main declarations

- `Papers.arxiv_2204_03377.exists_isMax_greenRPoset_of_rHeight_ne_top`,
  `Papers.arxiv_2204_03377.exists_isMin_greenRPoset_of_rHeight_ne_top`,
  `Papers.arxiv_2204_03377.exists_isKernel_of_rHeight_ne_top`,
  `Papers.arxiv_2204_03377.exists_max_min_greenRPoset_and_isKernel`.
- `Papers.arxiv_2204_03377.rHeight_eq_one_iff_eq_sUnion_minimalRightIdeals`,
  `Papers.arxiv_2204_03377.rHeight_eq_one_iff_forall_isMinimalRightIdealSet`.
- `Papers.arxiv_2204_03377.biIdeal_exists_strictMono_fin_head_mem_kernel`.
- `Papers.arxiv_2204_03377.biIdeal_greenRLE_and_greenRLT_iff_of_lri`,
  `Papers.arxiv_2204_03377.biIdeal_greenRLE_and_greenRLT_iff_of_kernel_cs`.

## Source correspondence

- `main.tex` (`arXiv:2204.03377v2`, Section 2):
  - `\label{max+min}`: `Papers.arxiv_2204_03377.exists_max_min_greenRPoset_and_isKernel`.
  - `\label{R-height1}`:
    `Papers.arxiv_2204_03377.rHeight_eq_one_iff_eq_sUnion_minimalRightIdeals`.
  - `\label{bi-ideal chain}`:
    `Papers.arxiv_2204_03377.biIdeal_exists_strictMono_fin_head_mem_kernel`.
  - `\label{lem:lri}`: `Papers.arxiv_2204_03377.biIdeal_greenRLE_and_greenRLT_iff_of_lri`.
  - `\label{cor:bi-ideal,CS}`:
    `Papers.arxiv_2204_03377.biIdeal_greenRLE_and_greenRLT_iff_of_kernel_cs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03377

open Semigroup

/-! ### 1. Strict $\mathcal{R}$-Order Helper Lemmas -/

section StrictGreenRHelpers

variable {S : Type*} [Semigroup S]

/-- Irreflexivity of the strict $\mathcal{R}$-order on `S`. -/
theorem greenRLT_irrefl (a : S) : ¬ (GreenRLE a a ∧ ¬ GreenRLE a a) :=
  fun h ↦ h.2 h.1

/-- Transitivity of `GreenRLE` followed by strict `<_R`. -/
theorem greenRLT_of_greenRLE_of_greenRLT {a b c : S} (hab : GreenRLE a b)
    (hbc : GreenRLE b c ∧ ¬ GreenRLE c b) : GreenRLE a c ∧ ¬ GreenRLE c a :=
  ⟨hab.trans hbc.1, fun hca ↦ hbc.2 (hca.trans hab)⟩

/-- Transitivity of strict `<_R` followed by `GreenRLE`. -/
theorem greenRLT_of_greenRLT_of_greenRLE {a b c : S} (hab : GreenRLE a b ∧ ¬ GreenRLE b a)
    (hbc : GreenRLE b c) : GreenRLE a c ∧ ¬ GreenRLE c a :=
  ⟨hab.1.trans hbc, fun hca ↦ hab.2 (hbc.trans hca)⟩

/-- Transitivity of the strict $\mathcal{R}$-order on `S`. -/
theorem greenRLT_trans {a b c : S} (hab : GreenRLE a b ∧ ¬ GreenRLE b a)
    (hbc : GreenRLE b c ∧ ¬ GreenRLE c b) : GreenRLE a c ∧ ¬ GreenRLE c a :=
  greenRLT_of_greenRLT_of_greenRLE hab hbc.1

/-- Subsemigroup inclusion maps `GreenRLE` inside a bi-ideal `B` to `GreenRLE` in `S`. -/
theorem biIdeal_greenRLE_val {B : BiIdeal S} {b c : B} (h : GreenRLE b c) :
    GreenRLE (b : S) (c : S) :=
  h.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : B →ₙ* S)

end StrictGreenRHelpers

/-! ### 2. Maximal and Minimal $\mathcal{R}$-Classes and Existence of Kernel -/

section ExtremalRClasses

variable {S : Type*} [Semigroup S]

/-- In a nonempty semigroup $S$ with finite $\mathcal{R}$-height, $S$ has a maximal
$\mathcal{R}$-class. -/
theorem exists_isMax_greenRPoset_of_rHeight_ne_top [Nonempty S] (hfin : rHeight S ≠ ⊤) :
    ∃ cmax : GreenRPoset S, IsMax cmax := by
  obtain ⟨m, hm1, hm_eq⟩ := exists_nat_rHeight_eq (S := S) hfin
  obtain ⟨f, hf⟩ := le_rHeight_iff.mp (hm_eq.symm.le : (m : ℕ∞) ≤ rHeight S)
  let topIdx : Fin m := ⟨m - 1, Nat.sub_lt hm1 Nat.one_pos⟩
  refine ⟨GreenRPoset.mk (f topIdx), fun x hle ↦ ?_⟩
  by_contra hnot
  have hlt : GreenRPoset.mk (f topIdx) < x := lt_of_le_of_ne hle fun hEq ↦ hnot hEq.ge
  obtain ⟨b, rfl⟩ := GreenRPoset.mk_surjective x
  have hm1_not : ¬ ((m + 1 : ℕ) : ℕ∞) ≤ rHeight S := by
    rw [hm_eq]; norm_cast; omega
  apply hm1_not
  refine le_rHeight_iff.mpr ⟨Fin.snoc f b, fun i j hij ↦ ?_⟩
  induction i using Fin.lastCases with
  | last => exact absurd hij (Fin.le_last j).not_gt
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← GreenRPoset.lt_iff]
      by_cases hi_top : i' = topIdx
      · subst hi_top; exact hlt
      · have hne : i'.1 ≠ m - 1 := fun h ↦ hi_top (Fin.ext h)
        have hi_lt := i'.isLt
        have hilt : i' < topIdx := Fin.lt_def.mpr (by change i'.1 < m - 1; omega)
        exact (GreenRPoset.lt_iff.mpr (hf hilt)).trans hlt
    | cast j' =>
      simpa only [Fin.snoc_castSucc] using hf (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- In a nonempty semigroup $S$ with finite $\mathcal{R}$-height, $S$ has a minimal
$\mathcal{R}$-class. -/
theorem exists_isMin_greenRPoset_of_rHeight_ne_top [Nonempty S] (hfin : rHeight S ≠ ⊤) :
    ∃ cmin : GreenRPoset S, IsMin cmin := by
  obtain ⟨m, hm1, hm_eq⟩ := exists_nat_rHeight_eq (S := S) hfin
  obtain ⟨f, hf⟩ := le_rHeight_iff.mp (hm_eq.symm.le : (m : ℕ∞) ≤ rHeight S)
  let botIdx : Fin m := ⟨0, hm1⟩
  refine ⟨GreenRPoset.mk (f botIdx), fun x hle ↦ ?_⟩
  by_contra hnot
  have hlt : x < GreenRPoset.mk (f botIdx) := lt_of_le_of_ne hle fun hEq ↦ hnot hEq.symm.le
  obtain ⟨a, rfl⟩ := GreenRPoset.mk_surjective x
  have hm1_not : ¬ ((m + 1 : ℕ) : ℕ∞) ≤ rHeight S := by
    rw [hm_eq]; norm_cast; omega
  apply hm1_not
  refine le_rHeight_iff.mpr ⟨Fin.cons a f, fun i j hij ↦ ?_⟩
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd hij (lt_irrefl _)
    | succ j' =>
      simp only [Fin.cons_zero, Fin.cons_succ, ← GreenRPoset.lt_iff]
      by_cases hj_bot : j' = botIdx
      · subst hj_bot; exact hlt
      · have hjlt : botIdx < j' := Nat.pos_of_ne_zero fun h ↦ hj_bot (Fin.ext h)
        exact hlt.trans (GreenRPoset.lt_iff.mpr (hf hjlt))
  | succ i' =>
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.succ_pos _).not_gt
    | succ j' =>
      simpa only [Fin.cons_succ] using hf (Fin.succ_lt_succ_iff.mp hij)

/-- In a nonempty semigroup $S$ with finite $\mathcal{R}$-height, $S$ possesses at least one
minimal right ideal. -/
theorem exists_isMinimalRightIdealSet_of_rHeight_ne_top [Nonempty S] (hfin : rHeight S ≠ ⊤) :
    ∃ R : Set S, IsMinimalRightIdealSet R := by
  obtain ⟨cmin, hcmin⟩ := exists_isMin_greenRPoset_of_rHeight_ne_top (S := S) hfin
  obtain ⟨a, rfl⟩ := GreenRPoset.mk_surjective cmin
  exact ⟨rightPrincipalIdeal a,
    (isMinimalRightIdealSet_rightPrincipalIdeal_iff_isMin a).mpr hcmin⟩

/-- In a nonempty semigroup $S$ with finite $\mathcal{R}$-height, $S$ has a kernel $K(S)$. -/
theorem exists_isKernel_of_rHeight_ne_top [Nonempty S] (hfin : rHeight S ≠ ⊤) :
    ∃ K : Set S, IsKernel S K :=
  ⟨⋃₀ {R : Set S | IsMinimalRightIdealSet R},
    sUnion_minimalRightIdeals_isMinimalTwoSidedIdeal
      (exists_isMinimalRightIdealSet_of_rHeight_ne_top hfin)⟩

/-- **Existence of extremal $\mathcal{R}$-classes and kernel**: a nonempty semigroup $S$ with
finite $\mathcal{R}$-height admits a maximal $\mathcal{R}$-class, a minimal $\mathcal{R}$-class,
and a kernel $K(S)$. -/
theorem exists_max_min_greenRPoset_and_isKernel [Nonempty S] (hfin : rHeight S ≠ ⊤) :
    (∃ cmax : GreenRPoset S, IsMax cmax) ∧
      (∃ cmin : GreenRPoset S, IsMin cmin) ∧
      ∃ K : Set S, IsKernel S K :=
  ⟨exists_isMax_greenRPoset_of_rHeight_ne_top hfin,
    exists_isMin_greenRPoset_of_rHeight_ne_top hfin,
    exists_isKernel_of_rHeight_ne_top hfin⟩

/-- Every element of the kernel $K(S)$ of a semigroup $S$ with finite $\mathcal{R}$-height lies in
a minimal $\mathcal{R}$-class of $S$. -/
theorem IsKernel.isMin_greenRPoset_of_rHeight_ne_top [Nonempty S] (hfin : rHeight S ≠ ⊤)
    {K : Set S} (hK : IsKernel S K) {k : S} (hk : k ∈ K) : IsMin (GreenRPoset.mk k) :=
  hK.isMin_greenRPoset_of_exists_isMinimalRightIdealSet
    (exists_isMinimalRightIdealSet_of_rHeight_ne_top hfin) hk

end ExtremalRClasses

/-! ### 3. Semigroups of $\mathcal{R}$-Height $1$ -/

section RHeightOne

variable {S : Type*} [Semigroup S]

/-- A nonempty semigroup $S$ has $\HR(S) = 1$ if and only if every principal right ideal of $S$ is
minimal. -/
theorem rHeight_eq_one_iff_forall_isMinimalRightIdealSet [Nonempty S] :
    rHeight S = 1 ↔ ∀ a : S, IsMinimalRightIdealSet (rightPrincipalIdeal a) := by
  constructor
  · intro h1 a
    rw [isMinimalRightIdealSet_rightPrincipalIdeal_iff_isMin]
    intro x hx
    exact GreenRPoset.mk_surjective x |>.elim fun b hb ↦ by
      subst hb
      exact GreenRPoset.le_iff.mpr (rHeight_le_one_iff.mp h1.le _ _ hx).1
  · intro hmin
    refine le_antisymm (rHeight_le_one_iff.mpr fun a b hab ↦ ?_) one_le_rHeight
    have hminb := (isMinimalRightIdealSet_rightPrincipalIdeal_iff_isMin b).mp (hmin b)
    exact ⟨hminb (GreenRPoset.le_iff.mpr hab), hab⟩

/-- **Characterization of $\HR(S) = 1$**: for a nonempty semigroup $S$, $\HR(S) = 1$ if and only
if $S$ is the union of its minimal right ideals. -/
theorem rHeight_eq_one_iff_eq_sUnion_minimalRightIdeals [Nonempty S] :
    rHeight S = 1 ↔ (Set.univ : Set S) = ⋃₀ {R : Set S | IsMinimalRightIdealSet R} := by
  rw [rHeight_eq_one_iff_forall_isMinimalRightIdealSet]
  constructor
  · intro h
    refine Set.Subset.antisymm (fun a _ ↦ ?_) (Set.subset_univ _)
    exact ⟨rightPrincipalIdeal a, h a, GreenRLE.refl a⟩
  · intro h a
    have ha : a ∈ ⋃₀ {R : Set S | IsMinimalRightIdealSet R} := h ▸ Set.mem_univ a
    obtain ⟨R, hR, haR⟩ := ha
    rwa [← hR.eq_rightPrincipalIdeal haR]

end RHeightOne

/-! ### 4. Bi-Ideal Strict Chains Anchored in the Kernel -/

section BiIdealChain

variable {S : Type*} [Semigroup S]

/-- **Kernel-anchored bi-ideal strict chain**: if $S$ has finite $\mathcal{R}$-height and
$B \le S$ is a bi-ideal with $\HR(B) \ge n \ge 1$, then there exists a strict chain
$b_1 <_B b_2 <_B \dots <_B b_n$ in $B$ with $b_1 \in K(S)$. -/
theorem biIdeal_exists_strictMono_fin_head_mem_kernel (hfin : rHeight S ≠ ⊤) (B : BiIdeal S)
    {n : ℕ} (hn : 1 ≤ n) (hBn : (n : ℕ∞) ≤ rHeight B) :
    ∃ K : Set S, IsKernel S K ∧
      ∃ b : Fin n → B, (b ⟨0, hn⟩ : S) ∈ K ∧
        ∀ ⦃i j : Fin n⦄, i < j → GreenRLE (b i) (b j) ∧ ¬ GreenRLE (b j) (b i) := by
  obtain ⟨a, ha⟩ := le_rHeight_iff.mp hBn
  have hS_ne : Nonempty S := ⟨(a ⟨0, hn⟩ : S)⟩
  obtain ⟨K, hK⟩ := exists_isKernel_of_rHeight_ne_top (S := S) hfin
  refine ⟨K, hK, ?_⟩
  by_cases ha0 : (a ⟨0, hn⟩ : S) ∈ K
  · exact ⟨a, ha0, ha⟩
  · obtain ⟨k, hk⟩ := hK.2.1
    let a0 : B := a ⟨0, hn⟩
    let uS : S := a0.1 * k * a0.1
    have huB : uS ∈ B := B.mul_mul_mem k a0.2 a0.2
    have huK : uS ∈ K := hK.1.mul_right (hK.1.mul_left a0.1 hk) a0.1
    let u : B := ⟨uS, huB⟩
    let b1 : B := a0 * u
    have hb1K : (b1 : S) ∈ K := hK.1.mul_left a0.1 huK
    have hb1_lt : GreenRLE b1 a0 ∧ ¬ GreenRLE a0 b1 := by
      refine ⟨greenRLE_mul_right a0 u, fun h ↦ ha0 ?_⟩
      obtain ⟨w, hw⟩ := greenRLE_iff.mp h
      cases w with
      | one =>
        have hEq := congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hw))
        exact hEq.symm ▸ hb1K
      | coe c =>
        have hmul : (b1 : S) * (c : S) = (a0 : S) :=
          congrArg Subtype.val (WithOne.coe_inj.mp ((WithOne.coe_mul b1 c).trans hw))
        exact hmul ▸ hK.1.mul_right hb1K c.1
    let b : Fin n → B := fun i ↦ if hi : i.1 = 0 then b1 else a ⟨i.1 - 1, by omega⟩
    refine ⟨b, ?_, fun i j hij ↦ ?_⟩
    · simp only [b, ↓reduceDIte]
      exact hb1K
    · by_cases hi : i.1 = 0
      · have hj0 : j.1 ≠ 0 := by
          have hij' : i.1 < j.1 := hij
          omega
        simp only [b, hi, ↓reduceDIte, hj0]
        by_cases hj1 : j.1 - 1 = 0
        · have hj_eq : (⟨j.1 - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext hj1
          simpa only [hj_eq] using hb1_lt
        · have hj_pos : (⟨0, hn⟩ : Fin n) < ⟨j.1 - 1, by omega⟩ := by
            change 0 < j.1 - 1
            omega
          exact greenRLT_trans hb1_lt (ha hj_pos)
      · have hj0 : j.1 ≠ 0 := by
          have hij' : i.1 < j.1 := hij
          omega
        simp only [b, hi, ↓reduceDIte, hj0]
        exact ha (show (⟨i.1 - 1, by omega⟩ : Fin n) < ⟨j.1 - 1, by omega⟩ from by
          change i.1 - 1 < j.1 - 1
          omega)

/-- Variant of `biIdeal_exists_strictMono_fin_head_mem_kernel` targeting a specific kernel witness
`K`. -/
theorem isKernel_exists_strictMono_fin_biIdeal_head_mem {K : Set S} (hK : IsKernel S K)
    (hfin : rHeight S ≠ ⊤) (B : BiIdeal S) {n : ℕ} (hn : 1 ≤ n)
    (hBn : (n : ℕ∞) ≤ rHeight B) :
    ∃ b : Fin n → B, (b ⟨0, hn⟩ : S) ∈ K ∧
      ∀ ⦃i j : Fin n⦄, i < j → GreenRLE (b i) (b j) ∧ ¬ GreenRLE (b j) (b i) := by
  obtain ⟨K', hK', b, hb0, hb_mono⟩ :=
    biIdeal_exists_strictMono_fin_head_mem_kernel hfin B hn hBn
  rw [hK'.unique hK] at hb0
  exact ⟨b, hb0, hb_mono⟩

end BiIdealChain

/-! ### 5. Local Right Identities and Completely Simple Kernel Inheritance -/

section LocalRightIdentityAndCS

variable {S : Type*} [Semigroup S]

/-- Inheritance of $\le_{\mathcal{R}}$ and $<_{\mathcal{R}}$ along a bi-ideal $B$ for elements
admitting local right identities in $B$. -/
theorem biIdeal_greenRLE_and_greenRLT_iff_of_lri (B : BiIdeal S) {b c : B}
    (hb : HasLocalRightIdentity b) (hc : HasLocalRightIdentity c) :
    (GreenRLE b c ↔ GreenRLE (b : S) (c : S)) ∧
      ((GreenRLE b c ∧ ¬ GreenRLE c b) ↔
        (GreenRLE (b : S) (c : S) ∧ ¬ GreenRLE (c : S) (b : S))) :=
  ⟨B.greenRLE_iff_of_hasLocalRightIdentity hb hc,
    B.greenRLT_iff_of_hasLocalRightIdentity hb hc⟩

/-- Every completely simple two-sided ideal of $S$ is the kernel of $S$. -/
theorem twoSidedIdeal_isKernel_of_isCompletelySimple {K : TwoSidedIdeal S}
    (hCS : IsCompletelySimple K) : IsKernel S K := by
  refine ⟨K.isTwoSidedIdeal, let ⟨x⟩ := hCS.1; ⟨x.1, x.2⟩, fun I hI hIne hIK ↦ ?_⟩
  let I' : Set K := (Subtype.val : K → S) ⁻¹' I
  have hI'_id : IsTwoSidedIdeal I' := hI.preimage
    ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : K →ₙ* S)
  have hI'_ne : I'.Nonempty := let ⟨x, hx⟩ := hIne; ⟨⟨x, hIK hx⟩, hx⟩
  have hEq : I' = Set.univ :=
    (isSimple_iff_forall_isTwoSidedIdeal_eq_univ.mp hCS.isSimple) I' hI'_id hI'_ne
  refine Set.Subset.antisymm hIK fun x hx ↦ ?_
  exact (Set.ext_iff.mp hEq ⟨x, hx⟩).mpr trivial

/-- Inheritance of $\le_{\mathcal{R}}$ and $<_{\mathcal{R}}$ on $B \cap K(S)$ when $K(S)$ is a
completely simple kernel of $S$. -/
theorem biIdeal_greenRLE_and_greenRLT_iff_of_kernel_cs {K : Set S} (hK : IsKernel S K)
    (hCS : IsCompletelySimple (TwoSidedIdeal.ofSet K hK.1)) (B : BiIdeal S)
    {b c : B} (hbK : (b : S) ∈ K) (hcK : (c : S) ∈ K) :
    (GreenRLE b c ↔ GreenRLE (b : S) (c : S)) ∧
      ((GreenRLE b c ∧ ¬ GreenRLE c b) ↔
        (GreenRLE (b : S) (c : S) ∧ ¬ GreenRLE (c : S) (b : S))) := by
  have hbLRI : HasLocalRightIdentity b := B.hasLocalRightIdentity_of_mem_kernel_cs hCS hbK
  have hcLRI : HasLocalRightIdentity c := B.hasLocalRightIdentity_of_mem_kernel_cs hCS hcK
  exact biIdeal_greenRLE_and_greenRLT_iff_of_lri B hbLRI hcLRI

end LocalRightIdentityAndCS

end Papers.arxiv_2204_03377
