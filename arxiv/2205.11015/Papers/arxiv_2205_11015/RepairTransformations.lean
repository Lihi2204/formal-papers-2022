module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xinh Dinh, Luu Y Nhi Nguyen, Lakshmi J.
   Mohan, Serdar Boztas, Tran Thi Luong, Son Hoang Dau, "Practical Considerations in Repairing
   Reed-Solomon Codes", arXiv:2205.11015 (v1), https://arxiv.org/abs/2205.11015. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TraceRepair
public import Papers.arxiv_2205_11015.FieldsAndBytes

/-!
# Trace Repair Framework, Degree Reduction, Lifting, Extension, and Bandwidth Profiles

This module formalizes the trace repair framework for Generalized Reed–Solomon codes, degree
reduction to exact degree $r - 1$, field-tower lifting and extension transformations for
polynomial trace repair schemes, and feasible and optimal bandwidth profiles (Sections 4.1–4.2 of
`arXiv:2205.11015v1`). All declarations are proved under standard Lean axioms.

## Main declarations

* `grs_traceRepair_of_poly`, `grs_traceRepairBandwidth_independent_of_multipliers`: bridge from
  polynomial trace repair schemes to `TauCeti.grsCode` dual trace repair schemes with identical
  bandwidth independent of column multipliers $\lambda_j$.
* `exists_exact_degree_polyTraceRepairScheme`: reduction of any polynomial trace repair scheme
  of degree $< r = n - k$ to one in which every check polynomial has exact degree $r - 1$ without
  increasing repair bandwidth.
* `liftPoly`, `liftFamily`, `lifting_polyTraceRepairScheme`: lifting a polynomial trace repair
  scheme over an intermediate field $E / F$ to $K / F$ via an $E$-basis of $K$, multiplying repair
  bandwidth by $[K : E]$.
* `extPoly`, `extFamily`, `extension_polyTraceRepairScheme`: extending a polynomial trace repair
  scheme over $K / E$ down to $K / F$ via an $F$-basis of $E$, multiplying repair bandwidth by
  $[E : F]$.
* `IsFeasibleBandwidthProfile`, `IsOptimalBandwidthProfile`, `maxBandwidth`,
  `isOptimalBandwidthProfile_iff_traceRepair`, `polyRepairBandwidth_le_card_sub_one_mul_finrank`,
  `exists_optimalBandwidthProfile_rs_four_two`,
  `not_exists_feasibleBandwidthProfile_le_finrank_rs_four_two`: feasible and optimal node-wise
  repair bandwidth profiles, equivalence with `TauCeti.LinearCode.IsTraceRepairScheme` on
  `TauCeti.reedSolomonCode`, sharp $(n - 1)[K : F]$ upper bound, cut-set optimal witness, and
  counterexample to the literal $b_j \in [\ell]$ bound of Definition 2 for $\mathrm{RS}(4, 2)$ over
  $\mathbb{F}_4 / \mathbb{F}_2$.

## Source correspondence

* `V2-ISIT-RS-PracticalConsiderations.tex` (`arXiv:2205.11015v1`,
  Section 4.1  and Section 4.2 ):
  * Trace repair framework for GRS codes and column-multiplier invariance:
    `grs_traceRepair_of_poly`, `grs_traceRepairBandwidth_independent_of_multipliers`.
  * Proposition 1: `exists_exact_degree_polyTraceRepairScheme`.
  * Proposition 2: `liftPoly`, `liftFamily`,
    `lifting_polyTraceRepairScheme`.
  * Proposition 3: `extPoly`, `extFamily`,
    `extension_polyTraceRepairScheme`.
  * Definition 2 (Bandwidth profile) and maximum bandwidth $\max_j b_j$:
    `IsFeasibleBandwidthProfile`, `IsOptimalBandwidthProfile`, `maxBandwidth`,
    `isOptimalBandwidthProfile_iff_traceRepair`, `polyRepairBandwidth_le_card_sub_one_mul_finrank`,
    `exists_optimalBandwidthProfile_rs_four_two`,
    `not_exists_feasibleBandwidthProfile_le_finrank_rs_four_two`.

## Formalization Notes

* `V2-ISIT-RS-PracticalConsiderations.tex:935` (`arXiv:2205.11015v1`,
  Definition 2): the paper states $b_j \in [\ell]$ (where $\ell = [K : F]$) and quantifies
  optimality over $j \in [\ell]$ rather than $b_j \in [(n - 1)\ell]$ and $j \in [n]$. The true
  general upper bound is $b_j \le (n - 1)[K : F]$
  (`polyRepairBandwidth_le_card_sub_one_mul_finrank`), and for $\mathrm{RS}(4, 2)$ over
  $\mathbb{F}_4 / \mathbb{F}_2$ ($\ell = 2$) every feasible bandwidth profile requires
  $b_j \ge 3 > 2$ (`not_exists_feasibleBandwidthProfile_le_finrank_rs_four_two`).
-/

public section

namespace Papers.arxiv_2205_11015

open Polynomial

/-! ### 1. Trace Repair Framework for GRS Codes -/

section TraceRepairFramework

/-- A polynomial trace repair scheme `g` for `(α, k)` at coordinate `jStar` induces a trace
repair scheme `TauCeti.polyDualWords hα v g` on `TauCeti.grsCode α v k` with identical repair
bandwidth, showing that nonzero column multipliers `v` do not affect repair bandwidth. -/
theorem grs_traceRepair_of_poly {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] {α : ι → K} (hα : Function.Injective α)
    (v : ι → Kˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) {jStar : ι} {ℓ : ℕ}
    {g : Fin ℓ → K[X]} (hg : InformationTheory.IsPolyTraceRepairScheme F α k jStar g) :
    (TauCeti.grsCode α v k).IsTraceRepairScheme F jStar (InformationTheory.polyDualWords hα v g) ∧
      InformationTheory.traceRepairBandwidth F jStar (InformationTheory.polyDualWords hα v g) =
        InformationTheory.polyRepairBandwidth F α jStar g :=
  ⟨hg.isTraceRepairScheme hα v hk,
    InformationTheory.traceRepairBandwidth_polyDualWords hα v jStar g⟩

/-- Any two choices of nonzero column multipliers `v₁ v₂ : ι → Kˣ` induce the same trace repair
bandwidth from a polynomial repair family `g`. -/
theorem grs_traceRepairBandwidth_independent_of_multipliers {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] {α : ι → K} (hα : Function.Injective α)
    (v₁ v₂ : ι → Kˣ) (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]) :
    InformationTheory.traceRepairBandwidth F jStar (InformationTheory.polyDualWords hα v₁ g) =
      InformationTheory.traceRepairBandwidth F jStar (InformationTheory.polyDualWords hα v₂ g) := by
  rw [InformationTheory.traceRepairBandwidth_polyDualWords,
    InformationTheory.traceRepairBandwidth_polyDualWords]

end TraceRepairFramework

/-! ### 2. Highest-Degree Reduction for Polynomial Trace Repair Schemes -/

section HighestDegreeReduction

private noncomputable def mulLeftLinearEquiv (F : Type*) [Field F] {K : Type*} [Field K]
    [Algebra F K] {u : K} (hu : u ≠ 0) : K ≃ₗ[F] K where
  toFun x := u * x
  invFun x := u⁻¹ * x
  left_inv x := by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  map_add' x y := mul_add u x y
  map_smul' r x := mul_smul_comm r u x

private def mulLeftLinearMap (F : Type*) [Field F] {K : Type*} [Field K]
    [Algebra F K] (u : K) : K →ₗ[F] K where
  toFun x := u * x
  map_add' x y := mul_add u x y
  map_smul' r x := mul_smul_comm r u x

private lemma natDegree_le_of_mem_degreeLT {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r)
    {p : K[X]} (hp : p ∈ Polynomial.degreeLT K r) :
    p.natDegree ≤ r - 1 := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [Polynomial.mem_degreeLT, degree_eq_natDegree hp0, Nat.cast_lt] at hp
    omega

private lemma mem_degreeLT_of_natDegree_le {K : Type*} [Field K] {r : ℕ} (hr : 1 ≤ r)
    {p : K[X]} (hp : p.natDegree ≤ r - 1) :
    p ∈ Polynomial.degreeLT K r := by
  rw [Polynomial.mem_degreeLT]
  exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))

private lemma exact_degree_of_exists_eq {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] (α : ι → K) {k : ℕ} (hk : k + 1 ≤ Fintype.card ι)
    (jStar : ι) {ℓ : ℕ} {g : Fin ℓ → K[X]}
    (hg : InformationTheory.IsPolyTraceRepairScheme F α k jStar g)
    (hex : ∃ i₀ : Fin ℓ, (g i₀).natDegree = Fintype.card ι - k - 1) :
    ∃ h : Fin ℓ → K[X],
      (∀ i : Fin ℓ, (h i).natDegree = Fintype.card ι - k - 1) ∧
      InformationTheory.IsPolyTraceRepairScheme F α k jStar h ∧
      InformationTheory.polyRepairBandwidth F α jStar h ≤
        InformationTheory.polyRepairBandwidth F α jStar g := by
  obtain ⟨i₀, hi₀⟩ := hex
  let r : ℕ := Fintype.card ι - k
  have hr : 1 ≤ r := by omega
  let h : Fin ℓ → K[X] := fun i ↦ if (g i).natDegree = r - 1 then g i else g i + g i₀
  have hdeg : ∀ i : Fin ℓ, (h i).natDegree = r - 1 := by
    intro i
    dsimp only [h]
    split_ifs with h_eq
    · exact h_eq
    · have hle : (g i).natDegree ≤ r - 1 := natDegree_le_of_mem_degreeLT hr (hg.1 i)
      have hlt : (g i).natDegree < (g i₀).natDegree := by omega
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hi₀]
  have hspan : ∀ j : ι,
      Submodule.span F (Set.range fun i : Fin ℓ ↦ (h i).eval (α j)) =
        Submodule.span F (Set.range fun i : Fin ℓ ↦ (g i).eval (α j)) := by
    intro j
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      dsimp only [h]
      split_ifs
      · exact Submodule.subset_span ⟨i, rfl⟩
      · rw [eval_add]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨i, rfl⟩)
          (Submodule.subset_span ⟨i₀, rfl⟩)
    · have hi₀_mem : (g i₀).eval (α j) ∈
          Submodule.span F (Set.range fun i : Fin ℓ ↦ (h i).eval (α j)) := by
        have h_eq : (h i₀).eval (α j) = (g i₀).eval (α j) := by simp only [h, hi₀, r, ↓reduceIte]
        rw [← h_eq]; exact Submodule.subset_span ⟨i₀, rfl⟩
      rintro _ ⟨i, rfl⟩
      change (g i).eval (α j) ∈ Submodule.span F (Set.range fun i : Fin ℓ ↦ (h i).eval (α j))
      by_cases h_eq : (g i).natDegree = r - 1
      · have hi_eq : (h i).eval (α j) = (g i).eval (α j) := by simp only [h, h_eq, ↓reduceIte]
        rw [← hi_eq]; exact Submodule.subset_span ⟨i, rfl⟩
      · have hi_eq : (h i).eval (α j) = (g i).eval (α j) + (g i₀).eval (α j) := by
          simp only [h, h_eq, ↓reduceIte, eval_add]
        have hsub : (h i).eval (α j) - (g i₀).eval (α j) = (g i).eval (α j) := by
          rw [hi_eq, add_sub_cancel_right]
        rw [← hsub]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) hi₀_mem
  have hbw : InformationTheory.polyRepairBandwidth F α jStar h =
      InformationTheory.polyRepairBandwidth F α jStar g := by
    rw [InformationTheory.polyRepairBandwidth_def, InformationTheory.polyRepairBandwidth_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hspan j]
  have hli : LinearIndependent F (fun i : Fin ℓ ↦ (h i).eval (α jStar)) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan jStar]
    have hli_g := hg.2.1
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank] at hli_g
    exact hli_g
  refine ⟨h, hdeg, ⟨fun i ↦ mem_degreeLT_of_natDegree_le hr (le_of_eq (hdeg i)), hli, ?_⟩,
    le_of_eq hbw⟩
  rw [hspan jStar]; exact hg.2.2

/-- Every polynomial trace repair scheme `g` of degree strictly less than `r = Fintype.card ι - k`
can be transformed into a polynomial trace repair scheme `h` whose polynomials all have exact
degree `r - 1` (so each `h i` is nonzero with `natDegree = r - 1`) and whose repair bandwidth is
at most that of `g`. -/
theorem exists_exact_degree_polyTraceRepairScheme {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] {α : ι → K} (hα : Function.Injective α)
    {k : ℕ} (jStar : ι) {ℓ : ℕ} {g : Fin ℓ → K[X]}
    (hg : InformationTheory.IsPolyTraceRepairScheme F α k jStar g) :
    ∃ h : Fin ℓ → K[X],
      (∀ i : Fin ℓ, (h i).degree = ((Fintype.card ι - k - 1 : ℕ) : WithBot ℕ)) ∧
      InformationTheory.IsPolyTraceRepairScheme F α k jStar h ∧
      InformationTheory.polyRepairBandwidth F α jStar h ≤
        InformationTheory.polyRepairBandwidth F α jStar g := by
  have hℓ : 1 ≤ ℓ := by
    by_contra h0
    have hemp : IsEmpty (Fin ℓ) := ⟨fun i ↦ h0 (Nat.succ_le_of_lt i.pos)⟩
    have hrange : (Set.range fun i : Fin ℓ ↦ (g i).eval (α jStar)) = ∅ := Set.range_eq_empty _
    have htop : (⊥ : Submodule F K) = ⊤ := by
      rw [← Submodule.span_empty (R := F), ← hrange]
      exact hg.2.2
    exact one_ne_zero ((Submodule.mem_bot F).mp (htop ▸ Submodule.mem_top))
  have hg_ne : ∀ i : Fin ℓ, g i ≠ 0 := by
    intro i hg0
    exact hg.2.1.ne_zero i (by rw [hg0, eval_zero])
  have hk : k + 1 ≤ Fintype.card ι := by
    let iInit : Fin ℓ := ⟨0, by omega⟩
    have hlt := Polynomial.mem_degreeLT.mp (hg.1 iInit)
    rw [degree_eq_natDegree (hg_ne iInit), Nat.cast_lt] at hlt
    omega
  suffices hnat : ∃ h : Fin ℓ → K[X],
      (∀ i : Fin ℓ, (h i).natDegree = Fintype.card ι - k - 1) ∧
      InformationTheory.IsPolyTraceRepairScheme F α k jStar h ∧
      InformationTheory.polyRepairBandwidth F α jStar h ≤
        InformationTheory.polyRepairBandwidth F α jStar g by
    obtain ⟨h, hh_deg, hh_scheme, hh_bw⟩ := hnat
    refine ⟨h, fun i ↦ ?_, hh_scheme, hh_bw⟩
    have hh_ne : h i ≠ 0 := fun h0 ↦ hh_scheme.2.1.ne_zero i (by rw [h0, eval_zero])
    rw [degree_eq_natDegree hh_ne, hh_deg i]
  by_cases hex : ∃ i₀ : Fin ℓ, (g i₀).natDegree = Fintype.card ι - k - 1
  · exact exact_degree_of_exists_eq α hk jStar hg hex
  · have _ : Module.Finite F K := Module.Finite.of_basis (Module.Basis.mk hg.2.1 hg.2.2.ge)
    let r : ℕ := Fintype.card ι - k
    have hr : 1 ≤ r := by omega
    have hlt_all : ∀ i : Fin ℓ, (g i).natDegree < r - 1 := by
      intro i
      have hle : (g i).natDegree ≤ r - 1 := natDegree_le_of_mem_degreeLT hr (hg.1 i)
      have hne : (g i).natDegree ≠ r - 1 := fun h_eq ↦ hex ⟨i, h_eq⟩
      omega
    have huniv_ne : (Finset.univ : Finset (Fin ℓ)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    let dMax : ℕ := Finset.univ.sup (fun i : Fin ℓ ↦ (g i).natDegree)
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_mem_eq_sup Finset.univ huniv_ne
      (fun i : Fin ℓ ↦ (g i).natDegree)
    have hdMax_lt : dMax < r - 1 := by
      dsimp only [dMax]
      rw [hi₀_max]
      exact hlt_all i₀
    have herase_ne : (Finset.univ.erase jStar).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ]
      omega
    obtain ⟨jBar, hjBar⟩ := herase_ne
    have hjBar_ne : jBar ≠ jStar := Finset.ne_of_mem_erase hjBar
    let s : ℕ := r - 1 - dMax
    let pFac : K[X] := (X - C (α jBar)) ^ s
    have hpFac_monic : pFac.Monic := (monic_X_sub_C (α jBar)).pow s
    have hpFac_deg : pFac.natDegree = s := by
      dsimp only [pFac]
      rw [Polynomial.Monic.natDegree_pow (monic_X_sub_C (α jBar)), natDegree_X_sub_C, mul_one]
    let g' : Fin ℓ → K[X] := fun i ↦ g i * pFac
    have hg'_deg : ∀ i : Fin ℓ, (g' i).natDegree = (g i).natDegree + s := by
      intro i
      dsimp only [g']
      rw [Polynomial.natDegree_mul (hg_ne i) hpFac_monic.ne_zero, hpFac_deg]
    have hg'_degLT : ∀ i : Fin ℓ, g' i ∈ Polynomial.degreeLT K r := by
      intro i
      refine mem_degreeLT_of_natDegree_le hr ?_
      have hle_max : (g i).natDegree ≤ dMax :=
        Finset.le_sup (f := fun t : Fin ℓ ↦ (g t).natDegree) (Finset.mem_univ i)
      rw [hg'_deg i]
      omega
    have hg'_i₀ : (g' i₀).natDegree = r - 1 := by
      rw [hg'_deg i₀, ← hi₀_max]
      omega
    let cStar : K := (α jStar - α jBar) ^ s
    have hcStar : cStar ≠ 0 := pow_ne_zero s (sub_ne_zero.mpr (hα.ne hjBar_ne.symm))
    let φStar : K ≃ₗ[F] K := mulLeftLinearEquiv F hcStar
    have hcompStar : (fun i : Fin ℓ ↦ (g' i).eval (α jStar)) =
        φStar.toLinearMap ∘ fun i : Fin ℓ ↦ (g i).eval (α jStar) := by
      ext i
      dsimp only [g', pFac, φStar, mulLeftLinearEquiv, Function.comp_apply, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, cStar]
      rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_comm]
    have hg'_scheme : InformationTheory.IsPolyTraceRepairScheme F α k jStar g' := by
      refine ⟨hg'_degLT, ?_, ?_⟩
      · rw [hcompStar]
        exact (φStar.toLinearMap.linearIndependent_iff (LinearEquiv.ker φStar)).mpr hg.2.1
      · rw [hcompStar, Set.range_comp, ← Submodule.map_span, hg.2.2, Submodule.map_top,
          LinearEquiv.range]
    have hg'_bw : InformationTheory.polyRepairBandwidth F α jStar g' ≤
        InformationTheory.polyRepairBandwidth F α jStar g := by
      rw [InformationTheory.polyRepairBandwidth_def, InformationTheory.polyRepairBandwidth_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      let T : K →ₗ[F] K := mulLeftLinearMap F ((α j - α jBar) ^ s)
      have hcomp_j : (fun i : Fin ℓ ↦ (g' i).eval (α j)) =
          T ∘ fun i : Fin ℓ ↦ (g i).eval (α j) := by
        ext i
        dsimp only [g', pFac, T, mulLeftLinearMap, Function.comp_apply, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_comm]
      rw [hcomp_j, Set.range_comp, ← Submodule.map_span]
      exact Submodule.finrank_map_le T _
    obtain ⟨h, hh_deg, hh_scheme, hh_bw⟩ :=
      exact_degree_of_exists_eq α hk jStar hg'_scheme ⟨i₀, hg'_i₀⟩
    exact ⟨h, hh_deg, hh_scheme, hh_bw.trans hg'_bw⟩

end HighestDegreeReduction

/-! ### 3. Lifting of Polynomial Trace Repair Schemes -/

section Lifting

/-- Lifted repair polynomial `C (β j) * (g i).map (algebraMap E K) ∈ K[X]` constructed from a
polynomial `g i ∈ E[X]` and an `E`-basis element `β j ∈ K`. -/
@[expose] noncomputable def liftPoly {E K : Type*} [CommSemiring E] [Semiring K] [Algebra E K]
    {m d : ℕ} (β : Module.Basis (Fin d) E K) (g : Fin m → E[X])
    (i : Fin m) (j : Fin d) : K[X] :=
  C (β j) * (g i).map (algebraMap E K)

/-- Definitional equation for `liftPoly`. -/
theorem liftPoly_def {E K : Type*} [CommSemiring E] [Semiring K] [Algebra E K]
    {m d : ℕ} (β : Module.Basis (Fin d) E K) (g : Fin m → E[X])
    (i : Fin m) (j : Fin d) :
    liftPoly β g i j = C (β j) * (g i).map (algebraMap E K) := rfl

/-- Evaluation of `liftPoly β g i j` at `algebraMap E K x` equals `(g i).eval x • β j`. -/
@[simp, grind =]
theorem eval_liftPoly {E K : Type*} [CommSemiring E] [CommSemiring K] [Algebra E K]
    {m d : ℕ} (β : Module.Basis (Fin d) E K) (g : Fin m → E[X])
    (i : Fin m) (j : Fin d) (x : E) :
    (liftPoly β g i j).eval (algebraMap E K x) = (g i).eval x • β j := by
  rw [liftPoly_def, eval_mul, eval_C, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    Algebra.smul_def, mul_comm]

/-- Indexed family `Fin (m * d) → K[X]` obtained by lifting `g : Fin m → E[X]` along an
`E`-basis `β : Module.Basis (Fin d) E K`. -/
@[expose] noncomputable def liftFamily {E K : Type*} [CommSemiring E] [Semiring K] [Algebra E K]
    {m d : ℕ} (β : Module.Basis (Fin d) E K) (g : Fin m → E[X]) :
    Fin (m * d) → K[X] :=
  fun p ↦
    let ij := finProdFinEquiv.symm p
    liftPoly β g ij.1 ij.2

/-- Definitional equation for `liftFamily`. -/
theorem liftFamily_def {E K : Type*} [CommSemiring E] [Semiring K] [Algebra E K]
    {m d : ℕ} (β : Module.Basis (Fin d) E K) (g : Fin m → E[X]) :
    liftFamily β g = fun p ↦
      let ij := finProdFinEquiv.symm p
      liftPoly β g ij.1 ij.2 := rfl

/-- Entry formula for `liftFamily β g` at `p : Fin (m * d)`. -/
@[simp, grind =]
theorem liftFamily_apply {E K : Type*} [CommSemiring E] [Semiring K] [Algebra E K]
    {m d : ℕ} (β : Module.Basis (Fin d) E K) (g : Fin m → E[X]) (p : Fin (m * d)) :
    liftFamily β g p = liftPoly β g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

/-- Entry formula for `liftFamily β g` at `finProdFinEquiv (i, j)`. -/
theorem liftFamily_finProdFinEquiv {E K : Type*} [CommSemiring E] [Semiring K] [Algebra E K]
    {m d : ℕ} (β : Module.Basis (Fin d) E K) (g : Fin m → E[X]) (i : Fin m) (j : Fin d) :
    liftFamily β g (finProdFinEquiv (i, j)) = liftPoly β g i j := by
  simp [liftFamily_apply]

/-- **Lifting of polynomial trace repair schemes**: if `g : Fin m → E[X]` is an `F`-linear
polynomial trace repair scheme for `(α, k)` at `jStar` over `E / F` with `m = Module.finrank F E`,
and `β : Module.Basis (Fin d) E K` is an `E`-basis of `K` with `d = Module.finrank E K`, then
`liftFamily β g : Fin (m * d) → K[X]` is an `F`-linear polynomial trace repair scheme for
`(algebraMap E K ∘ α, k)` at `jStar` with bandwidth `d * polyRepairBandwidth F α jStar g`. -/
theorem lifting_polyTraceRepairScheme {F E K ι : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [Module.Finite F E] [Fintype ι] [DecidableEq ι]
    (β : Module.Basis (Fin (Module.finrank E K)) E K) (α : ι → E) (k : ℕ) (jStar : ι)
    (g : Fin (Module.finrank F E) → E[X])
    (hg : InformationTheory.IsPolyTraceRepairScheme F α k jStar g) :
    InformationTheory.IsPolyTraceRepairScheme F (algebraMap E K ∘ α) k jStar (liftFamily β g) ∧
      InformationTheory.polyRepairBandwidth F (algebraMap E K ∘ α) jStar (liftFamily β g) =
        Module.finrank E K * InformationTheory.polyRepairBandwidth F α jStar g := by
  let m : ℕ := Module.finrank F E
  let d : ℕ := Module.finrank E K
  let bE : Module.Basis (Fin m) F E := Module.Basis.mk hg.2.1 hg.2.2.ge
  have hbE_apply : ∀ i : Fin m, bE i = (g i).eval (α jStar) :=
    Module.Basis.mk_apply hg.2.1 hg.2.2.ge
  refine ⟨⟨fun p ↦ ?_, ?_, ?_⟩, ?_⟩
  · rw [liftFamily_apply, liftPoly_def, Polynomial.mem_degreeLT]
    have hdeg_g := Polynomial.mem_degreeLT.mp (hg.1 (finProdFinEquiv.symm p).1)
    have hdeg_map :
        ((g (finProdFinEquiv.symm p).1).map (algebraMap E K)).degree =
          (g (finProdFinEquiv.symm p).1).degree :=
      Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap E K)) _
    refine (degree_mul_le _ _).trans_lt ?_
    exact (add_le_add degree_C_le le_rfl).trans_lt (by simpa only [zero_add, hdeg_map] using hdeg_g)
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_prod :
        ∑ j : Fin d, (∑ i : Fin m, c (finProdFinEquiv (i, j)) • bE i) • β j = 0 := by
      have hreindex :
          ∑ ij : Fin m × Fin d,
            c (finProdFinEquiv ij) •
              (liftFamily β g (finProdFinEquiv ij)).eval ((algebraMap E K ∘ α) jStar) = 0 := by
        rw [← hc]
        exact Equiv.sum_comp finProdFinEquiv
          (fun p ↦ c p • (liftFamily β g p).eval ((algebraMap E K ∘ α) jStar))
      rw [Fintype.sum_prod_type, Finset.sum_comm] at hreindex
      rw [← hreindex]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [liftFamily_finProdFinEquiv, Function.comp_apply, eval_liftPoly, hbE_apply, smul_assoc]
    have hcoeff_j := Fintype.linearIndependent_iff.mp β.linearIndependent _ hsum_prod
    intro p
    have hcoeff_i := Fintype.linearIndependent_iff.mp bE.linearIndependent _
      (hcoeff_j (finProdFinEquiv.symm p).2)
    have hp := hcoeff_i (finProdFinEquiv.symm p).1
    simpa only [finProdFinEquiv.apply_symm_apply] using hp
  · rw [eq_top_iff]
    intro x _
    have hx_repr : ∑ j : Fin d, β.repr x j • β j = x := β.sum_repr x
    rw [← hx_repr]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hy_repr : ∑ i : Fin m, bE.repr (β.repr x j) i • bE i = β.repr x j :=
      bE.sum_repr (β.repr x j)
    rw [← hy_repr, Finset.sum_smul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [smul_assoc]
    refine Submodule.smul_mem _ (bE.repr (β.repr x j) i) ?_
    have hev : (liftFamily β g (finProdFinEquiv (i, j))).eval ((algebraMap E K ∘ α) jStar) =
        bE i • β j := by
      rw [liftFamily_finProdFinEquiv, Function.comp_apply, eval_liftPoly, hbE_apply]
    rw [← hev]
    exact Submodule.subset_span ⟨finProdFinEquiv (i, j), rfl⟩
  · rw [InformationTheory.polyRepairBandwidth_def, InformationTheory.polyRepairBandwidth_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    let V : Submodule F E := Submodule.span F (Set.range fun i : Fin m ↦ (g i).eval (α j₀))
    let W : Submodule F K := Submodule.span F (Set.range fun p : Fin (m * d) ↦
      (liftFamily β g p).eval ((algebraMap E K ∘ α) j₀))
    let Φ : (Fin d → V) →ₗ[F] K :=
      { toFun := fun f ↦ ∑ j : Fin d, (f j : E) • β j
        map_add' := fun f₁ f₂ ↦ by
          simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r f ↦ by
          simp only [Pi.smul_apply, SetLike.val_smul, smul_assoc, Finset.smul_sum,
            RingHom.id_apply] }
    have hker : LinearMap.ker Φ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro f hf
      rw [LinearMap.mem_ker] at hf
      have hcoord := Fintype.linearIndependent_iff.mp β.linearIndependent
        (fun j : Fin d ↦ (f j : E)) hf
      ext j
      exact hcoord j
    have hrange : LinearMap.range Φ = W := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨f, rfl⟩
        change ∑ j : Fin d, (f j : E) • β j ∈ W
        refine Submodule.sum_mem W fun j _ ↦ ?_
        have hmem : ∀ e ∈ V, e • β j ∈ W := by
          intro e he
          induction he using Submodule.span_induction with
          | mem x hx =>
            obtain ⟨i, rfl⟩ := hx
            have hev : (liftFamily β g (finProdFinEquiv (i, j))).eval
                ((algebraMap E K ∘ α) j₀) = (g i).eval (α j₀) • β j := by
              rw [liftFamily_finProdFinEquiv, Function.comp_apply, eval_liftPoly]
            rw [← hev]
            exact Submodule.subset_span ⟨finProdFinEquiv (i, j), rfl⟩
          | zero =>
            rw [zero_smul]
            exact W.zero_mem
          | add x y _ _ hx hy =>
            rw [add_smul]
            exact W.add_mem hx hy
          | smul r x _ hx =>
            rw [smul_assoc]
            exact W.smul_mem r hx
        exact hmem (f j : E) (f j).2
      · rintro _ ⟨p, rfl⟩
        let i : Fin m := (finProdFinEquiv.symm p).1
        let j : Fin d := (finProdFinEquiv.symm p).2
        let f : Fin d → V := Pi.single j ⟨(g i).eval (α j₀), Submodule.subset_span ⟨i, rfl⟩⟩
        refine ⟨f, ?_⟩
        dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single j]
        · dsimp only [f]
          rw [Pi.single_eq_same, liftFamily_apply, Function.comp_apply, eval_liftPoly]
        · intro j' _ hj'
          dsimp only [f]
          rw [Pi.single_eq_of_ne hj', Submodule.coe_zero, zero_smul]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ j))
    let eΦ : (Fin d → V) ≃ₗ[F] W :=
      (LinearEquiv.ofInjective Φ (LinearMap.ker_eq_bot.mp hker)).trans
        (LinearEquiv.ofEq _ _ hrange)
    calc Module.finrank F W
        = Module.finrank F (Fin d → V) := eΦ.finrank_eq.symm
      _ = ∑ _ : Fin d, Module.finrank F V := Module.finrank_pi_fintype F
      _ = d * Module.finrank F V := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]

end Lifting

/-! ### 4. Extension of Polynomial Trace Repair Schemes -/

section Extension

/-- Extended repair polynomial `C (algebraMap E K (γ j)) * g i ∈ K[X]` constructed from a
polynomial `g i ∈ K[X]` and an `F`-basis element `γ j ∈ E`. -/
@[expose] noncomputable def extPoly {F E K : Type*} [CommSemiring F] [CommSemiring E] [Semiring K]
    [Algebra F E] [Algebra E K] {d m : ℕ} (γ : Module.Basis (Fin m) F E)
    (g : Fin d → K[X]) (i : Fin d) (j : Fin m) : K[X] :=
  C (algebraMap E K (γ j)) * g i

/-- Definitional equation for `extPoly`. -/
theorem extPoly_def {F E K : Type*} [CommSemiring F] [CommSemiring E] [Semiring K]
    [Algebra F E] [Algebra E K] {d m : ℕ} (γ : Module.Basis (Fin m) F E)
    (g : Fin d → K[X]) (i : Fin d) (j : Fin m) :
    extPoly γ g i j = C (algebraMap E K (γ j)) * g i := rfl

/-- Evaluation of `extPoly γ g i j` at `x : K` equals `γ j • (g i).eval x`. -/
@[simp, grind =]
theorem eval_extPoly {F E K : Type*} [CommSemiring F] [CommSemiring E] [CommSemiring K]
    [Algebra F E] [Algebra E K] {d m : ℕ} (γ : Module.Basis (Fin m) F E)
    (g : Fin d → K[X]) (i : Fin d) (j : Fin m) (x : K) :
    (extPoly γ g i j).eval x = γ j • (g i).eval x := by
  rw [extPoly_def, eval_mul, eval_C, Algebra.smul_def]

/-- Indexed family `Fin (d * m) → K[X]` obtained by extending `g : Fin d → K[X]` along an
`F`-basis `γ : Module.Basis (Fin m) F E`. -/
@[expose] noncomputable def extFamily {F E K : Type*} [CommSemiring F] [CommSemiring E] [Semiring K]
    [Algebra F E] [Algebra E K] {d m : ℕ} (γ : Module.Basis (Fin m) F E)
    (g : Fin d → K[X]) : Fin (d * m) → K[X] :=
  fun p ↦
    let ij := finProdFinEquiv.symm p
    extPoly γ g ij.1 ij.2

/-- Definitional equation for `extFamily`. -/
theorem extFamily_def {F E K : Type*} [CommSemiring F] [CommSemiring E] [Semiring K]
    [Algebra F E] [Algebra E K] {d m : ℕ} (γ : Module.Basis (Fin m) F E)
    (g : Fin d → K[X]) :
    extFamily γ g = fun p ↦
      let ij := finProdFinEquiv.symm p
      extPoly γ g ij.1 ij.2 := rfl

/-- Entry formula for `extFamily γ g` at `p : Fin (d * m)`. -/
@[simp, grind =]
theorem extFamily_apply {F E K : Type*} [CommSemiring F] [CommSemiring E] [Semiring K]
    [Algebra F E] [Algebra E K] {d m : ℕ} (γ : Module.Basis (Fin m) F E)
    (g : Fin d → K[X]) (p : Fin (d * m)) :
    extFamily γ g p = extPoly γ g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl

/-- Entry formula for `extFamily γ g` at `finProdFinEquiv (i, j)`. -/
theorem extFamily_finProdFinEquiv {F E K : Type*} [CommSemiring F] [CommSemiring E] [Semiring K]
    [Algebra F E] [Algebra E K] {d m : ℕ} (γ : Module.Basis (Fin m) F E)
    (g : Fin d → K[X]) (i : Fin d) (j : Fin m) :
    extFamily γ g (finProdFinEquiv (i, j)) = extPoly γ g i j := by
  simp [extFamily_apply]

/-- **Extension of polynomial trace repair schemes**: if `g : Fin d → K[X]` is an `E`-linear
polynomial trace repair scheme for `(α, k)` at `jStar` with `d = Module.finrank E K`, and
`γ : Module.Basis (Fin m) F E` is an `F`-basis of `E` with `m = Module.finrank F E`, then
`extFamily γ g : Fin (d * m) → K[X]` is an `F`-linear polynomial trace repair scheme for `(α, k)`
at `jStar` with bandwidth `polyRepairBandwidth E α jStar g * m`. -/
theorem extension_polyTraceRepairScheme {F E K ι : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K]
    [Fintype ι] [DecidableEq ι]
    (γ : Module.Basis (Fin (Module.finrank F E)) F E) (α : ι → K) (k : ℕ) (jStar : ι)
    (g : Fin (Module.finrank E K) → K[X])
    (hg : InformationTheory.IsPolyTraceRepairScheme E α k jStar g) :
    InformationTheory.IsPolyTraceRepairScheme F α k jStar (extFamily γ g) ∧
      InformationTheory.polyRepairBandwidth F α jStar (extFamily γ g) =
        InformationTheory.polyRepairBandwidth E α jStar g * Module.finrank F E := by
  let m : ℕ := Module.finrank F E
  let d : ℕ := Module.finrank E K
  let bK_E : Module.Basis (Fin d) E K := Module.Basis.mk hg.2.1 hg.2.2.ge
  have hbK_apply : ∀ i : Fin d, bK_E i = (g i).eval (α jStar) :=
    Module.Basis.mk_apply hg.2.1 hg.2.2.ge
  refine ⟨⟨fun p ↦ ?_, ?_, ?_⟩, ?_⟩
  · rw [extFamily_apply, extPoly_def, Polynomial.mem_degreeLT]
    have hdeg_g := Polynomial.mem_degreeLT.mp (hg.1 (finProdFinEquiv.symm p).1)
    refine (degree_mul_le _ _).trans_lt ?_
    exact (add_le_add degree_C_le le_rfl).trans_lt (by simpa only [zero_add] using hdeg_g)
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum_prod :
        ∑ i : Fin d, (∑ j : Fin m, c (finProdFinEquiv (i, j)) • γ j) • bK_E i = 0 := by
      have hreindex :
          ∑ ij : Fin d × Fin m,
            c (finProdFinEquiv ij) • (extFamily γ g (finProdFinEquiv ij)).eval (α jStar) = 0 := by
        rw [← hc]
        exact Equiv.sum_comp finProdFinEquiv
          (fun p ↦ c p • (extFamily γ g p).eval (α jStar))
      rw [Fintype.sum_prod_type] at hreindex
      rw [← hreindex]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [extFamily_finProdFinEquiv, eval_extPoly, hbK_apply, smul_assoc]
    have hcoeff_i := Fintype.linearIndependent_iff.mp bK_E.linearIndependent _ hsum_prod
    intro p
    have hcoeff_j := Fintype.linearIndependent_iff.mp γ.linearIndependent _
      (hcoeff_i (finProdFinEquiv.symm p).1)
    have hp := hcoeff_j (finProdFinEquiv.symm p).2
    simpa only [finProdFinEquiv.apply_symm_apply] using hp
  · rw [eq_top_iff]
    intro x _
    have hx_repr : ∑ i : Fin d, bK_E.repr x i • bK_E i = x := bK_E.sum_repr x
    rw [← hx_repr]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hy_repr : ∑ j : Fin m, γ.repr (bK_E.repr x i) j • γ j = bK_E.repr x i :=
      γ.sum_repr (bK_E.repr x i)
    rw [← hy_repr, Finset.sum_smul]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [smul_assoc]
    refine Submodule.smul_mem _ (γ.repr (bK_E.repr x i) j) ?_
    have hev : (extFamily γ g (finProdFinEquiv (i, j))).eval (α jStar) =
        γ j • bK_E i := by
      rw [extFamily_finProdFinEquiv, eval_extPoly, hbK_apply]
    rw [← hev]
    exact Submodule.subset_span ⟨finProdFinEquiv (i, j), rfl⟩
  · rw [InformationTheory.polyRepairBandwidth_def, InformationTheory.polyRepairBandwidth_def,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    let U : Submodule E K := Submodule.span E (Set.range fun i : Fin d ↦ (g i).eval (α j₀))
    let W : Submodule F K := Submodule.span F (Set.range fun p : Fin (d * m) ↦
      (extFamily γ g p).eval (α j₀))
    have hWU : W = U.restrictScalars F := by
      refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
      · rintro _ ⟨p, rfl⟩
        change (extFamily γ g p).eval (α j₀) ∈ U
        rw [extFamily_apply, eval_extPoly]
        exact U.smul_mem _ (Submodule.subset_span ⟨(finProdFinEquiv.symm p).1, rfl⟩)
      · change x ∈ U at hx
        rw [Submodule.mem_span_range_iff_exists_fun] at hx
        obtain ⟨c, rfl⟩ := hx
        refine Submodule.sum_mem W fun i _ ↦ ?_
        have hrepr : c i = ∑ j : Fin m, γ.repr (c i) j • γ j := (γ.sum_repr (c i)).symm
        rw [hrepr, Finset.sum_smul]
        refine Submodule.sum_mem W fun j _ ↦ ?_
        rw [smul_assoc]
        refine W.smul_mem (γ.repr (c i) j) ?_
        have hev : (extFamily γ g (finProdFinEquiv (i, j))).eval (α j₀) =
            γ j • (g i).eval (α j₀) := by
          rw [extFamily_finProdFinEquiv, eval_extPoly]
        rw [← hev]
        exact Submodule.subset_span ⟨finProdFinEquiv (i, j), rfl⟩
    change Module.finrank F W = Module.finrank E U * Module.finrank F E
    rw [hWU]
    exact (Module.finrank_mul_finrank F E U).symm.trans (mul_comm _ _)

end Extension

/-! ### 5. Bandwidth Profiles and Cut-Set Optimality Witness -/

section BandwidthProfiles

/-- A bandwidth profile `b : ι → ℕ` is **feasible** for `(α, k)` over `K / F` if every node
`jStar : ι` admits an `F`-linear polynomial trace repair scheme of length `Module.finrank F K`
achieving repair bandwidth `b jStar`. -/
@[expose] def IsFeasibleBandwidthProfile (F : Type*) [Field F] {K ι : Type*} [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] (α : ι → K) (k : ℕ) (b : ι → ℕ) : Prop :=
  ∀ jStar : ι, ∃ g : Fin (Module.finrank F K) → K[X],
    InformationTheory.IsPolyTraceRepairScheme F α k jStar g ∧
      InformationTheory.polyRepairBandwidth F α jStar g = b jStar

/-- Explicit definitional unfolding of `IsFeasibleBandwidthProfile`. -/
theorem isFeasibleBandwidthProfile_def (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (k : ℕ) (b : ι → ℕ) :
    IsFeasibleBandwidthProfile F α k b =
      (∀ jStar : ι, ∃ g : Fin (Module.finrank F K) → K[X],
        InformationTheory.IsPolyTraceRepairScheme F α k jStar g ∧
          InformationTheory.polyRepairBandwidth F α jStar g = b jStar) := rfl

/-- Equivalence characterization of `IsFeasibleBandwidthProfile`. -/
@[simp, grind =]
theorem isFeasibleBandwidthProfile_iff (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (k : ℕ) (b : ι → ℕ) :
    IsFeasibleBandwidthProfile F α k b ↔
      ∀ jStar : ι, ∃ g : Fin (Module.finrank F K) → K[X],
        InformationTheory.IsPolyTraceRepairScheme F α k jStar g ∧
          InformationTheory.polyRepairBandwidth F α jStar g = b jStar := Iff.rfl

/-- A bandwidth profile `bStar : ι → ℕ` is **optimal** for `(α, k)` over `K / F` if it is
feasible and `bStar jStar` is a lower bound on the repair bandwidth of every polynomial trace
repair scheme for node `jStar`. -/
@[expose] def IsOptimalBandwidthProfile (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (k : ℕ) (bStar : ι → ℕ) : Prop :=
  IsFeasibleBandwidthProfile F α k bStar ∧
    ∀ (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]),
      InformationTheory.IsPolyTraceRepairScheme F α k jStar g →
        bStar jStar ≤ InformationTheory.polyRepairBandwidth F α jStar g

/-- Explicit definitional unfolding of `IsOptimalBandwidthProfile`. -/
theorem isOptimalBandwidthProfile_def (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (k : ℕ) (bStar : ι → ℕ) :
    IsOptimalBandwidthProfile F α k bStar =
      (IsFeasibleBandwidthProfile F α k bStar ∧
        ∀ (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]),
          InformationTheory.IsPolyTraceRepairScheme F α k jStar g →
            bStar jStar ≤ InformationTheory.polyRepairBandwidth F α jStar g) := rfl

/-- Equivalence characterization of `IsOptimalBandwidthProfile`. -/
@[simp, grind =]
theorem isOptimalBandwidthProfile_iff (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (k : ℕ) (bStar : ι → ℕ) :
    IsOptimalBandwidthProfile F α k bStar ↔
      IsFeasibleBandwidthProfile F α k bStar ∧
        ∀ (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]),
          InformationTheory.IsPolyTraceRepairScheme F α k jStar g →
            bStar jStar ≤ InformationTheory.polyRepairBandwidth F α jStar g := Iff.rfl

private lemma exists_polyTraceRepairScheme_of_reedSolomonCode {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] {α : ι → K} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {jStar : ι} {ℓ : ℕ} {g : Fin ℓ → (ι → K)}
    (hg : (TauCeti.reedSolomonCode α k).IsTraceRepairScheme F jStar g) :
    ∃ p : Fin ℓ → K[X],
      InformationTheory.IsPolyTraceRepairScheme F α k jStar p ∧
        InformationTheory.polyRepairBandwidth F α jStar p =
          InformationTheory.traceRepairBandwidth F jStar g := by
  have hmem : ∀ i : Fin ℓ, ∃ q : K[X],
      q ∈ Polynomial.degreeLT K (Fintype.card ι - k) ∧
        ∀ j : ι, (TauCeti.grsNodalUnit hα j : K) * q.eval (α j) = g i j := by
    intro i
    have hi := hg.1 i
    rw [TauCeti.euclideanDual_reedSolomonCode hα hk, TauCeti.mem_grsCode] at hi
    exact hi
  choose p hp_deg hp_eval using hmem
  let φ : ι → (K ≃ₗ[F] K) := fun j ↦ mulLeftLinearEquiv F (TauCeti.grsNodalUnit hα j).ne_zero
  have hcomp : ∀ j : ι, (fun i : Fin ℓ ↦ g i j) =
      (φ j).toLinearMap ∘ fun i : Fin ℓ ↦ (p i).eval (α j) := by
    intro j
    ext i
    exact (hp_eval i j).symm
  refine ⟨p, ⟨hp_deg, ?_, ?_⟩, ?_⟩
  · have hli := hg.2.1
    rw [hcomp jStar] at hli
    exact ((φ jStar).toLinearMap.linearIndependent_iff (LinearEquiv.ker (φ jStar))).mp hli
  · have hspan := hg.2.2
    rw [hcomp jStar, Set.range_comp, ← Submodule.map_span] at hspan
    refine le_antisymm le_top ?_
    intro x _
    have hx : (φ jStar) x ∈
        Submodule.map (φ jStar).toLinearMap
          (Submodule.span F (Set.range fun i ↦ (p i).eval (α jStar))) := by
      rw [hspan]
      exact Submodule.mem_top
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp hx
    have hyx : y = x := (φ jStar).injective hxy
    rwa [← hyx]
  · rw [InformationTheory.polyRepairBandwidth_def, InformationTheory.traceRepairBandwidth_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [InformationTheory.helperTraceRank_def, hcomp j, Set.range_comp, ← Submodule.map_span]
    exact (LinearEquiv.finrank_map_eq (φ j) _).symm

/-- Equivalence between `IsOptimalBandwidthProfile F α k bStar` and coordinate-wise optimality
of `TauCeti.LinearCode.IsTraceRepairScheme` on `TauCeti.reedSolomonCode α k`. -/
theorem isOptimalBandwidthProfile_iff_traceRepair {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α) {k : ℕ} (hk : k ≤ Fintype.card ι)
    (bStar : ι → ℕ) :
    IsOptimalBandwidthProfile F α k bStar ↔
      (∀ jStar : ι, ∃ g : Fin (Module.finrank F K) → (ι → K),
        (TauCeti.reedSolomonCode α k).IsTraceRepairScheme F jStar g ∧
          InformationTheory.traceRepairBandwidth F jStar g = bStar jStar) ∧
      ∀ (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → (ι → K)),
        (TauCeti.reedSolomonCode α k).IsTraceRepairScheme F jStar g →
          bStar jStar ≤ InformationTheory.traceRepairBandwidth F jStar g := by
  refine ⟨fun hopt ↦ ⟨fun jStar ↦ ?_, fun jStar ℓ g hg ↦ ?_⟩,
    fun ⟨hfeas, hmin⟩ ↦ ⟨fun jStar ↦ ?_, fun jStar ℓ p hp ↦ ?_⟩⟩
  · obtain ⟨p, hp, hbw⟩ := hopt.1 jStar
    exact ⟨InformationTheory.polyDualWords hα 1 p,
      hp.isTraceRepairScheme_reedSolomonCode hα hk,
      (InformationTheory.traceRepairBandwidth_polyDualWords hα 1 jStar p).trans hbw⟩
  · obtain ⟨p, hp, hbw⟩ := exists_polyTraceRepairScheme_of_reedSolomonCode hα hk hg
    exact (hopt.2 jStar p hp).trans_eq hbw
  · obtain ⟨g, hg, hbw⟩ := hfeas jStar
    obtain ⟨p, hp, hbw_p⟩ := exists_polyTraceRepairScheme_of_reedSolomonCode hα hk hg
    exact ⟨p, hp, hbw_p.trans hbw⟩
  · exact (hmin jStar (InformationTheory.polyDualWords hα 1 p)
      (hp.isTraceRepairScheme_reedSolomonCode hα hk)).trans_eq
      (InformationTheory.traceRepairBandwidth_polyDualWords hα 1 jStar p)

/-- Sharp upper bound on polynomial trace repair bandwidth: every polynomial repair family `g`
has bandwidth at most `(Fintype.card ι - 1) * Module.finrank F K`. -/
theorem polyRepairBandwidth_le_card_sub_one_mul_finrank {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Module.Finite F K] [Fintype ι] [DecidableEq ι]
    (α : ι → K) (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]) :
    InformationTheory.polyRepairBandwidth F α jStar g ≤
      (Fintype.card ι - 1) * Module.finrank F K := by
  rw [InformationTheory.polyRepairBandwidth_def]
  refine (Finset.sum_le_sum fun j _ ↦ Submodule.finrank_le _).trans ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ,
    smul_eq_mul]

/-- Maximum node-wise repair bandwidth $\max_{j} b_j$ of a bandwidth profile `b : ι → ℕ`. -/
@[expose] def maxBandwidth {ι : Type*} [Fintype ι] (b : ι → ℕ) : ℕ :=
  Finset.univ.sup b

/-- Explicit definitional unfolding of `maxBandwidth`. -/
theorem maxBandwidth_def {ι : Type*} [Fintype ι] (b : ι → ℕ) :
    maxBandwidth b = Finset.univ.sup b := rfl

/-- Maximum bandwidth of a constant profile `fun _ ↦ c` over a nonempty index type equals `c`. -/
theorem maxBandwidth_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℕ) :
    maxBandwidth (fun _ : ι ↦ c) = c := by
  rw [maxBandwidth_def, Finset.sup_const Finset.univ_nonempty]

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma three_le_polyRepairBandwidth_rs_four_two
    (α : Fin 4 ≃ GaloisField 2 2) (jStar : Fin 4) {ℓ : ℕ}
    {g : Fin ℓ → (GaloisField 2 2)[X]}
    (hg : InformationTheory.IsPolyTraceRepairScheme (ZMod 2)
      (α : Fin 4 → GaloisField 2 2) 2 jStar g) :
    3 ≤ InformationTheory.polyRepairBandwidth (ZMod 2) (α : Fin 4 → GaloisField 2 2) jStar g := by
  classical
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (n := 2) (by decide)
  have hmds := TauCeti.isMDS_reedSolomonCode (k := 2) α.injective (by decide) (by decide)
  have hcode_dim :
      Module.finrank (GaloisField 2 2)
        (TauCeti.reedSolomonCode (α : Fin 4 → GaloisField 2 2) 2) = 2 :=
    TauCeti.finrank_reedSolomonCode α.injective (by decide)
  have htr := hg.isTraceRepairScheme_reedSolomonCode α.injective (by decide)
  have hcut := htr.cutSet_bound hmds (by rw [hcode_dim]; decide)
    (by rw [hcode_dim, Fintype.card_fin]; decide)
  rw [Fintype.card_fin, hfinrank, hcode_dim,
    InformationTheory.traceRepairBandwidth_polyDualWords] at hcut
  omega

/-- Concrete optimal bandwidth profile witness over $\mathbb{F}_4 / \mathbb{F}_2$:
the constant profile `bStar = fun _ : Fin 4 ↦ 3` is an optimal bandwidth profile for the
$[4, 2, 3]$ Reed–Solomon code (`k = 2`), with `maxBandwidth bStar = 3`. -/
theorem exists_optimalBandwidthProfile_rs_four_two :
    ∃ α : Fin 4 ≃ GaloisField 2 2,
      IsOptimalBandwidthProfile (ZMod 2) (α : Fin 4 → GaloisField 2 2) 2 (fun _ ↦ 3) ∧
        maxBandwidth (fun _ : Fin 4 ↦ 3) = 3 := by
  classical
  obtain ⟨α, b, W, _, hW_dim, _, _, _, _⟩ :=
    InformationTheory.exists_traceRepair_reedSolomon_four_two
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (n := 2) (by decide)
  have hdeg : Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) W ≤ Fintype.card (Fin 4) - 2 := by
    rw [hW_dim, Nat.card_zmod, Fintype.card_fin]; decide
  refine ⟨α, ⟨fun jStar ↦ ?_, fun jStar _ g hg ↦
    three_le_polyRepairBandwidth_rs_four_two α jStar hg⟩, maxBandwidth_const 3⟩
  let e : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)) ≃ Fin 2 := finCongr hfinrank
  let gSub := W.subspacePolyRepair b (α jStar)
  let g : Fin (Module.finrank (ZMod 2) (GaloisField 2 2)) → (GaloisField 2 2)[X] := gSub ∘ e
  have hsub := W.isPolyTraceRepairScheme_subspacePolyRepair
    (α := (α : Fin 4 → GaloisField 2 2)) b jStar hdeg
  have hbw_sub : InformationTheory.polyRepairBandwidth (ZMod 2) α jStar gSub = 3 := by
    rw [W.polyRepairBandwidth_subspacePolyRepair b α.injective jStar, hW_dim, Fintype.card_fin]
  have hrange : ∀ j : Fin 4,
      (Set.range fun i ↦ (g i).eval (α j)) = (Set.range fun i ↦ (gSub i).eval (α j)) :=
    fun j ↦ e.surjective.range_comp (fun i ↦ (gSub i).eval (α j))
  refine ⟨g, ⟨fun i ↦ hsub.1 (e i), ?_, ?_⟩, ?_⟩
  · exact (linearIndependent_equiv e).mpr hsub.2.1
  · rw [hrange jStar]; exact hsub.2.2
  · rw [InformationTheory.polyRepairBandwidth_def]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hbw_sub
    rw [hrange j]

/-- **Case-1 erratum counterexample for Definition 2**
(`V2-ISIT-RS-PracticalConsiderations.tex:935`): Definition 2 states $b_j \in [\ell]$ where
$\ell = [K : F]$. For the $[4, 2]$ Reed–Solomon code over $\mathbb{F}_4 / \mathbb{F}_2$ ($\ell =
2$),
no feasible bandwidth profile satisfies $b_j \le [K : F]$ for all nodes $j$, since every feasible
scheme requires at least $3$ bits per repaired node. -/
theorem not_exists_feasibleBandwidthProfile_le_finrank_rs_four_two
    (α : Fin 4 ≃ GaloisField 2 2) (b : Fin 4 → ℕ)
    (hb : IsFeasibleBandwidthProfile (ZMod 2) (α : Fin 4 → GaloisField 2 2) 2 b) :
    ¬ ∀ j : Fin 4, b j ≤ Module.finrank (ZMod 2) (GaloisField 2 2) := by
  intro hle
  let j₀ : Fin 4 := ⟨0, by decide⟩
  obtain ⟨g, hg, _⟩ := hb j₀
  have h3 := three_le_polyRepairBandwidth_rs_four_two α j₀ hg
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (n := 2) (by decide)
  have hj₀ := hle j₀
  omega

end BandwidthProfiles

end Papers.arxiv_2205_11015
