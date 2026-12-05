module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, "Zeta Functions for
   Tensor Codes", arXiv:2212.06249 (v1), https://arxiv.org/abs/2212.06249. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Papers.arxiv_2212_06249.RavagnaniTMRD
public import Papers.arxiv_2212_06249.RefinedClosure

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Section 6.4: Refined MacWilliams Identities and Multivariate Ravagnani Zeta Polynomials

This module formalizes the second half of Section 6 (`sec:refined`) of Giuseppe Cotardo,
*Zeta Functions for Tensor Codes* (`arXiv:2212.06249v1`), under standard Lean axioms:

* Dual-lattice expansion of refined binomial moments (`lem:BaBadual`,
  `refinedBinomMoment_eq_sum_dual`).
* Delsarte and Ravagnani refined MacWilliams identities (Theorem L1663: `item1:macwill`,
  `item2:macwill`).
* Multivariate Ravagnani tensor zeta polynomials, splitting decomposition, uniqueness, and
  rational generating-function identity (`thm:zetapolRrefined`), plus the degree-bound
  counterexample (`counterexample_thm_zetapolRrefined_degree`).

## Main declarations

* `Papers.arxiv_2212_06249.refinedBinomMoment_eq_sum_dual`
* `Papers.arxiv_2212_06249.refinedBinomMoment_delsarte_macwilliams`
* `Papers.arxiv_2212_06249.refinedBinomMoment_ravagnani_macwilliams`
* `Papers.arxiv_2212_06249.refinedZetaAt`
* `Papers.arxiv_2212_06249.refinedZeta_R_eq_sum_refinedZetaAt_sub`
* `Papers.arxiv_2212_06249.refinedZetaPolyCoeff_eq_zero_of_gt`
* `Papers.arxiv_2212_06249.refinedZetaAt_mul_prod_eq_refinedZetaPoly`
* `Papers.arxiv_2212_06249.eq_refinedZetaPoly_of_refinedZetaAt_mul_prod_eq`
* `Papers.arxiv_2212_06249.refinedZeta_R_mul_prod_eq`
* `Papers.arxiv_2212_06249.eq_refinedZetaPoly_of_mul_prod_eq`
* `Papers.arxiv_2212_06249.refinedZeta_R_eq_sum_div_prod_sub`
* `Papers.arxiv_2212_06249.counterexample_thm_zetapolRrefined_degree`

## Source correspondence

* `Zeta_Functions_for_Tensor_Codes.tex` (`arXiv:2212.06249v1`), Section 6 (`sec:refined`):
  `lem:BaBadual`, Theorem L1663 (`item1:macwill`, `item2:macwill`), `thm:zetapolRrefined`.

## Formalization notes

* `thm:zetapolRrefined` (`L1696`) states the degree cutoff of $P_{\mathcal{C}, i}^{(\mathrm{R},
  j)}$ as $n_1 - \frac{n_1}{n} t_j^{\mathrm{R}} + j + 1$ instead of
  $n_1 - \frac{n_1}{n}(t_1^{\mathrm{R}})^\perp + j + 1$
  (`counterexample_thm_zetapolRrefined_degree`).
-/

public section

namespace Papers.arxiv_2212_06249

open scoped BigOperators TensorProduct

/-! ### Private Ambient and Lattice Helpers -/

private lemma hr0_rmw {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) : 0 < r :=
  lt_of_lt_of_le (by decide) (isTensorDims_iff.mp h).1

private lemma dims_pos_rmw {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) (i : Fin r) :
    0 < dims i :=
  lt_of_lt_of_le (by decide) ((isTensorDims_iff.mp h).2.1.trans ((isTensorDims_iff.mp h).2.2.1 i))

private lemma firstDim_mul_ravagnaniStep_rmw {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) :
    firstDim dims * ravagnaniStep dims = totalDim dims := by
  have hr := hr0_rmw h; rw [ravagnaniStep_def, firstDim_of_pos dims hr, totalDim_def]
  exact Nat.mul_div_cancel' (Finset.dvd_prod_of_mem dims (Finset.mem_univ (⟨0, hr⟩ : Fin r)))

private lemma ravagnaniStep_pos_rmw {r : ℕ} {dims : Fin r → ℕ} (h : IsTensorDims dims) :
    0 < ravagnaniStep dims := Nat.pos_of_ne_zero fun h0 ↦ by
  have hm := firstDim_mul_ravagnaniStep_rmw h
  rw [h0, mul_zero, totalDim_def, eq_comm, Finset.prod_eq_zero_iff] at hm
  rcases hm with ⟨i, _, hi⟩; exact (dims_pos_rmw h i).ne' hi

private lemma one_lt_card_rat_rmw (Fq : Type*) [Field Fq] [Fintype Fq] :
    (1 : ℚ) < (Fintype.card Fq : ℚ) := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card Fq)

private lemma anticodeFamily_subset_closureAnticodes_rmw {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} (dims : Fin r → ℕ) (P : RefinedKind) :
    anticodeFamily Fq dims P.toAnticodeKind ⊆ closureAnticodes Fq dims := fun _ hA ↦ by
  cases P with
  | cl => simpa using hA
  | D => obtain ⟨_, _, i, _, W, rfl⟩ := mem_delsarteAnticodes_iff.mp (by simpa using hA)
         exact mem_closureAnticodes_iff.mpr ⟨_, (slotAnticode_def i W).symm⟩
  | R => obtain ⟨i, _, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp (by simpa using hA)
         exact mem_closureAnticodes_iff.mpr ⟨_, (slotAnticode_def i W).symm⟩

private lemma slotTuple_map_self_rmw {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} (i : Fin r)
    (h : dims i = dims i) (W : Submodule Fq (Fin (dims i) → Fq)) :
    W.map (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = W := by
  rw [show (LinearEquiv.funCongrLeft Fq Fq (finCongr h)).toLinearMap = LinearMap.id from by
    ext _ _; simp, Submodule.map_id]

private lemma slotAnticode_bot_rmw {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ} (i : Fin r) :
    slotAnticode (Fq := Fq) (dims := dims) i ⊥ = ⊥ := (slotAnticode_def i _).trans
  (closureSubspace_eq_bot_iff.mpr ⟨i, by rw [dite_eq_left rfl, Submodule.map_bot]⟩)

private lemma tensorWeight_le_of_mem_rmw {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    {A : Finset (TensorCode Fq dims)} {C B : TensorCode Fq dims} {j : ℕ} (hBA : B ∈ A)
    (hjB : j ≤ Module.finrank Fq ↥(C ⊓ B)) : tensorWeight A C j ≤ Module.finrank Fq ↥B := by
  rw [tensorWeight_def, ite_eq_left ⟨B, hBA, hjB⟩]; exact Nat.sInf_le ⟨B, hBA, hjB, rfl⟩

private lemma dimDist_slotAnticode_rmw {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (i : Fin r) {W : Submodule Fq (Fin (dims i) → Fq)}
    (hne : slotAnticode i W ≠ ⊥) :
    dimDist (slotAnticode i W) = ravagnaniTupleAt dims i (Module.finrank Fq ↥W) := by
  rw [slotAnticode_def] at hne ⊢; rw [dimDist_closureSubspace_of_ne_bot hne]; funext ℓ
  rcases eq_or_ne ℓ i with rfl | hℓ
  · rw [ravagnaniTupleAt_self, dite_eq_left rfl, slotTuple_map_self_rmw _ rfl]
  · rw [ravagnaniTupleAt_of_ne dims hℓ, dite_eq_right hℓ, finrank_top, Module.finrank_fin_fun]

private lemma finrank_orthogonal_slot {Fq : Type*} [Field Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hpos : ∀ j : Fin r, 0 < dims j) (i : Fin r) (W : Submodule Fq (Fin (dims i) → Fq)) :
    Module.finrank Fq ↥(LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) W) =
      dims i - Module.finrank Fq ↥W := by
  let S := totalDim dims / dims i
  have hS_pos : 0 < S := Nat.div_pos (Nat.le_of_dvd
    (by rw [totalDim_def]; exact Finset.prod_pos fun j _ ↦ hpos j)
    (by rw [totalDim_def]; exact Finset.dvd_prod_of_mem dims (Finset.mem_univ i))) (hpos i)
  have hS_mul : S * dims i = totalDim dims :=
    Nat.div_mul_cancel (by rw [totalDim_def]; exact Finset.dvd_prod_of_mem dims (Finset.mem_univ i))
  have h1 := finrank_slotAnticode hpos i
    (LinearMap.BilinForm.orthogonal (dotProductBilin Fq Fq) W)
  have h2 := finrank_dualCode (slotAnticode (Fq := Fq) (dims := dims) i W)
  rw [← dualCode_slotAnticode, h2, finrank_slotAnticode hpos i W] at h1
  have hW_le : Module.finrank Fq ↥W ≤ dims i := by simpa using Submodule.finrank_le W
  exact Nat.eq_of_mul_eq_mul_left hS_pos
    (h1.symm.trans (by
      change totalDim dims - S * Module.finrank Fq ↥W = _
      rw [← hS_mul, ← Nat.mul_sub_left_distrib]))

private lemma tupleMod_apply_mod {r : ℕ} (a b : ZTuple r) (ℓ : Fin r) :
    tupleMod a b ℓ = a ℓ % b ℓ := tupleMod_apply a b ℓ

private lemma dimDist_dualCode_slotAnticode {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (i : Fin r)
    (W : Submodule Fq (Fin (dims i) → Fq)) :
    dimDist (dualCode (slotAnticode (Fq := Fq) (dims := dims) i W)) =
      dualTuple dims (dimDist (slotAnticode (Fq := Fq) (dims := dims) i W)) := by
  have hr0 := hr0_rmw hdims; have hpos := dims_pos_rmw hdims
  have hne_zt : zeroTuple r ≠ fullTuple dims := fun h ↦ by
    have := congrFun h ⟨0, hr0⟩; rw [zeroTuple_apply, fullTuple_apply] at this
    have := hpos ⟨0, hr0⟩; omega
  have htop_dd : dimDist (⊤ : TensorCode Fq dims) = fullTuple dims := by
    rw [show (⊤ : TensorCode Fq dims) = closureSubspace fun _ ↦ ⊤ from
        ((closureSubspace_eq_top_iff hpos).mpr fun _ ↦ rfl).symm,
      dimDist_closureSubspace_of_ne_bot fun h ↦ by
        obtain ⟨j, hj⟩ := closureSubspace_eq_bot_iff.mp h
        have := congrArg (fun V : Submodule Fq (Fin (dims j) → Fq) ↦ Module.finrank Fq ↥V) hj
        rw [finrank_top, finrank_bot, Module.finrank_fin_fun] at this; exact (hpos j).ne' this]
    funext ℓ; rw [finrank_top, Module.finrank_fin_fun, fullTuple_apply]
  by_cases hbot : W = ⊥
  · subst hbot
    rw [slotAnticode_bot_rmw, dualCode_bot, dimDist_bot, htop_dd, dualTuple_def,
      ite_eq_right hne_zt]
    funext ℓ; rw [tupleMod_apply_mod, zeroTuple_apply, fullTuple_apply, Int.zero_emod, sub_zero]
  · by_cases htop : W = ⊤
    · subst htop
      rw [(slotAnticode_eq_top_iff hpos).mpr rfl, dualCode_top, dimDist_bot, dualTuple_def,
        htop_dd, ite_eq_left rfl]
    · have hA_ne : slotAnticode (Fq := Fq) (dims := dims) i W ≠ ⊥ := fun h ↦
        hbot ((slotAnticode_eq_bot_iff hpos).mp h)
      have hW_lt : Module.finrank Fq ↥W < dims i := lt_of_le_of_ne
        (by simpa using Submodule.finrank_le W) fun h ↦ htop (Submodule.eq_top_of_finrank_eq
          (by simpa [Module.finrank_fin_fun] using h))
      have hdual_ne : dualCode (slotAnticode (Fq := Fq) (dims := dims) i W) ≠ ⊥ := fun h ↦
        htop (by
          have := congrArg dualCode h; rw [dualCode_dualCode, dualCode_bot] at this
          exact (slotAnticode_eq_top_iff hpos).mp this)
      rw [dualCode_slotAnticode] at hdual_ne ⊢
      rw [dimDist_slotAnticode_rmw i hdual_ne, dimDist_slotAnticode_rmw i hA_ne,
        finrank_orthogonal_slot hpos i W, dualTuple_def, ite_eq_right fun h ↦ by
          have := congrFun h i; rw [ravagnaniTupleAt_self, fullTuple_apply] at this; omega]
      funext ℓ; rcases eq_or_ne ℓ i with rfl | hℓ
      · rw [ravagnaniTupleAt_self, tupleMod_apply_mod, fullTuple_apply, ravagnaniTupleAt_self,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hW_lt)]
        omega
      · rw [ravagnaniTupleAt_of_ne dims hℓ, tupleMod_apply_mod, fullTuple_apply,
          ravagnaniTupleAt_of_ne dims hℓ, Int.emod_self, sub_zero]

private lemma dualTuple_dualTuple_slot {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims)
    {P : RefinedKind} (hP : P = .D ∨ P = .R) {a : ZTuple r}
    (ha : a ∈ insert (zeroTuple r) (nLat dims P)) :
    dualTuple dims a ∈ insert (zeroTuple r) (nLat dims P) ∧
      dualTuple dims (dualTuple dims a) = a := by
  have hr0 := hr0_rmw hdims; have hpos := dims_pos_rmw hdims
  have hne_zt : zeroTuple r ≠ fullTuple dims := fun h ↦ by
    have := congrFun h ⟨0, hr0⟩; rw [zeroTuple_apply, fullTuple_apply] at this
    have := hpos ⟨0, hr0⟩; omega
  have hdz : dualTuple dims (zeroTuple r) = fullTuple dims := by
    rw [dualTuple_def, ite_eq_right hne_zt]; funext ℓ
    rw [tupleMod_apply_mod, zeroTuple_apply, fullTuple_apply, Int.zero_emod, sub_zero]
  have hdf : dualTuple dims (fullTuple dims) = zeroTuple r := by
    rw [dualTuple_def, ite_eq_left rfl]
  rcases Finset.mem_insert.mp ha with rfl | haP
  · exact ⟨Finset.mem_insert_of_mem (hdz ▸ fullTuple_mem_nLat hdims P), hdz ▸ hdf⟩
  · by_cases haf : a = fullTuple dims
    · subst haf; exact ⟨hdf ▸ Finset.mem_insert_self _ _, hdf ▸ hdz⟩
    · have haCl := nLat_subset_nLatCl dims P haP
      obtain ⟨i, hi_cond, hi_all⟩ : ∃ i : Fin r,
          ((P = .D → InZLatDAt dims i a) ∧ (P = .R → InZLatRAt dims i a)) ∧
            ∀ j : Fin r, j ≠ i → a j = (dims j : ℤ) := by
        rcases hP with rfl | rfl
        · obtain ⟨i, hi⟩ := inZLatD_iff.mp (mem_nLatD_iff.mp (nLat_D dims ▸ haP)).2
          exact ⟨i, ⟨fun _ ↦ hi, fun h ↦ by cases h⟩, (inZLatDAt_iff.mp hi).2⟩
        · obtain ⟨i, hi⟩ := inZLatR_iff.mp (mem_nLatR_iff.mp (nLat_R dims ▸ haP)).2
          exact ⟨i, ⟨(fun h ↦ by cases h), fun _ ↦ hi⟩, (inZLatRAt_iff.mp hi).2⟩
      have hai_lt : a i < (dims i : ℤ) := lt_of_le_of_ne (mem_nLatCl_iff.mp haCl i).2 fun heq ↦
        haf (funext fun j ↦ (eq_or_ne j i).elim (· ▸ heq.trans (fullTuple_apply dims i).symm)
          fun hj ↦ (hi_all j hj).trans (fullTuple_apply dims j).symm)
      have hai_ge : 1 ≤ a i := (mem_nLatCl_iff.mp haCl i).1
      have hda : dualTuple dims a = ravagnaniTupleAt dims i ((dims i : ℤ) - a i) := by
        rw [dualTuple_def, ite_eq_right haf]; funext ℓ; rcases eq_or_ne ℓ i with rfl | hℓ
        · rw [ravagnaniTupleAt_self, tupleMod_apply_mod, fullTuple_apply,
            Int.emod_eq_of_lt (by omega) hai_lt]
        · rw [ravagnaniTupleAt_of_ne dims hℓ, tupleMod_apply_mod, fullTuple_apply, hi_all ℓ hℓ,
            Int.emod_self, sub_zero]
      have hda_ne : dualTuple dims a ≠ fullTuple dims := fun h ↦ by
        have := congrFun h i; rw [hda, ravagnaniTupleAt_self, fullTuple_apply] at this; omega
      have hmem_nLat : dualTuple dims a ∈ nLat dims P := by
        have hcl' : dualTuple dims a ∈ nLatCl dims := mem_nLatCl_iff.mpr fun ℓ ↦ by
          rw [hda]; rcases eq_or_ne ℓ i with rfl | hℓ
          · rw [ravagnaniTupleAt_self]; omega
          · rw [ravagnaniTupleAt_of_ne dims hℓ]; have := hpos ℓ; omega
        rcases hP with rfl | rfl
        · exact nLat_D dims ▸ mem_nLatD_iff.mpr ⟨hcl', inZLatD_iff.mpr ⟨i, inZLatDAt_iff.mpr
            ⟨(inZLatDAt_iff.mp (hi_cond.1 rfl)).1, fun ℓ hℓ ↦ by
              rw [hda, ravagnaniTupleAt_of_ne dims hℓ]⟩⟩⟩
        · exact nLat_R dims ▸ mem_nLatR_iff.mpr ⟨hcl', inZLatR_iff.mpr ⟨i, inZLatRAt_iff.mpr
            ⟨(inZLatRAt_iff.mp (hi_cond.2 rfl)).1, fun ℓ hℓ ↦ by
              rw [hda, ravagnaniTupleAt_of_ne dims hℓ]⟩⟩⟩
      refine ⟨Finset.mem_insert_of_mem hmem_nLat, ?_⟩
      rw [dualTuple_def, ite_eq_right hda_ne]; funext ℓ; rcases eq_or_ne ℓ i with rfl | hℓ
      · rw [tupleMod_apply_mod, fullTuple_apply, hda, ravagnaniTupleAt_self,
          Int.emod_eq_of_lt (by omega) (by omega)]; ring
      · rw [tupleMod_apply_mod, fullTuple_apply, hda, ravagnaniTupleAt_of_ne dims hℓ,
          Int.emod_self, sub_zero, hi_all ℓ hℓ]

/-! ### 1. Dual Expansion and Refined MacWilliams Identities (`lem:BaBadual`, Theorem L1663) -/

/-- Dual-lattice expansion of refined tensor binomial moments (`lem:BaBadual`): for any anticode
family $\mathcal{A}^{\mathrm{P}}$ ($\mathrm{P} \in \{\mathrm{cl}, \mathrm{D}, \mathrm{R}\}$)
and $\mathfrak{a} \in \mathfrak{Z}^{\mathrm{cl}}$,
$B_{\mathfrak{a}}^{(\mathrm{P}, j)}(\mathcal{C}) = \sum_{s=0}^j q^{s(k +
\llbracket \mathfrak{a} \rrbracket - n - j + s)} \binom{k + \llbracket \mathfrak{a} \rrbracket
- n}{j - s}_q \sum_{A \in \mathcal{A}_{\mathfrak{a}}^{\mathrm{P}}}
\begin{bmatrix} \dim(\mathcal{C}^\perp \cap A^\perp) \\ s \end{bmatrix}_q$. -/
theorem refinedBinomMoment_eq_sum_dual {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (P : RefinedKind) (C : TensorCode Fq dims) (j : ℕ) (a : ZTuple r) :
    refinedBinomMoment P C j a =
      ∑ s ∈ Finset.range (j + 1),
        (Fintype.card Fq : ℚ) ^
            ((s : ℤ) * ((Module.finrank Fq ↥C : ℤ) + tupleProd a -
              (totalDim dims : ℤ) - (j : ℤ) + (s : ℤ))) *
          intQBinom (Fintype.card Fq : ℚ)
            ((Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ)) ((j - s : ℕ) : ℤ) *
          ∑ A ∈ refinedAnticodesOfDist Fq dims P a,
            (qBinom (Fintype.card Fq) (Module.finrank Fq ↥(dualCode C ⊓ dualCode A)) s : ℚ) := by
  let q : ℚ := (Fintype.card Fq : ℚ); have hq1 : (1 : ℚ) < q := one_lt_card_rat_rmw Fq
  let x : ℤ := (Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ)
  have hterm : ∀ A ∈ refinedAnticodesOfDist Fq dims P a,
      (binomMomentAt C A j : ℚ) = ∑ s ∈ Finset.range (j + 1),
        (Fintype.card Fq : ℚ) ^ ((s : ℤ) * (x - (j : ℤ) + (s : ℤ))) *
          intQBinom (Fintype.card Fq : ℚ) x ((j - s : ℕ) : ℤ) *
          (qBinom (Fintype.card Fq) (Module.finrank Fq ↥(dualCode C ⊓ dualCode A)) s : ℚ) := by
    intro A hA
    obtain ⟨hAP, hdim⟩ := mem_refinedAnticodesOfDist_iff.mp hA
    have hAdim : (Module.finrank Fq ↥A : ℤ) = tupleProd a := by
      rw [← tupleProd_dimDist_of_mem_closureAnticodes
        (anticodeFamily_subset_closureAnticodes_rmw dims P hAP), hdim]
    have hmod := finrank_inf_add_totalDim C A
    have hCA : (Module.finrank Fq ↥(C ⊓ A) : ℤ) =
        (Module.finrank Fq ↥(dualCode C ⊓ dualCode A) : ℤ) + x := by
      dsimp only [x]; omega
    rw [binomMomentAt_apply, ← intQBinom_natCast hq1, hCA, intQBinom_add_eq_sum_left hq1]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [intQBinom_natCast hq1]; dsimp only [q]; ring
  rw [refinedBinomMoment_def, Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]

private lemma refinedBinomMoment_slot_macwilliams {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) {P : RefinedKind} (hP : P = .D ∨ P = .R)
    (C : TensorCode Fq dims) (j : ℕ) {a : ZTuple r}
    (ha : a ∈ insert (zeroTuple r) (nLat dims P)) :
    refinedBinomMoment P C j a =
      ∑ s ∈ Finset.range (j + 1),
        (Fintype.card Fq : ℚ) ^
            ((s : ℤ) * ((Module.finrank Fq ↥C : ℤ) + tupleProd a -
              (totalDim dims : ℤ) - (j : ℤ) + (s : ℤ))) *
          intQBinom (Fintype.card Fq : ℚ)
            ((Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ)) ((j - s : ℕ) : ℤ) *
          refinedBinomMoment P (dualCode C) s (dualTuple dims a) := by
  have hmem_dual : ∀ {B : TensorCode Fq dims}, B ∈ anticodeFamily Fq dims P.toAnticodeKind →
      dualCode B ∈ anticodeFamily Fq dims P.toAnticodeKind ∧
        dimDist (dualCode B) = dualTuple dims (dimDist B) := fun {B} hB ↦ by
    rcases hP with rfl | rfl
    · rw [RefinedKind.toAnticodeKind_D, anticodeFamily_D] at hB ⊢
      obtain ⟨_, _, i, _, W, rfl⟩ := mem_delsarteAnticodes_iff.mp hB
      exact ⟨dualAnticodeFamily_delsarte_eq (Fq := Fq) dims ▸
          mem_dualAnticodeFamily_iff.mpr ⟨_, hB, rfl⟩,
        dimDist_dualCode_slotAnticode hdims i W⟩
    · rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R] at hB ⊢
      obtain ⟨i, _, W, rfl⟩ := mem_ravagnaniAnticodes_iff.mp hB
      exact ⟨dualAnticodeFamily_ravagnani_eq (Fq := Fq) dims ▸
          mem_dualAnticodeFamily_iff.mpr ⟨_, hB, rfl⟩,
        dimDist_dualCode_slotAnticode hdims i W⟩
  have hinv := (dualTuple_dualTuple_slot hdims hP ha).2
  rw [refinedBinomMoment_eq_sum_dual]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
  rw [refinedBinomMoment_def]
  refine Finset.sum_bij (fun A _ ↦ dualCode A)
    (fun A hA ↦ by
      obtain ⟨hAP, hdim⟩ := mem_refinedAnticodesOfDist_iff.mp hA
      have hd := hmem_dual hAP
      exact mem_refinedAnticodesOfDist_iff.mpr ⟨hd.1, hd.2.trans (hdim ▸ rfl)⟩)
    (fun A₁ _ A₂ _ heq ↦ by simpa using congrArg dualCode heq)
    (fun B hB ↦ by
      obtain ⟨hBP, hBdim⟩ := mem_refinedAnticodesOfDist_iff.mp hB
      have hd := hmem_dual hBP
      exact ⟨dualCode B, mem_refinedAnticodesOfDist_iff.mpr
        ⟨hd.1, hd.2.trans (hBdim ▸ hinv)⟩, dualCode_dualCode B⟩)
    fun _ _ ↦ by rw [binomMomentAt_apply]

/-- Delsarte refined MacWilliams identity (Theorem L1663(`item1:macwill`)): for every
$\mathfrak{a} \in \mathfrak{N}^{\mathrm{D}} \cup \{\mathfrak{o}\}$,
$B_{\mathfrak{a}}^{(\mathrm{D}, j)}(\mathcal{C}) = \sum_{s=0}^j q^{s(k +
\llbracket \mathfrak{a} \rrbracket - n - j + s)} \binom{k + \llbracket \mathfrak{a} \rrbracket
- n}{j - s}_q B_{\overline{\mathfrak{a}}}^{(\mathrm{D}, s)}(\mathcal{C}^\perp)$. -/
theorem refinedBinomMoment_delsarte_macwilliams {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ)
    {a : ZTuple r} (ha : a ∈ insert (zeroTuple r) (nLatD dims)) :
    refinedBinomMoment .D C j a =
      ∑ s ∈ Finset.range (j + 1),
        (Fintype.card Fq : ℚ) ^
            ((s : ℤ) * ((Module.finrank Fq ↥C : ℤ) + tupleProd a -
              (totalDim dims : ℤ) - (j : ℤ) + (s : ℤ))) *
          intQBinom (Fintype.card Fq : ℚ)
            ((Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ)) ((j - s : ℕ) : ℤ) *
          refinedBinomMoment .D (dualCode C) s (dualTuple dims a) :=
  refinedBinomMoment_slot_macwilliams hdims (Or.inl rfl) C j (nLat_D dims ▸ ha)

/-- Ravagnani refined MacWilliams identity (Theorem L1663(`item2:macwill`)): for every
$\mathfrak{a} \in \mathfrak{N}^{\mathrm{R}} \cup \{\mathfrak{o}\}$,
$B_{\mathfrak{a}}^{(\mathrm{R}, j)}(\mathcal{C}) = \sum_{s=0}^j q^{s(k +
\llbracket \mathfrak{a} \rrbracket - n - j + s)} \binom{k + \llbracket \mathfrak{a} \rrbracket
- n}{j - s}_q B_{\overline{\mathfrak{a}}}^{(\mathrm{R}, s)}(\mathcal{C}^\perp)$. -/
theorem refinedBinomMoment_ravagnani_macwilliams {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ)
    {a : ZTuple r} (ha : a ∈ insert (zeroTuple r) (nLatR dims)) :
    refinedBinomMoment .R C j a =
      ∑ s ∈ Finset.range (j + 1),
        (Fintype.card Fq : ℚ) ^
            ((s : ℤ) * ((Module.finrank Fq ↥C : ℤ) + tupleProd a -
              (totalDim dims : ℤ) - (j : ℤ) + (s : ℤ))) *
          intQBinom (Fintype.card Fq : ℚ)
            ((Module.finrank Fq ↥C : ℤ) + tupleProd a - (totalDim dims : ℤ)) ((j - s : ℕ) : ℤ) *
          refinedBinomMoment .R (dualCode C) s (dualTuple dims a) :=
  refinedBinomMoment_slot_macwilliams hdims (Or.inr rfl) C j (nLat_R dims ▸ ha)

/-! ### 2. Refined Ravagnani Zeta Polynomials (`thm:zetapolRrefined`) -/

/-- Directional formal power series $Z_{\mathcal{C}, i}^{(\mathrm{R}, j)}(\boldsymbol{T}) =
\left(\sum_{a \ge 0} b_{\mathfrak{a}_i(a)}^{(\mathrm{R}, j)}(\mathcal{C}) T_i^a\right)
\prod_{\ell \neq i} T_\ell^{n_\ell}$ (`thm:zetapolRrefined`, `L1705`). -/
noncomputable def refinedZetaAt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) : MvPowerSeries (Fin r) ℚ := by
  classical
  exact fun d : Fin r →₀ ℕ ↦
    if ∀ ℓ : Fin r, ℓ ≠ i → d ℓ = dims ℓ then
      refinedNormMoment .R C j (ravagnaniTupleAt dims i (d i : ℤ))
    else 0

theorem refinedZetaAt_def {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (C : TensorCode Fq dims) (j : ℕ) (i : Fin r) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d (refinedZetaAt C j i) =
      if ∀ ℓ : Fin r, ℓ ≠ i → d ℓ = dims ℓ then
        refinedNormMoment .R C j (ravagnaniTupleAt dims i (d i : ℤ))
      else 0 := by
  classical
  rfl

private lemma coeff_full_monomial_rmw {r : ℕ} (dims : Fin r → ℕ) (c : ℚ) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.C c * ∏ ℓ : Fin r, MvPowerSeries.X ℓ ^ dims ℓ) =
      if ∀ ℓ : Fin r, d ℓ = dims ℓ then c else 0 := by
  classical
  let d₀ : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm dims
  have hprod : (∏ ℓ : Fin r, (MvPowerSeries.X ℓ : MvPowerSeries (Fin r) ℚ) ^ dims ℓ) =
      MvPowerSeries.monomial d₀ 1 := by
    have hsum : ∀ s : Finset (Fin r),
        (∏ ℓ ∈ s, (MvPowerSeries.X ℓ : MvPowerSeries (Fin r) ℚ) ^ dims ℓ) =
          MvPowerSeries.monomial (∑ ℓ ∈ s, Finsupp.single ℓ (dims ℓ)) 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [MvPowerSeries.monomial_zero_eq_C]
      | insert ℓ s hℓ ih => rw [Finset.prod_insert hℓ, Finset.sum_insert hℓ, ih,
          MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial, mul_one]
    exact (hsum Finset.univ).trans <| congrArg (fun x ↦ MvPowerSeries.monomial x (1 : ℚ))
      (Finsupp.ext fun j ↦ by simp [d₀, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.single_apply])
  rw [hprod, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial]
  have heq : d = d₀ ↔ ∀ ℓ : Fin r, d ℓ = dims ℓ :=
    ⟨fun h ↦ h ▸ congrFun (Finsupp.equivFunOnFinite.apply_symm_apply dims),
      fun h ↦ Finsupp.ext fun ℓ ↦ (h ℓ).trans
        (congrFun (Finsupp.equivFunOnFinite.apply_symm_apply dims) ℓ).symm⟩
  by_cases hall : ∀ ℓ : Fin r, d ℓ = dims ℓ
  · rw [ite_eq_left hall, ite_eq_left (heq.mpr hall), mul_one]
  · rw [ite_eq_right hall, ite_eq_right (fun h ↦ hall (heq.mp h)), mul_zero]

/-- Inclusion-exclusion splitting of $Z_{\mathcal{C}}^{(\mathrm{R}, j)}(\boldsymbol{T})$ into
directional zeta series (`thm:zetapolRrefined`, `eq:zetarefined`). -/
theorem refinedZeta_R_eq_sum_refinedZetaAt_sub {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) :
    refinedZeta .R C j =
      (∑ i ∈ firstDeltaSet dims, refinedZetaAt C j i) -
        ((firstDeltaSet dims).card - 1 : ℚ) •
          (MvPowerSeries.C (refinedNormMoment .R C j (fullTuple dims)) *
            ∏ ℓ : Fin r, MvPowerSeries.X ℓ ^ dims ℓ) := by
  classical
  have hr0 := hr0_rmw hdims
  apply MvPowerSeries.ext; intro d
  rw [map_sub, map_sum, MvPowerSeries.coeff_smul, coeff_full_monomial_rmw]
  let P (i : Fin r) : Prop := ∀ ℓ : Fin r, ℓ ≠ i → d ℓ = dims ℓ
  by_cases hall : ∀ ℓ : Fin r, d ℓ = dims ℓ
  · have hnat : (fun i : Fin r ↦ (d i : ℤ)) = fullTuple dims := funext fun ℓ ↦ by
      rw [hall ℓ, fullTuple_apply]
    have hZ : InZLat dims .R (fullTuple dims) := (inZLat_R dims _).mpr <| inZLatR_iff.mpr
      ⟨⟨0, hr0⟩, inZLatRAt_iff.mpr ⟨mem_firstDeltaSet_iff.mpr (firstDim_of_pos dims hr0),
        fun j _ ↦ fullTuple_apply dims j⟩⟩
    have hQ : RefinedZetaPred dims .R (fullTuple dims) := by
      rw [refinedZetaPred_R, show tupleProd (fullTuple dims) = (totalDim dims : ℤ) by
        rw [tupleProd_def, totalDim_def, Nat.cast_prod]; simp [fullTuple_apply]]
      exact dvd_mul_right _ _
    rw [coeff_refinedZeta_of_mem _ _ _ _ (hnat ▸ ⟨hZ, hQ⟩), hnat, ite_eq_left hall,
      Finset.sum_congr rfl fun i _ ↦ by
        rw [refinedZetaAt_def, ite_eq_left fun ℓ _ ↦ hall ℓ,
          show ravagnaniTupleAt dims i (d i : ℤ) = fullTuple dims by
            funext ℓ; rcases eq_or_ne ℓ i with rfl | hℓ
            · rw [ravagnaniTupleAt_self, fullTuple_apply, hall ℓ]
            · rw [ravagnaniTupleAt_of_ne dims hℓ, fullTuple_apply]],
      Finset.sum_const, nsmul_eq_mul]; ring
  · rw [ite_eq_right hall, mul_zero, sub_zero]
    have huniq : ∀ i₁ ∈ firstDeltaSet dims, ∀ i₂ ∈ firstDeltaSet dims,
        P i₁ → P i₂ → i₁ = i₂ := fun i₁ _ i₂ _ h₁ h₂ ↦ by_contra fun hne ↦ hall fun ℓ ↦
      (eq_or_ne ℓ i₁).elim (fun h ↦ h₂ ℓ (h ▸ hne)) (h₁ ℓ)
    by_cases hex : ∃ i ∈ firstDeltaSet dims, P i
    · rcases hex with ⟨i₀, hi₀, hPi₀⟩
      have hvec : (fun ℓ : Fin r ↦ (d ℓ : ℤ)) = ravagnaniTupleAt dims i₀ (d i₀ : ℤ) :=
        funext fun ℓ ↦ (eq_or_ne ℓ i₀).elim (fun h ↦ h ▸ (ravagnaniTupleAt_self _ _ _).symm)
          fun h ↦ by rw [ravagnaniTupleAt_of_ne dims h, hPi₀ ℓ h]
      have hZ : InZLat dims .R (fun ℓ ↦ (d ℓ : ℤ)) := (inZLat_R dims _).mpr <| inZLatR_iff.mpr
        ⟨i₀, inZLatRAt_iff.mpr ⟨hi₀, fun ℓ hℓ ↦ by rw [hPi₀ ℓ hℓ]⟩⟩
      have hQ : RefinedZetaPred dims .R (fun ℓ ↦ (d ℓ : ℤ)) := by
        rw [hvec, refinedZetaPred_R, tupleProd_ravagnaniTupleAt_eq_mul hdims hi₀,
          ← firstDim_mul_ravagnaniStep_rmw hdims]; push_cast
        exact ⟨(d i₀ : ℤ), by ring⟩
      rw [coeff_refinedZeta_of_mem _ _ _ _ ⟨hZ, hQ⟩, hvec,
        Finset.sum_eq_single i₀ (fun i hi hne ↦ by
          rw [refinedZetaAt_def, ite_eq_right fun hPi ↦ hne (huniq i hi i₀ hi₀ hPi hPi₀)])
          (fun h ↦ absurd hi₀ h),
        refinedZetaAt_def, ite_eq_left hPi₀]
    · have hnotZ : ¬InZLat dims .R (fun ℓ ↦ (d ℓ : ℤ)) := fun h ↦ by
        obtain ⟨i, hi⟩ := inZLatR_iff.mp ((inZLat_R dims _).mp h)
        exact hex ⟨i, (inZLatRAt_iff.mp hi).1, fun ℓ hℓ ↦
          Int.ofNat.inj ((inZLatRAt_iff.mp hi).2 ℓ hℓ)⟩
      rw [coeff_refinedZeta_of_not_mem _ _ _ _ (fun ⟨h, _⟩ ↦ hnotZ h)]
      exact (Finset.sum_eq_zero fun i hi ↦ by
        rw [refinedZetaAt_def, ite_eq_right fun hPi ↦ hex ⟨i, hi, hPi⟩]).symm

/-- Vanishing of `refinedZetaPolyCoeff C j i a` for negative $a < 0$. -/
theorem refinedZetaPolyCoeff_of_neg {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) (j : ℕ) (i : Fin r)
    {a : ℤ} (ha : a < 0) : refinedZetaPolyCoeff C j i a = 0 := by
  have hpos := dims_pos_rmw hdims
  rw [refinedZetaPolyCoeff_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hneg : tupleProd (ravagnaniTupleAt dims i (a - (s : ℤ))) <
      (tensorWeight (anticodeFamily Fq dims RefinedKind.R.toAnticodeKind) C j : ℤ) := by
    have hprod_neg : tupleProd (ravagnaniTupleAt dims i (a - (s : ℤ))) < 0 := by
      rw [tupleProd_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ravagnaniTupleAt_self]
      exact mul_neg_of_neg_of_pos (by omega) (Finset.prod_pos fun ℓ hℓ ↦ by
        rw [ravagnaniTupleAt_of_ne dims (Finset.ne_of_mem_erase hℓ)]
        exact Int.natCast_pos.mpr (hpos ℓ))
    exact hprod_neg.trans_le (Int.natCast_nonneg _)
  rw [refinedNormMoment_of_lt .R C j hneg, mul_zero]

private lemma dual_ravagnaniWeight_le_finrank_add_step {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) :
    (ravagnaniWeight (dualCode C) 1 : ℤ) ≤
      (Module.finrank Fq ↥C : ℤ) + (ravagnaniStep dims : ℤ) := by
  have hm_pos := ravagnaniStep_pos_rmw hdims
  have hmZ : (0 : ℤ) < (ravagnaniStep dims : ℤ) := Nat.cast_pos.mpr hm_pos
  have hkd : Module.finrank Fq ↥C + Module.finrank Fq ↥(dualCode C) = totalDim dims := by
    have := finrank_dualCode C; have := Submodule.finrank_le C; rw [finrank_tensorSpace] at this
    omega
  rcases Nat.eq_zero_or_pos (Module.finrank Fq ↥(dualCode C)) with h0 | hp
  · rw [show dualCode C = ⊥ from Submodule.finrank_eq_zero.mp h0, ravagnaniWeight_bot_one]
    omega
  · have hsb := ravagnaniWeight_singleton_bound hdims (dualCode C) hp
    have := Int.mul_ediv_add_emod ((Module.finrank Fq ↥(dualCode C) : ℤ) - 1)
      (ravagnaniStep dims : ℤ)
    have := Int.emod_lt_of_pos ((Module.finrank Fq ↥(dualCode C) : ℤ) - 1) hmZ
    change (ravagnaniWeight (dualCode C) 1 : ℤ) ≤ (totalDim dims : ℤ) -
      (ravagnaniStep dims : ℤ) * (((Module.finrank Fq ↥(dualCode C) : ℤ) - 1) /
        (ravagnaniStep dims : ℤ)) at hsb
    omega

private lemma refinedNormMoment_ravagnaniTupleAt_eq_of_gt {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ Module.finrank Fq ↥C) {i : Fin r} (hi : i ∈ firstDeltaSet dims)
    {y : ℤ} (hy : (firstDim dims : ℤ) -
      ((ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims : ℕ) : ℤ) < y) :
    refinedNormMoment .R C j (ravagnaniTupleAt dims i y) =
      intQBinom (Fintype.card Fq : ℚ)
        ((Module.finrank Fq ↥C : ℤ) + (ravagnaniStep dims : ℤ) * y - (totalDim dims : ℤ))
        (j : ℤ) := by
  let q : ℚ := (Fintype.card Fq : ℚ); let m := ravagnaniStep dims
  have hq1 : (1 : ℚ) < q := one_lt_card_rat_rmw Fq; have hm_pos := ravagnaniStep_pos_rmw hdims
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
  have hdiv_eq : (ravagnaniWeight (dualCode C) 1 / m) * m = ravagnaniWeight (dualCode C) 1 :=
    Nat.div_mul_cancel (ravagnaniStep_dvd_ravagnaniWeight hdims (dualCode C) 1)
  have h1m : (firstDim dims : ℤ) * (m : ℤ) = (totalDim dims : ℤ) := by
    exact_mod_cast firstDim_mul_ravagnaniStep_rmw hdims
  have h2m : ((ravagnaniWeight (dualCode C) 1 / m : ℕ) : ℤ) * (m : ℤ) =
      (ravagnaniWeight (dualCode C) 1 : ℤ) := by exact_mod_cast hdiv_eq
  have hbound : (totalDim dims : ℤ) - (ravagnaniWeight (dualCode C) 1 : ℤ) =
      (m : ℤ) * ((firstDim dims : ℤ) -
        ((ravagnaniWeight (dualCode C) 1 / m : ℕ) : ℤ)) := by linarith
  have hprod : tupleProd (ravagnaniTupleAt dims i y) = (m : ℤ) * y :=
    tupleProd_ravagnaniTupleAt_eq_mul hdims hi y
  have hgt_dual : (totalDim dims : ℤ) -
      (dualTensorWeight (anticodeFamily Fq dims RefinedKind.R.toAnticodeKind)
        (dualCode C) 1 : ℤ) < tupleProd (ravagnaniTupleAt dims i y) := by
    rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R, dualTensorWeight_ravagnani_eq, hprod,
      hbound]
    exact mul_lt_mul_of_pos_left hy hmZ
  have hdual_le := dual_ravagnaniWeight_le_finrank_add_step hdims C
  have hmy : (totalDim dims : ℤ) - (ravagnaniWeight (dualCode C) 1 : ℤ) < (m : ℤ) * y := by
    rw [hbound]; exact mul_lt_mul_of_pos_left hy hmZ
  have harg_ge : 0 ≤ (Module.finrank Fq ↥C : ℤ) + (m : ℤ) * y - (totalDim dims : ℤ) := by
    have hmul_ge : (totalDim dims : ℤ) - (ravagnaniWeight (dualCode C) 1 : ℤ) + (m : ℤ) ≤
        (m : ℤ) * y := by
      have hy1 : (firstDim dims : ℤ) - ((ravagnaniWeight (dualCode C) 1 / m : ℕ) : ℤ) + 1 ≤ y :=
        by dsimp only [m] at hy ⊢; omega
      rw [hbound]; nlinarith
    have : (ravagnaniWeight (dualCode C) 1 : ℤ) ≤
        (Module.finrank Fq ↥C : ℤ) + (m : ℤ) := hdual_le
    omega
  have hZ : InZLat dims .R (ravagnaniTupleAt dims i y) := (inZLat_R dims _).mpr <| inZLatR_iff.mpr
    ⟨i, inZLatRAt_iff.mpr ⟨hi, fun ℓ hℓ ↦ ravagnaniTupleAt_of_ne dims hℓ y⟩⟩
  have hQ : RefinedZetaPred dims .R (ravagnaniTupleAt dims i y) := by
    rw [refinedZetaPred_R, hprod, ← h1m]; exact ⟨y, by ring⟩
  by_cases hlt : tupleProd (ravagnaniTupleAt dims i y) <
      (tensorWeight (anticodeFamily Fq dims RefinedKind.R.toAnticodeKind) C j : ℤ)
  · rw [refinedNormMoment_of_lt .R C j hlt]
    have hlt_j : (Module.finrank Fq ↥C : ℤ) + (m : ℤ) * y - (totalDim dims : ℤ) < (j : ℤ) := by
      rcases le_or_gt y 0 with hy0 | hy_pos
      · have hCle : Module.finrank Fq ↥C ≤ totalDim dims := by
          simpa [finrank_tensorSpace] using Submodule.finrank_le C
        have hm_y0 : (m : ℤ) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmZ.le hy0
        omega
      · have hy_le : y ≤ (firstDim dims : ℤ) := by
          by_contra! hgt1
          have := ravagnaniWeight_le_totalDim_of_le_finrank hdims C hjk
          rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R, ← ravagnaniWeight_def, hprod] at hlt
          nlinarith
        let yN := y.toNat
        have hyN_eq : (yN : ℤ) = y := Int.toNat_of_nonneg (by omega)
        have hyN_le : yN ≤ dims i := by
          have := mem_firstDeltaSet_iff.mp hi; omega
        obtain ⟨W, _, hWdim⟩ := Submodule.exists_le_and_finrank_eq
          (⊤ : Submodule Fq (Fin (dims i) → Fq)) (h := yN)
          (by rw [finrank_top, Module.finrank_fin_fun]; exact hyN_le)
        have hBA : slotAnticode i W ∈ anticodeFamily Fq dims RefinedKind.R.toAnticodeKind := by
          rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R, mem_ravagnaniAnticodes_iff]
          exact ⟨i, (mem_firstDeltaSet_iff.mp hi).symm, W, rfl⟩
        have hdiv : totalDim dims / dims i = m := by
          change totalDim dims / dims i = ravagnaniStep dims
          rw [ravagnaniStep_def, mem_firstDeltaSet_iff.mp hi]
        have hAdim : Module.finrank Fq ↥(slotAnticode (Fq := Fq) (dims := dims) i W) = yN * m := by
          rw [finrank_slotAnticode (dims_pos_rmw hdims) i W, hWdim, hdiv, mul_comm]
        have hdual0 : Module.finrank Fq ↥(dualCode C ⊓ dualCode (slotAnticode i W)) = 0 := by
          by_contra! hne0
          have hle := tensorWeight_le_of_mem_rmw (C := dualCode C) (j := 1)
            (mem_dualAnticodeFamily_iff.mpr ⟨slotAnticode i W, hBA, rfl⟩)
            (Nat.pos_of_ne_zero hne0)
          rw [finrank_dualCode, hAdim, ← dualTensorWeight_def] at hle
          rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R] at hle
          have hleZ : (dualTensorWeight (ravagnaniAnticodes Fq dims) (dualCode C) 1 : ℤ) ≤
              (totalDim dims : ℤ) - (m : ℤ) * y := by
            zify at hle ⊢
            have hprod_eq : ((yN * m : ℕ) : ℤ) = (m : ℤ) * y := by
              push_cast; rw [hyN_eq]; ring
            have hle_tot : yN * m ≤ totalDim dims := by
              rw [← hAdim]
              simpa [finrank_tensorSpace] using Submodule.finrank_le (slotAnticode i W)
            omega
          rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R, hprod] at hgt_dual
          omega
        have hmod := finrank_inf_add_totalDim C (slotAnticode i W)
        rw [hAdim, hdual0, add_zero] at hmod
        by_contra! hge_j
        have hle_wt := tensorWeight_le_of_mem_rmw (C := C) hBA (j := j) (by
          have hprod_eq' : (yN : ℤ) * (m : ℤ) = (m : ℤ) * y := by rw [hyN_eq]; ring
          have hleZ : (j : ℤ) ≤ (Module.finrank Fq ↥(C ⊓ slotAnticode i W) : ℤ) := by
            zify at hmod; rw [hprod_eq'] at hmod; omega
          exact_mod_cast hleZ)
        rw [hAdim] at hle_wt; rw [hprod] at hlt
        have hprod_eq : ((yN * m : ℕ) : ℤ) = (m : ℤ) * y := by
          push_cast; rw [hyN_eq]; ring
        omega
    exact (intQBinom_of_nonneg_of_lt harg_ge hlt_j).symm
  · rw [refinedNormMoment_of_gt_of_pred .R C j hZ (not_lt.mp hlt) hgt_dual hQ, hprod]

/-- Vanishing of `refinedZetaPolyCoeff C j i a` above the sharp unshifted degree bound
$b = n_1 - \frac{n_1}{n}(t_1^{\mathrm{R}})^\perp + j + 1$ (`thm:zetapolRrefined`). -/
theorem refinedZetaPolyCoeff_eq_zero_of_gt {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ Module.finrank Fq ↥C) {i : Fin r} (hi : i ∈ firstDeltaSet dims) {a : ℤ}
    (ha : (firstDim dims : ℤ) - ((ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims : ℕ) : ℤ) +
      (j : ℤ) + 1 < a) : refinedZetaPolyCoeff C j i a = 0 := by
  let m := ravagnaniStep dims
  have hq1 : (1 : ℚ) < (Fintype.card Fq : ℚ) := one_lt_card_rat_rmw Fq
  have hm_pos := ravagnaniStep_pos_rmw hdims
  let u₀ : ℤ := (Module.finrank Fq ↥C : ℤ) - (totalDim dims : ℤ)
  rw [refinedZetaPolyCoeff_def]
  refine (Finset.sum_congr rfl fun s hs ↦ ?_).trans
    (sum_qBinom_pow_intQBinom_step_eq_zero hq1 hm_pos j u₀ a)
  rw [Finset.mem_range] at hs
  rw [refinedNormMoment_ravagnaniTupleAt_eq_of_gt hdims C hj hjk hi (by omega)]
  congr 1; dsimp only [u₀]; ring_nf

/-- Coefficient formula for `refinedZetaPoly C j i` along slot $i$ (`thm:zetapolRrefined`). -/
theorem coeff_refinedZetaPoly_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ Module.finrank Fq ↥C) {i : Fin r} (hi : i ∈ firstDeltaSet dims) (d : Fin r →₀ ℕ) :
    (refinedZetaPoly C j i).coeff d =
      if ∀ ℓ : Fin r, ℓ ≠ i → d ℓ = dims ℓ then refinedZetaPolyCoeff C j i (d i : ℤ) else 0 := by
  classical
  let bBound : ℕ :=
    ((firstDim dims : ℤ) -
      ((ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims : ℕ) : ℤ) + (j : ℤ) + 1).toNat
  let rest : Fin r →₀ ℕ := ∑ ℓ ∈ Finset.univ.erase i, Finsupp.single ℓ (dims ℓ)
  have hrest : (∏ ℓ ∈ Finset.univ.erase i, (MvPolynomial.X ℓ : MvPolynomial (Fin r) ℚ) ^ dims ℓ) =
      MvPolynomial.monomial rest 1 := by
    have hsum : ∀ s : Finset (Fin r),
        (∏ ℓ ∈ s, (MvPolynomial.X ℓ : MvPolynomial (Fin r) ℚ) ^ dims ℓ) =
          MvPolynomial.monomial (∑ ℓ ∈ s, Finsupp.single ℓ (dims ℓ)) 1 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert ℓ s hℓ ih => rw [Finset.prod_insert hℓ, Finset.sum_insert hℓ, ih,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    exact hsum (Finset.univ.erase i)
  have hpoly : refinedZetaPoly C j i = ∑ a ∈ Finset.range (bBound + 1),
      MvPolynomial.monomial (Finsupp.single i a + rest) (refinedZetaPolyCoeff C j i (a : ℤ)) := by
    rw [refinedZetaPoly_def, hrest, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hpoly]; change (MvPolynomial.coeffAddMonoidHom d) _ = _; rw [map_sum]
  simp only [MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial]
  have hrest_self : rest i = 0 := by
    simp [rest, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  have hrest_ne : ∀ {ℓ : Fin r}, ℓ ≠ i → rest ℓ = dims ℓ := fun {ℓ} hℓ ↦ by
    simp [rest, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
      Finset.mem_erase.mpr ⟨hℓ, Finset.mem_univ ℓ⟩]
  have hiff : ∀ a : ℕ, Finsupp.single i a + rest = d ↔
      a = d i ∧ ∀ ℓ : Fin r, ℓ ≠ i → d ℓ = dims ℓ := fun a ↦
    ⟨fun h ↦ ⟨by have hi_eq := congrFun (congrArg DFunLike.coe h) i
                 simpa [hrest_self] using hi_eq,
      fun ℓ hℓ ↦ by
        have := congrFun (congrArg DFunLike.coe h) ℓ
        simpa [Finsupp.single_apply, hℓ.symm, hrest_ne hℓ] using this.symm⟩,
     fun ⟨ha, hd⟩ ↦ Finsupp.ext fun ℓ ↦ by
       rcases eq_or_ne ℓ i with rfl | hℓ
       · simp [ha, hrest_self]
       · simp [hℓ.symm, hrest_ne hℓ, hd ℓ hℓ]⟩
  by_cases hd_all : ∀ ℓ : Fin r, ℓ ≠ i → d ℓ = dims ℓ
  · rw [ite_eq_left hd_all]
    by_cases hdi : d i < bBound + 1
    · rw [Finset.sum_eq_single (d i) (fun a _ hne ↦ ite_eq_right (fun h ↦ hne ((hiff a).mp h).1))
        (fun h ↦ absurd (Finset.mem_range.mpr hdi) h), ite_eq_left ((hiff (d i)).mpr ⟨rfl, hd_all⟩)]
    · rw [Finset.sum_eq_zero fun a ha ↦ ite_eq_right fun h ↦
          hdi (((hiff a).mp h).1 ▸ Finset.mem_range.mp ha)]
      exact (refinedZetaPolyCoeff_eq_zero_of_gt hdims C hj hjk hi (by omega)).symm
  · rw [ite_eq_right hd_all]
    exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right fun h ↦ hd_all ((hiff a).mp h).2

/-- Directional rational identity (`thm:zetapolRrefined`): for each $i \in \delta_1$,
$Z_{\mathcal{C}, i}^{(\mathrm{R}, j)}(\boldsymbol{T}) \prod_{s=0}^j (1 - q^{s n / n_1} T_i) =
P_{\mathcal{C}, i}^{(\mathrm{R}, j)}(\boldsymbol{T})$. -/
theorem refinedZetaAt_mul_prod_eq_refinedZetaPoly {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ Module.finrank Fq ↥C) {i : Fin r} (hi : i ∈ firstDeltaSet dims) :
    refinedZetaAt C j i *
        ∏ s ∈ Finset.range (j + 1),
          (1 - MvPowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) *
            MvPowerSeries.X i) =
      (refinedZetaPoly C j i : MvPowerSeries (Fin r) ℚ) := by
  let Q : ℚ := (Fintype.card Fq : ℚ) ^ ravagnaniStep dims
  have hprod : (∏ s ∈ Finset.range (j + 1), (1 - MvPowerSeries.C (Q ^ s) * MvPowerSeries.X i)) =
      ∑ s ∈ Finset.range (j + 2), MvPowerSeries.C
        (qBinom Q (j + 1) s * (-1 : ℚ) ^ s * Q ^ (s.choose 2)) *
          MvPowerSeries.monomial (Finsupp.single i s) 1 := by
    rw [show (∏ s ∈ Finset.range (j + 1), (1 - MvPowerSeries.C (Q ^ s) * MvPowerSeries.X i)) =
        ∏ s ∈ Finset.range (j + 1), (1 - (MvPowerSeries.C Q) ^ s * MvPowerSeries.X i) from
      Finset.prod_congr rfl fun _ _ ↦ by rw [map_pow],
      ← sum_qBinom_neg_one_pow_mul (MvPowerSeries.C Q) 1 (MvPowerSeries.X i) (j + 1)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, RingHom.map_qBinom, one_pow, mul_one,
      MvPowerSeries.X_pow_eq]
  rw [hprod, Finset.mul_sum]; apply MvPowerSeries.ext; intro d
  rw [map_sum, show MvPowerSeries.coeff d (refinedZetaPoly C j i : MvPowerSeries (Fin r) ℚ) =
      (refinedZetaPoly C j i).coeff d from rfl,
    coeff_refinedZetaPoly_eq hdims C hj hjk hi]
  rw [Finset.sum_congr rfl fun s _ ↦ by
    rw [← mul_assoc, mul_comm (refinedZetaAt C j i) (MvPowerSeries.C _), mul_assoc,
      MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_mul_monomial, mul_one]]
  by_cases hd : ∀ ℓ : Fin r, ℓ ≠ i → d ℓ = dims ℓ
  · rw [ite_eq_left hd, refinedZetaPolyCoeff_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; congr 1
    by_cases hs : Finsupp.single i s ≤ d
    · have hdi : s ≤ d i := by simpa using hs i
      have hsub : ∀ ℓ : Fin r, ℓ ≠ i → (d - Finsupp.single i s) ℓ = dims ℓ := fun ℓ hℓ ↦ by
        simp [hℓ.symm, hd ℓ hℓ]
      rw [ite_eq_left hs, refinedZetaAt_def, ite_eq_left hsub, Finsupp.coe_tsub, Pi.sub_apply,
        Finsupp.single_eq_same, Int.ofNat_sub hdi]
    · have hdi : d i < s := by
        by_contra! hle; apply hs; intro ℓ; rcases eq_or_ne ℓ i with rfl | hℓ
        · simp [hle]
        · simp [hℓ.symm]
      rw [ite_eq_right hs]
      have hprod_neg : tupleProd (ravagnaniTupleAt dims i ((d i : ℤ) - (s : ℤ))) <
          (tensorWeight (anticodeFamily Fq dims RefinedKind.R.toAnticodeKind) C j : ℤ) := by
        have hlt0 : tupleProd (ravagnaniTupleAt dims i ((d i : ℤ) - (s : ℤ))) < 0 := by
          rw [tupleProd_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ravagnaniTupleAt_self]
          exact mul_neg_of_neg_of_pos (by omega) (Finset.prod_pos fun ℓ hℓ ↦ by
            rw [ravagnaniTupleAt_of_ne dims (Finset.ne_of_mem_erase hℓ)]
            exact Int.natCast_pos.mpr (dims_pos_rmw hdims ℓ))
        exact hlt0.trans_le (Int.natCast_nonneg _)
      exact (refinedNormMoment_of_lt .R C j hprod_neg).symm
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hs
    · have hnot : ¬∀ ℓ : Fin r, ℓ ≠ i → (d - Finsupp.single i s) ℓ = dims ℓ := fun h ↦ hd fun ℓ hℓ ↦
        by simpa [Finsupp.single_apply, hℓ.symm] using h ℓ hℓ
      rw [refinedZetaAt_def, ite_eq_right hnot, mul_zero]
    · rw [mul_zero]

/-- Uniqueness of the directional refined Ravagnani zeta polynomial (`thm:zetapolRrefined`). -/
theorem eq_refinedZetaPoly_of_refinedZetaAt_mul_prod_eq {Fq : Type*} [Field Fq] [Fintype Fq]
    {r : ℕ} {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ Module.finrank Fq ↥C) {i : Fin r} (hi : i ∈ firstDeltaSet dims)
    {P : MvPolynomial (Fin r) ℚ}
    (hP : refinedZetaAt C j i *
        ∏ s ∈ Finset.range (j + 1),
          (1 - MvPowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) *
            MvPowerSeries.X i) =
      (P : MvPowerSeries (Fin r) ℚ)) : P = refinedZetaPoly C j i := by
  ext d
  change MvPowerSeries.coeff d (P : MvPowerSeries (Fin r) ℚ) =
    MvPowerSeries.coeff d (refinedZetaPoly C j i : MvPowerSeries (Fin r) ℚ)
  rw [← hP, refinedZetaAt_mul_prod_eq_refinedZetaPoly hdims C hj hjk hi]

/-- Cleared-denominator rational generating identity for $Z_{\mathcal{C}}^{(\mathrm{R},
j)}(\boldsymbol{T})$ (`thm:zetapolRrefined`, `L1690`). -/
theorem refinedZeta_R_mul_prod_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ} {dims : Fin r → ℕ}
    (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ Module.finrank Fq ↥C) :
    (refinedZeta .R C j +
        ((firstDeltaSet dims).card - 1 : ℚ) •
          (MvPowerSeries.C (refinedNormMoment .R C j (fullTuple dims)) *
            ∏ ℓ : Fin r, MvPowerSeries.X ℓ ^ dims ℓ)) *
        (∏ ℓ ∈ firstDeltaSet dims, ∏ s ∈ Finset.range (j + 1),
          (1 - MvPowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) *
            MvPowerSeries.X ℓ)) =
      ∑ i ∈ firstDeltaSet dims,
        (refinedZetaPoly C j i : MvPowerSeries (Fin r) ℚ) *
          ∏ ℓ ∈ (firstDeltaSet dims).erase i, ∏ s ∈ Finset.range (j + 1),
            (1 - MvPowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) *
              MvPowerSeries.X ℓ) := by
  let D (ℓ : Fin r) : MvPowerSeries (Fin r) ℚ := ∏ s ∈ Finset.range (j + 1),
    (1 - MvPowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) * MvPowerSeries.X ℓ)
  have hsplit := refinedZeta_R_eq_sum_refinedZetaAt_sub hdims C j
  rw [eq_sub_iff_add_eq.mp hsplit, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.mul_prod_erase (firstDeltaSet dims) D hi, ← mul_assoc,
    refinedZetaAt_mul_prod_eq_refinedZetaPoly hdims C hj hjk hi]

/-- Global uniqueness of the family $(P_{\mathcal{C}, i}^{(\mathrm{R}, j)})_{i \in \delta_1}$
(`thm:zetapolRrefined`, `L1688–1694`): any family of polynomials $P_i$ of the directional form
$f_i(T_i) \prod_{\ell \ne i} T_\ell^{n_\ell}$ with $\deg f_i \le n_1 - \frac{n_1}{n}
(t_1^{\mathrm{R}})^\perp + j + 1$ satisfying the rational identity `L1690` must agree with
`refinedZetaPoly C j i` for every $i \in \delta_1$. -/
theorem eq_refinedZetaPoly_of_mul_prod_eq {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ Module.finrank Fq ↥C) {P : Fin r → MvPolynomial (Fin r) ℚ}
    (hform : ∀ i ∈ firstDeltaSet dims, ∃ f : Polynomial ℚ,
      f.natDegree ≤ ((firstDim dims : ℤ) -
        ((ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims : ℕ) : ℤ) + (j : ℤ) + 1).toNat ∧
      P i = Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i) f *
        ∏ ℓ ∈ Finset.univ.erase i, MvPolynomial.X ℓ ^ dims ℓ)
    (hsum : (refinedZeta .R C j +
        ((firstDeltaSet dims).card - 1 : ℚ) •
          (MvPowerSeries.C (refinedNormMoment .R C j (fullTuple dims)) *
            ∏ ℓ : Fin r, MvPowerSeries.X ℓ ^ dims ℓ)) *
        (∏ ℓ ∈ firstDeltaSet dims, ∏ s ∈ Finset.range (j + 1),
          (1 - MvPowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) *
            MvPowerSeries.X ℓ)) =
      ∑ i ∈ firstDeltaSet dims,
        (P i : MvPowerSeries (Fin r) ℚ) *
          ∏ ℓ ∈ (firstDeltaSet dims).erase i, ∏ s ∈ Finset.range (j + 1),
            (1 - MvPowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) *
              MvPowerSeries.X ℓ)) :
    ∀ i ∈ firstDeltaSet dims, P i = refinedZetaPoly C j i := by
  classical
  let Q : ℚ := (Fintype.card Fq : ℚ) ^ ravagnaniStep dims
  let bBound : ℕ := ((firstDim dims : ℤ) -
    ((ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims : ℕ) : ℤ) + (j : ℤ) + 1).toNat
  let Dpoly (ℓ : Fin r) : MvPolynomial (Fin r) ℚ :=
    ∏ s ∈ Finset.range (j + 1), (1 - MvPolynomial.C (Q ^ s) * MvPolynomial.X ℓ)
  have hQ1 : (1 : ℚ) < Q := one_lt_pow₀ (one_lt_card_rat_rmw Fq) (ravagnaniStep_pos_rmw hdims).ne'
  have hbBound_lt : bBound < firstDim dims + (j + 1) := by
    have hn1 : 2 ≤ firstDim dims := (isTensorDims_iff.mp hdims).2.1
    have hm_pos := ravagnaniStep_pos_rmw hdims
    have hkd : 1 ≤ ravagnaniWeight (dualCode C) 1 / ravagnaniStep dims := by
      rcases Nat.eq_zero_or_pos (Module.finrank Fq ↥(dualCode C)) with h0 | hp
      · rw [show dualCode C = ⊥ from Submodule.finrank_eq_zero.mp h0, ravagnaniWeight_bot_one,
          ← firstDim_mul_ravagnaniStep_rmw hdims, ← add_one_mul, Nat.mul_div_cancel _ hm_pos]
        omega
      · obtain ⟨q₀, hq₀⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims (dualCode C) 1
        have h1 : 1 ≤ ravagnaniWeight (dualCode C) 1 := le_ravagnaniWeight (dualCode C) hp
        rw [hq₀, Nat.mul_div_cancel_left _ hm_pos]
        exact Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hq₀; omega
    dsimp only [bBound]; omega
  have hDcoe (ℓ : Fin r) : (Dpoly ℓ : MvPowerSeries (Fin r) ℚ) =
      ∏ s ∈ Finset.range (j + 1), (1 - MvPowerSeries.C (Q ^ s) * MvPowerSeries.X ℓ) := by
    dsimp only [Dpoly]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp only [map_sub, map_one, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_C, MvPolynomial.coe_X]
  have hmv : ∑ i ∈ firstDeltaSet dims,
      (P i - refinedZetaPoly C j i) * ∏ ℓ ∈ (firstDeltaSet dims).erase i, Dpoly ℓ = 0 := by
    have hps := hsum.symm.trans (refinedZeta_R_mul_prod_eq hdims C hj hjk)
    have hps' : ((∑ i ∈ firstDeltaSet dims,
        (P i - refinedZetaPoly C j i) * ∏ ℓ ∈ (firstDeltaSet dims).erase i, Dpoly ℓ :
          MvPolynomial (Fin r) ℚ) : MvPowerSeries (Fin r) ℚ) = 0 := by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, ← sub_eq_zero]
      simp_rw [map_mul, map_sub, map_prod, MvPolynomial.coeToMvPowerSeries.ringHom_apply, hDcoe]
      rw [Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _, Finset.sum_sub_distrib, hps, sub_self,
        sub_zero]
    ext d
    change (∑ i ∈ firstDeltaSet dims,
        (P i - refinedZetaPoly C j i) * ∏ ℓ ∈ (firstDeltaSet dims).erase i, Dpoly ℓ).coeff d = 0
    rw [← MvPolynomial.coeff_coe, hps', MvPowerSeries.coeff_zero]
  intro i₀ hi₀
  obtain ⟨f, hf_deg, hPi₀⟩ := hform i₀ hi₀
  let f₀ : Polynomial ℚ := ∑ a ∈ Finset.range (bBound + 1),
    Polynomial.C (refinedZetaPolyCoeff C j i₀ (a : ℤ)) * Polynomial.X ^ a
  have hf₀_deg : f₀.natDegree ≤ bBound :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ a).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  have href_form : refinedZetaPoly C j i₀ =
      Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀) f₀ *
        ∏ ℓ ∈ Finset.univ.erase i₀, MvPolynomial.X ℓ ^ dims ℓ := by
    rw [refinedZetaPoly_def]; congr 1
    simp only [f₀, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]; rfl
  let ev : MvPolynomial (Fin r) ℚ →+* Polynomial ℚ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun ℓ ↦ if ℓ = i₀ then Polynomial.X else Polynomial.C 2)
  let dPolyX : Polynomial ℚ :=
    ∏ s ∈ Finset.range (j + 1), (1 - Polynomial.C (Q ^ s) * Polynomial.X)
  have hev_eval₂ (g : Polynomial ℚ) :
      ev (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i₀) g) = g := by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    have hc : ev.comp MvPolynomial.C = Polynomial.C := by ext; simp [ev]
    rw [hc, show ev (MvPolynomial.X i₀) = Polynomial.X by simp [ev]]
    exact Polynomial.eval₂_C_X
  have hdvd_sum : Polynomial.X ^ dims i₀ * dPolyX ∣
      ev ((P i₀ - refinedZetaPoly C j i₀) *
        ∏ ℓ ∈ (firstDeltaSet dims).erase i₀, Dpoly ℓ) := by
    have hneg : ev ((P i₀ - refinedZetaPoly C j i₀) *
          ∏ ℓ ∈ (firstDeltaSet dims).erase i₀, Dpoly ℓ) =
        -∑ i ∈ (firstDeltaSet dims).erase i₀,
          ev ((P i - refinedZetaPoly C j i) * ∏ ℓ ∈ (firstDeltaSet dims).erase i, Dpoly ℓ) := by
      have h0 := congrArg ev hmv
      rw [map_sum, map_zero, ← Finset.add_sum_erase (firstDeltaSet dims) _ hi₀] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [hneg]; refine dvd_neg.mpr (Finset.dvd_sum fun i hi ↦ ?_)
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hi_mem : i ∈ firstDeltaSet dims := (Finset.mem_erase.mp hi).2
    have hX : Polynomial.X ^ dims i₀ ∣ ev (P i - refinedZetaPoly C j i) := by
      have hxprod : MvPolynomial.X i₀ ^ dims i₀ ∣
          ∏ ℓ ∈ Finset.univ.erase i, MvPolynomial.X ℓ ^ dims ℓ :=
        Finset.dvd_prod_of_mem (fun ℓ ↦ (MvPolynomial.X ℓ : MvPolynomial (Fin r) ℚ) ^ dims ℓ)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩)
      have hPi : MvPolynomial.X i₀ ^ dims i₀ ∣ P i := by
        obtain ⟨fi, _, hfi⟩ := hform i hi_mem; exact hfi ▸ dvd_mul_of_dvd_right hxprod _
      have hrefi : MvPolynomial.X i₀ ^ dims i₀ ∣ refinedZetaPoly C j i := by
        rw [refinedZetaPoly_def]; exact dvd_mul_of_dvd_right hxprod _
      simpa [ev] using map_dvd ev (dvd_sub hPi hrefi)
    have hD : dPolyX ∣ ev (∏ ℓ ∈ (firstDeltaSet dims).erase i, Dpoly ℓ) := by
      have hD' : Dpoly i₀ ∣ ∏ ℓ ∈ (firstDeltaSet dims).erase i, Dpoly ℓ :=
        Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm, hi₀⟩)
      have hevD : ev (Dpoly i₀) = dPolyX := by
        simp [ev, Dpoly, dPolyX, map_prod, map_sub, map_mul]
      exact hevD ▸ map_dvd ev hD'
    rw [map_mul]; exact mul_dvd_mul hX hD
  let cRest : ℚ := ∏ ℓ ∈ Finset.univ.erase i₀, (2 : ℚ) ^ dims ℓ
  let cDenom : ℚ :=
    ∏ ℓ ∈ (firstDeltaSet dims).erase i₀, ∏ s ∈ Finset.range (j + 1), (1 - Q ^ s * 2)
  have hcRest_ne : cRest ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num)
  have hcDenom_ne : cDenom ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Finset.prod_ne_zero_iff.mpr fun s _ ↦ by
      have : 1 ≤ Q ^ s := one_le_pow₀ hQ1.le
      linarith
  have hev_lhs : ev ((P i₀ - refinedZetaPoly C j i₀) *
        ∏ ℓ ∈ (firstDeltaSet dims).erase i₀, Dpoly ℓ) =
      (f - f₀) * Polynomial.C (cRest * cDenom) := by
    rw [hPi₀, href_form, ← sub_mul, map_mul, map_mul, ← map_sub, hev_eval₂ (f - f₀)]
    have hev_rest : ev (∏ ℓ ∈ Finset.univ.erase i₀, MvPolynomial.X ℓ ^ dims ℓ) =
        Polynomial.C cRest := by
      simp only [cRest, map_prod, map_pow, ev, MvPolynomial.eval₂Hom_X']
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hℓ).1]
    have hev_denom : ev (∏ ℓ ∈ (firstDeltaSet dims).erase i₀, Dpoly ℓ) = Polynomial.C cDenom := by
      simp only [cDenom, Dpoly, map_prod, map_sub, map_one, map_mul, ev, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X']
      refine Finset.prod_congr rfl fun ℓ hℓ ↦ Finset.prod_congr rfl fun s _ ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hℓ).1]
    rw [hev_rest, hev_denom, mul_assoc, ← Polynomial.C_mul]
  rw [hev_lhs] at hdvd_sum
  have hdvd_diff : Polynomial.X ^ dims i₀ * dPolyX ∣ f - f₀ := by
    obtain ⟨q₀, hq₀⟩ := hdvd_sum
    refine ⟨q₀ * Polynomial.C (cRest * cDenom)⁻¹, ?_⟩
    calc f - f₀ = (f - f₀) * Polynomial.C (cRest * cDenom) * Polynomial.C (cRest * cDenom)⁻¹ := by
          rw [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (mul_ne_zero hcRest_ne hcDenom_ne),
            Polynomial.C_1, mul_one]
      _ = (Polynomial.X ^ dims i₀ * dPolyX) * (q₀ * Polynomial.C (cRest * cDenom)⁻¹) := by
          rw [hq₀, mul_assoc]
  have hdPoly_deg : dPolyX.natDegree = j + 1 ∧ dPolyX ≠ 0 := by
    have hfac : ∀ s ∈ Finset.range (j + 1),
        (1 - Polynomial.C (Q ^ s) * Polynomial.X).natDegree = 1 ∧
          1 - Polynomial.C (Q ^ s) * Polynomial.X ≠ 0 := fun s _ ↦ by
      have hqs : -(Q ^ s) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by linarith))
      have heq : (1 : Polynomial ℚ) - Polynomial.C (Q ^ s) * Polynomial.X =
          Polynomial.C (-(Q ^ s)) * Polynomial.X + Polynomial.C 1 := by
        rw [Polynomial.C_neg, Polynomial.C_1]; ring
      rw [heq]
      have hdeg1 : (Polynomial.C (-(Q ^ s)) * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X _ hqs
      have hdeg_add : (Polynomial.C (-(Q ^ s)) * Polynomial.X + Polynomial.C (1 : ℚ)).natDegree =
          1 :=
        (Polynomial.natDegree_add_eq_left_of_natDegree_lt
          ((Polynomial.natDegree_C 1).trans_lt (hdeg1 ▸ Nat.zero_lt_one))).trans hdeg1
      refine ⟨hdeg_add, fun h0 ↦ ?_⟩
      rw [h0, Polynomial.natDegree_zero] at hdeg_add
      exact Nat.zero_ne_one hdeg_add
    refine ⟨?_, Finset.prod_ne_zero_iff.mpr fun s hs ↦ (hfac s hs).2⟩
    dsimp only [dPolyX]
    rw [Polynomial.natDegree_prod _ _ fun s hs ↦ (hfac s hs).2,
      Finset.sum_congr rfl fun s hs ↦ (hfac s hs).1, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  have hdiff_zero : f - f₀ = 0 := by
    by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd_diff hne
    have hmul_deg : (Polynomial.X ^ dims i₀ * dPolyX).natDegree = dims i₀ + (j + 1) := by
      rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hdPoly_deg.2,
        Polynomial.natDegree_X_pow, hdPoly_deg.1]
    have hmax_deg : (f - f₀).natDegree ≤ bBound :=
      (Polynomial.natDegree_sub_le f f₀).trans (max_le hf_deg hf₀_deg)
    have hdi : dims i₀ = firstDim dims := (mem_firstDeltaSet_iff.mp hi₀).symm
    omega
  rw [hPi₀, href_form, sub_eq_zero.mp hdiff_zero]

private lemma isUnit_refinedZetaFactor {Fq : Type*} [Fintype Fq] {r : ℕ}
    (dims : Fin r → ℕ) (j : ℕ) (ℓ : Fin r) :
    IsUnit (∏ s ∈ Finset.range (j + 1),
      (1 - MvPowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) *
        (MvPowerSeries.X ℓ : MvPowerSeries (Fin r) ℚ))) :=
  Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun _ _ ↦
    MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Explicit formal power-series division form of `thm:zetapolRrefined` (`L1690`), using the
canonical inverse in $\mathbb{Q}\llbracket \boldsymbol{T} \rrbracket$. -/
theorem refinedZeta_R_eq_sum_div_prod_sub {Fq : Type*} [Field Fq] [Fintype Fq] {r : ℕ}
    {dims : Fin r → ℕ} (hdims : IsTensorDims dims) (C : TensorCode Fq dims) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ Module.finrank Fq ↥C) :
    let D : Fin r → MvPowerSeries (Fin r) ℚ := fun ℓ ↦ ∏ s ∈ Finset.range (j + 1),
      (1 - MvPowerSeries.C (((Fintype.card Fq : ℚ) ^ ravagnaniStep dims) ^ s) * MvPowerSeries.X ℓ)
    ∃ uAll : (MvPowerSeries (Fin r) ℚ)ˣ,
      (uAll : MvPowerSeries (Fin r) ℚ) = ∏ ℓ ∈ firstDeltaSet dims, D ℓ ∧
        refinedZeta .R C j =
          (↑uAll⁻¹ : MvPowerSeries (Fin r) ℚ) *
            (∑ i ∈ firstDeltaSet dims,
              (refinedZetaPoly C j i : MvPowerSeries (Fin r) ℚ) *
                ∏ ℓ ∈ (firstDeltaSet dims).erase i, D ℓ) -
            ((firstDeltaSet dims).card - 1 : ℚ) •
              (MvPowerSeries.C (refinedNormMoment .R C j (fullTuple dims)) *
                ∏ ℓ : Fin r, MvPowerSeries.X ℓ ^ dims ℓ) := by
  intro D
  have hu : IsUnit (∏ ℓ ∈ firstDeltaSet dims, D ℓ) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun ℓ _ ↦
      isUnit_refinedZetaFactor dims j ℓ
  refine ⟨hu.unit, hu.unit_spec, eq_sub_iff_add_eq.mpr ?_⟩
  have hmul := refinedZeta_R_mul_prod_eq hdims C hj hjk
  calc
    refinedZeta .R C j + _ =
        (refinedZeta .R C j + _) * (hu.unit : MvPowerSeries (Fin r) ℚ) *
          (↑hu.unit⁻¹ : MvPowerSeries (Fin r) ℚ) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [hu.unit_spec, hmul, mul_comm]

/-- Counterexample showing `thm:zetapolRrefined` (`L1696`) has degree cutoff
$n_1 - \frac{n_1}{n}(t_1^{\mathrm{R}})^\perp + j + 1$ rather than
$n_1 - \frac{n_1}{n} t_j^{\mathrm{R}} + j + 1$: on `Fq = ZMod 2`,
`dims = ![2, 2]`, `C = span {e₀₀ + e₁₁}` (`k = 1`, `j = 1`), we have
$t_1^{\mathrm{R}}(\mathcal{C}) = 4$ and $(t_1^{\mathrm{R}})^\perp = 2$, so the TeX bound gives
$b_{\mathrm{TeX}} = 2$, whereas `refinedZetaPolyCoeff C 1 0 3 = 2 ≠ 0`. -/
theorem counterexample_thm_zetapolRrefined_degree :
    let dims : Fin 2 → ℕ := ![2, 2]
    let t0 : ∀ j : Fin 2, Fin (dims j) → ZMod 2 := fun _ k ↦ if k.1 = 0 then 1 else 0
    let t1 : ∀ j : Fin 2, Fin (dims j) → ZMod 2 := fun _ k ↦ if k.1 = 1 then 1 else 0
    let v : TensorSpace (ZMod 2) dims := (⨂ₜ[ZMod 2] j, t0 j) + (⨂ₜ[ZMod 2] j, t1 j)
    let C : TensorCode (ZMod 2) dims := Submodule.span (ZMod 2) {v}
    IsTensorDims dims ∧ Module.finrank (ZMod 2) ↥C = 1 ∧
      ravagnaniWeight C 1 = 4 ∧ ravagnaniWeight (dualCode C) 1 = 2 ∧
      (firstDim dims : ℤ) - ((ravagnaniWeight C 1 / ravagnaniStep dims : ℕ) : ℤ) + 1 + 1 = 2 ∧
      refinedZetaPolyCoeff C 1 0 3 = 2 ∧ refinedZetaPolyCoeff C 1 0 3 ≠ 0 := by
  let dims : Fin 2 → ℕ := ![2, 2]
  let t0 : ∀ j : Fin 2, Fin (dims j) → ZMod 2 := fun _ k ↦ if k.1 = 0 then 1 else 0
  let t1 : ∀ j : Fin 2, Fin (dims j) → ZMod 2 := fun _ k ↦ if k.1 = 1 then 1 else 0
  let v : TensorSpace (ZMod 2) dims := (⨂ₜ[ZMod 2] j, t0 j) + (⨂ₜ[ZMod 2] j, t1 j)
  let C : TensorCode (ZMod 2) dims := Submodule.span (ZMod 2) {v}
  have hdims : IsTensorDims dims := by
    rw [isTensorDims_iff, firstDim_of_pos _ (by decide), lastDim_of_pos _ (by decide)]
    exact ⟨le_rfl, le_rfl, fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  have hpos := dims_pos_rmw hdims
  have hd_eq : ∀ j : Fin 2, dims j = 2 := fun j ↦ by fin_cases j <;> rfl
  have htot : totalDim dims = 4 := by rw [totalDim_def]; decide
  have hn1 : firstDim dims = 2 := by rw [firstDim_of_pos _ (by decide)]; decide
  have hm : ravagnaniStep dims = 2 := by rw [ravagnaniStep_def, htot, hn1]
  have hdot : ∀ y : ∀ j : Fin 2, Fin (dims j) → ZMod 2,
      tensorDot (ZMod 2) dims v (⨂ₜ[ZMod 2] j, y j) =
        y 0 ⟨0, hpos 0⟩ * y 1 ⟨0, hpos 1⟩ + y 0 ⟨1, by rw [hd_eq 0]; decide⟩ *
          y 1 ⟨1, by rw [hd_eq 1]; decide⟩ := fun y ↦ by
    change tensorDot (ZMod 2) dims ((⨂ₜ[ZMod 2] j, t0 j) + (⨂ₜ[ZMod 2] j, t1 j)) _ = _
    rw [map_add, LinearMap.add_apply, tensorDot_tprod, tensorDot_tprod, Fin.prod_univ_two,
      Fin.prod_univ_two]
    have hs0 : ∀ f : Fin (dims 0) → ZMod 2,
        (t0 0 ⬝ᵥ f) = f ⟨0, hpos 0⟩ := fun f ↦ by
      change (∑ i : Fin 2, t0 0 i * f i) = f ⟨0, hpos 0⟩
      rw [Fin.sum_univ_two]; simp [t0]; rfl
    have hs1 : ∀ f : Fin (dims 1) → ZMod 2,
        (t0 1 ⬝ᵥ f) = f ⟨0, hpos 1⟩ := fun f ↦ by
      change (∑ i : Fin 2, t0 1 i * f i) = f ⟨0, hpos 1⟩
      rw [Fin.sum_univ_two]; simp [t0]; rfl
    have hs0' : ∀ f : Fin (dims 0) → ZMod 2,
        (t1 0 ⬝ᵥ f) = f ⟨1, by rw [hd_eq 0]; decide⟩ := fun f ↦ by
      change (∑ i : Fin 2, t1 0 i * f i) = f ⟨1, by rw [hd_eq 0]; decide⟩
      rw [Fin.sum_univ_two]; simp [t1]; rfl
    have hs1' : ∀ f : Fin (dims 1) → ZMod 2,
        (t1 1 ⬝ᵥ f) = f ⟨1, by rw [hd_eq 1]; decide⟩ := fun f ↦ by
      change (∑ i : Fin 2, t1 1 i * f i) = f ⟨1, by rw [hd_eq 1]; decide⟩
      rw [Fin.sum_univ_two]; simp [t1]; rfl
    rw [hs0, hs1, hs0', hs1']
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrArg (tensorDot (ZMod 2) dims · (⨂ₜ[ZMod 2] j, t0 j)) h0
    rw [map_zero, LinearMap.zero_apply, hdot] at this
    revert this; simp [t0]
  have hCdim : Module.finrank (ZMod 2) ↥C = 1 := finrank_span_singleton hv_ne
  have hwt : ravagnaniWeight C 1 = 4 := by
    refine le_antisymm ((ravagnaniWeight_le_totalDim_of_le_finrank hdims C
        (by rw [hCdim])).trans_eq htot) ?_
    rw [ravagnaniWeight_def, tensorWeight_def]; split_ifs with hex
    · refine le_csInf ⟨_, hex.choose, hex.choose_spec.1, hex.choose_spec.2, rfl⟩ ?_
      rintro d ⟨B, hBR, h1B, rfl⟩
      rcases mem_ravagnaniAnticodes_iff.mp hBR with ⟨i, hi, W, rfl⟩
      have hWp : 1 ≤ Module.finrank (ZMod 2) ↥W := by_contra fun h0 ↦ by
        rw [Submodule.finrank_eq_zero.mp (by omega : Module.finrank (ZMod 2) ↥W = 0),
          slotAnticode_bot_rmw, inf_bot_eq, finrank_bot] at h1B; omega
      have hW_le : Module.finrank (ZMod 2) ↥W ≤ 2 :=
        (Submodule.finrank_le W).trans_eq (by rw [Module.finrank_fin_fun, hd_eq i])
      rcases eq_or_lt_of_le hW_le with hW2 | hW1
      · rw [finrank_slotAnticode hpos i W, totalDim_def, hW2, hd_eq i]
        have : dims i = 2 := hd_eq i; fin_cases i <;> simp [dims]
      · exfalso
        have hWdim : Module.finrank (ZMod 2) ↥W = 1 := by omega
        have hv_mem : v ∈ slotAnticode i W := by
          have hCB_dim : Module.finrank (ZMod 2) ↥(C ⊓ slotAnticode i W) = 1 :=
            le_antisymm ((Submodule.finrank_mono inf_le_left).trans_eq hCdim) h1B
          have hC_le : C ≤ slotAnticode i W := inf_eq_left.mp
            (Submodule.eq_of_le_of_finrank_eq inf_le_left (hCB_dim.trans hCdim.symm))
          exact hC_le (Submodule.subset_span (Set.mem_singleton v))
        let Wp := LinearMap.BilinForm.orthogonal (dotProductBilin (ZMod 2) (ZMod 2)) W
        have hWp_dim : Module.finrank (ZMod 2) ↥Wp = 1 := by
          rw [finrank_orthogonal_slot hpos i W, hWdim, hd_eq i]
        obtain ⟨u, hu_mem, hu_ne⟩ : ∃ u ∈ Wp, u ≠ 0 := by
          by_contra! h0; have : Wp = ⊥ := (Submodule.eq_bot_iff Wp).mpr h0
          rw [this, finrank_bot] at hWp_dim; omega
        have hdual : slotAnticode i W = dualCode (slotAnticode i Wp) := by
          have := congrArg dualCode (dualCode_slotAnticode (Fq := ZMod 2) (dims := dims) i W)
          rwa [dualCode_dualCode] at this
        rw [hdual, mem_dualCode_iff] at hv_mem
        have hv_orth : ∀ y : ∀ j : Fin 2, Fin (dims j) → ZMod 2,
            y i ∈ Wp → tensorDot (ZMod 2) dims v (⨂ₜ[ZMod 2] j, y j) = 0 := fun y hy ↦ by
          rw [tensorDot_symm]
          refine hv_mem _ ?_
          rw [slotAnticode_def]
          refine tprod_mem_closureSubspace fun j ↦ ?_
          by_cases hji : j = i
          · subst hji; rw [dite_eq_left rfl, slotTuple_map_self_rmw]; exact hy
          · rw [dite_eq_right hji]; exact trivial
        have hu_zero : u = 0 := funext fun k ↦ by
          fin_cases i
          · let y0 : ∀ j : Fin 2, Fin (dims j) → ZMod 2
              | 0 => u | 1 => fun m ↦ if m.1 = 0 then 1 else 0
            let y1 : ∀ j : Fin 2, Fin (dims j) → ZMod 2
              | 0 => u | 1 => fun m ↦ if m.1 = 1 then 1 else 0
            have h0 := hv_orth y0 hu_mem; have h1 := hv_orth y1 hu_mem
            rw [hdot] at h0 h1
            have hk_lt : k.1 < 2 := by have hk := k.2; change k.1 < 2 at hk; exact hk
            have hk01 : k.1 = 0 ∨ k.1 = 1 := by omega
            rcases hk01 with hk0 | hk1
            · rw [show k = ⟨0, hpos 0⟩ from Fin.ext hk0]; simpa [y0] using h0
            · rw [show k = ⟨1, by change 1 < 2; decide⟩ from Fin.ext hk1]
              simpa [y1] using h1
          · let y0 : ∀ j : Fin 2, Fin (dims j) → ZMod 2
              | 0 => fun m ↦ if m.1 = 0 then 1 else 0 | 1 => u
            let y1 : ∀ j : Fin 2, Fin (dims j) → ZMod 2
              | 0 => fun m ↦ if m.1 = 1 then 1 else 0 | 1 => u
            have h0 := hv_orth y0 hu_mem; have h1 := hv_orth y1 hu_mem
            rw [hdot] at h0 h1
            have hk_lt : k.1 < 2 := by have hk := k.2; change k.1 < 2 at hk; exact hk
            have hk01 : k.1 = 0 ∨ k.1 = 1 := by omega
            rcases hk01 with hk0 | hk1
            · rw [show k = ⟨0, hpos 1⟩ from Fin.ext hk0]; simpa [y0] using h0
            · rw [show k = ⟨1, by change 1 < 2; decide⟩ from Fin.ext hk1]
              simpa [y1] using h1
        exact hu_ne hu_zero
    · have htop_mem := (bot_top_mem_anticodeFamily (Fq := ZMod 2) hdims .R).2
      rw [RefinedKind.toAnticodeKind_R, anticodeFamily_R] at htop_mem
      exact absurd ⟨⊤, htop_mem, by rw [inf_top_eq, hCdim]⟩ hex
  have hs1p : ravagnaniWeight (dualCode C) 1 = 2 := by
    let y01 : ∀ j : Fin 2, Fin (dims j) → ZMod 2
      | 0 => fun m ↦ if m.1 = 0 then 1 else 0
      | 1 => fun m ↦ if m.1 = 1 then 1 else 0
    let w01 : TensorSpace (ZMod 2) dims := ⨂ₜ[ZMod 2] j, y01 j
    let e0 : Fin (dims 0) → ZMod 2 := fun m ↦ if m.1 = 0 then 1 else 0
    let L0 := Submodule.span (ZMod 2) {e0}
    have he0_ne : e0 ≠ 0 := fun h ↦ by
      have := congr_fun h ⟨0, hpos 0⟩; revert this; simp [e0]
    have hL0 : Module.finrank (ZMod 2) ↥L0 = 1 := finrank_span_singleton he0_ne
    have hw_ne : w01 ≠ 0 := fun h0 ↦ by
      have := congrArg (tensorDot (ZMod 2) dims · w01) h0
      rw [map_zero, LinearMap.zero_apply, tensorDot_tprod, Fin.prod_univ_two] at this
      have hdot0 : y01 0 ⬝ᵥ y01 0 = 1 := by
        change (∑ i : Fin 2, y01 0 i * y01 0 i) = 1
        rw [Fin.sum_univ_two]; simp [y01]
      have hdot1 : y01 1 ⬝ᵥ y01 1 = 1 := by
        change (∑ i : Fin 2, y01 1 i * y01 1 i) = 1
        rw [Fin.sum_univ_two]; simp [y01]
      rw [hdot0, hdot1, mul_one] at this; exact one_ne_zero this
    have hw_dual : w01 ∈ dualCode C := by
      rw [dualCode_def, LinearMap.BilinForm.mem_orthogonal_iff]
      intro x hx; rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul, LinearMap.smul_apply]
      change c • tensorDot (ZMod 2) dims v (⨂ₜ[ZMod 2] j, y01 j) = 0
      rw [hdot y01]; simp [y01]
    have hw_slot : w01 ∈ slotAnticode 0 L0 := by
      rw [slotAnticode_def]
      refine tprod_mem_closureSubspace fun j ↦ ?_
      fin_cases j <;> dsimp
      · rw [slotTuple_map_self_rmw]; exact Submodule.subset_span rfl
      · exact trivial
    have hle2 : ravagnaniWeight (dualCode C) 1 ≤ 2 := by
      have hBdim : Module.finrank (ZMod 2) ↥(slotAnticode (dims := dims) 0 L0) = 2 := by
        rw [finrank_slotAnticode hpos 0 L0, hL0, htot, hd_eq 0]
      rw [ravagnaniWeight_def]
      refine (tensorWeight_le_of_mem_rmw (A := ravagnaniAnticodes (ZMod 2) dims)
        (mem_ravagnaniAnticodes_iff.mpr
          ⟨0, (firstDim_of_pos dims (by decide)).symm, L0, rfl⟩) ?_).trans_eq hBdim
      have : Submodule.span (ZMod 2) {w01} ≤ dualCode C ⊓ slotAnticode 0 L0 :=
        le_inf (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_dual))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_slot))
      calc 1 = Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {w01}) :=
            (finrank_span_singleton hw_ne).symm
        _ ≤ Module.finrank (ZMod 2) ↥(dualCode C ⊓ slotAnticode 0 L0) := Submodule.finrank_mono this
    have hkd : 1 ≤ Module.finrank (ZMod 2) ↥(dualCode C) := by
      have := finrank_dualCode C; rw [hCdim, htot] at this; omega
    have hge1 := le_ravagnaniWeight (dualCode C) hkd
    obtain ⟨q0, hq0⟩ := ravagnaniStep_dvd_ravagnaniWeight hdims (dualCode C) 1
    rw [hm] at hq0; omega
  have h0_mem : (0 : Fin 2) ∈ firstDeltaSet dims := by
    rw [mem_firstDeltaSet_iff, hn1]; rfl
  have hb1 : refinedNormMoment .R C 1 (ravagnaniTupleAt dims 0 1) = 0 :=
    refinedNormMoment_of_lt .R C 1 (by
      rw [tupleProd_ravagnaniTupleAt_eq_mul hdims h0_mem, hm, RefinedKind.toAnticodeKind_R,
        anticodeFamily_R, ← ravagnaniWeight_def, hwt]; decide)
  have hb2 : refinedNormMoment .R C 1 (ravagnaniTupleAt dims 0 2) = 1 := by
    rw [refinedNormMoment_ravagnaniTupleAt_eq_of_gt hdims C le_rfl (by rw [hCdim]) h0_mem
      (by rw [hn1, hs1p, hm]; decide), hCdim, hm, htot, ZMod.card]; norm_num [intQBinom_def]
  have hb3 : refinedNormMoment .R C 1 (ravagnaniTupleAt dims 0 3) = 7 := by
    rw [refinedNormMoment_ravagnaniTupleAt_eq_of_gt hdims C le_rfl (by rw [hCdim]) h0_mem
      (by rw [hn1, hs1p, hm]; decide), hCdim, hm, htot, ZMod.card]; norm_num [intQBinom_def]
  have hcoeff3 : refinedZetaPolyCoeff C 1 0 3 = 2 := by
    rw [refinedZetaPolyCoeff_def, hm, ZMod.card, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [show ((0 : ℕ) : ℤ) = 0 from rfl, show ((1 : ℕ) : ℤ) = 1 from rfl,
      show ((1 + 1 : ℕ) : ℤ) = 2 from rfl,
      show (3 : ℤ) - 0 = 3 from rfl, show (3 : ℤ) - 1 = 2 from rfl,
      show (3 : ℤ) - 2 = 1 from rfl, hb1, hb2, hb3]
    norm_num [qBinom_def]
  refine ⟨hdims, hCdim, hwt, hs1p, ?_, hcoeff3, by rw [hcoeff3]; norm_num⟩
  rw [hn1, hwt, hm]; decide

end Papers.arxiv_2212_06249
