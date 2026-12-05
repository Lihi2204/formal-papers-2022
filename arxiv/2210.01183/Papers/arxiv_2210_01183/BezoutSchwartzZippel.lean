module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandar Juvekar, Arian Nadjimzadah, "Notions
   of Tensor Rank", arXiv:2210.01183, https://arxiv.org/abs/2210.01183. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2210_01183.AnalyticRank
public import Papers.arxiv_2210_01183.GeometricRank
public import Papers.arxiv_2210_01183.HilbertBezout
public import Papers.arxiv_2210_01183.SliceRankGeometricRank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variety Schwartz–Zippel Bound and Theorem `thm:ar-gr`

This module combines Bézout's hypersurface inequality (`HilbertBezout`) with finite-field point
counting to prove the variety Schwartz–Zippel lemma (`lem:schwarz-zippel`, `main.tex:692-697`)
and Cohen–Moshkovitz's lower bound on analytic rank in terms of geometric rank
(**Theorem `thm:ar-gr`**, `main.tex:554-559`, [CM21]), closing the loop between analytic rank,
geometric rank, partition rank, and slice rank for $3$-tensors over finite fields (`main.tex:545`).

## Main results

* `Papers.arxiv_2210_01183.card_points_le_projDeg_mul_pow`: point-counting bound
  $|U(\mathbb{F})| \le \deg(U) \cdot |\mathbb{F}|^{\dim U}$ for irreducible varieties over
  $\overline{\mathbb{F}}$.
* `Papers.arxiv_2210_01183.schwartzZippel_variety`: **Lemma `lem:schwarz-zippel`**
  (`main.tex:692-697`),
  $|V(\mathbb{F})| / |\mathbb{F}|^n \le (d / |\mathbb{F}|)^{\mathrm{codim}\, V}$.
* `Papers.arxiv_2210_01183.analyticRank_ge_one_sub_logb_mul_geometricRank`:
  **Theorem `thm:ar-gr`** (`main.tex:554-559`),
  $(1 - \log_{|\mathbb{F}|} 2)\,\mathrm{GR}(T) \le \mathrm{AR}(T)$ for every $3$-tensor over a
  finite field $\mathbb{F}$.
* `Papers.arxiv_2210_01183.threeTensor_rank_chain_over_finiteField`: combined asymptotic
  equivalence chain (`main.tex:545`) relating $\mathrm{AR}$, $\mathrm{GR}$, $\mathrm{PR}$, and
  $\mathrm{SR}$ for $3$-tensors over any finite field.
-/

public section

namespace Papers.arxiv_2210_01183

/-! ### Part 1: Finite-field point counting on irreducible varieties via Bézout -/

section PointCounting

private lemma isMaximal_of_ringKrullDim_quotient_zero {σ K : Type*} [Field K] [Finite σ]
    {P : Ideal (MvPolynomial σ K)} [P.IsPrime]
    (hdim : ringKrullDim (MvPolynomial σ K ⧸ P) = 0) : P.IsMaximal := by
  refine Ideal.isMaximal_iff.mpr
    ⟨fun h1 ↦ ‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one),
      fun J x hPJ hxP hxJ ↦ ?_⟩
  by_contra h1
  have hJne : J ≠ ⊤ := fun htop ↦ h1 (htop ▸ trivial)
  obtain ⟨M, hMmax, hJM⟩ := Ideal.exists_le_maximal J hJne
  have : M.IsPrime := hMmax.isPrime
  have hPM : P < M := lt_of_le_of_ne (hPJ.trans hJM) fun heq ↦ hxP (heq ▸ hJM hxJ)
  have hlt := ringKrullDim_quotient_strict_mono hPM
  obtain ⟨dM, hdM⟩ := ringKrullDim_quotient_eq_nat M
  rw [hdM, hdim] at hlt
  have : dM < 0 := by exact_mod_cast hlt
  omega

private lemma variety_eq_singleton_of_varietyDim_zero {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {U : Set (Fin n → K)} (hU : IsIrreducibleVariety K U) (hdim : varietyDim K U = 0) :
    ∃ p : Fin n → K, U = {p} := by
  obtain ⟨p, hpU⟩ := hU.2.1
  have : (varietyIdeal K U).IsPrime := (isIrreducibleVariety_iff_isPrime hU.1).mp hU
  have hkrull : ringKrullDim (MvPolynomial (Fin n) K ⧸ varietyIdeal K U) = 0 := by
    have h := varietyDim_cast_eq_ringKrullDim hU.1 hU.2.1
    rw [hdim] at h
    exact h.symm
  have hmax : (varietyIdeal K U).IsMaximal := isMaximal_of_ringKrullDim_quotient_zero hkrull
  have hle : varietyIdeal K U ≤ varietyIdeal K ({p} : Set (Fin n → K)) :=
    MvPolynomial.vanishingIdeal_anti_mono (Set.singleton_subset_iff.mpr hpU)
  have hne_top : varietyIdeal K ({p} : Set (Fin n → K)) ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin n) K) ∈ varietyIdeal K ({p} : Set (Fin n → K)) :=
      htop ▸ trivial
    have hv := h1 p rfl
    simp at hv
  have heq_I : varietyIdeal K U = varietyIdeal K ({p} : Set (Fin n → K)) :=
    hmax.eq_of_le hne_top hle
  refine ⟨p, ?_⟩
  ext q
  rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hU.1, heq_I, Set.mem_singleton_iff]
  constructor
  · intro hq
    funext i
    have hlin : MvPolynomial.X i - MvPolynomial.C (p i) ∈
        varietyIdeal K ({p} : Set (Fin n → K)) := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      simp
    have hv := hq _ hlin
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero] at hv
    exact hv
  · intro hq
    rw [hq]
    exact fun f hf ↦ hf p rfl

private lemma exists_nonconstant_coord_of_varietyDim_pos {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} {U : Set (Fin n → K)} (hU : IsIrreducibleVariety K U) (hpos : 0 < varietyDim K U) :
    ∃ i : Fin n, ∀ c : K, MvPolynomial.X i - MvPolynomial.C c ∉ varietyIdeal K U := by
  by_contra hall
  push Not at hall
  choose c hc using hall
  have hsub : U ⊆ {c} := by
    intro q hq
    rw [Set.mem_singleton_iff]
    funext i
    have hv := hc i q hq
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, sub_eq_zero] at hv
    exact hv
  have hUeq : U = {c} := Set.Subset.antisymm hsub (by
    obtain ⟨p, hp⟩ := hU.2.1
    rw [Set.singleton_subset_iff, ← Set.mem_singleton_iff.mp (hsub hp)]
    exact hp)
  have hle : varietyDim K U ≤ 0 := by
    rw [hUeq]
    -- Translate `{c}` to `{0}` (a 0-dimensional submodule) via `varietyDim_submodule`!
    have h0 : varietyIdeal K ({c} : Set (Fin n → K)) =
        RingHom.ker (MvPolynomial.aeval c).toRingHom := by
      ext f; simp [varietyIdeal_eq]
    have hsurj :
        Function.Surjective (MvPolynomial.aeval c : MvPolynomial (Fin n) K →ₐ[K] K).toRingHom :=
      fun a ↦ ⟨MvPolynomial.C a, MvPolynomial.aeval_C c a⟩
    have hiso : (MvPolynomial (Fin n) K ⧸ varietyIdeal K ({c} : Set (Fin n → K))) ≃+* K :=
      (Ideal.quotEquivOfEq h0).trans (RingHom.quotientKerEquivOfSurjective hsurj)
    have hvar : IsAffineVariety K ({c} : Set (Fin n → K)) := hUeq ▸ hU.1
    have hkrull := varietyDim_cast_eq_ringKrullDim hvar (Set.singleton_nonempty c)
    rw [ringKrullDim_eq_of_ringEquiv hiso, ringKrullDim_eq_zero_of_field] at hkrull
    have : varietyDim K ({c} : Set (Fin n → K)) = 0 := by exact_mod_cast hkrull
    omega
  omega

private lemma totalDegree_X_sub_C {n : ℕ} {K : Type*} [Field K] (i : Fin n) (c : K) :
    (MvPolynomial.X i - MvPolynomial.C c).totalDegree = 1 := by
  have hle : (MvPolynomial.X i - MvPolynomial.C c).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← map_neg MvPolynomial.C]
    refine (MvPolynomial.totalDegree_add _ _).trans
      (max_le (le_of_eq (MvPolynomial.totalDegree_X i)) ?_)
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1
  have hge : 1 ≤ (MvPolynomial.X i - MvPolynomial.C c).totalDegree := by
    have hcoeff : (MvPolynomial.X i - MvPolynomial.C c).coeff (Finsupp.single i 1) = 1 := by
      rw [sub_eq_add_neg, ← map_neg MvPolynomial.C]
      have hadd : (MvPolynomial.X i + MvPolynomial.C (-c)).coeff (Finsupp.single i 1) =
          (MvPolynomial.X i).coeff (Finsupp.single i 1) +
            (MvPolynomial.C (-c)).coeff (Finsupp.single i 1) := rfl
      rw [hadd, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
      have hne : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
      simp [hne.symm]
    have hmem : Finsupp.single i 1 ∈ (MvPolynomial.X i - MvPolynomial.C c).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hle_sup : Finsupp.degree (Finsupp.single i 1) ≤
        (MvPolynomial.X i - MvPolynomial.C c).totalDegree :=
      Finset.le_sup (f := Finsupp.degree) hmem
    have hdeg1 : Finsupp.degree (Finsupp.single i 1) = 1 := by
      simp [Finsupp.degree_apply]
    exact hdeg1 ▸ hle_sup
  exact le_antisymm hle hge

private lemma zeroLocus_subset_union_minimalPrimes {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) :
    let hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    (MvPolynomial.zeroLocus K I : Set (Fin n → K)) ⊆
      ⋃ Q ∈ hfin.toFinset, MvPolynomial.zeroLocus K Q := by
  intro hfin x hx
  have hI_le : I ≤ MvPolynomial.vanishingIdeal K ({x} : Set (Fin n → K)) := by
    intro f hf y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hx f hf
  have hprime : (MvPolynomial.vanishingIdeal K ({x} : Set (Fin n → K))).IsPrime := by
    have hker : MvPolynomial.vanishingIdeal K ({x} : Set (Fin n → K)) =
        RingHom.ker (MvPolynomial.aeval x).toRingHom := by
      ext f; simp
    rw [hker]
    exact RingHom.ker_isPrime _
  obtain ⟨Q, hQmin, hQle⟩ := Ideal.exists_minimalPrimes_le hI_le
  refine Set.mem_iUnion₂.mpr ⟨Q, hfin.mem_toFinset.mpr hQmin, fun f hf ↦ ?_⟩
  exact hQle hf x rfl

/-- **Finite-field point counting bound on irreducible varieties**: for any finite field `F` and
irreducible affine variety $U \subseteq \overline{\mathbb{F}}^n$,
$|U(\mathbb{F})| \le \deg(U) \cdot |\mathbb{F}|^{\dim U}$. -/
theorem card_points_le_projDeg_mul_pow {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {U : Set (Fin n → AlgebraicClosure F)}
    (hU : IsIrreducibleVariety (AlgebraicClosure F) U) :
    let K := AlgebraicClosure F
    let ι := algebraMap F K
    Nat.card {x : Fin n → F // (ι ∘ x) ∈ U} ≤
      projDeg K U * (Fintype.card F) ^ (varietyDim K U) := by
  classical
  let K := AlgebraicClosure F
  let ι := algebraMap F K
  change Nat.card {x : Fin n → F // (ι ∘ x) ∈ U} ≤
    projDeg K U * (Fintype.card F) ^ (varietyDim K U)
  rw [Nat.card_eq_fintype_card]
  have hmain : ∀ d : ℕ, ∀ {U : Set (Fin n → K)}, IsIrreducibleVariety K U →
      varietyDim K U = d →
      Fintype.card {x : Fin n → F // (ι ∘ x) ∈ U} ≤ projDeg K U * (Fintype.card F) ^ d := by
    intro d
    induction d with
    | zero =>
      intro U hU hd0
      obtain ⟨p, rfl⟩ := variety_eq_singleton_of_varietyDim_zero hU hd0
      have hle1 : Fintype.card {x : Fin n → F // (ι ∘ x) ∈ ({p} : Set (Fin n → K))} ≤ 1 := by
        refine Fintype.card_le_one_iff.mpr fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ Subtype.ext ?_
        have h1 : ι ∘ x₁ = p := Set.mem_singleton_iff.mp hx₁
        have h2 : ι ∘ x₂ = p := Set.mem_singleton_iff.mp hx₂
        funext i
        exact ι.injective (congrFun (h1.trans h2.symm) i)
      have hpos : 1 ≤ projDeg K ({p} : Set (Fin n → K)) :=
        projDeg_pos_of_isIrreducibleVariety hU
      simpa using hle1.trans hpos
    | succ k ih =>
      intro U hU hdk
      obtain ⟨i, hi_not⟩ := exists_nonconstant_coord_of_varietyDim_pos hU (by omega)
      have : (varietyIdeal K U).IsPrime := (isIrreducibleVariety_iff_isPrime hU.1).mp hU
      have hPdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ varietyIdeal K U) =
          ((k + 1 : ℕ) : WithBot ℕ∞) := by
        have h := varietyDim_cast_eq_ringKrullDim hU.1 hU.2.1
        rw [hdk] at h
        exact h.symm
      -- Partition `U(F)` by the `i`-th coordinate `x i = a ∈ F`.
      have hcard_eq : Fintype.card {x : Fin n → F // (ι ∘ x) ∈ U} =
          ∑ a : F, (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ U ∧ x i = a).card := by
        rw [Fintype.card_subtype, ← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          exact ⟨fun hx ↦ ⟨x i, hx, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
        · intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x ha hb
          exact hab ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp hb).2.2)
      rw [hcard_eq]
      have hslice (a : F) :
          (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ U ∧ x i = a).card ≤
            projDeg K U * (Fintype.card F) ^ k := by
        let fa : MvPolynomial (Fin n) K := MvPolynomial.X i - MvPolynomial.C (ι a)
        have hfa_not : fa ∉ varietyIdeal K U := hi_not (ι a)
        have hfa_deg : fa.totalDegree = 1 := totalDegree_X_sub_C i (ι a)
        let hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _
          (varietyIdeal K U ⊔ Ideal.span {fa})
        have hsub : (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ U ∧ x i = a) ⊆
            hfin.toFinset.biUnion fun Q ↦
              Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ MvPolynomial.zeroLocus K Q := by
          intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hxU, hxa⟩
          have hxI : ι ∘ x ∈ MvPolynomial.zeroLocus K (varietyIdeal K U ⊔ Ideal.span {fa}) := by
            intro g hg
            rw [Submodule.mem_sup] at hg
            rcases hg with ⟨p, hp, r, hr, rfl⟩
            rw [Ideal.mem_span_singleton] at hr
            rcases hr with ⟨q, rfl⟩
            rw [map_add, map_mul, hp (ι ∘ x) hxU, zero_add]
            have hfa0 : MvPolynomial.aeval (ι ∘ x) fa = 0 := by
              simp [fa, hxa]
            rw [hfa0, zero_mul]
          obtain ⟨Q, hQmem, hxQ⟩ :=
            Set.mem_iUnion₂.mp (zeroLocus_subset_union_minimalPrimes _ hxI)
          exact Finset.mem_biUnion.mpr ⟨Q, hQmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxQ⟩⟩
        have hcard_le : (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ U ∧ x i = a).card ≤
            ∑ Q ∈ hfin.toFinset,
              (Finset.univ.filter fun x : Fin n → F ↦
                (ι ∘ x) ∈ MvPolynomial.zeroLocus K Q).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        have hQ_bound (Q : Ideal (MvPolynomial (Fin n) K)) (hQ : Q ∈ hfin.toFinset) :
            (Finset.univ.filter fun x : Fin n → F ↦
              (ι ∘ x) ∈ MvPolynomial.zeroLocus K Q).card ≤
              homogDegree (homogenizeIdeal Q) * (Fintype.card F) ^ k := by
          have hQmin : Q ∈ (varietyIdeal K U ⊔ Ideal.span {fa}).minimalPrimes :=
            hfin.mem_toFinset.mp hQ
          have : Q.IsPrime := hQmin.1.1
          let WQ := MvPolynomial.zeroLocus K Q
          have hWQ_irr : IsIrreducibleVariety K WQ := isIrreducibleVariety_zeroLocus_of_isPrime Q
          have hIWQ : varietyIdeal K WQ = Q := by
            rw [varietyIdeal_eq, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
              ‹Q.IsPrime›.radical]
          have hWQ_dim : varietyDim K WQ = k := by
            have hadd := ringKrullDim_minimalPrime_add_one hfa_not hQmin
            rw [hPdim] at hadd
            have hdim_cast := varietyDim_cast_eq_ringKrullDim hWQ_irr.1 hWQ_irr.2.1
            rw [hIWQ] at hdim_cast
            rw [← hdim_cast] at hadd
            have hadd' :
                ((varietyDim K WQ + 1 : ℕ) : WithBot ℕ∞) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
              simpa only [Nat.cast_add, Nat.cast_one, WithBot.coe_natCast] using hadd
            have hnat : varietyDim K WQ + 1 = k + 1 := by exact_mod_cast hadd'
            omega
          have hIH := ih hWQ_irr hWQ_dim
          rw [Fintype.card_subtype] at hIH
          rw [projDeg_eq, hIWQ] at hIH
          exact hIH
        have hbez := bezout_hypersurface (varietyIdeal K U) hPdim fa hfa_not
        dsimp only at hbez
        rw [hfa_deg, mul_one, ← projDeg_eq] at hbez
        calc (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ U ∧ x i = a).card
            ≤ ∑ Q ∈ hfin.toFinset,
                (Finset.univ.filter fun x : Fin n → F ↦
                  (ι ∘ x) ∈ MvPolynomial.zeroLocus K Q).card := hcard_le
          _ ≤ ∑ Q ∈ hfin.toFinset, homogDegree (homogenizeIdeal Q) * (Fintype.card F) ^ k :=
              Finset.sum_le_sum hQ_bound
          _ = (∑ Q ∈ hfin.toFinset, homogDegree (homogenizeIdeal Q)) * (Fintype.card F) ^ k :=
              (Finset.sum_mul ..).symm
          _ ≤ projDeg K U * (Fintype.card F) ^ k := Nat.mul_le_mul_right _ hbez
      calc ∑ a : F, (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ U ∧ x i = a).card
          ≤ ∑ _a : F, projDeg K U * (Fintype.card F) ^ k := Finset.sum_le_sum fun a _ ↦ hslice a
        _ = Fintype.card F * (projDeg K U * (Fintype.card F) ^ k) := by simp
        _ = projDeg K U * (Fintype.card F) ^ (k + 1) := by rw [pow_succ']; ring
  exact hmain (varietyDim K U) hU rfl

end PointCounting

/-! ### Part 2: Bézout covering refinement and Lemma `lem:schwarz-zippel` -/

section SchwartzZippel

private lemma exists_irred_cover_bezout {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    (fs : List (MvPolynomial (Fin n) K))
    (hdeg : ∀ f ∈ fs, f.totalDegree ≤ d) :
    ∃ 𝒞 : List (Set (Fin n → K)),
      (∀ W ∈ 𝒞, IsIrreducibleVariety K W ∧ W ⊆ {x | ∀ f ∈ fs, MvPolynomial.eval x f = 0}) ∧
      ({x : Fin n → K | ∀ f ∈ fs, MvPolynomial.eval x f = 0} ⊆ ⋃ W ∈ 𝒞, W) ∧
      (𝒞.map fun W ↦ projDeg K W * d ^ varietyDim K W).sum ≤ d ^ n := by
  classical
  induction fs with
  | nil =>
    have huniv_irr : IsIrreducibleVariety K (Set.univ : Set (Fin n → K)) := by
      have htop : (Set.univ : Set (Fin n → K)) = ((⊤ : Submodule K (Fin n → K)) : Set _) := by
        ext x; simp
      rw [htop]
      exact isIrreducibleVariety_submodule ⊤
    have huniv_dim : varietyDim K (Set.univ : Set (Fin n → K)) = n := by
      have htop : (Set.univ : Set (Fin n → K)) = ((⊤ : Submodule K (Fin n → K)) : Set _) := by
        ext x; simp
      rw [htop, varietyDim_submodule, finrank_top, Module.finrank_fin_fun]
    refine ⟨[Set.univ], ?_, ?_, ?_⟩
    · intro W hW
      rw [List.mem_singleton.mp hW]
      exact ⟨huniv_irr, fun _ _ _ h ↦ by cases h⟩
    · intro x _; exact Set.mem_iUnion₂.mpr ⟨Set.univ, List.mem_singleton_self _, trivial⟩
    · simp [projDeg_univ, huniv_dim]
  | cons f fs ih =>
    have hdeg_f : f.totalDegree ≤ d := hdeg f List.mem_cons_self
    obtain ⟨𝒞, h𝒞_sub, h𝒞_cov, h𝒞_sum⟩ :=
      ih (fun g hg ↦ hdeg g (List.mem_cons_of_mem _ hg))
    -- Refine each irreducible component `W ∈ 𝒞` by intersecting with `{f = 0}`.
    have hrefine : ∀ W : Set (Fin n → K), IsIrreducibleVariety K W →
        ∃ 𝒟 : List (Set (Fin n → K)),
          (∀ U ∈ 𝒟, IsIrreducibleVariety K U ∧ U ⊆ W ∧ ∀ x ∈ U, MvPolynomial.eval x f = 0) ∧
          (W ∩ {x | MvPolynomial.eval x f = 0} ⊆ ⋃ U ∈ 𝒟, U) ∧
          (𝒟.map fun U ↦ projDeg K U * d ^ varietyDim K U).sum ≤
            projDeg K W * d ^ varietyDim K W := by
      intro W hW
      by_cases hfW : f ∈ varietyIdeal K W
      · refine ⟨[W], ?_, ?_, ?_⟩
        · intro U hU
          rw [List.mem_singleton.mp hU]
          exact ⟨hW, subset_rfl, fun x hx ↦ by
            have := hfW x hx; rwa [MvPolynomial.aeval_eq_eval] at this⟩
        · intro x hx
          exact Set.mem_iUnion₂.mpr ⟨W, List.mem_singleton_self _, hx.1⟩
        · simp
      · cases hdimW : varietyDim K W with
        | zero =>
          obtain ⟨p, hpW⟩ := variety_eq_singleton_of_varietyDim_zero hW hdimW
          have hfp : MvPolynomial.eval p f ≠ 0 := fun h0 ↦ hfW (by
            intro x hx
            rw [hpW, Set.mem_singleton_iff] at hx
            subst hx
            rwa [MvPolynomial.aeval_eq_eval])
          refine ⟨[], by simp, ?_, by simp⟩
          rintro x ⟨hxW, hxf⟩
          rw [hpW, Set.mem_singleton_iff] at hxW
          exact absurd (hxW ▸ hxf) hfp
        | succ k =>
          have : (varietyIdeal K W).IsPrime := (isIrreducibleVariety_iff_isPrime hW.1).mp hW
          have hPdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ varietyIdeal K W) =
              ((k + 1 : ℕ) : WithBot ℕ∞) := by
            have h := varietyDim_cast_eq_ringKrullDim hW.1 hW.2.1
            rw [hdimW] at h
            exact h.symm
          let hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _
            (varietyIdeal K W ⊔ Ideal.span {f})
          let Qs : List (Ideal (MvPolynomial (Fin n) K)) := hfin.toFinset.toList
          let 𝒟 : List (Set (Fin n → K)) := Qs.map (fun Q ↦ MvPolynomial.zeroLocus K Q)
          refine ⟨𝒟, ?_, ?_, ?_⟩
          · intro U hU
            rcases List.mem_map.mp hU with ⟨Q, hQ, rfl⟩
            have hQmin : Q ∈ (varietyIdeal K W ⊔ Ideal.span {f}).minimalPrimes :=
              hfin.mem_toFinset.mp (Finset.mem_toList.mp hQ)
            have : Q.IsPrime := hQmin.1.1
            refine ⟨isIrreducibleVariety_zeroLocus_of_isPrime Q, ?_, ?_⟩
            · intro x hx
              rw [isAffineVariety_iff_zeroLocus_vanishingIdeal.mp hW.1]
              exact fun g hg ↦ hx g (hQmin.1.2 (Ideal.mem_sup_left hg))
            · intro x hx
              have h0 := hx f (hQmin.1.2 (Ideal.mem_sup_right (Ideal.subset_span rfl)))
              rwa [MvPolynomial.aeval_eq_eval] at h0
          · rintro x ⟨hxW, hxf⟩
            have hxI : x ∈ MvPolynomial.zeroLocus K (varietyIdeal K W ⊔ Ideal.span {f}) := by
              intro g hg
              rw [Submodule.mem_sup] at hg
              rcases hg with ⟨p, hp, r, hr, rfl⟩
              rw [Ideal.mem_span_singleton] at hr
              rcases hr with ⟨q, rfl⟩
              rw [map_add, map_mul, hp x hxW, zero_add, MvPolynomial.aeval_eq_eval, hxf, zero_mul]
            obtain ⟨Q, hQmem, hxQ⟩ :=
              Set.mem_iUnion₂.mp (zeroLocus_subset_union_minimalPrimes _ hxI)
            exact Set.mem_iUnion₂.mpr ⟨MvPolynomial.zeroLocus K Q,
              List.mem_map_of_mem (Finset.mem_toList.mpr hQmem), hxQ⟩
          · have hbez := bezout_hypersurface (varietyIdeal K W) hPdim f hfW
            have hmap_sum : (𝒟.map fun U ↦ projDeg K U * d ^ varietyDim K U).sum =
                ∑ Q ∈ hfin.toFinset, homogDegree (homogenizeIdeal Q) * d ^ k := by
              simp only [𝒟, List.map_map]
              have hlist_eq : (Qs.map ((fun U ↦ projDeg K U * d ^ varietyDim K U) ∘
                  fun Q ↦ MvPolynomial.zeroLocus K Q)) =
                  Qs.map (fun Q ↦ homogDegree (homogenizeIdeal Q) * d ^ k) := by
                refine List.map_congr_left fun Q hQ ↦ ?_
                have hQmin : Q ∈ (varietyIdeal K W ⊔ Ideal.span {f}).minimalPrimes :=
                  hfin.mem_toFinset.mp (Finset.mem_toList.mp hQ)
                have : Q.IsPrime := hQmin.1.1
                let WQ := MvPolynomial.zeroLocus K Q
                have hWQ_irr : IsIrreducibleVariety K WQ :=
                  isIrreducibleVariety_zeroLocus_of_isPrime Q
                have hIWQ : varietyIdeal K WQ = Q := by
                  rw [varietyIdeal_eq, MvPolynomial.vanishingIdeal_zeroLocus_eq_radical,
                    ‹Q.IsPrime›.radical]
                have hWQ_dim : varietyDim K WQ = k := by
                  have hadd := ringKrullDim_minimalPrime_add_one hfW hQmin
                  rw [hPdim] at hadd
                  have hdim_cast := varietyDim_cast_eq_ringKrullDim hWQ_irr.1 hWQ_irr.2.1
                  rw [hIWQ] at hdim_cast
                  rw [← hdim_cast] at hadd
                  have hadd' :
                      ((varietyDim K WQ + 1 : ℕ) : WithBot ℕ∞) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
                    simpa only [Nat.cast_add, Nat.cast_one, WithBot.coe_natCast] using hadd
                  have hnat : varietyDim K WQ + 1 = k + 1 := by exact_mod_cast hadd'
                  omega
                simp only [Function.comp_apply, projDeg_eq, WQ, hIWQ, hWQ_dim]
              rw [hlist_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
              rfl
            dsimp only at hbez
            rw [← projDeg_eq] at hbez
            rw [hmap_sum, ← Finset.sum_mul, pow_succ]
            calc (∑ Q ∈ hfin.toFinset, homogDegree (homogenizeIdeal Q)) * d ^ k
                ≤ (projDeg K W * f.totalDegree) * d ^ k := Nat.mul_le_mul_right _ hbez
              _ ≤ (projDeg K W * d) * d ^ k :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdeg_f)
              _ = projDeg K W * (d ^ k * d) := by ring
    let refFn (W : Set (Fin n → K)) : List (Set (Fin n → K)) :=
      if h : IsIrreducibleVariety K W then (hrefine W h).choose else []
    refine ⟨𝒞.flatMap refFn, ?_, ?_, ?_⟩
    · intro U hU
      rcases List.mem_flatMap.mp hU with ⟨W, hW𝒞, hUW⟩
      have hWirr : IsIrreducibleVariety K W := (h𝒞_sub W hW𝒞).1
      simp only [refFn, hWirr, ↓reduceDIte] at hUW
      rcases (hrefine W hWirr).choose_spec.1 U hUW with ⟨hUirr, hUWsub, hUf⟩
      refine ⟨hUirr, fun x hx g hg ↦ ?_⟩
      rcases List.mem_cons.mp hg with rfl | hgfs
      · exact hUf x hx
      · exact (h𝒞_sub W hW𝒞).2 (hUWsub hx) g hgfs
    · intro x hx
      have hxfs : x ∈ {y : Fin n → K | ∀ g ∈ fs, MvPolynomial.eval y g = 0} :=
        fun g hg ↦ hx g (List.mem_cons_of_mem _ hg)
      obtain ⟨W, hW𝒞, hxW⟩ := Set.mem_iUnion₂.mp (h𝒞_cov hxfs)
      have hWirr : IsIrreducibleVariety K W := (h𝒞_sub W hW𝒞).1
      have hxf : MvPolynomial.eval x f = 0 := hx f List.mem_cons_self
      obtain ⟨U, hUref, hxU⟩ := Set.mem_iUnion₂.mp ((hrefine W hWirr).choose_spec.2.1 ⟨hxW, hxf⟩)
      refine Set.mem_iUnion₂.mpr ⟨U, List.mem_flatMap.mpr ⟨W, hW𝒞, ?_⟩, hxU⟩
      simpa only [refFn, hWirr, ↓reduceDIte] using hUref
    · have hsum_flat : ∀ l : List (Set (Fin n → K)), (∀ W ∈ l, IsIrreducibleVariety K W) →
          ((l.flatMap refFn).map fun U ↦ projDeg K U * d ^ varietyDim K U).sum ≤
            (l.map fun W ↦ projDeg K W * d ^ varietyDim K W).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons W tl ihtl =>
          have hW := hl W List.mem_cons_self
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons]
          refine Nat.add_le_add ?_ (ihtl fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
          simpa only [refFn, hW, ↓reduceDIte] using (hrefine W hW).choose_spec.2.2
      exact (hsum_flat 𝒞 fun W hW ↦ (h𝒞_sub W hW).1).trans h𝒞_sum

/-- General Schwartz–Zippel bound over `AlgebraicClosure F` for any set of polynomials `S` of
degree at most `d`. -/
theorem schwartzZippel_variety_over_algClosure {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (S : Set (MvPolynomial (Fin n) (AlgebraicClosure F)))
    (hdeg : ∀ f ∈ S, f.totalDegree ≤ d) :
    let K := AlgebraicClosure F
    let V : Set (Fin n → K) := {x | ∀ f ∈ S, MvPolynomial.eval x f = 0}
    (Nat.card {x : Fin n → F // (algebraMap F K ∘ x) ∈ V} : ℝ) / (Fintype.card F : ℝ) ^ n ≤
      ((d : ℝ) / (Fintype.card F : ℝ)) ^ varietyCodim K V := by
  classical
  let K := AlgebraicClosure F
  let ι := algebraMap F K
  let V : Set (Fin n → K) := {x | ∀ f ∈ S, MvPolynomial.eval x f = 0}
  change (Nat.card {x : Fin n → F // (ι ∘ x) ∈ V} : ℝ) / (Fintype.card F : ℝ) ^ n ≤
    ((d : ℝ) / (Fintype.card F : ℝ)) ^ varietyCodim K V
  rw [Nat.card_eq_fintype_card]
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Case 1: `V = ∅`.
  by_cases hVne : V.Nonempty
  swap
  · have hemp : IsEmpty {x : Fin n → F // (ι ∘ x) ∈ V} :=
      ⟨fun ⟨x, hx⟩ ↦ hVne ⟨ι ∘ x, hx⟩⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero, zero_div]
    positivity
  -- Case 2: `d = 0` and `V.Nonempty` ⇒ every `f ∈ S` is `0`, so `V = Set.univ` and `codim V = 0`.
  by_cases hd0 : d = 0
  · subst hd0
    have hVuniv : V = Set.univ := by
      ext x
      simp only [V, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro f hf
      have hf0 : f.totalDegree = 0 := Nat.eq_zero_of_le_zero (hdeg f hf)
      have hC : f = MvPolynomial.C (f.coeff 0) := by
        have hhom := (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin n)).mp hf0
        have := MvPolynomial.homogeneousComponent_eq_self hhom
        rw [MvPolynomial.homogeneousComponent_zero] at this
        exact this.symm
      obtain ⟨y, hy⟩ := hVne
      have hy0 := hy f hf
      rw [hC, MvPolynomial.eval_C] at hy0 ⊢
      exact hy0
    have hcod0 : varietyCodim K V = 0 := by
      rw [hVuniv, varietyCodim_eq, Fintype.card_fin]
      have htop : (Set.univ : Set (Fin n → K)) = ((⊤ : Submodule K (Fin n → K)) : Set _) := by
        ext x; simp
      rw [htop, varietyDim_submodule, finrank_top, Module.finrank_fin_fun, Nat.sub_self]
    rw [hcod0, pow_zero, div_le_one (by positivity)]
    have hle : Fintype.card {x : Fin n → F // (ι ∘ x) ∈ V} ≤ Fintype.card (Fin n → F) :=
      Fintype.card_subtype_le _
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
    exact_mod_cast hle
  -- Case 3: `Fintype.card F < d` ⇒ `(d / |F|) ^ codim V ≥ 1 ≥ |V(F)| / |F|^n`.
  by_cases hdF : Fintype.card F < d
  · have hge1 : (1 : ℝ) ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
      rw [one_le_div hF_pos]
      exact_mod_cast hdF.le
    have hpow1 : (1 : ℝ) ≤ ((d : ℝ) / (Fintype.card F : ℝ)) ^ varietyCodim K V :=
      one_le_pow₀ hge1
    have hle1 : (Fintype.card {x : Fin n → F // (ι ∘ x) ∈ V} : ℝ) / (Fintype.card F : ℝ) ^ n ≤
        1 := by
      rw [div_le_one (by positivity)]
      have hle : Fintype.card {x : Fin n → F // (ι ∘ x) ∈ V} ≤ Fintype.card (Fin n → F) :=
        Fintype.card_subtype_le _
      rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
      exact_mod_cast hle
    exact hle1.trans hpow1
  -- Main case: `1 ≤ d ≤ Fintype.card F` and `V.Nonempty`.
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hd_le_F : d ≤ Fintype.card F := not_lt.mp hdF
  -- Extract a finite subset `S₀ ⊆ S` with `Ideal.span S₀ = Ideal.span S` via Noetherianity.
  have : IsNoetherianRing (MvPolynomial (Fin n) K) := inferInstance
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (Ideal.span S) : (Ideal.span S).FG)
  have hG_fin : ∀ g ∈ G, ∃ T : Finset (MvPolynomial (Fin n) K),
      (T : Set (MvPolynomial (Fin n) K)) ⊆ S ∧ g ∈ Ideal.span (T : Set _) := by
    intro g hg
    have hgS : g ∈ Ideal.span S := by rw [← hG]; exact Ideal.subset_span hg
    exact Submodule.mem_span_finite_of_mem_span hgS
  let Tfn (g : MvPolynomial (Fin n) K) : Finset (MvPolynomial (Fin n) K) :=
    if h : g ∈ G then (hG_fin g h).choose else ∅
  let S₀ : Finset (MvPolynomial (Fin n) K) := G.biUnion Tfn
  have hS₀_sub : (S₀ : Set (MvPolynomial (Fin n) K)) ⊆ S := by
    intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨g, hgG, hfT⟩
    simp only [Tfn, hgG, ↓reduceDIte] at hfT
    exact (hG_fin g hgG).choose_spec.1 hfT
  have hV_eq_S₀ : V = {x : Fin n → K | ∀ f ∈ S₀.toList, MvPolynomial.eval x f = 0} := by
    ext x
    simp only [V, Set.mem_ofPred_eq, Finset.mem_toList]
    constructor
    · intro hx f hf; exact hx f (hS₀_sub hf)
    · intro hx f hf
      have hfI : f ∈ Ideal.span (S₀ : Set _) := by
        have hle : Ideal.span S ≤ Ideal.span (S₀ : Set _) := by
          rw [← hG, Ideal.span_le]
          intro g hgG
          have hgT := (hG_fin g hgG).choose_spec.2
          have hsub : ((hG_fin g hgG).choose : Set (MvPolynomial (Fin n) K)) ⊆
              (S₀ : Set (MvPolynomial (Fin n) K)) := by
            intro u hu
            refine Finset.mem_biUnion.mpr ⟨g, hgG, ?_⟩
            dsimp only [Tfn]
            split_ifs with hg'
            · exact hu
            · exact absurd (Finset.mem_coe.mp hgG) hg'
          exact Ideal.span_mono hsub hgT
        exact hle (Ideal.subset_span hf)
      refine Submodule.span_induction (p := fun p _ ↦ MvPolynomial.eval x p = 0) ?_ ?_ ?_ ?_ hfI
      · intro p hp; exact hx p hp
      · simp
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro a b _ hb; simp [hb]
  have hV_var : IsAffineVariety K V := by
    rw [isAffineVariety_iff_exists_set]; exact ⟨S, rfl⟩
  obtain ⟨𝒞, h𝒞_sub, h𝒞_cov, h𝒞_sum⟩ := exists_irred_cover_bezout S₀.toList
    (fun f hf ↦ hdeg f (hS₀_sub (Finset.mem_toList.mp hf)))
  -- Bound `|V(F)| ≤ ∑_{W ∈ 𝒞} |W(F)| ≤ (∑_{W ∈ 𝒞} deg W * d^{dim W}) * (|F| / d)^{dim V}`.
  have hcard_V_le : (Fintype.card {x : Fin n → F // (ι ∘ x) ∈ V} : ℝ) ≤
      (𝒞.map fun W ↦ (Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W} : ℝ)).sum := by
    have hnat : Fintype.card {x : Fin n → F // (ι ∘ x) ∈ V} ≤
        (𝒞.map fun W ↦ Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W}).sum := by
      have hlist : ∀ l : List (Set (Fin n → K)),
          (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ ⋃ W ∈ l, W).card ≤
            (l.map fun W ↦ Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W}).sum := by
        intro l
        induction l with
        | nil => simp
        | cons W tl ihtl =>
          simp only [List.map_cons, List.sum_cons]
          have hsub : (Finset.univ.filter fun x : Fin n → F ↦
              (ι ∘ x) ∈ ⋃ U ∈ W :: tl, U) ⊆
              (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ W) ∪
              (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ ⋃ U ∈ tl, U) := by
            intro x hx
            have hx' := (Finset.mem_filter.mp hx).2
            rcases Set.mem_iUnion₂.mp hx' with ⟨U, hU, hxU⟩
            rw [Finset.mem_union]
            rcases List.mem_cons.mp hU with rfl | hUtl
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Set.mem_iUnion₂.mpr ⟨U, hUtl, hxU⟩⟩)
          calc (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ ⋃ U ∈ W :: tl, U).card
              ≤ ((Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ W) ∪
                  (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ ⋃ U ∈ tl, U)).card :=
                Finset.card_le_card hsub
            _ ≤ (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ W).card +
                (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ ⋃ U ∈ tl, U).card :=
                Finset.card_union_le _ _
            _ ≤ Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W} +
                (tl.map fun W ↦ Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W}).sum := by
                rw [Fintype.card_subtype]
                exact Nat.add_le_add_left ihtl _
      rw [Fintype.card_subtype]
      have hsub : (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ V) ⊆
          (Finset.univ.filter fun x : Fin n → F ↦ (ι ∘ x) ∈ ⋃ W ∈ 𝒞, W) := by
        intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒞_cov ?_⟩
        rw [← hV_eq_S₀]
        exact (Finset.mem_filter.mp hx).2
      exact (Finset.card_le_card hsub).trans (hlist 𝒞)
    have hcast : ∀ l : List (Set (Fin n → K)),
        ((l.map fun W ↦ Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W}).sum : ℝ) =
        (l.map fun W ↦ (Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W} : ℝ)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons W tl ih => simp [Nat.cast_add, ih]
    rw [← hcast 𝒞]
    exact_mod_cast hnat
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by positivity
  have hratio_ge : (1 : ℝ) ≤ (Fintype.card F : ℝ) / (d : ℝ) := by
    rw [one_le_div hd_pos_r]
    exact_mod_cast hd_le_F
  have hterm_le : ∀ W ∈ 𝒞,
      (Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W} : ℝ) ≤
        ((projDeg K W * d ^ varietyDim K W : ℕ) : ℝ) *
          ((Fintype.card F : ℝ) / (d : ℝ)) ^ varietyDim K V := by
    intro W hW
    have hWirr := (h𝒞_sub W hW).1
    have hWsubV : W ⊆ V := by rw [hV_eq_S₀]; exact (h𝒞_sub W hW).2
    have hdim_le : varietyDim K W ≤ varietyDim K V := varietyDim_mono hWirr.1 hV_var hWsubV
    have hpt_nat := card_points_le_projDeg_mul_pow hWirr
    dsimp only at hpt_nat
    rw [Nat.card_eq_fintype_card] at hpt_nat
    have hpt : (Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W} : ℝ) ≤
        (projDeg K W : ℝ) * (Fintype.card F : ℝ) ^ varietyDim K W := by
      exact_mod_cast hpt_nat
    have heq : (projDeg K W : ℝ) * (Fintype.card F : ℝ) ^ varietyDim K W =
        ((projDeg K W * d ^ varietyDim K W : ℕ) : ℝ) *
          ((Fintype.card F : ℝ) / (d : ℝ)) ^ varietyDim K W := by
      push_cast
      rw [div_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
    rw [heq] at hpt
    exact hpt.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hratio_ge hdim_le)
      (by positivity))
  have hsum_real : (𝒞.map fun W ↦ (Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W} : ℝ)).sum ≤
      ((𝒞.map fun W ↦ projDeg K W * d ^ varietyDim K W).sum : ℝ) *
        ((Fintype.card F : ℝ) / (d : ℝ)) ^ varietyDim K V := by
    have hlist : ∀ l : List (Set (Fin n → K)), (∀ W ∈ l, W ∈ 𝒞) →
        (l.map fun W ↦ (Fintype.card {x : Fin n → F // (ι ∘ x) ∈ W} : ℝ)).sum ≤
          ((l.map fun W ↦ projDeg K W * d ^ varietyDim K W).sum : ℝ) *
            ((Fintype.card F : ℝ) / (d : ℝ)) ^ varietyDim K V := by
      intro l hl
      induction l with
      | nil => simp
      | cons W tl ihtl =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
        exact add_le_add (hterm_le W (hl W List.mem_cons_self))
          (ihtl fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
    exact hlist 𝒞 fun _ h ↦ h
  have hdim_le_n : varietyDim K V ≤ n := by
    have h := varietyDim_le_card hV_var
    simpa [Fintype.card_fin] using h
  have hcod_eq : varietyCodim K V = n - varietyDim K V := by
    rw [varietyCodim_eq, Fintype.card_fin]
  have htotal : (Fintype.card {x : Fin n → F // (ι ∘ x) ∈ V} : ℝ) ≤
      (d : ℝ) ^ n * ((Fintype.card F : ℝ) / (d : ℝ)) ^ varietyDim K V := by
    have h𝒞_r : ((𝒞.map fun W ↦ projDeg K W * d ^ varietyDim K W).sum : ℝ) ≤ (d : ℝ) ^ n := by
      exact_mod_cast h𝒞_sum
    exact hcard_V_le.trans (hsum_real.trans
      (mul_le_mul_of_nonneg_right h𝒞_r (by positivity)))
  rw [hcod_eq, div_le_iff₀ (by positivity)]
  refine htotal.trans_eq ?_
  have hn : n = (n - varietyDim K V) + varietyDim K V := by omega
  rw [div_pow, div_pow]
  conv_lhs => arg 1; rw [hn]
  conv_rhs => arg 2; rw [hn]
  have hFne : (Fintype.card F : ℝ) ≠ 0 := hF_pos.ne'
  have hdne : (d : ℝ) ≠ 0 := hd_pos_r.ne'
  rw [pow_add, pow_add]
  field_simp [hFne, hdne]

/-- **Lemma `lem:schwarz-zippel` (`main.tex:692-697`)**: for any variety $V \subseteq
\overline{\mathbb{F}}^n$ defined over a finite field $\mathbb{F}$ and cut out by polynomials of
degree at most $d$,
$$\frac{|V(\mathbb{F})|}{|\mathbb{F}|^n}
\le \left(\frac{d}{|\mathbb{F}|}\right)^{\mathrm{codim}\, V}.$$ -/
theorem schwartzZippel_variety {F : Type*} [Field F] [Fintype F] {n d : ℕ}
    (S : Set (MvPolynomial (Fin n) F)) (hdeg : ∀ f ∈ S, f.totalDegree ≤ d) :
    let K := AlgebraicClosure F
    let V : Set (Fin n → K) :=
      {x | ∀ f ∈ S, MvPolynomial.eval x (MvPolynomial.map (algebraMap F K) f) = 0}
    (Nat.card {x : Fin n → F // (algebraMap F K ∘ x) ∈ V} : ℝ) / (Fintype.card F : ℝ) ^ n ≤
      ((d : ℝ) / (Fintype.card F : ℝ)) ^ varietyCodim K V := by
  let K := AlgebraicClosure F
  let S' : Set (MvPolynomial (Fin n) K) := (MvPolynomial.map (algebraMap F K)) '' S
  have htd_map (f : MvPolynomial (Fin n) F) :
      (MvPolynomial.map (algebraMap F K) f).totalDegree ≤ f.totalDegree := by
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro m hm
    exact Finset.le_sup (f := Finsupp.degree)
      (MvPolynomial.support_map_subset (algebraMap F K) f hm)
  have hdeg' : ∀ g ∈ S', g.totalDegree ≤ d := by
    rintro _ ⟨f, hf, rfl⟩
    exact (htd_map f).trans (hdeg f hf)
  have hVeq : ({x : Fin n → K | ∀ f ∈ S,
      MvPolynomial.eval x (MvPolynomial.map (algebraMap F K) f) = 0}) =
      {x : Fin n → K | ∀ g ∈ S', MvPolynomial.eval x g = 0} := by
    ext x; simp [S']
  have h := schwartzZippel_variety_over_algClosure (F := F) S' hdeg'
  dsimp only at h ⊢
  rw [hVeq]
  exact h

end SchwartzZippel

/-! ### Part 3: Theorem `thm:ar-gr` and the finite-field 3-tensor equivalence chain -/

section AnalyticGeometricComparison

/-- **Theorem `thm:ar-gr` (`main.tex:554-559`, [CM21])**: for any $3$-tensor $T$ over any finite
field $\mathbb{F}$,
$$(1 - \log_{|\mathbb{F}|} 2)\,\mathrm{GR}(T) \le \mathrm{AR}(T).$$ -/
theorem analyticRank_ge_one_sub_logb_mul_geometricRank {F : Type*} [Field F] [Fintype F]
    {n₀ n₁ n₂ : ℕ} (T : DTensor F ![n₀, n₁, n₂]) :
    (1 - Real.logb (Fintype.card F : ℝ) 2) * (geometricRank (by decide) T : ℝ) ≤
      analyticRank T := by
  classical
  have hcard_ge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hcard2 : Fintype.card F = 2
  · rw [hcard2]
    have hlog1 : Real.logb ((2 : ℕ) : ℝ) 2 = 1 := by
      push_cast
      exact Real.logb_self_eq_one (by norm_num)
    rw [hlog1, sub_self, zero_mul]
    exact analyticRank_nonneg T
  have hcard_ge3 : 3 ≤ Fintype.card F := by omega
  let K := AlgebraicClosure F
  let ι := algebraMap F K
  let TK := baseChangeTensor ι T
  -- Identify `GeoRankCoord ![n₀, n₁, n₂]` with `Fin (n₀ + n₁)`.
  let eIdx : Fin (n₀ + n₁) ≃ GeoRankCoord ![n₀, n₁, n₂] :=
    (finSumFinEquiv (m := n₀) (n := n₁)).symm.trans
      { toFun := fun p ↦ match p with
          | Sum.inl i => ⟨⟨0, by decide⟩, i⟩
          | Sum.inr j => ⟨⟨1, by decide⟩, j⟩
        invFun := fun ⟨⟨s, hs⟩, j⟩ ↦ match s, hs, j with
          | ⟨0, _⟩, _, j => Sum.inl j
          | ⟨1, _⟩, _, j => Sum.inr j
          | ⟨k + 2, _⟩, hs, _ => absurd hs (by dsimp only; omega)
        left_inv := fun p ↦ by cases p <;> rfl
        right_inv := fun ⟨⟨s, hs⟩, j⟩ ↦ by
          fin_cases s
          · rfl
          · rfl
          · exact absurd hs (by decide) }
  let eK : (Fin (n₀ + n₁) → K) ≃ₗ[K] (GeoRankCoord ![n₀, n₁, n₂] → K) :=
    LinearEquiv.funCongrLeft K K eIdx.symm
  -- Pull back the degree-`≤ 2` polynomials defining `geoRankVariety` to `Fin (n₀ + n₁)`.
  have hpoly_base (k : Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩)) :=
    exists_geoRankSlicePoly_over_base (by decide) T k
  let basePoly (k : Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩)) : MvPolynomial (Fin (n₀ + n₁)) F :=
    MvPolynomial.rename eIdx.symm (hpoly_base k).choose
  let S : Set (MvPolynomial (Fin (n₀ + n₁)) F) := Set.range basePoly
  have hdeg : ∀ f ∈ S, f.totalDegree ≤ 2 := by
    rintro _ ⟨k, rfl⟩
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (hpoly_base k).choose_spec.1
  let V : Set (Fin (n₀ + n₁) → K) :=
    {x | ∀ f ∈ S, MvPolynomial.eval x (MvPolynomial.map ι f) = 0}
  -- Show `eK '' V = geoRankVariety (by decide) T`, hence `varietyCodim K V = geometricRank T`.
  have heK_V : eK '' V = geoRankVariety (by decide) T := by
    ext y
    rw [geoRankVariety_eq_zeroLocus]
    simp only [Set.mem_image, V, S, Set.mem_ofPred_eq, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff]
    have hev (x : Fin (n₀ + n₁) → K) (k : Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩)) :
        MvPolynomial.eval x (MvPolynomial.map ι (basePoly k)) =
          MvPolynomial.eval (eK x) (geoRankSlicePoly (by decide) T k) := by
      dsimp only [basePoly]
      rw [MvPolynomial.map_rename, MvPolynomial.eval_rename, (hpoly_base k).choose_spec.2]
      rfl
    constructor
    · rintro ⟨x, hx, rfl⟩ k
      rw [← hev x k]
      exact hx k
    · intro hy
      refine ⟨eK.symm y, fun k ↦ ?_, eK.apply_symm_apply y⟩
      rw [hev, eK.apply_symm_apply]
      exact hy k
  have hcod_eq : varietyCodim K V = geometricRank (by decide) T := by
    have hcard : Fintype.card (GeoRankCoord ![n₀, n₁, n₂]) = n₀ + n₁ := by
      rw [← Fintype.card_congr eIdx, Fintype.card_fin]
    rw [geometricRank_eq_varietyCodim, varietyCodim_eq, varietyCodim_eq, Fintype.card_fin, hcard,
      ← heK_V, varietyDim_image_linearEquiv]
  -- Relate `tensorBias T` to `|V(F)| / |F|^{n₀ + n₁}` via `tensorBias_eq_prob` (`eq:prob`).
  have hbias_eq : tensorBias T =
      (Nat.card {x : Fin (n₀ + n₁) → F // (ι ∘ x) ∈ V} : ℝ) /
        (Fintype.card F : ℝ) ^ (n₀ + n₁) := by
    rw [tensorBias_eq_prob (d := 2) (V := fun i : Fin 3 ↦ Fin (![n₀, n₁, n₂] i) → F) T]
    -- Bijection between the first two modes and `Fin (n₀ + n₁) → F`.
    let eDom : ((i : Fin 2) → (Fin (![n₀, n₁, n₂] i.castSucc) → F)) ≃ (Fin (n₀ + n₁) → F) :=
      { toFun := fun v p ↦
          match (finSumFinEquiv (m := n₀) (n := n₁)).symm p with
          | Sum.inl i => v 0 i
          | Sum.inr j => v 1 j
        invFun := fun x i ↦
          match i with
          | ⟨0, _⟩ => fun a ↦ x (finSumFinEquiv (Sum.inl a))
          | ⟨1, _⟩ => fun b ↦ x (finSumFinEquiv (Sum.inr b))
        left_inv := fun v ↦ by
          funext i a
          fin_cases i
          · simp
          · simp
        right_inv := fun x ↦ by
          funext p
          cases h : (finSumFinEquiv (m := n₀) (n := n₁)).symm p with
          | inl a =>
            have hp : p = finSumFinEquiv (Sum.inl a) := by
              rw [← h, Equiv.apply_symm_apply]
            simp [hp]
          | inr b =>
            have hp : p = finSumFinEquiv (Sum.inr b) := by
              rw [← h, Equiv.apply_symm_apply]
            simp [hp] }
    have hcard_dom : Fintype.card ((i : Fin 2) → (Fin (![n₀, n₁, n₂] i.castSucc) → F)) =
        (Fintype.card F) ^ (n₀ + n₁) := by
      rw [Fintype.card_congr eDom, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hiff (v : (i : Fin 2) → (Fin (![n₀, n₁, n₂] i.castSucc) → F)) :
        lastLinearForm T v = 0 ↔ (ι ∘ eDom v) ∈ V := by
      have hmemV : (ι ∘ eDom v) ∈ V ↔ eK (ι ∘ eDom v) ∈ geoRankVariety (by decide) T := by
        rw [← heK_V]
        exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ eK.injective heq ▸ hu⟩
      rw [hmemV, mem_geoRankVariety_iff]
      have hT_eq (z : Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩) → F) :
          TK (geoRankAssemble (d := 3) (n := ![n₀, n₁, n₂]) (by decide)
            (eK (ι ∘ eDom v)) (ι ∘ z)) =
            ι (T (Fin.snoc (α := fun i : Fin 3 ↦ Fin (![n₀, n₁, n₂] i) → F) v z)) := by
        let sn : (i : Fin 3) → Fin (![n₀, n₁, n₂] i) → F :=
          Fin.snoc (α := fun i : Fin 3 ↦ Fin (![n₀, n₁, n₂] i) → F) v z
        have hass : geoRankAssemble (d := 3) (n := ![n₀, n₁, n₂]) (by decide)
            (eK (ι ∘ eDom v)) (ι ∘ z) = fun idx j ↦ ι (sn idx j) := by
          funext idx j
          fin_cases idx
          · dsimp only
            rw [geoRankAssemble_lt (by decide) _ _ ⟨0, by decide⟩ (by decide) j]
            change ι (eDom v (eIdx.symm ⟨⟨0, by decide⟩, j⟩)) = ι (sn 0 j)
            simp [eDom, eIdx, sn]
          · dsimp only
            rw [geoRankAssemble_lt (by decide) _ _ ⟨1, by decide⟩ (by decide) j]
            change ι (eDom v (eIdx.symm ⟨⟨1, by decide⟩, j⟩)) = ι (sn 1 j)
            have hsn1 : sn 1 = v 1 :=
              Fin.snoc_castSucc (α := fun i : Fin 3 ↦ Fin (![n₀, n₁, n₂] i) → F) z v 1
            rw [hsn1]
            simp [eDom, eIdx]
          · dsimp only
            rw [congrFun (geoRankAssemble_last (d := 3) (n := ![n₀, n₁, n₂]) (by decide)
              (eK (ι ∘ eDom v)) (ι ∘ z)) j]
            have hsn2 : sn (Fin.last 2) = z :=
              Fin.snoc_last (α := fun i : Fin 3 ↦ Fin (![n₀, n₁, n₂] i) → F) z v
            change ι (z j) = ι (sn (Fin.last 2) j)
            rw [hsn2]
        rw [hass]
        simp only [TK, baseChangeTensor_apply]
        conv_rhs => rw [← tensorOfArray_arrayOfTensor T, tensorOfArray_apply, map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_mul, map_prod]
      constructor
      · intro hv0 zK
        have hz : zK = ∑ k : Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩),
            zK k • (fun j ↦ ι ((Pi.single k (1 : F) :
              Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩) → F) j)) := by
          funext j
          rw [Finset.sum_apply, Finset.sum_eq_single j]
          · change zK j = zK j * ι ((Pi.single j (1 : F) :
              Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩) → F) j)
            rw [Pi.single_eq_same, map_one, mul_one]
          · intro k _ hne
            change zK k * ι ((Pi.single k (1 : F) :
              Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩) → F) j) = 0
            rw [Pi.single_eq_of_ne hne.symm, map_zero, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ j) hnot
        have hupd (w : Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩) → K) :
            geoRankAssemble (d := 3) (n := ![n₀, n₁, n₂]) (by decide) (eK (ι ∘ eDom v)) w =
              Function.update (geoRankAssemble (d := 3) (n := ![n₀, n₁, n₂]) (by decide)
                (eK (ι ∘ eDom v)) 0) ⟨2, by decide⟩ w := by
          funext idx
          fin_cases idx
          · dsimp only
            funext j
            rw [Function.update_of_ne (by decide),
              geoRankAssemble_lt (d := 3) (n := ![n₀, n₁, n₂]) (by decide) _ _ ⟨0, by decide⟩
                (by decide),
              geoRankAssemble_lt (d := 3) (n := ![n₀, n₁, n₂]) (by decide) _ _ ⟨0, by decide⟩
                (by decide)]
          · dsimp only
            funext j
            rw [Function.update_of_ne (by decide),
              geoRankAssemble_lt (d := 3) (n := ![n₀, n₁, n₂]) (by decide) _ _ ⟨1, by decide⟩
                (by decide),
              geoRankAssemble_lt (d := 3) (n := ![n₀, n₁, n₂]) (by decide) _ _ ⟨1, by decide⟩
                (by decide)]
          · dsimp only
            rw [Function.update_self]
            exact geoRankAssemble_last (d := 3) (n := ![n₀, n₁, n₂]) (by decide) _ _
        rw [hz, hupd, TK.map_update_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [TK.map_update_smul, RingHom.id_apply, smul_eq_mul, ← hupd,
          show (fun j ↦ ι ((Pi.single k (1 : F) :
            Fin (![n₀, n₁, n₂] ⟨3 - 1, by decide⟩) → F) j)) = ι ∘ Pi.single k (1 : F) from rfl,
          hT_eq]
        have hk0 : T (Fin.snoc v (Pi.single k 1)) = 0 := by
          rw [← lastLinearForm_apply, hv0, LinearMap.zero_apply]
        rw [hk0, map_zero, mul_zero]
      · intro hK
        apply LinearMap.ext
        intro z
        rw [lastLinearForm_apply, LinearMap.zero_apply]
        apply ι.injective
        rw [map_zero, ← hT_eq z]
        exact hK (ι ∘ z)
    have hcard_sub :
        Nat.card {v : (i : Fin 2) → (Fin (![n₀, n₁, n₂] i.castSucc) → F) //
          lastLinearForm T v = 0} =
        Nat.card {x : Fin (n₀ + n₁) → F // (ι ∘ x) ∈ V} :=
      Nat.card_congr (Equiv.subtypeEquiv eDom hiff)
    rw [hcard_sub, hcard_dom, Nat.cast_pow]
  -- Apply Lemma `lem:schwarz-zippel` with `d = 2` and take `-log_{|F|}`!
  have hsz := schwartzZippel_variety S hdeg
  dsimp only at hsz
  rw [← hbias_eq, hcod_eq] at hsz
  have hF1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card F)
  have hbias_pos : 0 < tensorBias T := tensorBias_pos T
  have hlog_le : Real.logb (Fintype.card F : ℝ) (tensorBias T) ≤
      Real.logb (Fintype.card F : ℝ)
        (((2 : ℝ) / (Fintype.card F : ℝ)) ^ geometricRank (by decide) T) :=
    Real.logb_le_logb_of_le hF1 hbias_pos hsz
  have hlog_rhs : Real.logb (Fintype.card F : ℝ)
      (((2 : ℝ) / (Fintype.card F : ℝ)) ^ geometricRank (by decide) T) =
      (geometricRank (by decide) T : ℝ) * (Real.logb (Fintype.card F : ℝ) 2 - 1) := by
    rw [Real.logb_pow, Real.logb_div (by positivity) (by positivity),
      Real.logb_self_eq_one hF1]
  rw [hlog_rhs] at hlog_le
  rw [analyticRank_eq]
  linarith

/-- **Combined finite-field 3-tensor equivalence chain (`main.tex:545`)**: for any $3$-tensor $T$
over any finite field $\mathbb{F}$,
$$(1 - \log_{|\mathbb{F}|} 2)\,\mathrm{GR}(T) \le \mathrm{AR}(T) \le \mathrm{PR}(T) \le
\mathrm{SR}(T) \le 3\,\mathrm{GR}(T).$$
When $|\mathbb{F}| \ge 3$, $1 - \log_{|\mathbb{F}|} 2 > 0$, yielding asymptotic equivalence of
analytic rank, geometric rank, partition rank, and slice rank. -/
theorem threeTensor_rank_chain_over_finiteField {F : Type*} [Field F] [Fintype F]
    {n₀ n₁ n₂ : ℕ} (T : DTensor F ![n₀, n₁, n₂]) :
    (1 - Real.logb (Fintype.card F : ℝ) 2) * (geometricRank (by decide) T : ℝ) ≤
      analyticRank T ∧
    analyticRank T ≤ (partitionRank T : ℝ) ∧
    partitionRank T ≤ sliceRank T ∧
    sliceRank T ≤ 3 * geometricRank (by decide) T :=
  ⟨analyticRank_ge_one_sub_logb_mul_geometricRank T,
    analyticRank_le_partitionRank T,
    partitionRank_le_sliceRank (by decide) T,
    sliceRank_le_three_mul_geometricRank T⟩

end AnalyticGeometricComparison

/-! ### Part 4: Unconditional non-degenerate joint-hypothesis witnesses -/

section NonDegenerateWitnesses

/-- Unconditional non-degenerate witness over $\mathbb{F}_3$ ($e_0 \otimes e_0 \otimes e_0 +
e_1 \otimes e_1 \otimes e_1$), showing that all headline $3$-tensor bounds over finite fields with
$|\mathbb{F}| \ge 3$ hold on non-degenerate intended-domain objects. -/
theorem witness_threeTensor_nondegenerate :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (T : DTensor F ![2, 2, 2]),
      T ≠ 0 ∧
      0 < 1 - Real.logb (Fintype.card F : ℝ) 2 ∧
      (1 - Real.logb (Fintype.card F : ℝ) 2) * (geometricRank (by decide) T : ℝ) ≤
        analyticRank T ∧
      analyticRank T ≤ (partitionRank T : ℝ) ∧
      partitionRank T ≤ sliceRank T ∧
      sliceRank T ≤ 3 * geometricRank (by decide) T := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let T : DTensor (ZMod 3) ![2, 2, 2] :=
    tensorOfArray fun a ↦ if (a 0).val = (a 1).val ∧ (a 1).val = (a 2).val then 1 else 0
  have hne : T ≠ 0 := by
    intro h0
    let e0 : (i : Fin 3) → Fin (![2, 2, 2] i) := fun i ↦ ⟨0, by fin_cases i <;> decide⟩
    have hv := congrArg (fun S : DTensor (ZMod 3) ![2, 2, 2] ↦ S (fun i ↦ Pi.single (e0 i) 1)) h0
    simp only [zero_apply] at hv
    have h1 : T (fun i ↦ Pi.single (e0 i) 1) = 1 := by
      rw [show T = tensorOfArray
        (fun a : (i : Fin 3) → Fin (![2, 2, 2] i) ↦
          if (a 0).val = (a 1).val ∧ (a 1).val = (a 2).val then (1 : ZMod 3) else 0) from rfl,
        ← arrayOfTensor_apply, arrayOfTensor_tensorOfArray]
      simp [e0]
    rw [h1] at hv
    exact one_ne_zero hv
  have hlog_pos : 0 < 1 - Real.logb (Fintype.card (ZMod 3) : ℝ) 2 := by
    rw [ZMod.card 3]
    have hlt : Real.logb ((3 : ℕ) : ℝ) 2 < 1 := by
      rw [show (1 : ℝ) = Real.logb ((3 : ℕ) : ℝ) ((3 : ℕ) : ℝ) from
        (Real.logb_self_eq_one (by norm_num)).symm]
      exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    linarith
  obtain ⟨h1, h2, h3, h4⟩ := threeTensor_rank_chain_over_finiteField T
  exact ⟨ZMod 3, inferInstance, inferInstance, T, hne, hlog_pos, h1, h2, h3, h4⟩

end NonDegenerateWitnesses

end Papers.arxiv_2210_01183
