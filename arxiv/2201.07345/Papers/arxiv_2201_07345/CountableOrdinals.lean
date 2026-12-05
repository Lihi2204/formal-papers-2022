module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Trombetti, "A note on the series' of
   ordinal numbers", arXiv:2201.07345v1, https://arxiv.org/abs/2201.07345. Original paper
   copyright (c) 2022 Marco Trombetti, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07345.OmegaTwoAndOmega

import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Countability of Injective and Arbitrary Series Sums below $\aleph_1$

This module formalizes Theorem 2.3 and Corollary 2.4 of
Marco Trombetti, *A note on the series' of ordinal numbers* (`arXiv:2201.07345v1`), together with
sharpness and non-vacuity witnesses:

* **Theorem 2.3**: For every countable infinite ordinal $\omega \le \lambda <
  \aleph_1$ and every $\lambda$-indexed ordinal series $\mathcal{S} = \{\alpha_i\}_{i \in \lambda}$,
  $T'(\mathcal{S})$ is at most countable (`# ≤ ℵ₀`).
* **Corollary 2.4**: Under the same hypotheses $\omega \le \lambda < \aleph_1$,
  $T''(\mathcal{S})$ is at most countable (`# ≤ ℵ₀`), proved by constructing a $\lambda$-series
  $\mathcal{S}_1$ repeating every term of $\mathcal{S}$ infinitely many times so that
  $T''(\mathcal{S}) \subseteq T'(\mathcal{S}_1)$.
* **Sharpness and intended-domain witnesses**:
  - `infinite_bijectiveSums_omega0_mul_two_indicator`: $T(\mathcal{S})$ can be countably infinite
    already at $\lambda = \omega \cdot 2$ (`main.tex`, line 160).
  - `not_countable_bijectiveSums_aleph1_ord`: at $\lambda = \aleph_1$, $T(\mathcal{S})$ can have
    cardinality $\aleph_1$ (uncountable), showing $\lambda < \aleph_1$ is sharp.
  - `omega0_sq_add_omega0_bounds`: concrete intended-domain verification at
    $\lambda = \omega^2 + \omega$.

## Main declarations

* `Papers.arxiv_2201_07345.rangeSums`,
  `Papers.arxiv_2201_07345.countable_rangeSums_omega0`,
  `Papers.arxiv_2201_07345.countable_rangeSums_of_lt_aleph1_ord`: transfinite induction on
  countable ordinals $\lambda < \aleph_1$ grounded in Corollary 2.2.
* `Papers.arxiv_2201_07345.countable_injectiveSums`,
  `Papers.arxiv_2201_07345.card_injectiveSums_le_aleph0`: Theorem 2.3.
* `Papers.arxiv_2201_07345.arbitrarySums_subset_injectiveSums_repeated`,
  `Papers.arxiv_2201_07345.countable_arbitrarySums`,
  `Papers.arxiv_2201_07345.card_arbitrarySums_le_aleph0`: Corollary 2.4.
* `Papers.arxiv_2201_07345.countable_arbitrarySums_of_lt_aleph1_ord`,
  `Papers.arxiv_2201_07345.countable_bijectiveSums_of_lt_aleph1_ord`: countability of
  $T''(\mathcal{S})$ and $T(\mathcal{S})$ for arbitrary $\lambda < \aleph_1$.
* `Papers.arxiv_2201_07345.infinite_bijectiveSums_omega0_mul_two_indicator`,
  `Papers.arxiv_2201_07345.not_countable_bijectiveSums_aleph1_ord`,
  `Papers.arxiv_2201_07345.omega0_sq_add_omega0_bounds`: sharpness and non-vacuity witnesses.

## Source correspondence

* `main.tex` (`arXiv:2201.07345v1`):
  - Section 1, line 160 & Section 2, line 170 (countability of $T(\mathcal{S})$ and
    $T''(\mathcal{S})$ for $\lambda < \aleph_1$, and existence of infinite $T(\mathcal{S})$):
    `countable_bijectiveSums_of_lt_aleph1_ord`, `countable_arbitrarySums_of_lt_aleph1_ord`,
    `infinite_bijectiveSums_omega0_mul_two_indicator`.
  -  (lines 204–209): `countable_injectiveSums`, `card_injectiveSums_le_aleph0`.
  -  (lines 211–216): `arbitrarySums_subset_injectiveSums_repeated`,
    `countable_arbitrarySums`, `card_arbitrarySums_le_aleph0`.

## Formalization Notes

In the proof of Theorem 2.3 (`main.tex`, line 208), the block-union series $\mathcal{U}$ formed
from $T'(\mathcal{S}_i)$ need not satisfy $T'(\mathcal{U}) = T'(\mathcal{S})$ because an injection
$\varphi : \lambda \to \lambda$ need not preserve the blocks $[\lambda_i, \lambda_{i+1})$. Carrying
out the transfinite induction on countable value sets `rangeSums μ C` repairs the block step via
Corollary 2.2 and proves Theorem 2.3 verbatim with no change to its statement or hypotheses; see
`README.md#formalization-notes` and `Papers/arxiv_2201_07345/Errata.lean`.
-/

public noncomputable section

namespace Papers.arxiv_2201_07345

open Function Order Set
open scoped Cardinal Ordinal

universe u

section CardinalPrelims

private lemma card_le_aleph0_of_lt_aleph1_ord {lam : Ordinal.{u}}
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord) :
    lam.card ≤ ℵ₀ := by
  have hlt : lam.card < ℵ₁ := Cardinal.lt_ord.mp hlam
  exact Cardinal.lt_aleph_one_iff.mp hlt

private lemma countable_iio_of_lt_aleph1_ord {lam : Ordinal.{u}}
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord) :
    Countable (Set.Iio lam) := by
  rw [Cardinal.ord_aleph] at hlam
  exact (Cardinal.countable_Iio_of_lt_omega_one hlam).to_subtype

private lemma nonempty_equiv_nat_of_omega0_le_of_lt_aleph1_ord {lam : Ordinal.{u}}
    (hω : ω ≤ lam) (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord) :
    Nonempty (Set.Iio lam ≃ ℕ) := by
  have hcard : lam.card = ℵ₀ := by
    apply le_antisymm (card_le_aleph0_of_lt_aleph1_ord hlam)
    have hle := Ordinal.card_le_card hω
    rwa [Ordinal.card_omega0] at hle
  have hmk : #(ULift.{u} ℕ) = #lam.ToType := by
    rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.mk_toType, hcard]
  obtain ⟨e⟩ := Cardinal.eq.mp hmk
  exact ⟨Ordinal.ToType.mk.toEquiv.trans (e.symm.trans Equiv.ulift)⟩

end CardinalPrelims

section TransfiniteInduction

/-- The set of all $\lambda$-indexed ordinal sums $\sum_{i < \lambda} f(i)$ whose summands lie in
a given set `C : Set Ordinal.{u}`. -/
def rangeSums (lam : Ordinal.{u}) (C : Set Ordinal.{u}) : Set Ordinal.{u} :=
  { x : Ordinal.{u} |
    ∃ f : Set.Iio lam → Ordinal.{u}, (∀ i, f i ∈ C) ∧ x = Ordinal.sumIio lam f }

@[simp]
theorem mem_rangeSums_iff {lam : Ordinal.{u}} {C : Set Ordinal.{u}} {x : Ordinal.{u}} :
    x ∈ rangeSums lam C ↔
      ∃ f : Set.Iio lam → Ordinal.{u}, (∀ i, f i ∈ C) ∧ x = Ordinal.sumIio lam f := by
  rfl

/-- Base $\omega$-step of the transfinite induction, proved directly from **Corollary 2.2**
(`countable_injectiveSums_omega0`) by repeating every element of `C` infinitely often. -/
theorem countable_rangeSums_omega0 {C : Set Ordinal.{u}} (hC : C.Countable) :
    (rangeSums (ω : Ordinal.{u}) C).Countable := by
  by_cases hne : C.Nonempty
  · have _ : Countable C := hC.to_subtype
    have _ : Nonempty C := hne.to_subtype
    obtain ⟨g, hg⟩ := exists_surjective_nat C
    have hpairCard : #(ℕ × ℕ) = #ℕ := by simp
    obtain ⟨ePair⟩ : Nonempty ((ℕ × ℕ) ≃ ℕ) := Cardinal.eq.mp hpairCard
    let eNat := natEquivIioOmega0.{u}
    let Sω : Set.Iio (ω : Ordinal.{u}) → Ordinal.{u} :=
      fun i ↦ (g (ePair.symm (eNat.symm i)).1).1
    refine (countable_injectiveSums_omega0 Sω).mono fun x hx ↦ ?_
    rw [mem_rangeSums_iff] at hx
    rcases hx with ⟨f, hfC, rfl⟩
    let idx : Set.Iio (ω : Ordinal.{u}) → ℕ := fun i ↦ (hg ⟨f i, hfC i⟩).choose
    have hidx : ∀ i, (g (idx i)).1 = f i :=
      fun i ↦ congrArg Subtype.val (hg ⟨f i, hfC i⟩).choose_spec
    let τ : Set.Iio (ω : Ordinal.{u}) → Set.Iio (ω : Ordinal.{u}) :=
      fun i ↦ eNat (ePair (idx i, eNat.symm i))
    have hτ_inj : Function.Injective τ := by
      intro i j hij
      have h1 := ePair.injective (eNat.injective hij)
      exact eNat.symm.injective (congrArg Prod.snd h1)
    rw [mem_injectiveSums_iff]
    refine ⟨τ, hτ_inj, ?_⟩
    refine Ordinal.sumIio_congr_fun fun i ↦ ?_
    dsimp only [Function.comp_apply, Sω, τ]
    rw [eNat.symm_apply_apply, ePair.symm_apply_apply]
    exact (hidx i).symm
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    refine Set.countable_empty.mono fun x hx ↦ ?_
    rw [mem_rangeSums_iff] at hx
    rcases hx with ⟨f, hf, _⟩
    exact False.elim (hf ⟨0, Set.mem_Iio.mpr Ordinal.omega0_pos⟩)

/-- Transfinite induction on countable ordinals: for every $\lambda < \aleph_1$ and every
countable set `C : Set Ordinal.{u}`, `(rangeSums lam C).Countable`. -/
theorem countable_rangeSums_of_lt_aleph1_ord {lam : Ordinal.{u}}
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord) {C : Set Ordinal.{u}}
    (hC : C.Countable) :
    (rangeSums lam C).Countable := by
  induction lam using WellFoundedLT.induction with
  | ind lam ih =>
    by_cases h0 : lam = 0
    · subst h0
      refine (Set.countable_singleton 0).mono fun x hx ↦ ?_
      rw [mem_rangeSums_iff] at hx
      rcases hx with ⟨f, _, rfl⟩
      exact Ordinal.sumIio_zero f
    · by_cases hlim : Order.IsSuccLimit lam
      · have hpos : 0 < lam := pos_iff_ne_zero.mpr h0
        have _ : Countable (Set.Iio lam) := countable_iio_of_lt_aleph1_ord hlam
        have _ : Nonempty (Set.Iio lam) := ⟨⟨0, Set.mem_Iio.mpr hpos⟩⟩
        obtain ⟨s, hs⟩ := exists_surjective_nat (Set.Iio lam)
        let γ : ℕ → Set.Iio lam :=
          Nat.rec ⟨0, Set.mem_Iio.mpr hpos⟩ fun n prev ↦
            ⟨max prev.1 (s n).1,
              Set.mem_Iio.mpr (max_lt (Set.mem_Iio.mp prev.2) (Set.mem_Iio.mp (s n).2))⟩
        have hγ0 : (γ 0).1 = 0 := rfl
        have hγ_mono : ∀ n : ℕ, (γ n).1 ≤ (γ (n + 1)).1 := fun n ↦ le_max_left _ _
        have hcof : ∀ δ < lam, ∃ n : ℕ, δ ≤ (γ n).1 := by
          intro δ hδ
          obtain ⟨n, hn⟩ := hs ⟨δ, Set.mem_Iio.mpr hδ⟩
          refine ⟨n + 1, ?_⟩
          have hsn : (s n).1 = δ := congrArg Subtype.val hn
          exact hsn ▸ le_max_right (γ n).1 (s n).1
        let δ : ℕ → Ordinal.{u} := fun n ↦ (γ (n + 1)).1 - (γ n).1
        have hδ_lt : ∀ n : ℕ, δ n < lam := fun n ↦ by
          have hle : δ n ≤ (γ (n + 1)).1 := by
            have hadd := Ordinal.add_sub_cancel_of_le (hγ_mono n)
            exact le_add_self.trans_eq hadd
          exact lt_of_le_of_lt hle (Set.mem_Iio.mp (γ (n + 1)).2)
        let U : Set Ordinal.{u} := ⋃ n : ℕ, rangeSums (δ n) C
        have hU : U.Countable := Set.countable_iUnion fun n ↦
          ih (δ n) (hδ_lt n) ((hδ_lt n).trans hlam)
        refine (countable_rangeSums_omega0 hU).mono fun x hx ↦ ?_
        rw [mem_rangeSums_iff] at hx ⊢
        rcases hx with ⟨f, hfC, rfl⟩
        let b : ℕ → Ordinal.{u} := fun n ↦
          Ordinal.sumIco (γ n).1 (γ (n + 1)).1 (fun i ↦
            f ⟨i.1, Set.mem_Iio.mpr
              ((Set.mem_Iio.mp i.2).trans (Set.mem_Iio.mp (γ (n + 1)).2))⟩)
        have hb_mem : ∀ n : ℕ, b n ∈ U := fun n ↦ by
          refine Set.mem_iUnion.mpr ⟨n, ?_⟩
          rw [mem_rangeSums_iff]
          refine ⟨fun j ↦ f ⟨(γ n).1 + j.1, Set.mem_Iio.mpr
            ((Ordinal.lt_sub.mp (Set.mem_Iio.mp j.2)).trans
              (Set.mem_Iio.mp (γ (n + 1)).2))⟩, fun j ↦ hfC _, ?_⟩
          exact Ordinal.sumIco_eq_sumIio_sub (γ n).1 (γ (n + 1)).1 _
        have hpart : ∀ N : ℕ,
            Ordinal.iSum (fun k : Fin N ↦ b k.1) =
              Ordinal.sumIio (γ N).1 (fun i ↦
                f ⟨i.1, Set.mem_Iio.mpr
                  ((Set.mem_Iio.mp i.2).trans (Set.mem_Iio.mp (γ N).2))⟩) := by
          intro N
          induction N with
          | zero =>
            rw [PaperLib.Ordinal.iSum_fin_zero]
            symm
            exact (Ordinal.sumIio_congr hγ0 (f₂ := fun _ ↦ 0)
              (fun _ ha _ ↦ False.elim
                ((not_lt.mpr zero_le) (Set.mem_Iio.mp (hγ0 ▸ ha))))).trans
              (Ordinal.sumIio_zero _)
          | succ N ihN =>
            rw [PaperLib.Ordinal.iSum_fin_succ]
            dsimp only [Fin.val_castSucc, Fin.val_last]
            rw [ihN, Ordinal.sumIio_split (hγ_mono N)]
        have hsum_eq : Ordinal.sumIio lam f = Ordinal.iSum b := by
          rw [Ordinal.sumIio_cofinal hlim γ hcof f, PaperLib.Ordinal.iSum_nat_eq_iSup]
          congr 1
          ext N
          exact (hpart N).symm
        let eNat := natEquivIioOmega0.{u}
        refine ⟨fun i ↦ b (eNat.symm i), fun i ↦ hb_mem _, ?_⟩
        rw [hsum_eq, Ordinal.sumIio_omega0]
        refine Ordinal.iSum_congr_fun fun n ↦ congrArg b ?_
        have hn : (⟨(n : Ordinal.{u}), Set.mem_Iio.mpr (Ordinal.natCast_lt_omega0 n)⟩ :
            Set.Iio (ω : Ordinal.{u})) = eNat n := (natEquivIioOmega0_apply n).symm
        rw [hn, eNat.symm_apply_apply]
      · have hnotMin : ¬ IsMin lam := fun hmin ↦ h0 (le_antisymm (hmin zero_le) zero_le)
        have hnotPrelim : ¬ Order.IsSuccPrelimit lam := fun hpre ↦ hlim ⟨hnotMin, hpre⟩
        rw [Order.IsSuccPrelimit] at hnotPrelim
        push Not at hnotPrelim
        obtain ⟨μ, hμ_cov⟩ := hnotPrelim
        have hμ_lt : μ < lam := hμ_cov.lt
        have hlam_eq : lam = μ + 1 :=
          ((hμ_cov.eq_or_eq (lt_add_one μ).le (Order.add_one_le_of_lt hμ_lt)).resolve_left
            (ne_of_gt (lt_add_one μ))).symm
        subst hlam_eq
        have hμ_cnt : (rangeSums μ C).Countable := ih μ hμ_lt (hμ_lt.trans hlam)
        refine ((hμ_cnt.prod hC).image fun p : Ordinal.{u} × Ordinal.{u} ↦ p.1 + p.2).mono
          fun x hx ↦ ?_
        rw [mem_rangeSums_iff] at hx
        rcases hx with ⟨f, hfC, rfl⟩
        rw [Ordinal.sumIio_add_one, Ordinal.lift_id]
        refine ⟨(Ordinal.sumIio μ (fun i ↦ f ⟨i.1, Set.mem_Iio.mpr
            ((Set.mem_Iio.mp i.2).trans (lt_add_one μ))⟩),
          f ⟨μ, Set.mem_Iio.mpr (lt_add_one μ)⟩), ⟨?_, hfC _⟩, rfl⟩
        rw [mem_rangeSums_iff]
        exact ⟨_, fun _ ↦ hfC _, rfl⟩

end TransfiniteInduction

section MainResults

/-- **Theorem 2.3** (, `arXiv:2201.07345v1`): let $\lambda$ be an ordinal number
such that $\omega \le \lambda < \aleph_1$. For any collection $\mathcal{S} = \{\alpha_i\}_{i \in
\lambda}$ of ordinal numbers, $T'(\mathcal{S})$ is at most countable. -/
theorem countable_injectiveSums {lam : Ordinal.{u}} (hω : ω ≤ lam)
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord)
    (S : Set.Iio lam → Ordinal.{u}) :
    (injectiveSums S).Countable := by
  rcases hω.eq_or_lt with rfl | hlt
  · exact countable_injectiveSums_omega0 S
  · have _ : Countable (Set.Iio lam) := countable_iio_of_lt_aleph1_ord hlam
    have hC : (Set.range S).Countable := Set.countable_range S
    have hpos : 0 < lam := Ordinal.omega0_pos.trans hlt
    have _ : Nonempty (Set.Iio lam) := ⟨⟨0, Set.mem_Iio.mpr hpos⟩⟩
    refine (countable_rangeSums_of_lt_aleph1_ord hlam hC).mono fun x hx ↦ ?_
    rw [mem_injectiveSums_iff] at hx
    rcases hx with ⟨φ, _, rfl⟩
    rw [mem_rangeSums_iff]
    exact ⟨S ∘ φ, fun i ↦ ⟨φ i, rfl⟩, rfl⟩

/-- Cardinal formulation of **Theorem 2.3** (, `arXiv:2201.07345v1`): for any
ordinal $\omega \le \lambda < \aleph_1$ and $\mathcal{S} = \{\alpha_i\}_{i \in \lambda}$,
`#(injectiveSums S) ≤ ℵ₀`. -/
theorem card_injectiveSums_le_aleph0 {lam : Ordinal.{u}} (hω : ω ≤ lam)
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord)
    (S : Set.Iio lam → Ordinal.{u}) :
    #(injectiveSums S) ≤ ℵ₀ :=
  Cardinal.mk_le_aleph0_iff.mpr (countable_injectiveSums hω hlam S).to_subtype

/-- Reduction step of **Corollary 2.4** (, `main.tex`, line 215): for any
$\omega \le \lambda < \aleph_1$ and $\mathcal{S} = \{\alpha_i\}_{i \in \lambda}$, there exists a
$\lambda$-series $\mathcal{S}_1$ in which every value of $\mathcal{S}$ occurs infinitely many times
and $T''(\mathcal{S}) \subseteq T'(\mathcal{S}_1)$. -/
theorem arbitrarySums_subset_injectiveSums_repeated {lam : Ordinal.{u}} (hω : ω ≤ lam)
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord)
    (S : Set.Iio lam → Ordinal.{u}) :
    ∃ S₁ : Set.Iio lam → Ordinal.{u},
      (∀ i : Set.Iio lam, { k : Set.Iio lam | S₁ k = S i }.Infinite) ∧
        arbitrarySums S ⊆ injectiveSums S₁ := by
  obtain ⟨eNat⟩ := nonempty_equiv_nat_of_omega0_le_of_lt_aleph1_ord hω hlam
  have hpairCard : #(ℕ × ℕ) = #ℕ := by simp
  obtain ⟨ePair⟩ : Nonempty ((ℕ × ℕ) ≃ ℕ) := Cardinal.eq.mp hpairCard
  let eProd : (Set.Iio lam × ℕ) ≃ Set.Iio lam :=
    (Equiv.prodCongrLeft fun _ ↦ eNat).trans (ePair.trans eNat.symm)
  let S₁ : Set.Iio lam → Ordinal.{u} := fun k ↦ S (eProd.symm k).1
  refine ⟨S₁, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · let ι : ℕ → Set.Iio lam := fun n ↦ eProd (i, n)
    have hι_inj : Function.Injective ι :=
      eProd.injective.comp fun _ _ h ↦ congrArg Prod.snd h
    refine (Set.infinite_range_of_injective hι_inj).mono ?_
    rintro _ ⟨n, rfl⟩
    dsimp only [Set.mem_ofPred_eq, S₁, ι]
    rw [eProd.symm_apply_apply]
  · rw [mem_arbitrarySums_iff] at hx
    rcases hx with ⟨φ, rfl⟩
    let ψ : Set.Iio lam → Set.Iio lam := fun i ↦ eProd (φ i, eNat i)
    have hψ_inj : Function.Injective ψ := by
      intro i j hij
      exact eNat.injective (congrArg Prod.snd (eProd.injective hij))
    rw [mem_injectiveSums_iff]
    refine ⟨ψ, hψ_inj, Ordinal.sumIio_congr_fun fun i ↦ ?_⟩
    dsimp only [Function.comp_apply, S₁, ψ]
    rw [eProd.symm_apply_apply]

/-- **Corollary 2.4** (, `arXiv:2201.07345v1`): let $\lambda$ be an ordinal number
such that $\omega \le \lambda < \aleph_1$. For any collection $\mathcal{S} = \{\alpha_i\}_{i \in
\lambda}$ of ordinal numbers, $T''(\mathcal{S})$ is at most countable. -/
theorem countable_arbitrarySums {lam : Ordinal.{u}} (hω : ω ≤ lam)
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord)
    (S : Set.Iio lam → Ordinal.{u}) :
    (arbitrarySums S).Countable := by
  obtain ⟨S₁, _, hsub⟩ := arbitrarySums_subset_injectiveSums_repeated hω hlam S
  exact (countable_injectiveSums hω hlam S₁).mono hsub

/-- Cardinal formulation of **Corollary 2.4** (, `arXiv:2201.07345v1`): for any
ordinal $\omega \le \lambda < \aleph_1$ and $\mathcal{S} = \{\alpha_i\}_{i \in \lambda}$,
`#(arbitrarySums S) ≤ ℵ₀`. -/
theorem card_arbitrarySums_le_aleph0 {lam : Ordinal.{u}} (hω : ω ≤ lam)
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord)
    (S : Set.Iio lam → Ordinal.{u}) :
    #(arbitrarySums S) ≤ ℵ₀ :=
  Cardinal.mk_le_aleph0_iff.mpr (countable_arbitrarySums hω hlam S).to_subtype

/-- General countable-ordinal bound (`main.tex`, line 170): for every ordinal $\lambda < \aleph_1$
(finite or countably infinite) and every $\mathcal{S} = \{\alpha_i\}_{i \in \lambda}$,
$T''(\mathcal{S})$ is at most countable. -/
theorem countable_arbitrarySums_of_lt_aleph1_ord {lam : Ordinal.{u}}
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord)
    (S : Set.Iio lam → Ordinal.{u}) :
    (arbitrarySums S).Countable := by
  have _ : Countable (Set.Iio lam) := countable_iio_of_lt_aleph1_ord hlam
  refine (countable_rangeSums_of_lt_aleph1_ord hlam (Set.countable_range S)).mono fun x hx ↦ ?_
  rw [mem_arbitrarySums_iff] at hx
  rcases hx with ⟨φ, rfl⟩
  rw [mem_rangeSums_iff]
  exact ⟨S ∘ φ, fun i ↦ ⟨φ i, rfl⟩, rfl⟩

/-- Sierpiński's stated theorem for all countable ordinals (`main.tex`, lines 160 and 170): for
every ordinal $\lambda < \aleph_1$ and every $\mathcal{S} = \{\alpha_i\}_{i \in \lambda}$,
$T(\mathcal{S})$ is at most countable. -/
theorem countable_bijectiveSums_of_lt_aleph1_ord {lam : Ordinal.{u}}
    (hlam : lam < (Cardinal.aleph 1 : Cardinal.{u}).ord)
    (S : Set.Iio lam → Ordinal.{u}) :
    (bijectiveSums S).Countable :=
  (countable_arbitrarySums_of_lt_aleph1_ord hlam S).mono
    ((bijectiveSums_subset_injectiveSums S).trans (injectiveSums_subset_arbitrarySums S))

end MainResults

section SharpnessAndNonVacuity

/-- Explicit witness for Section 1 (`main.tex`, line 160): on $\lambda = \omega \cdot 2 < \aleph_1$,
the indicator series $\alpha_n = 1$ ($n < \omega$), $\alpha_{\omega + n} = 0$ ($n < \omega$) has a
countably infinite set $T(\mathcal{S})$ of bijective rearrangement sums (containing $\omega + m$
for every $m \in \mathbb{N}$). -/
theorem infinite_bijectiveSums_omega0_mul_two_indicator :
    let S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u} :=
      fun i ↦ if i.1 < ω then 1 else 0
    (bijectiveSums S).Infinite := by
  intro S
  let eTwo := natSumNatEquivIioOmega0MulTwo.{u}
  have hinj : Function.Injective (fun m : ℕ ↦ (ω : Ordinal.{u}) + m) :=
    fun m₁ m₂ h ↦ Nat.cast_inj.mp ((add_left_cancel_iff).mp h)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  let g₀ : (ℕ ⊕ ℕ) ≃ (ℕ ⊕ ℕ) :=
    { toFun := fun s ↦ match s with
        | Sum.inl n => Sum.inl (m + n)
        | Sum.inr k => if k < m then Sum.inl k else Sum.inr (k - m)
      invFun := fun t ↦ match t with
        | Sum.inl j => if j < m then Sum.inr j else Sum.inl (j - m)
        | Sum.inr r => Sum.inr (m + r)
      left_inv := fun s ↦ by
        cases s with
        | inl n =>
          have hnot : ¬ m + n < m := by omega
          simp [hnot]
        | inr k =>
          by_cases hk : k < m
          · simp [hk]
          · simp only [hk, ↓reduceIte]
            congr 1; omega
      right_inv := fun t ↦ by
        cases t with
        | inl j =>
          by_cases hj : j < m
          · simp [hj]
          · simp only [hj, ↓reduceIte]
            congr 1; omega
        | inr r =>
          have hnot : ¬ m + r < m := by omega
          simp [hnot] }
  let φ : Set.Iio (ω * 2 : Ordinal.{u}) ≃ Set.Iio (ω * 2 : Ordinal.{u}) :=
    eTwo.symm.trans (g₀.trans eTwo)
  rw [mem_bijectiveSums_iff]
  refine ⟨φ, φ.bijective, ?_⟩
  rw [Ordinal.sumIio_omega0_mul_two]
  have hfirst : (Ordinal.iSum fun n : ℕ ↦
      (S ∘ φ) ⟨n, Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 n).trans_le
        (Ordinal.mul_two ω ▸ le_self_add))⟩) = ω := by
    have h1 : (fun n : ℕ ↦
        (S ∘ φ) ⟨n, Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 n).trans_le
          (Ordinal.mul_two ω ▸ le_self_add))⟩) = fun _ : ℕ ↦ (1 : Ordinal.{u}) := by
      ext n
      have hinl : eTwo.symm ⟨n, Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 n).trans_le
          (Ordinal.mul_two ω ▸ le_self_add))⟩ = Sum.inl n := by
        rw [← natSumNatEquivIioOmega0MulTwo_inl n, eTwo.symm_apply_apply]
      dsimp only [Function.comp_apply, φ, Equiv.trans_apply]
      rw [hinl]
      have hlt : (m : Ordinal.{u}) + n < ω := by
        rw [← Nat.cast_add]
        exact Ordinal.natCast_lt_omega0 (m + n)
      simp [g₀, eTwo, S, hlt]
    rw [h1, Ordinal.iSum_const, Ordinal.lift_uzero, one_mul, Ordinal.type_nat_lt,
      Ordinal.lift_omega0]
  have hsecond : (Ordinal.iSum fun n : ℕ ↦
      (S ∘ φ) ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩) = (m : Ordinal.{u}) := by
    rw [PaperLib.Ordinal.iSum_nat_split _ m]
    have hhead : (Ordinal.iSum fun k : Fin m ↦
        (S ∘ φ) ⟨ω + k.1, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two k.1)⟩) =
        (m : Ordinal.{u}) := by
      have h1 : (fun k : Fin m ↦
          (S ∘ φ) ⟨ω + k.1, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two k.1)⟩) =
          fun _ : Fin m ↦ (1 : Ordinal.{u}) := by
        ext k
        have hinr : eTwo.symm ⟨ω + k.1, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two k.1)⟩ =
            Sum.inr k.1 := by
          rw [← natSumNatEquivIioOmega0MulTwo_inr k.1, eTwo.symm_apply_apply]
        dsimp only [Function.comp_apply, φ, Equiv.trans_apply]
        rw [hinr]
        dsimp only [g₀, Equiv.coe_fn_mk]
        simp [k.isLt, S, eTwo, Ordinal.natCast_lt_omega0 k.1]
      rw [h1, Ordinal.iSum_const, Ordinal.lift_uzero, one_mul, Ordinal.type_fin,
        Ordinal.lift_natCast]
    have htail : (Ordinal.iSum fun n : ℕ ↦
        (S ∘ φ) ⟨ω + ((m + n : ℕ) : Ordinal.{u}),
          Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two (m + n))⟩) = 0 := by
      rw [Ordinal.iSum_eq_zero_iff]
      intro n
      have hinr : eTwo.symm ⟨ω + ((m + n : ℕ) : Ordinal.{u}),
          Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two (m + n))⟩ = Sum.inr (m + n) := by
        rw [← natSumNatEquivIioOmega0MulTwo_inr (m + n), eTwo.symm_apply_apply]
      have hnot : ¬ m + n < m := by omega
      have hnotω : ¬ (ω : Ordinal.{u}) + n < ω := not_lt.mpr le_self_add
      dsimp only [Function.comp_apply, φ, Equiv.trans_apply]
      rw [hinr]
      dsimp only [g₀, Equiv.coe_fn_mk]
      simp [hnot, S, eTwo, hnotω]
    rw [hhead, htail, add_zero]
  rw [hfirst, hsecond]

/-- Sharpness of $\lambda < \aleph_1$ in Theorem 2.3 and Corollary 2.4: at
$\lambda = \aleph_1 = (\mathrm{aleph}\,1).\mathrm{ord}$, the series $\alpha_n = 1$ ($n < \omega$),
$\alpha_i = 0$ ($\omega \le i < \omega_1$) achieves every countably infinite ordinal
$\gamma \in [\omega, \omega_1)$ in $T(\mathcal{S})$, so $T(\mathcal{S})$ is uncountable. -/
theorem not_countable_bijectiveSums_aleph1_ord :
    let o1 : Ordinal.{u} := (Cardinal.aleph 1 : Cardinal.{u}).ord
    let S : Set.Iio o1 → Ordinal.{u} := fun i ↦ if i.1 < ω then 1 else 0
    ¬ (bijectiveSums S).Countable := by
  intro o1 S hcnt
  have hω_lt_o1 : (ω : Ordinal.{u}) < o1 := by
    rw [Cardinal.lt_ord, Ordinal.card_omega0]
    exact Cardinal.aleph0_lt_aleph_one
  let L : Set Ordinal.{u} := Set.Ico ω o1
  have hL_sub : L ⊆ bijectiveSums S := by
    rintro γ ⟨hωγ, hγo1⟩
    let Aγ : Set (Set.Iio o1) := { i : Set.Iio o1 | i.1 < γ }
    let Bγ : Set (Set.Iio o1) := { i : Set.Iio o1 | γ ≤ i.1 }
    let Aω : Set (Set.Iio o1) := { i : Set.Iio o1 | i.1 < ω }
    let Bω : Set (Set.Iio o1) := { i : Set.Iio o1 | ω ≤ i.1 }
    have eAγ : Aγ ≃ Set.Iio γ :=
      { toFun := fun x ↦ ⟨x.1.1, Set.mem_Iio.mpr x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp y.2).trans hγo1)⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have eAω : Aω ≃ Set.Iio (ω : Ordinal.{u}) :=
      { toFun := fun x ↦ ⟨x.1.1, Set.mem_Iio.mpr x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp y.2).trans hω_lt_o1)⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    obtain ⟨eγNat⟩ := nonempty_equiv_nat_of_omega0_le_of_lt_aleph1_ord hωγ hγo1
    let eA : Aγ ≃ Aω :=
      eAγ.trans (eγNat.trans (natEquivIioOmega0.{u}.trans eAω.symm))
    have hsub_o1 : ∀ δ < o1, o1 - δ = o1 := by
      intro δ hδ
      apply Ordinal.sub_eq_of_add_eq
      have hP : Ordinal.IsPrincipal (· + ·) o1 :=
        Ordinal.isPrincipal_add_ord Cardinal.aleph0_lt_aleph_one.le
      exact hP.add_eq_right hδ
    have eB : ∀ δ (_ : δ < o1), { i : Set.Iio o1 | δ ≤ i.1 } ≃ Set.Iio (o1 - δ) :=
      fun δ _ ↦
        { toFun := fun x ↦ ⟨x.1.1 - δ, Set.mem_Iio.mpr (by
            rw [Ordinal.lt_sub, Ordinal.add_sub_cancel_of_le x.2]
            exact Set.mem_Iio.mp x.1.2)⟩
          invFun := fun y ↦ ⟨⟨δ + y.1, Set.mem_Iio.mpr (Ordinal.lt_sub.mp (Set.mem_Iio.mp y.2))⟩,
            show δ ≤ δ + y.1 from le_self_add⟩
          left_inv := fun x ↦ Subtype.ext <| Subtype.ext (Ordinal.add_sub_cancel_of_le x.2)
          right_inv := fun y ↦ Subtype.ext (Ordinal.add_sub_cancel δ y.1) }
    have heq_sub : o1 - γ = o1 - ω := (hsub_o1 γ hγo1).trans (hsub_o1 ω hω_lt_o1).symm
    have eMid : Set.Iio (o1 - γ) ≃ Set.Iio (o1 - ω) :=
      { toFun := fun x ↦ ⟨x.1, heq_sub ▸ x.2⟩
        invFun := fun y ↦ ⟨y.1, heq_sub.symm ▸ y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eBc : Bγ ≃ Bω := (eB γ hγo1).trans (eMid.trans (eB ω hω_lt_o1).symm)
    let φ : Set.Iio o1 → Set.Iio o1 := fun i ↦
      if hi : i.1 < γ then (eA ⟨i, hi⟩).1 else (eBc ⟨i, not_lt.mp hi⟩).1
    have hφ_bij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        dsimp only [φ] at hij
        split_ifs at hij with hi hj hj
        · exact congrArg Subtype.val (eA.injective (Subtype.ext hij))
        · exfalso
          have hlt : (eBc ⟨j, not_lt.mp hj⟩).1.1 < ω :=
            hij ▸ (show (eA ⟨i, hi⟩).1.1 < ω from (eA ⟨i, hi⟩).2)
          exact (not_lt_of_ge (show ω ≤ (eBc ⟨j, not_lt.mp hj⟩).1.1 from
            (eBc ⟨j, not_lt.mp hj⟩).2)) hlt
        · exfalso
          have hlt : (eBc ⟨i, not_lt.mp hi⟩).1.1 < ω :=
            hij.symm ▸ (show (eA ⟨j, hj⟩).1.1 < ω from (eA ⟨j, hj⟩).2)
          exact (not_lt_of_ge (show ω ≤ (eBc ⟨i, not_lt.mp hi⟩).1.1 from
            (eBc ⟨i, not_lt.mp hi⟩).2)) hlt
        · exact congrArg Subtype.val (eBc.injective (Subtype.ext hij))
      · intro y
        by_cases hy : y.1 < ω
        · let x := eA.symm ⟨y, hy⟩
          have hxlt : x.1.1 < γ := x.2
          refine ⟨x.1, ?_⟩
          simp [φ, hxlt, x]
        · let x := eBc.symm ⟨y, not_lt.mp hy⟩
          have hnot : ¬ x.1.1 < γ := not_lt.mpr x.2
          refine ⟨x.1, ?_⟩
          simp [φ, hnot, x]
    rw [mem_bijectiveSums_iff]
    refine ⟨φ, hφ_bij, ?_⟩
    rw [Ordinal.sumIio_split hγo1.le (S ∘ φ)]
    have hhead : Ordinal.sumIio γ
        (fun i ↦ (S ∘ φ) ⟨i.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.2).trans_le hγo1.le)⟩) = γ := by
      have h1 : (fun i : Set.Iio γ ↦
          (S ∘ φ) ⟨i.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.2).trans_le hγo1.le)⟩) =
          fun _ ↦ (1 : Ordinal.{u}) := by
        ext i
        have hi : i.1 < γ := Set.mem_Iio.mp i.2
        have hltω : (eA ⟨⟨i.1, Set.mem_Iio.mpr (hi.trans_le hγo1.le)⟩, hi⟩).1.1 < ω :=
          (eA ⟨⟨i.1, Set.mem_Iio.mpr (hi.trans_le hγo1.le)⟩, hi⟩).2
        simp [Function.comp_apply, φ, hi, S, hltω]
      rw [h1, Ordinal.sumIio_def, Ordinal.iSum_const, Ordinal.lift_id, one_mul,
        Ordinal.type_toType, Ordinal.lift_id]
    have htail : Ordinal.sumIco γ o1 (S ∘ φ) = 0 := by
      rw [Ordinal.sumIco_def, Ordinal.iSum_eq_zero_iff]
      intro j
      have hnot : ¬ j.1.toOrd.1 < γ := not_lt.mpr j.2
      have hgeω : ω ≤ (eBc ⟨j.1.toOrd, j.2⟩).1.1 := (eBc ⟨j.1.toOrd, j.2⟩).2
      have hnotω : ¬ (eBc ⟨j.1.toOrd, j.2⟩).1.1 < ω := not_lt.mpr hgeω
      simp [Function.comp_apply, φ, hnot, S, hnotω]
    rw [hhead, htail, add_zero]
  have hL_cnt : L.Countable := hcnt.mono hL_sub
  have hIio_sub : Set.Iio o1 ⊆ Set.Iio (ω : Ordinal.{u}) ∪ L := fun x hx ↦ by
    by_cases hxω : x < ω
    · exact Or.inl hxω
    · exact Or.inr ⟨not_lt.mp hxω, hx⟩
  have _ : Countable (Set.Iio (ω : Ordinal.{u})) :=
    Countable.of_equiv ℕ natEquivIioOmega0.{u}
  have hIio_cnt : (Set.Iio o1).Countable :=
    ((Set.to_countable (Set.Iio (ω : Ordinal.{u}))).union hL_cnt).mono hIio_sub
  have _ : Countable (Set.Iio o1) := hIio_cnt.to_subtype
  have _ : Countable o1.ToType := Countable.of_equiv (Set.Iio o1) Ordinal.ToType.mk.toEquiv
  have hmk_le : #o1.ToType ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hmk_le
  exact (not_le_of_gt Cardinal.aleph0_lt_aleph_one) hmk_le

/-- Joint intended-domain satisfiability check for Theorem 2.3 and Corollary 2.4 on the
nontrivial countable limit ordinal $\lambda = \omega^2 + \omega$: both $\omega \le \lambda$ and
$\lambda < \aleph_1$ hold simultaneously, and $T''(\mathcal{S})$ is countable for every
$\mathcal{S}$ on $\omega^2 + \omega$. -/
theorem omega0_sq_add_omega0_bounds
    (S : Set.Iio ((ω : Ordinal.{u}) ^ 2 + ω) → Ordinal.{u}) :
    ω ≤ (ω : Ordinal.{u}) ^ 2 + ω ∧
      (ω : Ordinal.{u}) ^ 2 + ω < (Cardinal.aleph 1 : Cardinal.{u}).ord ∧
      (arbitrarySums S).Countable := by
  have hω : ω ≤ (ω : Ordinal.{u}) ^ 2 + ω := le_add_self
  have hlt : (ω : Ordinal.{u}) ^ 2 + ω < (Cardinal.aleph 1 : Cardinal.{u}).ord := by
    rw [Cardinal.lt_ord, Cardinal.lt_aleph_one_iff]
    rw [Ordinal.card_add, Ordinal.card_omega0]
    have hsq : ((ω : Ordinal.{u}) ^ 2).card = ℵ₀ := by
      have hmul : (ω : Ordinal.{u}) ^ 2 = ω * ω := sq ω
      rw [hmul, Ordinal.card_mul, Ordinal.card_omega0, Cardinal.mul_eq_self le_rfl]
    rw [hsq, Cardinal.add_eq_self le_rfl]
  exact ⟨hω, hlt, countable_arbitrarySums hω hlt S⟩

end SharpnessAndNonVacuity

end Papers.arxiv_2201_07345
