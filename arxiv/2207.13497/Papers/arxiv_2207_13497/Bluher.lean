module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Göloğlu, Lukas Kölsch, "Counting the
   number of non-isotopic Taniguchi semifields", arXiv:2207.13497,
   https://arxiv.org/abs/2207.13497. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_13497.AdditiveHilbert90

/-!
# Bluher's Projective Polynomial Root Count (`Theorem bluher`)

Formalization of `Theorem \label{bluher}` (citing Bluher, *On $x^{q+1} + ax + b$*, Finite Fields
Appl. 10 (2004), Theorem 5.6) from Section 5 of Faruk Göloğlu and Lukas
Kölsch, *Counting the number of non-isotopic Taniguchi semifields* (`arXiv:2207.13497`):

For $q = p^k$, $d = \gcd(k, m)$, and $l = m / d$, the number $N(p, m)$ of $b \in \mathbb{F}_{p^m}$
for which $x^{q+1} + x + b$ has no root in $\mathbb{F}_{p^m}$ is
- $\frac{p^{m+d} - p^d}{2(p^d + 1)}$ if $l$ is even,
- $\frac{p^{m+d} - 1}{2(p^d + 1)}$ if $p$ and $l$ are odd,
- $\frac{p^{m+d} + p^d}{2(p^d + 1)}$ if $p = 2$ and $l$ is odd.

## Main declarations

- `frobAddLin_ker_and_pairs`: kernel size of $u \mapsto u^{p^k} + u$ and off-diagonal collision
  count.
- `bluher_projPoly_no_root_card`: exact formula for $N(p, m)$ (`Theorem bluher`).

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Theorem `\label{bluher}`: `bluher_projPoly_no_root_card`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

section BluherTheorem

/-- Characterization of `ker (x ↦ x ^ (p ^ k) + x)` and number of pairs `(u, w) ∈ F × Fˣ` with
`u ^ (p ^ k) + u = -(w ^ (p ^ k) + 1)`. -/
theorem frobAddLin_ker_and_pairs {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m)
    (hm : 0 < m) (k : ℕ) (hk : 0 < k) :
    let d := Nat.gcd k m
    let l := m / d
    Nat.card ↥(LinearMap.ker (frobAddLin p k F)) = (if Even l ∨ p = 2 then p ^ d else 1) ∧
    (Finset.univ.filter (fun uw : F × Fˣ ↦
      frobAddLin p k F uw.1 = -((uw.2 : F) ^ (p ^ k) + 1))).card =
      if Even l then p ^ m - p ^ d
      else if p = 2 then p ^ m
      else p ^ m - 1 := by
  classical
  intro d l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk
  have hl_pos : 0 < l := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right k m)) hd_pos
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_right k m)
  have hdl : d * l = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
  have hq_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : Nat.Prime p).pos
  have hd_ge1 : 1 ≤ p ^ d := Nat.one_le_pow d p (Fact.out : Nat.Prime p).pos
  have hpm_gt1 : 1 < p ^ m := Nat.one_lt_pow hm.ne' (Fact.out : Nat.Prime p).one_lt
  by_cases hp2 : p = 2
  · subst hp2
    have hadd_eq_sub : frobAddLin 2 k F = frobSubLin 2 k F := by
      ext x
      simp only [frobAddLin_apply, frobSubLin_apply]
      rw [sub_eq_add_neg, CharTwo.neg_eq]
    have hker : Nat.card ↥(LinearMap.ker (frobAddLin 2 k F)) = 2 ^ d := by
      rw [hadd_eq_sub]; exact card_ker_frobSubLin F hcard k
    refine ⟨by rw [hker]; simp, ?_⟩
    have hrng_eq : LinearMap.range (frobAddLin 2 k F) = LinearMap.ker (relTraceLin 2 d l F) := by
      rw [hadd_eq_sub]; exact range_frobSubLin_eq_ker_relTraceLin F hcard hm k hk
    have htr_1 : relTraceLin 2 d l F 1 = (l : F) := by
      simp [relTraceLin_apply]
    have htr_w : ∀ w : F,
        relTraceLin 2 d l F (-(w ^ (2 ^ k) + 1)) = relTraceLin 2 d l F w + (l : F) := by
      intro w
      rw [CharTwo.neg_eq, map_add, htr_1]
      have hwk : relTraceLin 2 d l F (w ^ (2 ^ k)) = relTraceLin 2 d l F w := by
        have hsub : w ^ (2 ^ k) - w ∈ LinearMap.range (frobSubLin 2 k F) := ⟨w, rfl⟩
        rw [range_frobSubLin_eq_ker_relTraceLin F hcard hm k hk, LinearMap.mem_ker, map_sub,
          sub_eq_zero] at hsub
        exact hsub
      rw [hwk]
    by_cases hl_even : Even l
    · simp only [hl_even, ↓reduceIte]
      have hl_zero : (l : F) = 0 := by
        rcases hl_even with ⟨r, hr⟩
        rw [hr, Nat.cast_add, CharTwo.add_self_eq_zero]
      have hcond : ∀ w : Fˣ, (-((w : F) ^ (2 ^ k) + 1) ∈ LinearMap.range (frobAddLin 2 k F)) ↔
          (w : F) ∈ LinearMap.ker (relTraceLin 2 d l F) := by
        intro w
        rw [hrng_eq, LinearMap.mem_ker, LinearMap.mem_ker, htr_w, hl_zero, add_zero]
      let Wset : Finset Fˣ :=
        Finset.univ.filter (fun w : Fˣ ↦ (w : F) ∈ LinearMap.ker (relTraceLin 2 d l F))
      have hW_card : Wset.card = 2 ^ (m - d) - 1 := by
        have hker_card : (Finset.univ.filter (fun x : F ↦
            x ∈ LinearMap.ker (relTraceLin 2 d l F))).card = 2 ^ (m - d) := by
          have hc := card_fiber_relTraceLin F hcard hm k hk 0 (zero_mem _)
          simpa [LinearMap.mem_ker] using hc
        have h0_mem : (0 : F) ∈ Finset.univ.filter (fun x : F ↦
            x ∈ LinearMap.ker (relTraceLin 2 d l F)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_mem _⟩
        have hbij : Wset.card + 1 = (Finset.univ.filter (fun x : F ↦
            x ∈ LinearMap.ker (relTraceLin 2 d l F))).card := by
          rw [← Finset.card_erase_add_one h0_mem]
          congr 1
          refine Finset.card_bij (fun w _ ↦ (w : F))
            (fun w hw ↦ Finset.mem_erase.mpr
              ⟨w.ne_zero, by simpa using (Finset.mem_filter.mp hw).2⟩)
            (fun w₁ _ w₂ _ h ↦ Units.ext h)
            (fun x hx ↦ ?_)
          rcases Finset.mem_erase.mp hx with ⟨hx0, hxf⟩
          exact ⟨Units.mk0 x hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxf⟩,
            rfl⟩
        omega
      have hpair_card : (Finset.univ.filter (fun uw : F × Fˣ ↦
          frobAddLin 2 k F uw.1 = -((uw.2 : F) ^ (2 ^ k) + 1))).card =
          Wset.card * 2 ^ d := by
        have hfib : ∀ w ∈ Wset, (Finset.univ.filter (fun u : F ↦
            frobAddLin 2 k F u = -((w : F) ^ (2 ^ k) + 1))).card = 2 ^ d := by
          intro w hw
          have hrng : -((w : F) ^ (2 ^ k) + 1) ∈ LinearMap.range (frobAddLin 2 k F) :=
            (hcond w).mpr (Finset.mem_filter.mp hw).2
          rcases hrng with ⟨u₀, hu₀⟩
          let eqv : ↥(LinearMap.ker (frobAddLin 2 k F)) ≃
              {u : F // frobAddLin 2 k F u = -((w : F) ^ (2 ^ k) + 1)} :=
            { toFun := fun z ↦ ⟨u₀ + z.1, by rw [map_add, LinearMap.mem_ker.mp z.2, add_zero, hu₀]⟩
              invFun := fun u ↦ ⟨u.1 - u₀, by rw [LinearMap.mem_ker, map_sub, u.2, hu₀, sub_self]⟩
              left_inv := fun z ↦ Subtype.ext (add_sub_cancel_left u₀ z.1)
              right_inv := fun u ↦ Subtype.ext (add_sub_cancel u₀ u.1) }
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr eqv, hker]
        have hsum : (Finset.univ.filter (fun uw : F × Fˣ ↦
              frobAddLin 2 k F uw.1 = -((uw.2 : F) ^ (2 ^ k) + 1))) =
              Wset.biUnion (fun w ↦ (Finset.univ.filter (fun u : F ↦
                frobAddLin 2 k F u = -((w : F) ^ (2 ^ k) + 1))).image (fun u ↦ (u, w))) := by
          ext ⟨u, w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image]
          constructor
          · intro hu
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond w).mp ⟨u, hu⟩⟩,
              u, hu, rfl⟩
          · rintro ⟨w', _, u', hu', heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact hu'
        rw [hsum, Finset.card_biUnion]
        · simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
        · intro w₁ _ w₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          rintro ⟨u, w⟩ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
          exact hne ((Prod.mk.inj heq1).2.trans (Prod.mk.inj heq2).2.symm)
      rw [hpair_card, hW_card, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hd_le_m]
    · simp only [hl_even, ↓reduceIte]
      have hl_odd : Odd l := Nat.not_even_iff_odd.mp hl_even
      have hl_one : (l : F) = 1 := by
        rcases hl_odd with ⟨r, hr⟩
        rw [hr]
        push_cast
        simp [CharTwo.two_eq_zero]
      have h1_ker : (1 : F) ∈ LinearMap.ker (frobSubLin 2 d F) := by
        simp [one_pow]
      have hfib1 := card_fiber_relTraceLin F hcard hm k hk 1 h1_ker
      have hcond : ∀ w : Fˣ, (-((w : F) ^ (2 ^ k) + 1) ∈ LinearMap.range (frobAddLin 2 k F)) ↔
          relTraceLin 2 d l F (w : F) = 1 := by
        intro w
        rw [hrng_eq, LinearMap.mem_ker, htr_w, hl_one]
        exact CharTwo.add_eq_zero
      let Wset : Finset Fˣ :=
        Finset.univ.filter (fun w : Fˣ ↦ relTraceLin 2 d l F (w : F) = 1)
      have hW_card : Wset.card = 2 ^ (m - d) := by
        rw [← hfib1]
        refine Finset.card_bij (fun w _ ↦ (w : F))
          (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
          (fun w₁ _ w₂ _ h ↦ Units.ext h)
          (fun x hx ↦ ?_)
        have htr_x : relTraceLin 2 d l F x = 1 := (Finset.mem_filter.mp hx).2
        have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at htr_x
        exact ⟨Units.mk0 x hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr_x⟩, rfl⟩
      have hpair_card : (Finset.univ.filter (fun uw : F × Fˣ ↦
          frobAddLin 2 k F uw.1 = -((uw.2 : F) ^ (2 ^ k) + 1))).card =
          Wset.card * 2 ^ d := by
        have hfib : ∀ w ∈ Wset, (Finset.univ.filter (fun u : F ↦
            frobAddLin 2 k F u = -((w : F) ^ (2 ^ k) + 1))).card = 2 ^ d := by
          intro w hw
          have hrng : -((w : F) ^ (2 ^ k) + 1) ∈ LinearMap.range (frobAddLin 2 k F) :=
            (hcond w).mpr (Finset.mem_filter.mp hw).2
          rcases hrng with ⟨u₀, hu₀⟩
          let eqv : ↥(LinearMap.ker (frobAddLin 2 k F)) ≃
              {u : F // frobAddLin 2 k F u = -((w : F) ^ (2 ^ k) + 1)} :=
            { toFun := fun z ↦ ⟨u₀ + z.1, by rw [map_add, LinearMap.mem_ker.mp z.2, add_zero, hu₀]⟩
              invFun := fun u ↦ ⟨u.1 - u₀, by rw [LinearMap.mem_ker, map_sub, u.2, hu₀, sub_self]⟩
              left_inv := fun z ↦ Subtype.ext (add_sub_cancel_left u₀ z.1)
              right_inv := fun u ↦ Subtype.ext (add_sub_cancel u₀ u.1) }
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr eqv, hker]
        have hsum : (Finset.univ.filter (fun uw : F × Fˣ ↦
            frobAddLin 2 k F uw.1 = -((uw.2 : F) ^ (2 ^ k) + 1))) =
            Wset.biUnion (fun w ↦ (Finset.univ.filter (fun u : F ↦
              frobAddLin 2 k F u = -((w : F) ^ (2 ^ k) + 1))).image (fun u ↦ (u, w))) := by
          ext ⟨u, w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image]
          constructor
          · intro hu
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond w).mp ⟨u, hu⟩⟩,
              u, hu, rfl⟩
          · rintro ⟨w', _, u', hu', heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact hu'
        rw [hsum, Finset.card_biUnion]
        · simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
        · intro w₁ _ w₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          rintro ⟨u, w⟩ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
          exact hne ((Prod.mk.inj heq1).2.trans (Prod.mk.inj heq2).2.symm)
      rw [hpair_card, hW_card, ← pow_add, Nat.sub_add_cancel hd_le_m]
  · -- Odd prime `p`:
    have hp_odd : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
    have hneg1_ne1 : (-1 : F) ≠ 1 := by
      intro h
      have h2 : ((2 : ℕ) : F) = 0 := by
        calc
          ((2 : ℕ) : F) = (1 : F) + 1 := by norm_num
          _ = (-1 : F) + 1 := by rw [h]
          _ = 0 := neg_add_cancel 1
      have hchar := (CharP.cast_eq_zero_iff F p 2).mp h2
      have hp_le2 := Nat.le_of_dvd (by decide) hchar
      have hp_gt2 : 2 < p := (Fact.out : Nat.Prime p).two_le.lt_of_ne' hp2
      omega
    have hgeom : p ^ m - 1 = (p ^ d - 1) * ∑ j ∈ Finset.range l, p ^ (d * j) := by
      have h1 : ∀ r : ℕ, (p ^ d - 1) * ∑ j ∈ Finset.range r, p ^ (d * j) = p ^ (d * r) - 1 := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, pow_add]
          have hle1 : 1 ≤ p ^ (d * r) := Nat.one_le_pow _ p (Fact.out : Nat.Prime p).pos
          have hle2 : 1 ≤ p ^ (d * r) * p ^ d := Nat.mul_pos hle1 hd_ge1
          zify [hd_ge1, hle1, hle2]
          ring
      rw [h1 l, hdl]
    let S_geom := ∑ j ∈ Finset.range l, p ^ (d * j)
    have hS_parity : Even S_geom ↔ Even l := by
      have hpar : ∀ r : ℕ, (Even (∑ j ∈ Finset.range r, p ^ (d * j)) ↔ Even r) := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, Nat.even_add, Nat.even_add_one]
          have hodd_term : ¬ Even (p ^ (d * r)) :=
            Nat.not_even_iff_odd.mpr (hp_odd.pow)
          tauto
      exact hpar l
    by_cases hl_even : Even l
    · simp only [hl_even, true_or, ↓reduceIte, hp2]
      obtain ⟨r, hr⟩ := hS_parity.mpr hl_even
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hord : orderOf g = p ^ m - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, hcard]
      let η : Fˣ := g ^ r
      have hη_d : (η : F) ^ (p ^ d - 1) = -1 := by
        have hord_half : (g ^ ((p ^ m - 1) / 2) : Fˣ) ^ 2 = 1 := by
          rw [← pow_mul]
          have hev : Even (p ^ m - 1) := by
            rw [hgeom]; exact Even.mul_left ⟨r, hr⟩ _
          rw [Nat.div_mul_cancel (even_iff_two_dvd.mp hev), ← hord, pow_orderOf_eq_one]
        have hne1 : (g ^ ((p ^ m - 1) / 2) : Fˣ) ≠ 1 := by
          intro h1
          have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
          rw [hord] at hdvd
          have hpm2 : 2 ≤ p ^ m - 1 := by
            obtain ⟨u, hu⟩ := hp_odd.pow
            rw [hu] at hpm_gt1 ⊢
            omega
          have hhalf_pos : 0 < (p ^ m - 1) / 2 := by omega
          have hle := Nat.le_of_dvd hhalf_pos hdvd
          omega
        have hsq : ((g ^ ((p ^ m - 1) / 2) : Fˣ) : F) ^ 2 = 1 := congrArg Units.val hord_half
        have hfac : (((g ^ ((p ^ m - 1) / 2) : Fˣ) : F) - 1) *
            (((g ^ ((p ^ m - 1) / 2) : Fˣ) : F) + 1) = 0 := by linear_combination hsq
        have hneg1 : ((g ^ ((p ^ m - 1) / 2) : Fˣ) : F) = -1 := by
          rcases mul_eq_zero.mp hfac with hs | ha
          · exact absurd (Units.ext (sub_eq_zero.mp hs)) hne1
          · exact eq_neg_of_add_eq_zero_left ha
        have hexp : (p ^ m - 1) / 2 = r * (p ^ d - 1) := by
          have hsum_eq : ∑ j ∈ Finset.range l, p ^ (d * j) = r + r := hr
          have h1 : p ^ m - 1 = 2 * (r * (p ^ d - 1)) := by
            rw [hgeom, hsum_eq]; ring
          omega
        dsimp [η]
        rw [← pow_mul, ← hexp, ← Units.val_pow_eq_pow_val, hneg1]
      obtain ⟨kd, hkd⟩ := Nat.gcd_dvd_left k m
      have hkd_odd : Odd kd := by
        by_contra hnot
        rcases Nat.even_or_odd kd with ⟨s, hs⟩ | hodd
        · obtain ⟨t, ht⟩ := hl_even
          have h2d : 2 * d ∣ k := ⟨s, by rw [hkd, hs]; ring⟩
          have h2d' : 2 * d ∣ m := ⟨t, by rw [← hdl, ht]; ring⟩
          have hdvd := Nat.dvd_gcd h2d h2d'
          have hle := Nat.le_of_dvd hd_pos hdvd
          omega
        · exact hnot hodd
      have hη_k : (η : F) ^ (p ^ k - 1) = -1 := by
        have hgeom_k : p ^ k - 1 = (p ^ d - 1) * ∑ j ∈ Finset.range kd, p ^ (d * j) := by
          have h1 : ∀ u : ℕ, (p ^ d - 1) * ∑ j ∈ Finset.range u, p ^ (d * j) = p ^ (d * u) - 1 := by
            intro u
            induction u with
            | zero => simp
            | succ u ih =>
              rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, pow_add]
              have hle1 : 1 ≤ p ^ (d * u) := Nat.one_le_pow _ p (Fact.out : Nat.Prime p).pos
              have hle2 : 1 ≤ p ^ (d * u) * p ^ d := Nat.mul_pos hle1 hd_ge1
              zify [hd_ge1, hle1, hle2]
              ring
          rw [h1 kd, ← hkd]
        have hodd_sum : Odd (∑ j ∈ Finset.range kd, p ^ (d * j)) := by
          have hpar : ∀ u : ℕ, (Even (∑ j ∈ Finset.range u, p ^ (d * j)) ↔ Even u) := by
            intro u
            induction u with
            | zero => simp
            | succ u ih =>
              rw [Finset.sum_range_succ, Nat.even_add, Nat.even_add_one]
              have hodd_term : ¬ Even (p ^ (d * u)) := Nat.not_even_iff_odd.mpr hp_odd.pow
              tauto
          exact Nat.not_even_iff_odd.mp ((hpar kd).not.mpr (Nat.not_even_iff_odd.mpr hkd_odd))
        rw [hgeom_k, pow_mul, hη_d, hodd_sum.neg_one_pow]
      have hη_pk : (η : F) ^ (p ^ k) = -(η : F) := by
        calc
          (η : F) ^ (p ^ k) = (η : F) ^ (p ^ k - 1) * (η : F) := by
            conv_lhs => rw [← Nat.sub_add_cancel hq_ge1, pow_succ]
          _ = -1 * (η : F) := by rw [hη_k]
          _ = -(η : F) := by ring
      have hrel : ∀ u : F, frobAddLin p k F u = -(η : F) * frobSubLin p k F (u / (η : F)) := by
        intro u
        simp only [frobAddLin_apply, frobSubLin_apply, div_pow, hη_pk, div_neg]
        field_simp [η.ne_zero]
        ring
      have hker : Nat.card ↥(LinearMap.ker (frobAddLin p k F)) = p ^ d := by
        let eqv : ↥(LinearMap.ker (frobSubLin p k F)) ≃ ↥(LinearMap.ker (frobAddLin p k F)) :=
          { toFun := fun z ↦ ⟨(η : F) * z.1, by
              rw [LinearMap.mem_ker, hrel, mul_div_cancel_left₀ _ η.ne_zero,
                LinearMap.mem_ker.mp z.2, mul_zero]⟩
            invFun := fun u ↦ ⟨u.1 / (η : F), by
              rw [LinearMap.mem_ker]
              have hu := LinearMap.mem_ker.mp u.2
              rw [hrel] at hu
              exact (mul_eq_zero.mp hu).resolve_left (neg_ne_zero.mpr η.ne_zero)⟩
            left_inv := fun z ↦ Subtype.ext (mul_div_cancel_left₀ z.1 η.ne_zero)
            right_inv := fun u ↦ Subtype.ext (mul_div_cancel₀ u.1 η.ne_zero) }
        rw [← Nat.card_congr eqv, card_ker_frobSubLin F hcard k]
      refine ⟨hker, ?_⟩
      have htr_inv : relTraceLin p d l F (1 / (η : F)) = 0 := by
        have h1 : frobAddLin p k F (-((2 : F)⁻¹)) = -1 := by
          simp only [frobAddLin_apply, (hp_odd.pow).neg_pow]
          have hp2_le : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
          have h2_ne : (2 : F) ≠ 0 := fun h ↦ by
            have hdvd := (CharP.cast_eq_zero_iff F p 2).mp h
            have hle := Nat.le_of_dvd (by decide) hdvd
            omega
          have hinv_pow : ((2 : F)⁻¹) ^ (p ^ k) = (2 : F)⁻¹ := by
            rw [inv_pow]
            congr 1
            have h2k : (2 : F) ^ (p ^ k) = 2 := by
              have h2z : ∀ n : ℕ, (2 : ZMod p) ^ (p ^ n) = 2 := by
                intro n
                induction n with
                | zero => simp
                | succ n ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
              have hmap := congrArg (algebraMap (ZMod p) F) (h2z k)
              simpa only [map_pow, map_ofNat] using hmap
            exact h2k
          rw [hinv_pow]
          field_simp [h2_ne]
          ring
        have h2 : frobSubLin p k F (-((2 : F)⁻¹) / (η : F)) = 1 / (η : F) := by
          have h3 := hrel (-((2 : F)⁻¹))
          rw [h1] at h3
          field_simp [η.ne_zero] at h3 ⊢
          linear_combination h3
        have hmem : (1 / (η : F)) ∈ LinearMap.range (frobSubLin p k F) := ⟨_, h2⟩
        rw [range_frobSubLin_eq_ker_relTraceLin F hcard hm k hk, LinearMap.mem_ker] at hmem
        exact hmem
      have hcond : ∀ w : Fˣ, (-((w : F) ^ (p ^ k) + 1) ∈ LinearMap.range (frobAddLin p k F)) ↔
          (w : F) / (η : F) ∈ LinearMap.ker (relTraceLin p d l F) := by
        intro w
        constructor
        · rintro ⟨u, hu⟩
          rw [hrel] at hu
          have hdiv : ((w : F) ^ (p ^ k) + 1) / (η : F) ∈ LinearMap.range (frobSubLin p k F) :=
            ⟨u / (η : F), by field_simp [η.ne_zero] at hu ⊢; linear_combination -hu⟩
          rw [range_frobSubLin_eq_ker_relTraceLin F hcard hm k hk, LinearMap.mem_ker] at hdiv
          have hw_eq : ((w : F) ^ (p ^ k) + 1) / (η : F) =
              -(((w : F) / (η : F)) ^ (p ^ k) - 1 / (η : F)) := by
            rw [div_pow, hη_pk]
            field_simp [η.ne_zero]
            ring
          rw [hw_eq, map_neg, map_sub, htr_inv, sub_zero, neg_eq_zero] at hdiv
          have hwk : ((w : F) / (η : F)) ^ (p ^ k) - (w : F) / (η : F) ∈
              LinearMap.range (frobSubLin p k F) := ⟨(w : F) / (η : F), rfl⟩
          rw [range_frobSubLin_eq_ker_relTraceLin F hcard hm k hk, LinearMap.mem_ker, map_sub,
            sub_eq_zero] at hwk
          rw [LinearMap.mem_ker, ← hwk]
          exact hdiv
        · intro hw
          have hwk : ((w : F) / (η : F)) ^ (p ^ k) - (w : F) / (η : F) ∈
              LinearMap.range (frobSubLin p k F) := ⟨(w : F) / (η : F), rfl⟩
          rw [range_frobSubLin_eq_ker_relTraceLin F hcard hm k hk, LinearMap.mem_ker, map_sub,
            sub_eq_zero] at hwk
          have hdiv : ((w : F) ^ (p ^ k) + 1) / (η : F) ∈
              LinearMap.ker (relTraceLin p d l F) := by
            rw [LinearMap.mem_ker]
            have hw_eq : ((w : F) ^ (p ^ k) + 1) / (η : F) =
                -(((w : F) / (η : F)) ^ (p ^ k) - 1 / (η : F)) := by
              rw [div_pow, hη_pk]; field_simp [η.ne_zero]; ring
            rw [hw_eq, map_neg, map_sub, hwk, htr_inv, sub_zero, neg_eq_zero]
            exact LinearMap.mem_ker.mp hw
          rw [← range_frobSubLin_eq_ker_relTraceLin F hcard hm k hk] at hdiv
          rcases hdiv with ⟨z, hz⟩
          refine ⟨(η : F) * z, ?_⟩
          rw [hrel, mul_div_cancel_left₀ z η.ne_zero, hz]
          field_simp [η.ne_zero]
      let Wset : Finset Fˣ :=
        Finset.univ.filter (fun w : Fˣ ↦ (w : F) / (η : F) ∈ LinearMap.ker (relTraceLin p d l F))
      have hW_card : Wset.card = p ^ (m - d) - 1 := by
        have hker_card : (Finset.univ.filter (fun x : F ↦
            x ∈ LinearMap.ker (relTraceLin p d l F))).card = p ^ (m - d) := by
          have hc := card_fiber_relTraceLin F hcard hm k hk 0 (zero_mem _)
          simpa [LinearMap.mem_ker] using hc
        have h0_mem : (0 : F) ∈ Finset.univ.filter (fun x : F ↦
            x ∈ LinearMap.ker (relTraceLin p d l F)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_mem _⟩
        have hbij : Wset.card + 1 = (Finset.univ.filter (fun x : F ↦
            x ∈ LinearMap.ker (relTraceLin p d l F))).card := by
          rw [← Finset.card_erase_add_one h0_mem]
          congr 1
          refine Finset.card_bij (fun w _ ↦ (w : F) / (η : F))
            (fun w hw ↦ Finset.mem_erase.mpr ⟨div_ne_zero w.ne_zero η.ne_zero,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩⟩)
            (fun w₁ _ w₂ _ h ↦ Units.ext (div_left_inj₀ η.ne_zero |>.mp h))
            (fun x hx ↦ ?_)
          rcases Finset.mem_erase.mp hx with ⟨hx0, hxf⟩
          refine ⟨Units.mk0 (x * (η : F)) (mul_ne_zero hx0 η.ne_zero),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simpa [mul_div_cancel_right₀ x η.ne_zero] using hxf
          · simp [mul_div_cancel_right₀ x η.ne_zero]
        omega
      have hpair_card : (Finset.univ.filter (fun uw : F × Fˣ ↦
          frobAddLin p k F uw.1 = -((uw.2 : F) ^ (p ^ k) + 1))).card =
          Wset.card * p ^ d := by
        have hfib : ∀ w ∈ Wset, (Finset.univ.filter (fun u : F ↦
            frobAddLin p k F u = -((w : F) ^ (p ^ k) + 1))).card = p ^ d := by
          intro w hw
          have hrng : -((w : F) ^ (p ^ k) + 1) ∈ LinearMap.range (frobAddLin p k F) :=
            (hcond w).mpr (Finset.mem_filter.mp hw).2
          rcases hrng with ⟨u₀, hu₀⟩
          let eqv : ↥(LinearMap.ker (frobAddLin p k F)) ≃
              {u : F // frobAddLin p k F u = -((w : F) ^ (p ^ k) + 1)} :=
            { toFun := fun z ↦ ⟨u₀ + z.1, by rw [map_add, LinearMap.mem_ker.mp z.2, add_zero, hu₀]⟩
              invFun := fun u ↦ ⟨u.1 - u₀, by rw [LinearMap.mem_ker, map_sub, u.2, hu₀, sub_self]⟩
              left_inv := fun z ↦ Subtype.ext (add_sub_cancel_left u₀ z.1)
              right_inv := fun u ↦ Subtype.ext (add_sub_cancel u₀ u.1) }
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr eqv, hker]
        have hsum : (Finset.univ.filter (fun uw : F × Fˣ ↦
            frobAddLin p k F uw.1 = -((uw.2 : F) ^ (p ^ k) + 1))) =
            Wset.biUnion (fun w ↦ (Finset.univ.filter (fun u : F ↦
              frobAddLin p k F u = -((w : F) ^ (p ^ k) + 1))).image (fun u ↦ (u, w))) := by
          ext ⟨u, w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image]
          constructor
          · intro hu
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond w).mp ⟨u, hu⟩⟩,
              u, hu, rfl⟩
          · rintro ⟨w', _, u', hu', heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact hu'
        rw [hsum, Finset.card_biUnion]
        · simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
        · intro w₁ _ w₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          rintro ⟨u, w⟩ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, heq1⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq2⟩
          exact hne ((Prod.mk.inj heq1).2.trans (Prod.mk.inj heq2).2.symm)
      rw [hpair_card, hW_card, Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hd_le_m]
    · simp only [hl_even, false_or, hp2, ↓reduceIte]
      have hS_odd : Odd S_geom := Nat.not_even_iff_odd.mp ((hS_parity).not.mpr hl_even)
      have hker_bot : LinearMap.ker (frobAddLin p k F) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro u hu
        rw [LinearMap.mem_ker, frobAddLin_apply] at hu
        by_contra hu0
        have hupk : u ^ (p ^ k - 1) = -1 := by
          apply mul_right_cancel₀ hu0
          rw [← pow_succ, Nat.sub_add_cancel hq_ge1, neg_one_mul]
          exact eq_neg_of_add_eq_zero_left hu
        have hpow_m : u ^ (p ^ m - 1) = 1 := by
          have h1 := FiniteField.pow_card u
          rw [hcard] at h1
          apply mul_right_cancel₀ hu0
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p ^ m), one_mul, h1]
        obtain ⟨kd, hkd⟩ := Nat.gcd_dvd_left k m
        have hgeom_k : p ^ k - 1 = (p ^ d - 1) * ∑ j ∈ Finset.range kd, p ^ (d * j) := by
          have h1 : ∀ v : ℕ, (p ^ d - 1) * ∑ j ∈ Finset.range v, p ^ (d * j) = p ^ (d * v) - 1 := by
            intro v
            induction v with
            | zero => simp
            | succ v ih =>
              rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, pow_add]
              have hle1 : 1 ≤ p ^ (d * v) := Nat.one_le_pow _ p (Fact.out : Nat.Prime p).pos
              have hle2 : 1 ≤ p ^ (d * v) * p ^ d := Nat.mul_pos hle1 hd_ge1
              zify [hd_ge1, hle1, hle2]
              ring
          rw [h1 kd, ← hkd]
        have h1 : (u ^ (p ^ k - 1)) ^ S_geom = 1 := by
          rw [hgeom_k, ← pow_mul, mul_assoc, mul_comm _ S_geom, ← mul_assoc, ← hgeom, pow_mul,
            hpow_m, one_pow]
        rw [hupk, hS_odd.neg_one_pow] at h1
        exact hneg1_ne1 h1
      have hker : Nat.card ↥(LinearMap.ker (frobAddLin p k F)) = 1 := by
        rw [hker_bot]; simp
      refine ⟨hker, ?_⟩
      have hinj : Function.Injective (frobAddLin p k F) := LinearMap.ker_eq_bot.mp hker_bot
      have hbij : Function.Bijective (frobAddLin p k F) :=
        ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      let eqv : Fˣ ≃ {uw : F × Fˣ // frobAddLin p k F uw.1 = -((uw.2 : F) ^ (p ^ k) + 1)} :=
        { toFun := fun w ↦ ⟨((Equiv.ofBijective _ hbij).symm (-((w : F) ^ (p ^ k) + 1)), w),
            (Equiv.ofBijective _ hbij).apply_symm_apply _⟩
          invFun := fun uw ↦ uw.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun uw ↦ by
            apply Subtype.ext
            apply Prod.ext
            · exact hbij.1 (((Equiv.ofBijective _ hbij).apply_symm_apply _).trans uw.2.symm)
            · rfl }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr eqv,
        Nat.card_eq_fintype_card, Fintype.card_units, hcard]

/-- `Theorem bluher` (`\cite[Theorem 5.6.]{Bluher}`): for `q = p ^ k`, `d = gcd(k, m)`, and
`l = m / d`, the number `N(p, m)` of `b ∈ F` (`|F| = p ^ m`) such that `x ^ (q + 1) + x + b` has no
root in `F` equals:
- `(p ^ (m + d) - p ^ d) / (2 * (p ^ d + 1))` if `l` is even,
- `(p ^ (m + d) - 1) / (2 * (p ^ d + 1))` if `p` and `l` are odd,
- `(p ^ (m + d) + p ^ d) / (2 * (p ^ d + 1))` if `p = 2` and `l` is odd. -/
theorem bluher_projPoly_no_root_card {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m)
    (hm : 0 < m) (k : ℕ) (hk : 0 < k) :
    let d := Nat.gcd k m
    let l := m / d
    (Finset.univ.filter (fun b : F ↦ ∀ x : F, x ^ (p ^ k + 1) + x + b ≠ 0)).card =
      if Even l then (p ^ (m + d) - p ^ d) / (2 * (p ^ d + 1))
      else if p = 2 then (p ^ (m + d) + p ^ d) / (2 * (p ^ d + 1))
      else (p ^ (m + d) - 1) / (2 * (p ^ d + 1)) := by
  classical
  intro d l
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left m hk
  have hl_pos : 0 < l := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right k m)) hd_pos
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_right k m)
  have hdl : d * l = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right k m)
  have hq_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : Nat.Prime p).pos
  have hd_ge1 : 1 ≤ p ^ d := Nat.one_le_pow d p (Fact.out : Nat.Prime p).pos
  have hd_gt1 : 1 < p ^ d := Nat.one_lt_pow hd_pos.ne' (Fact.out : Nat.Prime p).one_lt
  have hpow_m : ∀ z : F, z ^ (p ^ m) = z := fun z ↦ by
    rw [← hcard]; exact FiniteField.pow_card z
  have hpow_pk_inj : Function.Injective (fun z : F ↦ z ^ (p ^ k)) := by
    intro x y h
    have hmul_m : ∀ (n : ℕ) (z : F), z ^ (p ^ (m * n)) = z := fun n z ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpow_m]
    have h1 := congrArg (fun z : F ↦ z ^ ((p ^ k) ^ (m - 1))) h
    simp only [← pow_mul] at h1
    have hexp : p ^ k * p ^ (k * (m - 1)) = p ^ (m * k) := by
      rw [← pow_add]; congr 1; zify [hm]; ring
    rw [hexp, hmul_m, hmul_m] at h1
    exact h1
  let f : F → F := fun x ↦ -(x ^ (p ^ k + 1) + x)
  let fiber : F → Finset F := fun b ↦ Finset.univ.filter (fun x : F ↦ f x = b)
  let img : Finset F := Finset.univ.image f
  have hcompl : (Finset.univ.filter (fun b : F ↦ ∀ x : F, x ^ (p ^ k + 1) + x + b ≠ 0)).card =
      p ^ m - img.card := by
    have heq : (Finset.univ.filter (fun b : F ↦ ∀ x : F, x ^ (p ^ k + 1) + x + b ≠ 0)) =
        Finset.univ \ img := by
      ext b
      dsimp only [img, f]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · intro h
        rintro ⟨x, hfx⟩
        exact h x (by linear_combination -hfx)
      · intro h x hroot
        exact h ⟨x, by linear_combination -hroot⟩
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ img), Finset.card_univ, hcard]
  have hf_neg1 : (-1 : F) ^ (p ^ k) = -1 := by
    by_cases hp2 : p = 2
    · subst hp2
      have hneg1 : (-1 : F) = 1 := CharTwo.neg_eq 1
      rw [hneg1, one_pow]
    · have hp_odd : Odd p := (Fact.out : Nat.Prime p).odd_of_ne_two hp2
      exact (hp_odd.pow).neg_one_pow
  have hfiber0_eq : fiber 0 = {0, -1} := by
    ext x
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, f, neg_eq_zero]
    have hfac : x ^ (p ^ k + 1) + x = x * (x ^ (p ^ k) + 1) := by rw [pow_succ]; ring
    rw [hfac, mul_eq_zero, add_eq_zero_iff_eq_neg]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (hpow_pk_inj (h.trans hf_neg1.symm))
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr hf_neg1
  have h0_ne_neg1 : (0 : F) ≠ -1 := (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)).symm
  have h0_mem : (0 : F) ∈ img := Finset.mem_image.mpr
    ⟨0, Finset.mem_univ 0, by simp [f, zero_pow (Nat.succ_ne_zero _)]⟩
  have hfiber0_card : (fiber 0).card = 2 := by
    rw [hfiber0_eq, Finset.card_pair h0_ne_neg1]
  have hpart_F : p ^ m = 2 + ∑ b ∈ img.erase 0, (fiber b).card := by
    have hsum : (Finset.univ : Finset F).card = ∑ b ∈ img, (fiber b).card := by
      simpa [fiber, img] using Finset.card_eq_sum_card_image f Finset.univ
    rw [Finset.card_univ, hcard, ← Finset.add_sum_erase img (fun b ↦ (fiber b).card) h0_mem,
      hfiber0_card] at hsum
    exact hsum
  let mkLx : F → (F →ₗ[ZMod p] F) := fun x₀ ↦
    (x₀ ^ (p ^ k) + 1) • frobEnd p F k + x₀ • LinearMap.id
  have hker_Lx_card : ∀ x₀ : F, x₀ ^ (p ^ k) + 1 ≠ 0 →
      Nat.card ↥(LinearMap.ker (mkLx x₀)) =
        if (-x₀ / (x₀ ^ (p ^ k) + 1)) ∈ Set.range (fun c : Fˣ ↦ (c : F) ^ (p ^ k - 1)) then
          p ^ d
        else 1 := by
    intro x₀ hx₀1
    let r₀ := -x₀ / (x₀ ^ (p ^ k) + 1)
    by_cases hmem : r₀ ∈ Set.range (fun c : Fˣ ↦ (c : F) ^ (p ^ k - 1))
    · simp only [r₀, hmem, ↓reduceIte]
      rcases hmem with ⟨c₀, hc₀⟩
      have hrel : ∀ w : F, mkLx x₀ w = (x₀ ^ (p ^ k) + 1) * (c₀ : F) ^ (p ^ k) *
          frobSubLin p k F (w / (c₀ : F)) := by
        intro w
        simp only [mkLx, LinearMap.add_apply, LinearMap.smul_apply, frobEnd_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul, frobSubLin_apply, div_pow]
        have hcpk : (c₀ : F) ^ (p ^ k) = r₀ * (c₀ : F) := by
          rw [← hc₀, ← pow_succ, Nat.sub_add_cancel hq_ge1]
        have hmul_c : (x₀ ^ (p ^ k) + 1) * (c₀ : F) ^ (p ^ k) = -x₀ * (c₀ : F) := by
          rw [hcpk]; dsimp [r₀]; field_simp [hx₀1]
        have hc_inv : (c₀ : F) ^ (p ^ k) * ((c₀ : F) ^ (p ^ k))⁻¹ = 1 :=
          mul_inv_cancel₀ (pow_ne_zero _ c₀.ne_zero)
        have hc_inv1 : (c₀ : F) * (c₀ : F)⁻¹ = 1 := mul_inv_cancel₀ c₀.ne_zero
        simp only [div_eq_mul_inv]
        calc
          (x₀ ^ (p ^ k) + 1) * w ^ (p ^ k) + x₀ * w
            = (x₀ ^ (p ^ k) + 1) * w ^ (p ^ k) * 1 + x₀ * w * 1 := by ring
          _ = (x₀ ^ (p ^ k) + 1) * w ^ (p ^ k) * ((c₀ : F) ^ (p ^ k) * ((c₀ : F) ^ (p ^ k))⁻¹) +
                x₀ * w * ((c₀ : F) * (c₀ : F)⁻¹) := by rw [hc_inv, hc_inv1]
          _ = (x₀ ^ (p ^ k) + 1) * (c₀ : F) ^ (p ^ k) * (w ^ (p ^ k) * ((c₀ : F) ^ (p ^ k))⁻¹) -
                (-x₀ * (c₀ : F)) * (w * (c₀ : F)⁻¹) := by ring
          _ = (x₀ ^ (p ^ k) + 1) * (c₀ : F) ^ (p ^ k) * (w ^ (p ^ k) * ((c₀ : F) ^ (p ^ k))⁻¹) -
                ((x₀ ^ (p ^ k) + 1) * (c₀ : F) ^ (p ^ k)) * (w * (c₀ : F)⁻¹) := by rw [hmul_c]
          _ = (x₀ ^ (p ^ k) + 1) * (c₀ : F) ^ (p ^ k) *
                (w ^ (p ^ k) * ((c₀ : F) ^ (p ^ k))⁻¹ - w * (c₀ : F)⁻¹) := by ring
      have hscale_ne : (x₀ ^ (p ^ k) + 1) * (c₀ : F) ^ (p ^ k) ≠ 0 :=
        mul_ne_zero hx₀1 (pow_ne_zero _ c₀.ne_zero)
      let eqv : ↥(LinearMap.ker (frobSubLin p k F)) ≃ ↥(LinearMap.ker (mkLx x₀)) :=
        { toFun := fun z ↦ ⟨(c₀ : F) * z.1, by
            rw [LinearMap.mem_ker, hrel, mul_div_cancel_left₀ _ c₀.ne_zero,
              LinearMap.mem_ker.mp z.2, mul_zero]⟩
          invFun := fun w ↦ ⟨w.1 / (c₀ : F), by
            rw [LinearMap.mem_ker]
            have hw := LinearMap.mem_ker.mp w.2
            rw [hrel] at hw
            exact (mul_eq_zero.mp hw).resolve_left hscale_ne⟩
          left_inv := fun z ↦ Subtype.ext (mul_div_cancel_left₀ z.1 c₀.ne_zero)
          right_inv := fun w ↦ Subtype.ext (mul_div_cancel₀ w.1 c₀.ne_zero) }
      rw [← Nat.card_congr eqv, card_ker_frobSubLin F hcard k]
    · simp only [r₀, hmem, ↓reduceIte]
      have hbot : LinearMap.ker (mkLx x₀) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro w hw
        rw [LinearMap.mem_ker] at hw
        simp only [mkLx, LinearMap.add_apply, LinearMap.smul_apply, frobEnd_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul] at hw
        by_contra hw0
        have hpow : w ^ (p ^ k - 1) = r₀ := by
          dsimp [r₀]
          rw [eq_div_iff hx₀1]
          apply mul_right_cancel₀ hw0
          have h1 : w ^ (p ^ k - 1) * (x₀ ^ (p ^ k) + 1) * w =
              (x₀ ^ (p ^ k) + 1) * (w ^ (p ^ k - 1) * w) := by ring
          rw [h1, ← pow_succ, Nat.sub_add_cancel hq_ge1]
          linear_combination hw
        exact hmem ⟨Units.mk0 w hw0, hpow⟩
      rw [hbot]; simp
  have hfiber_sizes : ∀ b ∈ img.erase 0,
      (fiber b).card = 1 ∨ (fiber b).card = 2 ∨ (fiber b).card = p ^ d + 1 := by
    intro b hb
    rcases Finset.mem_erase.mp hb with ⟨hb0, hb_img⟩
    rcases Finset.mem_image.mp hb_img with ⟨x₀, _, hfx₀⟩
    have hx₀_ne0 : x₀ ≠ 0 := fun h0 ↦ hb0 (by
      rw [← hfx₀, h0]; simp [f, zero_pow (Nat.succ_ne_zero _)])
    have hx₀1 : x₀ ^ (p ^ k) + 1 ≠ 0 := by
      intro h0
      have hx₀_neg1 : x₀ = -1 := hpow_pk_inj ((add_eq_zero_iff_eq_neg.mp h0).trans hf_neg1.symm)
      exact hb0 (by rw [← hfx₀, hx₀_neg1]; dsimp [f]; rw [pow_succ, hf_neg1]; ring)
    have hfib_bij : (fiber b).card =
        1 + (Finset.univ.filter (fun w : F ↦ mkLx x₀ w = -1)).card := by
      have hx₀_mem : x₀ ∈ fiber b := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hfx₀⟩
      rw [← Finset.card_erase_add_one hx₀_mem, add_comm]
      congr 1
      refine Finset.card_bij (fun y _ ↦ (y - x₀)⁻¹)
        (fun y hy ↦ ?_)
        (fun y₁ _ y₂ _ h ↦ by
          have hsub := inv_injective h
          linear_combination hsub)
        (fun w hw ↦ ?_)
      · rcases Finset.mem_erase.mp hy with ⟨hyx, hyb⟩
        have hfy : f y = f x₀ := (Finset.mem_filter.mp hyb).2.trans hfx₀.symm
        have hsub_ne : y - x₀ ≠ 0 := sub_ne_zero.mpr hyx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [mkLx, LinearMap.add_apply, LinearMap.smul_apply, frobEnd_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul, inv_pow]
        have hexp : -(y ^ (p ^ k + 1) + y) = -(x₀ ^ (p ^ k + 1) + x₀) := hfy
        have hdiff : (y - x₀) ^ (p ^ k + 1) *
            ((x₀ ^ (p ^ k) + 1) * ((y - x₀) ^ (p ^ k))⁻¹ + x₀ * (y - x₀)⁻¹ + 1) = 0 := by
          have hpow_z : (y - x₀) ^ (p ^ k + 1) = (y - x₀) ^ (p ^ k) * (y - x₀) :=
            pow_succ (y - x₀) (p ^ k)
          have h1 : (y - x₀) ^ (p ^ k + 1) * ((x₀ ^ (p ^ k) + 1) * ((y - x₀) ^ (p ^ k))⁻¹) =
              (x₀ ^ (p ^ k) + 1) * (y - x₀) := by
            rw [hpow_z]
            have h2 : (y - x₀) ^ (p ^ k) * (y - x₀) *
                ((x₀ ^ (p ^ k) + 1) * ((y - x₀) ^ (p ^ k))⁻¹) =
                ((y - x₀) ^ (p ^ k) * ((y - x₀) ^ (p ^ k))⁻¹) *
                  ((x₀ ^ (p ^ k) + 1) * (y - x₀)) := by ring
            rw [h2, mul_inv_cancel₀ (pow_ne_zero _ hsub_ne), one_mul]
          have h2 : (y - x₀) ^ (p ^ k + 1) * (x₀ * (y - x₀)⁻¹) =
              x₀ * (y - x₀) ^ (p ^ k) := by
            rw [pow_succ (y - x₀) (p ^ k)]
            have h3 : (y - x₀) ^ (p ^ k) * (y - x₀) * (x₀ * (y - x₀)⁻¹) =
                ((y - x₀) * (y - x₀)⁻¹) * (x₀ * (y - x₀) ^ (p ^ k)) := by ring
            rw [h3, mul_inv_cancel₀ hsub_ne, one_mul]
          rw [mul_add, mul_add, h1, h2, mul_one, pow_succ (y - x₀) (p ^ k),
            sub_pow_char_pow]
          have hy_pow : y ^ (p ^ k + 1) = y ^ (p ^ k) * y := pow_succ y (p ^ k)
          have hx_pow : x₀ ^ (p ^ k + 1) = x₀ ^ (p ^ k) * x₀ := pow_succ x₀ (p ^ k)
          linear_combination -hexp - hy_pow + hx_pow
        have hzero := (mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero _ hsub_ne)
        linear_combination hzero
      · have hw_eq : mkLx x₀ w = -1 := (Finset.mem_filter.mp hw).2
        have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_eq
        refine ⟨x₀ + w⁻¹, Finset.mem_erase.mpr ⟨by simp [inv_ne_zero hw0],
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, by simp⟩
        rw [← hfx₀]
        dsimp [f]
        rw [neg_inj, pow_succ (x₀ + w⁻¹) (p ^ k), pow_succ x₀ (p ^ k), add_pow_char_pow, inv_pow]
        simp only [mkLx, LinearMap.add_apply, LinearMap.smul_apply, frobEnd_apply,
          LinearMap.id_coe, id_eq, smul_eq_mul] at hw_eq
        field_simp [hw0, pow_ne_zero (p ^ k) hw0]
        linear_combination hw_eq
    by_cases hex_sol : ∃ w₀ : F, mkLx x₀ w₀ = -1
    · rcases hex_sol with ⟨w₀, hw₀⟩
      let eqv : ↥(LinearMap.ker (mkLx x₀)) ≃ {w : F // mkLx x₀ w = -1} :=
        { toFun := fun z ↦ ⟨w₀ + z.1, by rw [map_add, LinearMap.mem_ker.mp z.2, add_zero, hw₀]⟩
          invFun := fun w ↦ ⟨w.1 - w₀, by rw [LinearMap.mem_ker, map_sub, w.2, hw₀, sub_self]⟩
          left_inv := fun z ↦ Subtype.ext (add_sub_cancel_left w₀ z.1)
          right_inv := fun w ↦ Subtype.ext (add_sub_cancel w₀ w.1) }
      have hsol_card : (Finset.univ.filter (fun w : F ↦ mkLx x₀ w = -1)).card =
          Nat.card ↥(LinearMap.ker (mkLx x₀)) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr eqv]
      rw [hfib_bij, hsol_card, hker_Lx_card x₀ hx₀1]
      split_ifs
      · exact Or.inr (Or.inr (add_comm 1 (p ^ d)))
      · exact Or.inr (Or.inl rfl)
    · push Not at hex_sol
      have h0_sol : (Finset.univ.filter (fun w : F ↦ mkLx x₀ w = -1)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun w _ ↦ hex_sol w
      rw [hfib_bij, h0_sol, add_zero]
      exact Or.inl rfl
  let S₁ := (img.erase 0).filter (fun b ↦ (fiber b).card = 1)
  let S₂ := (img.erase 0).filter (fun b ↦ (fiber b).card = 2)
  let Sq := (img.erase 0).filter (fun b ↦ (fiber b).card = p ^ d + 1)
  have hS_disj12 : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hS_disj1q : Disjoint S₁ Sq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hS_disj2q : Disjoint S₂ Sq := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hS_union : img.erase 0 = S₁ ∪ S₂ ∪ Sq := by
    ext b
    simp only [S₁, S₂, Sq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      rcases hfiber_sizes b hb with h | h | h
      · exact Or.inl (Or.inl ⟨hb, h⟩)
      · exact Or.inl (Or.inr ⟨hb, h⟩)
      · exact Or.inr ⟨hb, h⟩
    · rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | ⟨hb, _⟩) <;> exact hb
  have himg_card : img.card = 1 + S₁.card + S₂.card + Sq.card := by
    have h1 := Finset.card_erase_add_one h0_mem
    have hdisj := Finset.disjoint_union_left.mpr ⟨hS_disj1q, hS_disj2q⟩
    rw [hS_union, Finset.card_union_of_disjoint hdisj,
      Finset.card_union_of_disjoint hS_disj12] at h1
    omega
  have heq1 : 2 + S₁.card + 2 * S₂.card + (p ^ d + 1) * Sq.card = p ^ m := by
    rw [hpart_F, hS_union,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hS_disj1q, hS_disj2q⟩),
      Finset.sum_union hS_disj12]
    have hs1 : ∑ b ∈ S₁, (fiber b).card = S₁.card := by
      rw [Finset.sum_congr rfl (fun b hb ↦ (Finset.mem_filter.mp hb).2), Finset.sum_const,
        smul_eq_mul, mul_one]
    have hs2 : ∑ b ∈ S₂, (fiber b).card = 2 * S₂.card := by
      rw [Finset.sum_congr rfl (fun b hb ↦ (Finset.mem_filter.mp hb).2), Finset.sum_const,
        smul_eq_mul, mul_comm]
    have hsq : ∑ b ∈ Sq, (fiber b).card = (p ^ d + 1) * Sq.card := by
      rw [Finset.sum_congr rfl (fun b hb ↦ (Finset.mem_filter.mp hb).2), Finset.sum_const,
        smul_eq_mul, mul_comm]
    rw [hs1, hs2, hsq]
    ring
  let offDiag :=
    (Finset.univ ×ˢ Finset.univ).filter (fun xy : F × F ↦ xy.1 ≠ xy.2 ∧ f xy.1 = f xy.2)
  have hoff_fibers : offDiag.card = 2 + 2 * S₂.card + (p ^ d + 1) * p ^ d * Sq.card := by
    have hpart : offDiag = img.biUnion (fun b ↦ (fiber b).offDiag) := by
      ext ⟨x, y⟩
      simp only [offDiag, img, fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_offDiag]
      constructor
      · rintro ⟨hne, hxy⟩
        exact ⟨f x, ⟨x, rfl⟩, rfl, hxy.symm, hne⟩
      · rintro ⟨b, ⟨z, rfl⟩, hx, hy, hne⟩
        exact ⟨hne, hx.trans hy.symm⟩
    rw [hpart, Finset.card_biUnion]
    · simp only [Finset.offDiag_card]
      rw [← Finset.add_sum_erase img _ h0_mem, hfiber0_card, hS_union,
        Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hS_disj1q, hS_disj2q⟩),
        Finset.sum_union hS_disj12]
      have hs1 : ∑ b ∈ S₁, ((fiber b).card * (fiber b).card - (fiber b).card) = 0 := by
        refine Finset.sum_eq_zero fun b hb ↦ ?_
        rw [(Finset.mem_filter.mp hb).2]; simp
      have hs2 : ∑ b ∈ S₂, ((fiber b).card * (fiber b).card - (fiber b).card) = 2 * S₂.card := by
        rw [Finset.sum_congr rfl (fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]),
          Finset.sum_const, smul_eq_mul]
        ring
      have hsq : ∑ b ∈ Sq, ((fiber b).card * (fiber b).card - (fiber b).card) =
          (p ^ d + 1) * p ^ d * Sq.card := by
        rw [Finset.sum_congr rfl (fun b hb ↦ by rw [(Finset.mem_filter.mp hb).2]),
          Finset.sum_const, smul_eq_mul]
        have hsub : (p ^ d + 1) * (p ^ d + 1) - (p ^ d + 1) = (p ^ d + 1) * p ^ d := by
          zify [show p ^ d + 1 ≤ (p ^ d + 1) * (p ^ d + 1) from Nat.le_mul_self _]
          ring
        rw [hsub, mul_comm]
      rw [hs1, hs2, hsq]
      ring
    · intro b₁ _ b₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [fiber, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hoff_pairs : offDiag.card = (Finset.univ.filter (fun uw : F × Fˣ ↦
      frobAddLin p k F uw.1 = -((uw.2 : F) ^ (p ^ k) + 1))).card := by
    refine Finset.card_bij
      (fun xy hxy ↦
        let hne : xy.1 ≠ xy.2 := (Finset.mem_filter.mp hxy).2.1
        let w : Fˣ := Units.mk0 (xy.2 - xy.1)⁻¹ (inv_ne_zero (sub_ne_zero.mpr hne.symm))
        (xy.1 * (w : F), w))
      (fun xy hxy ↦ ?_)
      (fun xy₁ hxy₁ xy₂ hxy₂ h ↦ ?_)
      (fun uw huw ↦ ?_)
    · obtain ⟨hne, hfeq⟩ := (Finset.mem_filter.mp hxy).2
      have hsub_ne : xy.2 - xy.1 ≠ 0 := sub_ne_zero.mpr hne.symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [frobAddLin_apply, Units.val_mk0, mul_pow, inv_pow]
      have hdiff : -(xy.1 ^ (p ^ k + 1) + xy.1) = -(xy.2 ^ (p ^ k + 1) + xy.2) := hfeq
      have hpow_y : xy.2 ^ (p ^ k + 1) = xy.2 ^ (p ^ k) * xy.2 := pow_succ xy.2 (p ^ k)
      have hpow_x : xy.1 ^ (p ^ k + 1) = xy.1 ^ (p ^ k) * xy.1 := pow_succ xy.1 (p ^ k)
      have h1 : (xy.2 - xy.1) ^ (p ^ k) = xy.2 ^ (p ^ k) - xy.1 ^ (p ^ k) :=
        sub_pow_char_pow xy.2 xy.1 k
      field_simp [hsub_ne, pow_ne_zero _ hsub_ne]
      rw [h1]
      linear_combination hdiff + hpow_y - hpow_x
    · have hw_eq := congrArg Units.val (Prod.mk.inj h).2
      simp only [Units.val_mk0] at hw_eq
      have hsub_eq : xy₁.2 - xy₁.1 = xy₂.2 - xy₂.1 := inv_injective hw_eq
      have hx_eq := (Prod.mk.inj h).1
      simp only [Units.val_mk0, hw_eq] at hx_eq
      have hne₂ : (xy₂.2 - xy₂.1)⁻¹ ≠ 0 :=
        inv_ne_zero (sub_ne_zero.mpr (Finset.mem_filter.mp hxy₂).2.1.symm)
      have hx12 : xy₁.1 = xy₂.1 := mul_right_cancel₀ hne₂ hx_eq
      exact Prod.ext hx12 (by linear_combination hsub_eq + hx12)
    · have huw_eq : frobAddLin p k F uw.1 = -((uw.2 : F) ^ (p ^ k) + 1) :=
        (Finset.mem_filter.mp huw).2
      let x := uw.1 * (uw.2 : F)⁻¹
      let y := x + (uw.2 : F)⁻¹
      have hne : x ≠ y := by
        dsimp [y]; simp [inv_ne_zero uw.2.ne_zero]
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, ?_⟩, ?_⟩
      · dsimp [f, y]
        rw [neg_inj, pow_succ (x + (uw.2 : F)⁻¹) (p ^ k), pow_succ x (p ^ k),
          add_pow_char_pow, inv_pow]
        simp only [frobAddLin_apply] at huw_eq
        dsimp only [x]
        rw [mul_pow, inv_pow]
        field_simp [uw.2.ne_zero, pow_ne_zero _ uw.2.ne_zero]
        linear_combination -huw_eq
      · apply Prod.ext
        · dsimp [y, x]; simp
        · apply Units.ext
          simp [y, add_sub_cancel_left]
  let X_ker := ((Finset.univ.erase (0 : F)).erase (-1)).filter (fun x : F ↦
    (-x / (x ^ (p ^ k) + 1)) ∈ Set.range (fun c : Fˣ ↦ (c : F) ^ (p ^ k - 1)))
  have hX_fibers : X_ker.card = S₁.card + (p ^ d + 1) * Sq.card := by
    have hX_eq : X_ker = (S₁ ∪ Sq).biUnion fiber := by
      ext x
      simp only [X_ker, S₁, Sq, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨⟨hx_neg1, hx0⟩, hmem⟩
        have hfb0 : f x ≠ 0 := by
          intro h0
          have hx_mem : x ∈ fiber 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩
          rw [hfiber0_eq, Finset.mem_insert, Finset.mem_singleton] at hx_mem
          rcases hx_mem with rfl | rfl <;> contradiction
        have hfb_mem : f x ∈ img.erase 0 :=
          Finset.mem_erase.mpr ⟨hfb0, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩
        have hx1 : x ^ (p ^ k) + 1 ≠ 0 := by
          intro h0
          exact hx_neg1 (hpow_pk_inj ((add_eq_zero_iff_eq_neg.mp h0).trans hf_neg1.symm))
        have hx_in : x ∈ fiber (f x) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
        rcases hfiber_sizes (f x) hfb_mem with h1 | h2 | hq
        · exact ⟨f x, Or.inl ⟨Finset.mem_erase.mp hfb_mem, h1⟩, hx_in⟩
        · exfalso
          have hkLx := hker_Lx_card x hx1
          simp only [hmem, ↓reduceIte] at hkLx
          have herase_card : ((fiber (f x)).erase x).card = 1 := by
            rw [Finset.card_erase_of_mem hx_in, h2]
          obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp (by omega : 0 < ((fiber (f x)).erase x).card)
          rcases Finset.mem_erase.mp hy_mem with ⟨hyx, hyb⟩
          have hfy : f y = f x := (Finset.mem_filter.mp hyb).2
          have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hyx
          let w₀ : F := (y - x)⁻¹
          have hw₀ : mkLx x w₀ = -1 := by
            simp only [mkLx, LinearMap.add_apply, LinearMap.smul_apply, frobEnd_apply,
              LinearMap.id_coe, id_eq, smul_eq_mul, w₀, inv_pow]
            have hexp : -(y ^ (p ^ k + 1) + y) = -(x ^ (p ^ k + 1) + x) := hfy
            have hdiff : (y - x) ^ (p ^ k + 1) *
                ((x ^ (p ^ k) + 1) * ((y - x) ^ (p ^ k))⁻¹ + x * (y - x)⁻¹ + 1) = 0 := by
              have hpow_z : (y - x) ^ (p ^ k + 1) = (y - x) ^ (p ^ k) * (y - x) :=
                pow_succ (y - x) (p ^ k)
              have h1' : (y - x) ^ (p ^ k + 1) * ((x ^ (p ^ k) + 1) * ((y - x) ^ (p ^ k))⁻¹) =
                  (x ^ (p ^ k) + 1) * (y - x) := by
                rw [hpow_z]
                have h2' : (y - x) ^ (p ^ k) * (y - x) *
                    ((x ^ (p ^ k) + 1) * ((y - x) ^ (p ^ k))⁻¹) =
                    ((y - x) ^ (p ^ k) * ((y - x) ^ (p ^ k))⁻¹) *
                      ((x ^ (p ^ k) + 1) * (y - x)) := by ring
                rw [h2', mul_inv_cancel₀ (pow_ne_zero _ hsub_ne), one_mul]
              have h2' : (y - x) ^ (p ^ k + 1) * (x * (y - x)⁻¹) =
                  x * (y - x) ^ (p ^ k) := by
                rw [pow_succ (y - x) (p ^ k)]
                have h3' : (y - x) ^ (p ^ k) * (y - x) * (x * (y - x)⁻¹) =
                    ((y - x) * (y - x)⁻¹) * (x * (y - x) ^ (p ^ k)) := by ring
                rw [h3', mul_inv_cancel₀ hsub_ne, one_mul]
              rw [mul_add, mul_add, h1', h2', mul_one, pow_succ (y - x) (p ^ k),
                sub_pow_char_pow]
              have hy_pow : y ^ (p ^ k + 1) = y ^ (p ^ k) * y := pow_succ y (p ^ k)
              have hx_pow : x ^ (p ^ k + 1) = x ^ (p ^ k) * x := pow_succ x (p ^ k)
              linear_combination -hexp - hy_pow + hx_pow
            have hzero := (mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero _ hsub_ne)
            linear_combination hzero
          have hw_sol : ∀ z : ↥(LinearMap.ker (mkLx x)),
              w₀ + (z : F) ≠ 0 ∧ x + (w₀ + (z : F))⁻¹ ∈ (fiber (f x)).erase x := by
            intro z
            have hmk : mkLx x (w₀ + (z : F)) = -1 := by
              rw [map_add, hw₀, LinearMap.mem_ker.mp z.2, add_zero]
            have hwz0 : w₀ + (z : F) ≠ 0 := fun h0 ↦ by
              rw [h0, map_zero] at hmk
              exact h0_ne_neg1 hmk
            refine ⟨hwz0, Finset.mem_erase.mpr ⟨by simp [inv_ne_zero hwz0],
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
            dsimp [f]
            rw [neg_inj, pow_succ (x + (w₀ + (z : F))⁻¹) (p ^ k), pow_succ x (p ^ k),
              add_pow_char_pow, inv_pow]
            simp only [mkLx, LinearMap.add_apply, LinearMap.smul_apply, frobEnd_apply,
              LinearMap.id_coe, id_eq, smul_eq_mul] at hmk
            field_simp [hwz0, pow_ne_zero _ hwz0]
            linear_combination hmk
          have hinj_z : Function.Injective
              (fun z : ↥(LinearMap.ker (mkLx x)) ↦
                (⟨x + (w₀ + (z : F))⁻¹, (hw_sol z).2⟩ : ↥((fiber (f x)).erase x))) := by
            intro z₁ z₂ h
            have hinv : (w₀ + (z₁ : F))⁻¹ = (w₀ + (z₂ : F))⁻¹ := by
              have hval := congrArg Subtype.val h
              dsimp only at hval
              linear_combination hval
            have hsum_eq : w₀ + (z₁ : F) = w₀ + (z₂ : F) := inv_injective hinv
            exact Subtype.ext (by linear_combination hsum_eq)
          have hle_card : Nat.card ↥(LinearMap.ker (mkLx x)) ≤ ((fiber (f x)).erase x).card := by
            rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
            exact Fintype.card_le_of_injective _ hinj_z
          rw [hkLx, herase_card] at hle_card
          omega
        · exact ⟨f x, Or.inr ⟨Finset.mem_erase.mp hfb_mem, hq⟩, hx_in⟩
      · rintro ⟨b, hb_u, hx_b⟩
        have hx_fb : f x = b := (Finset.mem_filter.mp hx_b).2
        have hb_erase : b ∈ img.erase 0 := by
          rcases hb_u with ⟨hb, _⟩ | ⟨hb, _⟩ <;> exact Finset.mem_erase.mpr hb
        have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb_erase).1
        have hx0 : x ≠ 0 := fun h0 ↦ hb0 (by
          rw [← hx_fb, h0]; simp [f, zero_pow (Nat.succ_ne_zero _)])
        have hx_neg1 : x ≠ -1 := fun h1 ↦ hb0 (by
          rw [← hx_fb, h1]; dsimp [f]; rw [pow_succ, hf_neg1]; ring)
        have hx1 : x ^ (p ^ k) + 1 ≠ 0 := fun h0 ↦
          hx_neg1 (hpow_pk_inj ((add_eq_zero_iff_eq_neg.mp h0).trans hf_neg1.symm))
        refine ⟨⟨hx_neg1, hx0⟩, ?_⟩
        by_contra hnot
        have hkLx := hker_Lx_card x hx1
        simp only [hnot, ↓reduceIte] at hkLx
        have hbot : LinearMap.ker (mkLx x) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro w hw
          by_contra hw0
          have h2 : 2 ≤ Nat.card ↥(LinearMap.ker (mkLx x)) := by
            have hfin : ({0, ⟨w, hw⟩} : Finset ↥(LinearMap.ker (mkLx x))).card ≤
                Fintype.card ↥(LinearMap.ker (mkLx x)) := Finset.card_le_univ _
            rw [Finset.card_pair (fun h ↦ hw0 (congrArg Subtype.val h).symm),
              ← Nat.card_eq_fintype_card] at hfin
            exact hfin
          omega
        have hinj : Function.Injective (mkLx x) := LinearMap.ker_eq_bot.mp hbot
        have hbij : Function.Bijective (mkLx x) :=
          ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
        obtain ⟨w₀, hw₀⟩ := hbij.2 (-1)
        have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by simp [h0] at hw₀
        have hy_mem : x + w₀⁻¹ ∈ fiber b := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hx_fb]
          dsimp [f]
          rw [neg_inj, pow_succ (x + w₀⁻¹) (p ^ k), pow_succ x (p ^ k), add_pow_char_pow, inv_pow]
          simp only [mkLx, LinearMap.add_apply, LinearMap.smul_apply, frobEnd_apply,
            LinearMap.id_coe, id_eq, smul_eq_mul] at hw₀
          field_simp [hw₀_ne, pow_ne_zero _ hw₀_ne]
          linear_combination hw₀
        have hy_ne_x : x + w₀⁻¹ ≠ x := by simp [inv_ne_zero hw₀_ne]
        have h2_le : 2 ≤ (fiber b).card := by
          have hsub : ({x, x + w₀⁻¹} : Finset F).card ≤ (fiber b).card :=
            Finset.card_le_card (fun u hu ↦ by
              rcases Finset.mem_insert.mp hu with rfl | hu'
              · exact hx_b
              · rcases Finset.mem_singleton.mp hu' with rfl; exact hy_mem)
          rw [Finset.card_pair hy_ne_x.symm] at hsub
          exact hsub
        rcases hb_u with ⟨_, h1⟩ | ⟨_, hq⟩
        · omega
        · have hcard_eq2 : (fiber b).card = 2 := by
            have hx_mem : x ∈ fiber b := hx_b
            rw [← Finset.card_erase_add_one hx_mem, add_comm]
            have hfib_bij' : ((fiber b).erase x).card =
                (Finset.univ.filter (fun w : F ↦ mkLx x w = -1)).card := by
              refine Finset.card_bij (fun y _ ↦ (y - x)⁻¹)
                (fun y hy ↦ ?_)
                (fun y₁ _ y₂ _ h ↦ by have hsub := inv_injective h; linear_combination hsub)
                (fun w hw ↦ ?_)
              · rcases Finset.mem_erase.mp hy with ⟨hyx, hyb⟩
                have hfy : f y = f x := (Finset.mem_filter.mp hyb).2.trans hx_fb.symm
                have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hyx
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                simp only [mkLx, LinearMap.add_apply, LinearMap.smul_apply, frobEnd_apply,
                  LinearMap.id_coe, id_eq, smul_eq_mul, inv_pow]
                have hexp : -(y ^ (p ^ k + 1) + y) = -(x ^ (p ^ k + 1) + x) := hfy
                have hdiff : (y - x) ^ (p ^ k + 1) *
                    ((x ^ (p ^ k) + 1) * ((y - x) ^ (p ^ k))⁻¹ + x * (y - x)⁻¹ + 1) = 0 := by
                  have hpow_z : (y - x) ^ (p ^ k + 1) = (y - x) ^ (p ^ k) * (y - x) :=
                    pow_succ (y - x) (p ^ k)
                  have h1' : (y - x) ^ (p ^ k + 1) * ((x ^ (p ^ k) + 1) * ((y - x) ^ (p ^ k))⁻¹) =
                      (x ^ (p ^ k) + 1) * (y - x) := by
                    rw [hpow_z]
                    have h2' : (y - x) ^ (p ^ k) * (y - x) *
                        ((x ^ (p ^ k) + 1) * ((y - x) ^ (p ^ k))⁻¹) =
                        ((y - x) ^ (p ^ k) * ((y - x) ^ (p ^ k))⁻¹) *
                          ((x ^ (p ^ k) + 1) * (y - x)) := by ring
                    rw [h2', mul_inv_cancel₀ (pow_ne_zero _ hsub_ne), one_mul]
                  have h2' : (y - x) ^ (p ^ k + 1) * (x * (y - x)⁻¹) =
                      x * (y - x) ^ (p ^ k) := by
                    rw [pow_succ (y - x) (p ^ k)]
                    have h3' : (y - x) ^ (p ^ k) * (y - x) * (x * (y - x)⁻¹) =
                        ((y - x) * (y - x)⁻¹) * (x * (y - x) ^ (p ^ k)) := by ring
                    rw [h3', mul_inv_cancel₀ hsub_ne, one_mul]
                  rw [mul_add, mul_add, h1', h2', mul_one, pow_succ (y - x) (p ^ k),
                    sub_pow_char_pow]
                  have hy_pow : y ^ (p ^ k + 1) = y ^ (p ^ k) * y := pow_succ y (p ^ k)
                  have hx_pow : x ^ (p ^ k + 1) = x ^ (p ^ k) * x := pow_succ x (p ^ k)
                  linear_combination -hexp - hy_pow + hx_pow
                have hzero := (mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero _ hsub_ne)
                linear_combination hzero
              · have hw_eq : mkLx x w = -1 := (Finset.mem_filter.mp hw).2
                have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_eq
                refine ⟨x + w⁻¹, Finset.mem_erase.mpr ⟨by simp [inv_ne_zero hw0],
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, by simp⟩
                rw [← hx_fb]
                dsimp [f]
                rw [neg_inj, pow_succ (x + w⁻¹) (p ^ k), pow_succ x (p ^ k), add_pow_char_pow,
                  inv_pow]
                simp only [mkLx, LinearMap.add_apply, LinearMap.smul_apply, frobEnd_apply,
                  LinearMap.id_coe, id_eq, smul_eq_mul] at hw_eq
                field_simp [hw0, pow_ne_zero _ hw0]
                linear_combination hw_eq
            have huniq : Finset.univ.filter (fun w : F ↦ mkLx x w = -1) = {w₀} := by
              ext w
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun hw ↦ hbij.1 (hw.trans hw₀.symm), fun h ↦ h ▸ hw₀⟩
            rw [hfib_bij', huniq, Finset.card_singleton]
          omega
    rw [hX_eq, Finset.card_biUnion, Finset.sum_union hS_disj1q]
    · have hs1 : ∑ b ∈ S₁, (fiber b).card = S₁.card := by
        rw [Finset.sum_congr rfl (fun b hb ↦ (Finset.mem_filter.mp hb).2), Finset.sum_const,
          smul_eq_mul, mul_one]
      have hsq : ∑ b ∈ Sq, (fiber b).card = (p ^ d + 1) * Sq.card := by
        rw [Finset.sum_congr rfl (fun b hb ↦ (Finset.mem_filter.mp hb).2), Finset.sum_const,
          smul_eq_mul, mul_comm]
      rw [hs1, hsq]
    · intro b₁ _ b₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  have heq3 : (p ^ d - 1) * X_ker.card =
      p ^ m - Nat.card ↥(LinearMap.ker (frobAddLin p k F)) := by
    let CY := Finset.univ.filter (fun cy : Fˣ × F ↦ frobAddLin p k F ((cy.1 : F) * cy.2) = cy.1)
    have hCY_fibers : CY.card = (p ^ d - 1) * X_ker.card := by
      have hpart : CY = X_ker.biUnion (fun x ↦ Finset.univ.filter (fun cy : Fˣ × F ↦
          cy.2 = x + 1 ∧ frobAddLin p k F ((cy.1 : F) * cy.2) = cy.1)) := by
        ext ⟨c, y⟩
        simp only [CY, X_ker, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_erase, and_true]
        constructor
        · intro hcy
          have hy0 : y ≠ 0 := fun h0 ↦ by
            simp [h0, zero_pow (Nat.pow_pos (Fact.out : Nat.Prime p).pos).ne'] at hcy
            exact c.ne_zero hcy.symm
          have hy1 : y ≠ 1 := fun h1 ↦ by
            rw [h1, mul_one, frobAddLin_apply] at hcy
            have hcpk : (c : F) ^ (p ^ k) = 0 := by linear_combination hcy
            exact pow_ne_zero _ c.ne_zero hcpk
          refine ⟨y - 1, ⟨⟨fun h ↦ hy0 (by linear_combination h), sub_ne_zero.mpr hy1⟩, ⟨c, ?_⟩⟩,
            by ring, hcy⟩
          have hy_sub : (y - 1) ^ (p ^ k) + 1 = y ^ (p ^ k) := by
            rw [sub_pow_char_pow, one_pow, sub_add_cancel]
          rw [hy_sub, eq_div_iff (pow_ne_zero _ hy0)]
          apply mul_right_cancel₀ c.ne_zero
          simp only [frobAddLin_apply, mul_pow] at hcy
          have h1 : (c : F) ^ (p ^ k - 1) * y ^ (p ^ k) * (c : F) =
              ((c : F) ^ (p ^ k - 1) * (c : F)) * y ^ (p ^ k) := by ring
          rw [h1, ← pow_succ, Nat.sub_add_cancel hq_ge1]
          linear_combination hcy
        · rintro ⟨x, _, rfl, hcy⟩
          exact hcy
      rw [hpart, Finset.card_biUnion]
      · have hfib_c : ∀ x ∈ X_ker, (Finset.univ.filter (fun cy : Fˣ × F ↦
            cy.2 = x + 1 ∧ frobAddLin p k F ((cy.1 : F) * cy.2) = cy.1)).card = p ^ d - 1 := by
          intro x hx
          have hx_neg1 : x ≠ -1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
          obtain ⟨c₀, hc₀⟩ := (Finset.mem_filter.mp hx).2
          have hy0 : x + 1 ≠ 0 := by
            intro h0; exact hx_neg1 (eq_neg_of_add_eq_zero_left h0)
          have hsol_c : ∀ c : Fˣ, frobAddLin p k F ((c : F) * (x + 1)) = c ↔
              (c / c₀) ∈ (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker := by
            intro c
            rw [MonoidHom.mem_ker, powMonoidHom_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
              Units.val_div_eq_div_val, Units.val_one, div_pow,
              div_eq_one_iff_eq (pow_ne_zero _ c₀.ne_zero)]
            have hx1 : (x + 1) ^ (p ^ k) = x ^ (p ^ k) + 1 := by
              rw [add_pow_char_pow, one_pow]
            have hx1_ne : x ^ (p ^ k) + 1 ≠ 0 := by rw [← hx1]; exact pow_ne_zero _ hy0
            have hc₀' : (c₀ : F) ^ (p ^ k - 1) = -x / (x ^ (p ^ k) + 1) := hc₀
            rw [hc₀']
            simp only [frobAddLin_apply, mul_pow, hx1]
            constructor
            · intro h
              rw [eq_div_iff hx1_ne]
              apply mul_right_cancel₀ c.ne_zero
              have h1 : (c : F) ^ (p ^ k - 1) * (x ^ (p ^ k) + 1) * (c : F) =
                  (c : F) ^ (p ^ k) * (x ^ (p ^ k) + 1) := by
                rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hq_ge1]
              rw [h1]
              linear_combination h
            · intro h
              have hpow_c : (c : F) ^ (p ^ k) = (-x / (x ^ (p ^ k) + 1)) * (c : F) := by
                rw [← h, ← pow_succ, Nat.sub_add_cancel hq_ge1]
              rw [hpow_c]
              field_simp [hx1_ne]
              ring
          let eqv : ↥(powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker ≃
              {cy : Fˣ × F // cy.2 = x + 1 ∧ frobAddLin p k F ((cy.1 : F) * cy.2) = cy.1} :=
            { toFun := fun u ↦ ⟨(c₀ * u.1, x + 1), rfl, (hsol_c (c₀ * u.1)).mpr (by
                have hu := u.2
                simp only [MonoidHom.mem_ker, powMonoidHom_apply] at hu ⊢
                rw [mul_div_cancel_left]
                exact hu)⟩
              invFun := fun cy ↦ ⟨cy.1.1 / c₀, (hsol_c cy.1.1).mp (by
                have hcy2 := cy.2.2
                rw [cy.2.1] at hcy2
                exact hcy2)⟩
              left_inv := fun u ↦ Subtype.ext (mul_div_cancel_left c₀ u.1)
              right_inv := fun cy ↦ Subtype.ext (Prod.ext
                (by dsimp only; rw [mul_div_cancel]) cy.2.1.symm) }
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr eqv,
            card_powMonoidHom_units_ker, hcard, Nat.gcd_comm (p ^ m - 1),
            gcd_prime_pow_sub_one_prime_pow_sub_one]
        rw [Finset.sum_congr rfl hfib_c, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro x₁ _ x₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        rintro ⟨c, y⟩ h1 h2
        have h1' := (Finset.mem_filter.mp h1).2.1
        have h2' := (Finset.mem_filter.mp h2).2.1
        dsimp only at h1' h2'
        exact hne (add_right_cancel (h1'.symm.trans h2'))
    have hCY_ker : CY.card + Nat.card ↥(LinearMap.ker (frobAddLin p k F)) = p ^ m := by
      let eqv : F ≃ CY ⊕ ↥(LinearMap.ker (frobAddLin p k F)) :=
        { toFun := fun z ↦
            if hz : frobAddLin p k F z = 0 then
              Sum.inr ⟨z, hz⟩
            else
              let c := Units.mk0 (frobAddLin p k F z) hz
              have hmem : (c, z * (c : F)⁻¹) ∈ CY := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hmul : (c : F) * (z * (c : F)⁻¹) = z := by
                  rw [mul_comm (c : F), mul_assoc, inv_mul_cancel₀ c.ne_zero, mul_one]
                rw [hmul]
                rfl
              Sum.inl ⟨(c, z * (c : F)⁻¹), hmem⟩
          invFun := fun s ↦ match s with
            | Sum.inl cy => (cy.1.1 : F) * cy.1.2
            | Sum.inr z => z.1
          left_inv := fun z ↦ by
            by_cases hz : frobAddLin p k F z = 0
            · simp [hz]
            · simp only [hz, ↓reduceDIte, Units.val_mk0]
              rw [mul_left_comm, mul_inv_cancel₀ hz, mul_one]
          right_inv := fun s ↦ by
            rcases s with ⟨⟨c, y⟩, hcy⟩ | ⟨z, hz⟩
            · have hc_eq : frobAddLin p k F ((c : F) * y) = c := (Finset.mem_filter.mp hcy).2
              have hne : frobAddLin p k F ((c : F) * y) ≠ 0 := by rw [hc_eq]; exact c.ne_zero
              simp only [hne, ↓reduceDIte, Sum.inl.injEq]
              apply Subtype.ext
              apply Prod.ext
              · apply Units.ext
                simpa using hc_eq
              · simp only [Units.val_mk0]
                rw [hc_eq, mul_comm (c : F) y, mul_assoc, mul_inv_cancel₀ c.ne_zero, mul_one]
            · have hz' : frobAddLin p k F z = 0 := hz
              simp [hz'] }
      have hc := Nat.card_congr eqv
      rw [Nat.card_sum, Nat.card_eq_fintype_card (α := ↥CY), Fintype.card_coe] at hc
      rw [Nat.card_eq_fintype_card (α := F), hcard] at hc
      exact hc.symm
    omega
  rw [hX_fibers] at heq3
  obtain ⟨hker_add, hpairs_add⟩ := frobAddLin_ker_and_pairs F hcard hm k hk
  rw [hoff_fibers] at hoff_pairs
  rw [hcompl]
  have h1_le_pm : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : Nat.Prime p).pos
  have hpd_le_pm : p ^ d ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hd_le_m
  have hden_pos : 0 < 2 * (p ^ d + 1) := by omega
  by_cases hl_even : Even (m / Nat.gcd k m)
  · have hl_even' : Even l := hl_even
    simp only [hl_even, hl_even', true_or, ↓reduceIte] at hker_add hpairs_add ⊢
    rw [hker_add] at heq3
    rw [hpairs_add] at hoff_pairs
    have himg_le : img.card ≤ p ^ m := by
      have : img.card ≤ (Finset.univ : Finset F).card := Finset.card_le_univ img
      simpa [hcard] using this
    have hmul_eq : 2 * (p ^ d + 1) * (p ^ m - img.card) = p ^ (m + d) - p ^ d := by
      have hpmd : p ^ (m + d) = p ^ m * p ^ d := pow_add p m d
      have hoff' : 2 + 2 * S₂.card + (p ^ d + 1) * p ^ d * Sq.card = p ^ m - p ^ d := hoff_pairs
      have heq3' : (p ^ d - 1) * (S₁.card + (p ^ d + 1) * Sq.card) = p ^ m - p ^ d := heq3
      rw [hpmd]
      zify [himg_le, hd_ge1, hpd_le_pm, Nat.le_mul_of_pos_left (p ^ d) h1_le_pm]
        at heq1 hoff' heq3' himg_card ⊢
      linear_combination -(p ^ d + 3) * heq1 + 2 * hoff' - heq3' -
        2 * (p ^ d + 1) * himg_card
    rw [← hmul_eq, Nat.mul_div_cancel_left _ hden_pos]
  · have hl_even' : ¬ Even l := hl_even
    simp only [hl_even, hl_even', false_or, ↓reduceIte] at hker_add hpairs_add ⊢
    by_cases hp2 : p = 2
    · subst hp2
      simp only [↓reduceIte] at hker_add hpairs_add ⊢
      rw [hker_add] at heq3
      rw [hpairs_add] at hoff_pairs
      have himg_le : img.card ≤ 2 ^ m := by
        have : img.card ≤ (Finset.univ : Finset F).card := Finset.card_le_univ img
        simpa [hcard] using this
      have hmul_eq : 2 * (2 ^ d + 1) * (2 ^ m - img.card) = 2 ^ (m + d) + 2 ^ d := by
        have hpmd : 2 ^ (m + d) = 2 ^ m * 2 ^ d := pow_add 2 m d
        have hd_ge1' : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
        have hpd_le_pm' : 2 ^ d ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hd_le_m
        have heq3' : (2 ^ d - 1) * (S₁.card + (2 ^ d + 1) * Sq.card) = 2 ^ m - 2 ^ d := heq3
        rw [hpmd]
        zify [himg_le, hd_ge1', hpd_le_pm', Nat.le_mul_of_pos_left (2 ^ d) h1_le_pm]
          at heq1 hoff_pairs heq3' himg_card ⊢
        linear_combination -(2 ^ d + 3) * heq1 + 2 * hoff_pairs - heq3' -
          2 * (2 ^ d + 1) * himg_card
      rw [← hmul_eq, Nat.mul_div_cancel_left _ (by omega)]
    · simp only [hp2, ↓reduceIte] at hker_add hpairs_add ⊢
      rw [hker_add] at heq3
      rw [hpairs_add] at hoff_pairs
      have himg_le : img.card ≤ p ^ m := by
        have : img.card ≤ (Finset.univ : Finset F).card := Finset.card_le_univ img
        simpa [hcard] using this
      have hmul_eq : 2 * (p ^ d + 1) * (p ^ m - img.card) = p ^ (m + d) - 1 := by
        have hpmd : p ^ (m + d) = p ^ m * p ^ d := pow_add p m d
        rw [hpmd]
        zify [himg_le, hd_ge1, h1_le_pm, Nat.mul_pos h1_le_pm hd_ge1]
          at heq1 hoff_pairs heq3 himg_card ⊢
        linear_combination -(p ^ d + 3) * heq1 + 2 * hoff_pairs - heq3 -
          2 * (p ^ d + 1) * himg_card
      rw [← hmul_eq, Nat.mul_div_cancel_left _ hden_pos]

end BluherTheorem

end Papers.arxiv_2207_13497
