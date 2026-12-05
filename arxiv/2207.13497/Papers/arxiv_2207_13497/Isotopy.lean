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

public import PaperLib.Data.Nat.PowGcd
public import Papers.arxiv_2207_13497.DiagonalIsotopy

import Mathlib.Data.Nat.GCD.Basic

/-!
# Centralizer Order, Condition `(C)`, and Complete Isotopy Classification
(`Proposition prop:2` & `Theorem thm:tani_isotopy`)

Formalization of the centralizer cardinality in Proposition `\label{prop:2}`, Condition `(C)`, and
Theorem `\label{thm:tani_isotopy}` from Section 4 of Faruk Göloğlu and
Lukas Kölsch, *Counting the number of non-isotopic Taniguchi semifields* (`arXiv:2207.13497v1`):

1. **Order of the centralizer $C_{q,\alpha,a,b}$ (`card_centralizerZR`, `Proposition prop:2`)**:
   $|C_{q,\alpha,a,b}| = (p^{\gcd(k,m)} - 1)(p^m - 1)$ when $a \ne 0$, and
   $(p^{\gcd(k,m)} - 1)(p^m - 1)\gcd(p^m - 1, p^k + 1)$ (or twice that when $m = 4k$ and the
   anti-diagonal coset is nonempty) when $a = 0$.
2. **Verification of Condition `(C)` & complete isotopy classification
   (`not_dvd_relIndex_centralizerZR`, `taniguchi_isotopy_classification_lt`,
   `taniguchi_not_areIsotopic_of_k_ne`, `Theorem thm:tani_isotopy`)**:
   For every Zsigmondy prime $p'$ of $(p, m)$, $p' \nmid [C_{q_1,\alpha,a,b} : Z^{(q_1)}]$, and
   two Taniguchi pre-semifields with $k_1 \ne m/2$ (and $m > 2$, $(p, m) \ne (2, 6)$) are Albert
   isotopic if and only if either $k_1 = k_2$ and the parameter condition of Proposition `prop:2`
   holds, or $k_1 + k_2 = m$ and the dual parameter condition holds.

## Main declarations

- `card_powMonoidHom_units_ker`, `card_centralizerZR`: exact order of $C_{q,\alpha,a,b}$
  (Proposition `\label{prop:2}`).
- `not_dvd_relIndex_centralizerZR`: verification of Condition `(C)` (`\eqref{eq:condition}`).
- `taniguchi_exists_normalized_dual`, `taniguchi_isotopy_dual_exists`,
  `taniguchi_isotopy_classification_lt`, `taniguchi_not_areIsotopic_of_k_ne`: complete Albert
  isotopy classification (Theorem `\label{thm:tani_isotopy}`).

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Proposition `\label{prop:2}` (centralizer order): `card_centralizerZR`.
  - Theorem `\label{thm:tani_isotopy}`: `not_dvd_relIndex_centralizerZR`,
    `taniguchi_isotopy_dual_exists`, `taniguchi_not_areIsotopic_of_k_ne`,
    `taniguchi_isotopy_classification_lt`.

## Formalization notes

- In `Proposition prop:2` (`taniguchi_sf_final_faruk.tex`, lines 437–438, 512, 527) and
  `Theorem thm:tani_isotopy` (lines 550–551), the printed statement writes $b'^{p^t}/b$ is a
  $(q+1)$-st power and $b = b'^{p^t}$ for the same $0 \le t \le m-1$ as $\alpha^{p^t}/\alpha'$,
  whereas Eq. (484) and line 506 of the proof give $b'^{p^{m-t}}/b$, i.e., $b^{p^t}/b'$ is a
  $(q+1)$-st power and $b' = b^{p^t}$. Formalized with $b^{p^t}/b'$ and $b' = b^{p^t}$ (see
  `Papers/arxiv_2207_13497/README.md` under `## Formalization Notes`).
- When $m = 4k$ and $a = 0$, the swapped anti-diagonal branch doubles $|C_{q,\alpha,0,b}|$ whenever
  it is nonempty (Proposition `\label{prop:2}`, line 443); `card_centralizerZR` accounts for both
  cases, and Condition `(C)` still holds because $p' > 2$.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

section CentralizerAndClassification

/-- In the multiplicative group `Fˣ` of a finite field `F`, the kernel of `x ↦ x ^ d` has
cardinality `Nat.gcd (Fintype.card F - 1) d`. -/
theorem card_powMonoidHom_units_ker (F : Type*) [Field F] [Fintype F] (d : ℕ) :
    Nat.card ↥(powMonoidHom d : Fˣ →* Fˣ).ker = Nat.gcd (Fintype.card F - 1) d := by
  classical
  let N := Fintype.card F - 1
  have hcard_u : Fintype.card Fˣ = N := Fintype.card_units F
  have h1_lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hN_pos : 0 < N := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = N := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  let g_gcd := Nat.gcd N d
  have hgcd_pos : 0 < g_gcd := Nat.gcd_pos_of_pos_left d hN_pos
  let q_step := N / g_gcd
  have hq_mul : g_gcd * q_step = N := Nat.mul_div_cancel' (Nat.gcd_dvd_left N d)
  have hq_pos : 0 < q_step := Nat.pos_of_ne_zero fun hq0 ↦ by
    rw [hq0, mul_zero] at hq_mul
    exact hN_pos.ne' hq_mul.symm
  obtain ⟨d', hd'⟩ := Nat.gcd_dvd_right N d
  have hcop : Nat.Coprime q_step d' := by
    have hc := Nat.coprime_div_gcd_div_gcd (m := N) (n := d) hgcd_pos
    have hd_div : d / g_gcd = d' := by
      rw [hd']
      exact Nat.mul_div_cancel_left d' hgcd_pos
    rwa [hd_div] at hc
  let powFin : Fin N ≃ Fˣ :=
    Equiv.ofBijective (fun j : Fin N ↦ g ^ j.val)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
        dsimp only at hij
        rcases le_total i.val j.val with hle | hle
        · have h1 : g ^ (j.val - i.val) = 1 := by
            apply mul_left_cancel (a := g ^ i.val)
            rw [← pow_add, Nat.add_sub_cancel' hle, hij, mul_one]
          have hdvd : N ∣ j.val - i.val := by
            have h' := orderOf_dvd_iff_pow_eq_one.mpr h1
            rwa [hord] at h'
          have hzero : j.val - i.val = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          exact Fin.ext (by omega)
        · have h1 : g ^ (i.val - j.val) = 1 := by
            apply mul_left_cancel (a := g ^ j.val)
            rw [← pow_add, Nat.add_sub_cancel' hle, ← hij, mul_one]
          have hdvd : N ∣ i.val - j.val := by
            have h' := orderOf_dvd_iff_pow_eq_one.mpr h1
            rwa [hord] at h'
          have hzero : i.val - j.val = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          exact Fin.ext (by omega), by simp [hcard_u]⟩)
  let eqv : Fin g_gcd ≃ ↥(powMonoidHom d : Fˣ →* Fˣ).ker :=
    { toFun := fun i ↦ ⟨g ^ (q_step * i.val), by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← pow_mul]
        have hmul : q_step * i.val * d = orderOf g * (i.val * d') := by
          rw [hord, ← hq_mul, hd']; ring
        rw [hmul, pow_mul, pow_orderOf_eq_one, one_pow]⟩
      invFun := fun u ↦
        let j := powFin.symm u.1
        ⟨j.val / q_step, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq_mul.symm ▸ j.isLt)⟩
      left_inv := fun i ↦ by
        apply Fin.ext
        have hj : powFin.symm (g ^ (q_step * i.val)) =
            ⟨q_step * i.val, by
              have hlt : i.val * q_step < g_gcd * q_step :=
                Nat.mul_lt_mul_of_pos_right i.isLt hq_pos
              rw [mul_comm] at hlt
              exact hq_mul ▸ hlt⟩ :=
          powFin.symm_apply_eq.mpr rfl
        simp [hj, Nat.mul_div_cancel_left _ hq_pos]
      right_inv := fun u ↦ by
        apply Subtype.ext
        let j := powFin.symm u.1
        have hj_eq : g ^ j.val = u.1 := powFin.apply_symm_apply u.1
        have hdvd_N : N ∣ j.val * d := by
          have hord_dvd : orderOf g ∣ j.val * d := by
            rw [orderOf_dvd_iff_pow_eq_one, pow_mul, hj_eq]
            exact u.2
          rwa [hord] at hord_dvd
        have hq_dvd : q_step ∣ j.val := by
          have h1 : g_gcd * q_step ∣ g_gcd * (j.val * d') := by
            convert hdvd_N using 1; rw [hd']; ring
          have h2 : q_step ∣ j.val * d' := Nat.dvd_of_mul_dvd_mul_left hgcd_pos h1
          exact hcop.dvd_of_dvd_mul_right h2
        change g ^ (q_step * (j.val / q_step)) = u.1
        rw [Nat.mul_div_cancel' hq_dvd, hj_eq] }
  rw [Nat.card_congr eqv.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

private def centralizerMkElem {p m k : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    {α a b : F} (hp : IsTaniguchiParam p m k F α a b)
    (u₂ : Fˣ)
    (γ₀ : (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker)
    (δ₀ : (powMonoidHom (p ^ k + 1) : Fˣ →* Fˣ).ker) :
    Autotopism (ZMod p) (TaniguchiMul F p k α a b) :=
  let hm : 0 < m := hp.pos_m
  let t₀ : Fin m := ⟨0, hm⟩
  let d₂u : Fˣ := if a = 0 then u₂ * δ₀.1 else u₂
  let a₃u : Fˣ := u₂ * γ₀.1
  let d₃u : Fˣ := d₂u * γ₀.1
  let a₁u : Fˣ := u₂ ^ (p ^ k + 1) * γ₀.1
  let d₁u : Fˣ := u₂ * d₃u ^ (p ^ (2 * k))
  have hp0 : p ≠ 0 := (Fact.out : Nat.Prime p).ne_zero
  have hq_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : Nat.Prime p).pos
  have hγ_pow : (γ₀.1 : F) ^ (p ^ k - 1) = 1 := congrArg Units.val γ₀.2
  have hγ_pk : (γ₀.1 : F) ^ (p ^ k) = (γ₀.1 : F) := by
    calc
      (γ₀.1 : F) ^ (p ^ k) = (γ₀.1 : F) ^ (p ^ k - 1) * (γ₀.1 : F) := by
        rw [← pow_succ, Nat.sub_add_cancel hq_ge1]
      _ = 1 * (γ₀.1 : F) := by rw [hγ_pow]
      _ = (γ₀.1 : F) := one_mul _
  have hγ_p2k : (γ₀.1 : F) ^ (p ^ (2 * k)) = (γ₀.1 : F) := by
    have h2k : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
    rw [h2k, pow_mul, hγ_pk, hγ_pk]
  have hd₂_pow : (d₂u : F) ^ (p ^ k + 1) = (u₂ : F) ^ (p ^ k + 1) := by
    by_cases ha0 : a = 0
    · simp only [d₂u, ha0, ↓reduceIte, Units.val_mul, mul_pow]
      have hδ : (δ₀.1 : F) ^ (p ^ k + 1) = 1 := congrArg Units.val δ₀.2
      rw [hδ, mul_one]
    · simp [d₂u, ha0]
  taniguchi_isotopy_of_eight_eqs hp (a₁u : F) (d₁u : F) (u₂ : F) (d₂u : F) (a₃u : F) (d₃u : F)
    a₁u.ne_zero d₁u.ne_zero u₂.ne_zero d₂u.ne_zero a₃u.ne_zero d₃u.ne_zero t₀
    (by simp [a₁u, a₃u, pow_succ]; ring)
    (by
      simp only [t₀, add_zero, a₁u, a₃u, Units.val_pow_eq_pow_val,
        Units.val_mul, mul_pow, hγ_pk]; ring)
    (by
      by_cases ha0 : a = 0
      · simp [ha0, hp0]
      · simp only [ha0, ↓reduceIte, t₀, pow_zero, pow_one,
          a₁u, d₂u, d₃u, Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, hγ_pk,
          pow_succ]; ring)
    (by
      by_cases ha0 : a = 0
      · simp [ha0, hp0]
      · simp only [ha0, ↓reduceIte, t₀, pow_zero, pow_one, add_zero,
          a₁u, d₂u, a₃u, Units.val_pow_eq_pow_val, Units.val_mul, pow_succ]; ring)
    (by
      simp only [t₀, pow_zero, pow_one, a₁u, d₃u, Units.val_pow_eq_pow_val, Units.val_mul]
      calc
        (u₂ : F) ^ (p ^ k + 1) * (γ₀.1 : F) * b =
            b * ((d₂u : F) ^ (p ^ k + 1) * (γ₀.1 : F)) := by rw [hd₂_pow]; ring
        _ = b * ((d₂u : F) ^ (p ^ k) * ((d₂u : F) * (γ₀.1 : F))) := by
            rw [pow_succ (d₂u : F)]; ring
        _ = b * (d₂u : F) ^ (p ^ k) * ((d₂u : F) * (γ₀.1 : F)) := by ring)
    (by
      simp only [t₀, pow_zero, pow_one, a₁u, d₃u, Units.val_pow_eq_pow_val, Units.val_mul]
      calc
        (u₂ : F) ^ (p ^ k + 1) * (γ₀.1 : F) * b * α =
            b * α * ((d₂u : F) ^ (p ^ k + 1) * (γ₀.1 : F)) := by rw [hd₂_pow]; ring
        _ = b * α * ((d₂u : F) * ((d₂u : F) * (γ₀.1 : F)) ^ (p ^ k)) := by
            rw [mul_pow, hγ_pk, pow_succ' (d₂u : F)]; ring
        _ = b * α * (d₂u : F) * ((d₂u : F) * (γ₀.1 : F)) ^ (p ^ k) := by ring)
    (by simp [d₁u])
    (by
      simp only [d₁u, a₃u, d₃u, Units.val_pow_eq_pow_val,
        Units.val_mul, mul_pow, hγ_p2k]; ring)

private lemma centralizerMkElem_mem {p m k p' : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    {α a b : F} (hp : IsTaniguchiParam p m k F α a b)
    (u₂ : Fˣ)
    (γ₀ : (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker)
    (δ₀ : (powMonoidHom (p ^ k + 1) : Fˣ →* Fˣ).ker) :
    centralizerMkElem hp u₂ γ₀ δ₀ ∈ centralizerZR (p := p) (k := k) α a b p' := by
  rw [centralizerZR_def, Subgroup.mem_centralizer_iff]
  rintro _ ⟨s, _, rfl⟩
  refine NonAssocRing.Isotopy.ext ?_ ?_ ?_
  · refine LinearEquiv.ext fun z ↦ ?_
    rcases z with ⟨⟨x, y⟩⟩
    apply TaniguchiMul.ext_iff.mpr
    simp only [LinearEquiv.trans_apply, autotopism_mul_left, gammaHom_apply,
      gammaAutotopism_apply_left, centralizerMkElem, taniguchi_isotopy_of_eight_eqs_left,
      diagMonomialTaniguchiEquiv_apply_toProd, pow_zero, pow_one]
    ring
  · refine LinearEquiv.ext fun z ↦ ?_
    rcases z with ⟨⟨x, y⟩⟩
    apply TaniguchiMul.ext_iff.mpr
    simp only [LinearEquiv.trans_apply, autotopism_mul_right, gammaHom_apply,
      gammaAutotopism_apply_right, centralizerMkElem, taniguchi_isotopy_of_eight_eqs_right,
      diagMonomialTaniguchiEquiv_apply_toProd, pow_zero, pow_one]
    ring
  · refine LinearEquiv.ext fun z ↦ ?_
    rcases z with ⟨⟨x, y⟩⟩
    apply TaniguchiMul.ext_iff.mpr
    simp only [LinearEquiv.trans_apply, autotopism_mul_out, gammaHom_apply,
      gammaAutotopism_apply_out, centralizerMkElem, taniguchi_isotopy_of_eight_eqs_out,
      diagMonomialTaniguchiEquiv_apply_toProd, pow_zero, pow_one]
    ring

private lemma centralizerMkElem_subfn12 {p m k : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    {α a b : F} (hp : IsTaniguchiParam p m k F α a b)
    (u₂ : Fˣ)
    (γ₀ : (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker)
    (δ₀ : (powMonoidHom (p ^ k + 1) : Fˣ →* Fˣ).ker) :
    subfn12 (conjByToProd (centralizerMkElem hp u₂ γ₀ δ₀).left.toLinearMap) = 0 := by
  ext y
  simp only [subfn12_apply, conjByToProd_apply, LinearEquiv.coe_toLinearMap, centralizerMkElem,
    taniguchi_isotopy_of_eight_eqs_left, diagMonomialTaniguchiEquiv_apply_toProd,
    pow_zero, pow_one, mul_zero, LinearMap.zero_apply]

private lemma centralizerMkElem_injective {p m k : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    {α a b : F} (hp : IsTaniguchiParam p m k F α a b)
    (u₂ u₂' : Fˣ)
    (γ₀ γ₀' : (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker)
    (δ₀ δ₀' : (powMonoidHom (p ^ k + 1) : Fˣ →* Fˣ).ker)
    (hδ : a ≠ 0 → δ₀ = 1) (hδ' : a ≠ 0 → δ₀' = 1)
    (heq : centralizerMkElem hp u₂ γ₀ δ₀ = centralizerMkElem hp u₂' γ₀' δ₀') :
    u₂ = u₂' ∧ γ₀ = γ₀' ∧ δ₀ = δ₀' := by
  have hL1 := congrArg (fun g ↦ (g.left ⟨(1, 0)⟩).toProd.1) heq
  have hR1 := congrArg (fun g ↦ (g.right ⟨(1, 0)⟩).toProd.1) heq
  have hL2 := congrArg (fun g ↦ (g.left ⟨(0, 1)⟩).toProd.2) heq
  simp only [centralizerMkElem, taniguchi_isotopy_of_eight_eqs_left,
    taniguchi_isotopy_of_eight_eqs_right, diagMonomialTaniguchiEquiv_apply_toProd,
    pow_zero, pow_one, mul_one] at hL1 hR1 hL2
  have hu_eq : u₂ = u₂' := Units.ext hL1
  subst hu_eq
  have hγ_eq : γ₀ = γ₀' := Subtype.ext (Units.ext (mul_left_cancel₀ u₂.ne_zero hR1))
  subst hγ_eq
  refine ⟨rfl, rfl, ?_⟩
  by_cases ha0 : a = 0
  · simp only [ha0, ↓reduceIte, Units.val_mul] at hL2
    exact Subtype.ext (Units.ext (mul_left_cancel₀ u₂.ne_zero hL2))
  · rw [hδ ha0, hδ' ha0]

private lemma centralizerZR_first_step {p m k p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b : F}
    (hp : IsTaniguchiParam p m k F α a b) (hk : 2 * k < m)
    (hzsig : p.IsZsigmondyPrime m p')
    (γ : Autotopism (ZMod p) (TaniguchiMul F p k α a b))
    (hγ : γ ∈ centralizerZR (p := p) (k := k) α a b p') :
    (∃ (a₁ d₁ a₂ d₂ a₃ d₃ : F) (t : Fin m),
        a₁ ≠ 0 ∧ d₁ ≠ 0 ∧ a₂ ≠ 0 ∧ d₂ ≠ 0 ∧ a₃ ≠ 0 ∧ d₃ ≠ 0 ∧
        conjByToProd γ.out.toLinearMap =
          blockLinearMap (monomialLinearMap p F a₁ t.val) 0 0 (monomialLinearMap p F d₁ t.val) ∧
        conjByToProd γ.left.toLinearMap =
          blockLinearMap (monomialLinearMap p F a₂ t.val) 0 0 (monomialLinearMap p F d₂ t.val) ∧
        conjByToProd γ.right.toLinearMap =
          blockLinearMap (monomialLinearMap p F a₃ t.val) 0 0 (monomialLinearMap p F d₃ t.val)) ∨
     (m = 4 * k ∧ a = 0 ∧
      ∃ (a₁ d₁ b₂ c₂ b₃ c₃ : F) (t : Fin m),
        a₁ ≠ 0 ∧ d₁ ≠ 0 ∧ b₂ ≠ 0 ∧ c₂ ≠ 0 ∧ b₃ ≠ 0 ∧ c₃ ≠ 0 ∧
        conjByToProd γ.out.toLinearMap =
          blockLinearMap (monomialLinearMap p F a₁ t.val) 0 0
            (monomialLinearMap p F d₁ (t.val + 2 * k)) ∧
        conjByToProd γ.left.toLinearMap =
          blockLinearMap 0 (monomialLinearMap p F b₂ t.val) (monomialLinearMap p F c₂ t.val) 0 ∧
        conjByToProd γ.right.toLinearMap =
          blockLinearMap 0 (monomialLinearMap p F b₃ t.val)
            (monomialLinearMap p F c₃ t.val) 0) := by
  have hm : 0 < m := hp.pos_m
  have hcard : Fintype.card F = p ^ m := hp.card_eq
  let t₀ : Fin m := ⟨0, hm⟩
  have hL_cent : (TaniguchiMul.toProdLinearEquiv (ZMod p)).symm.trans
      (γ.left.trans (TaniguchiMul.toProdLinearEquiv (ZMod p))) ∈
      Subgroup.centralizer (SRSubgroup p F p') := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨s, hs, rfl⟩
    have hcomm := (Subgroup.mem_centralizer_iff.mp hγ) (gammaAutotopism α a b s) ⟨s, hs, rfl⟩
    have hl := congrArg NonAssocRing.Isotopy.left hcomm
    ext1 ⟨x, y⟩
    have hz := DFunLike.congr_fun hl ((TaniguchiMul.toProdLinearEquiv (ZMod p)).symm (x, y))
    simp only [mul_apply_eq_comp, LinearEquiv.trans_apply, diagSameHom_apply,
      diagLinearEquiv_apply, autotopism_mul_left,
      gammaAutotopism_apply_left, TaniguchiMul.toProdLinearEquiv_symm_apply,
      TaniguchiMul.toProdLinearEquiv_apply] at hz ⊢
    exact congrArg (TaniguchiMul.toProdLinearEquiv (ZMod p)) hz
  have hR_cent : (TaniguchiMul.toProdLinearEquiv (ZMod p)).symm.trans
      (γ.right.trans (TaniguchiMul.toProdLinearEquiv (ZMod p))) ∈
      Subgroup.centralizer (SRSubgroup p F p') := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨s, hs, rfl⟩
    have hcomm := (Subgroup.mem_centralizer_iff.mp hγ) (gammaAutotopism α a b s) ⟨s, hs, rfl⟩
    have hr := congrArg NonAssocRing.Isotopy.right hcomm
    ext1 ⟨x, y⟩
    have hz := DFunLike.congr_fun hr ((TaniguchiMul.toProdLinearEquiv (ZMod p)).symm (x, y))
    simp only [mul_apply_eq_comp, LinearEquiv.trans_apply, diagSameHom_apply,
      diagLinearEquiv_apply, autotopism_mul_right,
      gammaAutotopism_apply_right, TaniguchiMul.toProdLinearEquiv_symm_apply,
      TaniguchiMul.toProdLinearEquiv_apply] at hz ⊢
    exact congrArg (TaniguchiMul.toProdLinearEquiv (ZMod p)) hz
  obtain ⟨c₁, c₂, c₃, c₄, hcL⟩ :=
    (mem_centralizer_SRSubgroup_iff hcard hm hzsig _).mp hL_cent
  obtain ⟨e₁, e₂, e₃, e₄, hcR⟩ :=
    (mem_centralizer_SRSubgroup_iff hcard hm hzsig _).mp hR_cent
  have hcL' : conjByToProd γ.left.toLinearMap =
      blockLinearMap (monomialLinearMap p F c₁ t₀.val) (monomialLinearMap p F c₂ t₀.val)
        (monomialLinearMap p F c₃ t₀.val) (monomialLinearMap p F c₄ t₀.val) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    have h := DFunLike.congr_fun hcL (x, y)
    simpa [conjByToProd_apply, blockLinearMap_apply, monomialLinearMap_apply,
      mulByLinearMap_apply, t₀] using h
  have hcR' : conjByToProd γ.right.toLinearMap =
      blockLinearMap (monomialLinearMap p F e₁ t₀.val) (monomialLinearMap p F e₂ t₀.val)
        (monomialLinearMap p F e₃ t₀.val) (monomialLinearMap p F e₄ t₀.val) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    have h := DFunLike.congr_fun hcR (x, y)
    simpa [conjByToProd_apply, blockLinearMap_apply, monomialLinearMap_apply,
      mulByLinearMap_apply, t₀] using h
  obtain ⟨_, hdiag | ⟨hm4, ha0, _, a₁, d₁, b₂, c₂', b₃, c₃', t, ha₁, hd₁, hb₂, hc₂, hb₃, hc₃,
    hN, hL', hM'⟩⟩ :=
    isotopy_monomial_reduction_firststep hp hp hk (by omega) γ
      ⟨c₁, c₂, c₃, c₄, t₀, hcL'⟩ ⟨e₁, e₂, e₃, e₄, t₀, hcR'⟩
  · exact Or.inl hdiag
  · exact Or.inr
      ⟨hm4, ha0, a₁, d₁, b₂, c₂', b₃, c₃', t, ha₁, hd₁, hb₂, hc₂, hb₃, hc₃, hN, hL', hM'⟩

private lemma centralizerZR_diag_decomp {p m k p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p] [Algebra (ZMod p) F]
    {α a b : F} (hp : IsTaniguchiParam p m k F α a b) (hk : 2 * k < m)
    (hzsig : p.IsZsigmondyPrime m p')
    (γ : Autotopism (ZMod p) (TaniguchiMul F p k α a b))
    (hγ : γ ∈ centralizerZR (p := p) (k := k) α a b p')
    (hsub12 : subfn12 (conjByToProd γ.left.toLinearMap) = 0) :
    ∃ (u₂ : Fˣ)
      (γ₀ : (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker)
      (δ₀ : (powMonoidHom (p ^ k + 1) : Fˣ →* Fˣ).ker),
      (a ≠ 0 → δ₀ = 1) ∧ γ = centralizerMkElem hp u₂ γ₀ δ₀ := by
  have hm : 0 < m := hp.pos_m
  have hcard : Fintype.card F = p ^ m := hp.card_eq
  have hq_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : Nat.Prime p).pos
  have hpow_sub : ∀ z : F, z ≠ 0 → z ^ (p ^ k - 1) * z = z ^ (p ^ k) := fun z _ ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hq_ge1]
  let t₀ : Fin m := ⟨0, hm⟩
  have hL_cent : (TaniguchiMul.toProdLinearEquiv (ZMod p)).symm.trans
      (γ.left.trans (TaniguchiMul.toProdLinearEquiv (ZMod p))) ∈
      Subgroup.centralizer (SRSubgroup p F p') := by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨s, hs, rfl⟩
    have hcomm := (Subgroup.mem_centralizer_iff.mp hγ) (gammaAutotopism α a b s) ⟨s, hs, rfl⟩
    have hl := congrArg NonAssocRing.Isotopy.left hcomm
    ext1 ⟨x, y⟩
    have hz := DFunLike.congr_fun hl ((TaniguchiMul.toProdLinearEquiv (ZMod p)).symm (x, y))
    simp only [mul_apply_eq_comp, LinearEquiv.trans_apply, diagSameHom_apply,
      diagLinearEquiv_apply, autotopism_mul_left,
      gammaAutotopism_apply_left, TaniguchiMul.toProdLinearEquiv_symm_apply,
      TaniguchiMul.toProdLinearEquiv_apply] at hz ⊢
    exact congrArg (TaniguchiMul.toProdLinearEquiv (ZMod p)) hz
  obtain ⟨c₁, _, _, _, hcL⟩ :=
    (mem_centralizer_SRSubgroup_iff hcard hm hzsig _).mp hL_cent
  obtain ⟨a₁, d₁, a₂, d₂, a₃, d₃, t, ha₁, hd₁, ha₂, hd₂, ha₃, hd₃, hN, hL', hM'⟩ |
    ⟨_, _, _, _, b₂, _, _, _, t, _, _, hb₂, _, _, _, _, hL', _⟩ :=
    centralizerZR_first_step hp hk hzsig γ hγ
  · have ht0 : t = t₀ := by
      by_contra hne
      have h1 : monomialLinearMap p F c₁ 0 = monomialLinearMap p F a₂ t.val := by
        refine LinearMap.ext fun x ↦ ?_
        have hhc := congrArg Prod.fst (DFunLike.congr_fun hcL (x, 0))
        have hhL := congrArg Prod.fst (DFunLike.congr_fun hL' (x, 0))
        simpa [conjByToProd_apply, blockLinearMap_apply, monomialLinearMap_apply,
          mulByLinearMap_apply] using hhc.symm.trans hhL
      have hlin : (fun i : Fin m ↦ (if i = t₀ then c₁ else if i = t then -a₂ else 0)) = 0 := by
        refine frob_coeff_eq_zero_of_forall_eval_eq_zero F hcard _ fun x ↦ ?_
        have hx := DFunLike.congr_fun h1 x
        simp only [monomialLinearMap_apply] at hx
        rw [Finset.sum_eq_add t₀ t (Ne.symm hne)]
        · simp only [↓reduceIte, hne, t₀, pow_zero, pow_one] at hx ⊢
          linear_combination hx
        · intro i _ hne12; simp [hne12.1, hne12.2]
        · exact absurd (Finset.mem_univ t₀)
        · exact absurd (Finset.mem_univ t)
      have hf := congrFun hlin t
      simp only [hne, ↓reduceIte] at hf
      exact ha₂ (neg_eq_zero.mp hf)
    subst ht0
    obtain ⟨eq_l1, _, eq_l3, _, eq_r1, eq_r2, eq_r3, eq_r4⟩ :=
      taniguchi_diagonal_eight_eqs hp hk γ a₁ d₁ a₂ d₂ a₃ d₃ t₀ hN hL' hM'
    simp only [t₀, pow_zero, pow_one] at eq_l1 eq_l3 eq_r1 eq_r2 eq_r3 eq_r4
    have hγ_val : (a₃ / a₂) ^ (p ^ k - 1) = 1 := by
      have h1 : d₂ ^ (p ^ k) * d₃ * α = α * (d₂ * d₃ ^ (p ^ k)) := by
        have he := eq_r2; rw [eq_r1] at he
        exact mul_left_cancel₀ hp.b_ne_zero (by convert he using 1 <;> ring)
      have h2 : (d₃ / d₂) ^ (p ^ k - 1) = 1 := by
        have h3 : d₂ ^ (p ^ k) * d₃ = d₂ * d₃ ^ (p ^ k) :=
          mul_left_cancel₀ hp.alpha_ne_zero (by convert h1 using 1; ring)
        have h4 : (d₂ ^ (p ^ k - 1) * d₂) * d₃ = d₂ * (d₃ ^ (p ^ k - 1) * d₃) := by
          rw [hpow_sub d₂ hd₂, hpow_sub d₃ hd₃, h3]
        have h5 : d₂ ^ (p ^ k - 1) = d₃ ^ (p ^ k - 1) := by
          apply mul_right_cancel₀ hd₂
          apply mul_right_cancel₀ hd₃
          calc
            (d₂ ^ (p ^ k - 1) * d₂) * d₃ = d₂ * (d₃ ^ (p ^ k - 1) * d₃) := h4
            _ = (d₃ ^ (p ^ k - 1) * d₂) * d₃ := by ring
        rw [div_pow, h5, div_self (pow_ne_zero _ hd₃)]
      have hA_D : a₃ / a₂ = (d₃ / d₂) ^ (p ^ (2 * k)) := by
        have he := eq_r3.symm.trans eq_r4
        rw [div_pow]; field_simp [ha₂, hd₂]; exact he.symm
      have hd_pk : (d₃ / d₂) ^ (p ^ k) = d₃ / d₂ := by
        rw [← hpow_sub _ (div_ne_zero hd₃ hd₂), h2, one_mul]
      have hd_eq : a₃ / a₂ = d₃ / d₂ := by
        have h2k : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
        rw [hA_D, h2k, pow_mul, hd_pk, hd_pk]
      rw [hd_eq, h2]
    have hd_eq : a₃ / a₂ = d₃ / d₂ := by
      have hA_D : a₃ / a₂ = (d₃ / d₂) ^ (p ^ (2 * k)) := by
        have he := eq_r3.symm.trans eq_r4
        rw [div_pow]; field_simp [ha₂, hd₂]; exact he.symm
      have hγ_pk : (a₃ / a₂) ^ (p ^ k) = a₃ / a₂ := by
        rw [← hpow_sub _ (div_ne_zero ha₃ ha₂), hγ_val, one_mul]
      have h2k : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
      have hd_p2k : ((d₃ / d₂) ^ (p ^ (2 * k))) ^ (p ^ k) = (d₃ / d₂) ^ (p ^ (2 * k)) := by
        rw [← hA_D]; exact hγ_pk
      have hp_m : (d₃ / d₂) ^ (p ^ k) = d₃ / d₂ := by
        have hpow := congrArg (fun z : F ↦ z ^ (p ^ (m - 2 * k))) hd_p2k
        have hsum : 2 * k + (m - 2 * k) = m := by omega
        have hsum2 : (2 * k + k) + (m - 2 * k) = m + k := by omega
        have hlhs : (((d₃ / d₂) ^ (p ^ (2 * k))) ^ (p ^ k)) ^ (p ^ (m - 2 * k)) =
            ((d₃ / d₂) ^ (p ^ m)) ^ (p ^ k) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← add_assoc, hsum2, pow_add, pow_mul]
        have hrhs : ((d₃ / d₂) ^ (p ^ (2 * k))) ^ (p ^ (m - 2 * k)) =
            (d₃ / d₂) ^ (p ^ m) := by
          rw [← pow_mul, ← pow_add, hsum]
        rw [hlhs, hrhs, hp.pow_prime_pow_m] at hpow
        exact hpow
      rw [hA_D, h2k, pow_mul, hp_m, hp_m]
    have hd_rel : (d₂ / a₂) ^ (p ^ k + 1) = 1 := by
      have h1 : b * (a₂ ^ (p ^ k) * a₃) = b * (d₂ ^ (p ^ k) * d₃) := by
        calc
          b * (a₂ ^ (p ^ k) * a₃) = a₁ * b := by rw [eq_l1]; ring
          _ = b * d₂ ^ (p ^ k) * d₃ := eq_r1
          _ = b * (d₂ ^ (p ^ k) * d₃) := by ring
      have h2 := mul_left_cancel₀ hp.b_ne_zero h1
      have hd_mul : a₃ * d₂ = d₃ * a₂ := (div_eq_div_iff ha₂ hd₂).mp hd_eq
      have h3 : a₂ ^ (p ^ k) * (a₃ * d₂) = (d₂ ^ (p ^ k) * d₃) * d₂ := by
        calc
          a₂ ^ (p ^ k) * (a₃ * d₂) = (a₂ ^ (p ^ k) * a₃) * d₂ := by ring
          _ = (d₂ ^ (p ^ k) * d₃) * d₂ := by rw [h2]
      rw [hd_mul] at h3
      have h4 : d₂ * d₂ ^ (p ^ k) = a₂ * a₂ ^ (p ^ k) := by
        apply mul_left_cancel₀ hd₃
        calc
          d₃ * (d₂ * d₂ ^ (p ^ k)) = (d₂ ^ (p ^ k) * d₃) * d₂ := by ring
          _ = a₂ ^ (p ^ k) * (d₃ * a₂) := h3.symm
          _ = d₃ * (a₂ * a₂ ^ (p ^ k)) := by ring
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ ha₂), pow_succ' d₂, pow_succ' a₂]
      exact h4
    let u₂ : Fˣ := Units.mk0 a₂ ha₂
    let γ₀ : (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker :=
      ⟨Units.mk0 (a₃ / a₂) (div_ne_zero ha₃ ha₂), by ext; exact hγ_val⟩
    let δ₀ : (powMonoidHom (p ^ k + 1) : Fˣ →* Fˣ).ker :=
      if ha0 : a = 0 then
        ⟨Units.mk0 (d₂ / a₂) (div_ne_zero hd₂ ha₂), by ext; exact hd_rel⟩
      else 1
    refine ⟨u₂, γ₀, δ₀, fun ha0 ↦ by simp [δ₀, ha0], ?_⟩
    have hd₂_eq : (if a = 0 then (u₂ * δ₀.1 : Fˣ) else u₂ : Fˣ) = Units.mk0 d₂ hd₂ := by
      by_cases ha0 : a = 0
      · ext; simp [δ₀, ha0, u₂, mul_div_cancel₀ _ ha₂]
      · simp only [ha0, ↓reduceIte]
        have he : a₂ ^ (p ^ k) * a₃ = a₂ * d₃ ^ (p ^ k) :=
          mul_left_cancel₀ ha0 (by rw [← eq_l1]; linear_combination eq_l3)
        have hstep : a₂ ^ (p ^ k) * (a₃ * d₂) = a₂ * d₃ ^ (p ^ k) * d₂ := by
          linear_combination d₂ * he
        have hd_mul : a₃ * d₂ = d₃ * a₂ := (div_eq_div_iff ha₂ hd₂).mp hd_eq
        rw [hd_mul] at hstep
        have hd₃_pk : d₃ ^ (p ^ k) = d₂ ^ (p ^ k) * (d₃ / d₂) := by
          have h1 : (d₃ / d₂) ^ (p ^ k) = d₃ / d₂ := by
            rw [← hpow_sub _ (div_ne_zero hd₃ hd₂), ← hd_eq, hγ_val, one_mul]
          rw [div_pow] at h1; field_simp [hd₂] at h1 ⊢; exact h1
        rw [hd₃_pk] at hstep
        have hpow_eq : d₂ ^ (p ^ k) = a₂ ^ (p ^ k) := by
          apply mul_left_cancel₀ ha₂
          apply mul_left_cancel₀ hd₃
          calc
            d₃ * (a₂ * d₂ ^ (p ^ k))
              = a₂ * (d₂ ^ (p ^ k) * (d₃ / d₂)) * d₂ := by field_simp [hd₂]
            _ = a₂ ^ (p ^ k) * (d₃ * a₂) := hstep.symm
            _ = d₃ * (a₂ * a₂ ^ (p ^ k)) := by ring
        have hfin := congrArg (fun z : F ↦ z ^ (p ^ (m - k))) hpow_eq
        simp only [← pow_mul, ← pow_add] at hfin
        have hsum : k + (m - k) = m := by omega
        rw [hsum, hp.pow_prime_pow_m, hp.pow_prime_pow_m] at hfin
        exact Units.ext hfin.symm
    have ha₃_eq : (u₂ * γ₀.1 : Fˣ) = Units.mk0 a₃ ha₃ := by
      ext; simp [u₂, γ₀, mul_div_cancel₀ _ ha₂]
    have hd₃_eq : ((if a = 0 then u₂ * δ₀.1 else u₂) * γ₀.1 : Fˣ) = Units.mk0 d₃ hd₃ := by
      rw [hd₂_eq]; ext; simp [γ₀, hd_eq, mul_div_cancel₀ _ hd₂]
    have ha₁_eq : (u₂ ^ (p ^ k + 1) * γ₀.1 : Fˣ) = Units.mk0 a₁ ha₁ := by
      ext; simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, u₂, γ₀]
      rw [eq_l1, pow_succ a₂]; field_simp [ha₂]
    have hd₁_eq : (u₂ * ((if a = 0 then u₂ * δ₀.1 else u₂) * γ₀.1) ^ (p ^ (2 * k)) : Fˣ) =
        Units.mk0 d₁ hd₁ := by
      rw [hd₃_eq]; ext; simp [u₂, eq_r3]
    refine NonAssocRing.Isotopy.ext ?_ ?_ ?_
    · refine LinearEquiv.ext fun z ↦ ?_; rcases z with ⟨⟨x, y⟩⟩
      have hz := DFunLike.congr_fun hL' (x, y)
      apply TaniguchiMul.ext_iff.mpr
      simp only [centralizerMkElem, taniguchi_isotopy_of_eight_eqs_left,
        diagMonomialTaniguchiEquiv_apply_toProd, hd₂_eq, Units.val_mk0, u₂]
      simpa [conjByToProd_apply, blockLinearMap_apply, monomialLinearMap_apply, t₀] using hz
    · refine LinearEquiv.ext fun z ↦ ?_; rcases z with ⟨⟨x, y⟩⟩
      have hz := DFunLike.congr_fun hM' (x, y)
      apply TaniguchiMul.ext_iff.mpr
      simp only [centralizerMkElem, taniguchi_isotopy_of_eight_eqs_right,
        diagMonomialTaniguchiEquiv_apply_toProd, ha₃_eq, hd₃_eq, Units.val_mk0]
      simpa [conjByToProd_apply, blockLinearMap_apply, monomialLinearMap_apply, t₀] using hz
    · refine LinearEquiv.ext fun z ↦ ?_; rcases z with ⟨⟨x, y⟩⟩
      have hz := DFunLike.congr_fun hN (x, y)
      apply TaniguchiMul.ext_iff.mpr
      simp only [centralizerMkElem, taniguchi_isotopy_of_eight_eqs_out,
        diagMonomialTaniguchiEquiv_apply_toProd, ha₁_eq, hd₁_eq, Units.val_mk0]
      simpa [conjByToProd_apply, blockLinearMap_apply, monomialLinearMap_apply, t₀] using hz
  · exfalso
    have h1 := DFunLike.congr_fun hsub12 (1 : F)
    rw [hL', subfn12_blockLinearMap, monomialLinearMap_apply, one_pow, mul_one] at h1
    exact hb₂ h1

/-- Order of the centralizer `C_{q, α, a, b}` (`Proposition prop:2`):
for `0 < k < m / 2`, let
`N₀ = (p ^ gcd(k, m) - 1) * (p ^ m - 1)` when `a ≠ 0` and
`N₀ = (p ^ gcd(k, m) - 1) * (p ^ m - 1) * gcd(p ^ m - 1, p ^ k + 1)` when `a = 0`.
Then `|C_{q, α, a, b}| = N₀`, or `m = 4 * k ∧ a = 0` and `|C_{q, α, a, b}| = 2 * N₀`. -/
theorem card_centralizerZR {p m k p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b : F}
    (hp : IsTaniguchiParam p m k F α a b) (hk : 2 * k < m)
    (hzsig : p.IsZsigmondyPrime m p') :
    (a = 0 →
      let N₀ := (p ^ Nat.gcd k m - 1) * (p ^ m - 1) * Nat.gcd (p ^ m - 1) (p ^ k + 1)
      Nat.card ↥(centralizerZR (p := p) (k := k) α a b p') = N₀ ∨
        (m = 4 * k ∧ Nat.card ↥(centralizerZR (p := p) (k := k) α a b p') = 2 * N₀)) ∧
    (a ≠ 0 →
      Nat.card ↥(centralizerZR (p := p) (k := k) α a b p') =
        (p ^ Nat.gcd k m - 1) * (p ^ m - 1)) := by
  classical
  let N₀ : ℕ := if a = 0 then
      (p ^ Nat.gcd k m - 1) * (p ^ m - 1) * Nat.gcd (p ^ m - 1) (p ^ k + 1)
    else
      (p ^ Nat.gcd k m - 1) * (p ^ m - 1)
  have hcard : Fintype.card F = p ^ m := hp.card_eq
  let K₁ := (powMonoidHom (p ^ k - 1) : Fˣ →* Fˣ).ker
  let K₂ := (powMonoidHom (p ^ k + 1) : Fˣ →* Fˣ).ker
  have hK₁_card : Nat.card ↥K₁ = p ^ Nat.gcd k m - 1 := by
    rw [card_powMonoidHom_units_ker, hcard, Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_comm]
  have hK₂_card : Nat.card ↥K₂ = Nat.gcd (p ^ m - 1) (p ^ k + 1) := by
    rw [card_powMonoidHom_units_ker, hcard]
  have hU_card : Nat.card Fˣ = p ^ m - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have : Finite (TaniguchiMul F p k α a b ≃ₗ[ZMod p] TaniguchiMul F p k α a b) :=
    Finite.of_injective
      (fun g : TaniguchiMul F p k α a b ≃ₗ[ZMod p] TaniguchiMul F p k α a b ↦
        (g : TaniguchiMul F p k α a b → TaniguchiMul F p k α a b))
      DFunLike.coe_injective
  have : Finite (Autotopism (ZMod p) (TaniguchiMul F p k α a b)) :=
    Finite.of_injective Autotopism.toGLProd Autotopism.toGLProd_injective
  let C := ↥(centralizerZR (p := p) (k := k) α a b p')
  let isDiag : C → Prop := fun g ↦ subfn12 (conjByToProd g.1.left.toLinearMap) = 0
  let C_diag := {g : C // isDiag g}
  let C_anti := {g : C // ¬ isDiag g}
  have hC_diag_card : Nat.card C_diag = N₀ := by
    dsimp [N₀]
    split_ifs with ha0
    · let f : Fˣ × K₁ × K₂ → C_diag := fun x ↦
        ⟨⟨centralizerMkElem hp x.1 x.2.1 x.2.2, centralizerMkElem_mem hp x.1 x.2.1 x.2.2⟩,
          centralizerMkElem_subfn12 hp x.1 x.2.1 x.2.2⟩
      have hbij : Function.Bijective f := by
        constructor
        · intro x₁ x₂ heq
          have heq' : centralizerMkElem hp x₁.1 x₁.2.1 x₁.2.2 =
              centralizerMkElem hp x₂.1 x₂.2.1 x₂.2.2 :=
            congrArg (fun z : C_diag ↦ z.1.1) heq
          obtain ⟨h1, h2, h3⟩ := centralizerMkElem_injective hp _ _ _ _ _ _
            (fun h0 ↦ absurd ha0 h0) (fun h0 ↦ absurd ha0 h0) heq'
          exact Prod.ext h1 (Prod.ext h2 h3)
        · rintro ⟨⟨γ, hγ⟩, hmem⟩
          obtain ⟨u₂, γ₀, δ₀, _, hγ_eq⟩ := centralizerZR_diag_decomp hp hk hzsig γ hγ hmem
          exact ⟨(u₂, γ₀, δ₀), Subtype.ext (Subtype.ext hγ_eq.symm)⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Nat.card_prod,
        hK₁_card, hK₂_card, hU_card]
      ring
    · let f : Fˣ × K₁ → C_diag := fun x ↦
        ⟨⟨centralizerMkElem hp x.1 x.2 1, centralizerMkElem_mem hp x.1 x.2 1⟩,
          centralizerMkElem_subfn12 hp x.1 x.2 1⟩
      have hbij : Function.Bijective f := by
        constructor
        · intro x₁ x₂ heq
          have heq' : centralizerMkElem hp x₁.1 x₁.2 1 =
              centralizerMkElem hp x₂.1 x₂.2 1 :=
            congrArg (fun z : C_diag ↦ z.1.1) heq
          obtain ⟨h1, h2, _⟩ := centralizerMkElem_injective hp _ _ _ _ _ _
            (fun _ ↦ rfl) (fun _ ↦ rfl) heq'
          exact Prod.ext h1 h2
        · rintro ⟨⟨γ, hγ⟩, hmem⟩
          obtain ⟨u₂, γ₀, δ₀, hδ1, hγ_eq⟩ := centralizerZR_diag_decomp hp hk hzsig γ hγ hmem
          have hδ_one : δ₀ = 1 := hδ1 ha0
          cases hδ_one
          exact ⟨(u₂, γ₀), Subtype.ext (Subtype.ext hγ_eq.symm)⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, hK₁_card, hU_card]
      ring
  have hsum_card : Nat.card C = Nat.card C_diag + Nat.card C_anti := by
    let eqv : C ≃ C_diag ⊕ C_anti :=
      { toFun := fun g ↦ if h : isDiag g then Sum.inl ⟨g, h⟩ else Sum.inr ⟨g, h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun g ↦ by by_cases h : isDiag g <;> simp [h]
        right_inv := fun x ↦ by rcases x with ⟨g, h⟩ | ⟨g, h⟩ <;> simp [h] }
    rw [Nat.card_congr eqv, Nat.card_sum]
  rcases isEmpty_or_nonempty C_anti with hemp | ⟨⟨g₀, hg₀⟩⟩
  · have hanti0 : Nat.card C_anti = 0 := Nat.card_eq_zero.mpr (Or.inl hemp)
    have htot : Nat.card C = N₀ := by rw [hsum_card, hanti0, add_zero, hC_diag_card]
    refine ⟨fun ha0 ↦ Or.inl ?_, fun ha0 ↦ ?_⟩
    · simpa [N₀, ha0] using htot
    · simpa [N₀, ha0] using htot
  · have hg₀_anti : ∀ g : C_anti, m = 4 * k ∧ a = 0 ∧
        ∃ (b₂ c₂ : F) (t : Fin m), b₂ ≠ 0 ∧ c₂ ≠ 0 ∧
          conjByToProd g.1.1.left.toLinearMap =
            blockLinearMap 0 (monomialLinearMap p F b₂ t.val)
              (monomialLinearMap p F c₂ t.val) 0 := by
      rintro ⟨g, hne⟩
      rcases centralizerZR_first_step hp hk hzsig g.1 g.2 with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hL', _⟩ |
        ⟨hm4, ha0, _, _, b₂, c₂, _, _, t, _, _, hb₂, hc₂, _, _, _, hL', _⟩
      · exfalso; apply hne; dsimp [isDiag]; ext y; simp [hL']
      · exact ⟨hm4, ha0, b₂, c₂, t, hb₂, hc₂, hL'⟩
    obtain ⟨hm4, ha0, b₀, c₀, t₁, hb₀, hc₀, hL₀⟩ := hg₀_anti ⟨g₀, hg₀⟩
    have hanti_le : Nat.card C_anti ≤ Nat.card C_diag := by
      refine Nat.card_le_card_of_injective (fun g : C_anti ↦
        (⟨g₀ * g.1, ?_⟩ : C_diag)) (fun g₁ g₂ h ↦ ?_)
      · obtain ⟨_, _, b₂, c₂, t₂, _, _, hL₂⟩ := hg₀_anti g
        change subfn12 (conjByToProd (g₀ * g.1).1.left.toLinearMap) = 0
        ext y
        have hp_t₂ : p ^ t₂.val ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
        have h2 := DFunLike.congr_fun hL₂ (0, y)
        simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
          LinearMap.zero_apply, monomialLinearMap_apply, zero_pow hp_t₂, mul_zero,
          zero_add, add_zero] at h2
        have h2' : g.1.1.left ⟨(0, y)⟩ = ⟨(b₂ * y ^ (p ^ t₂.val), 0)⟩ :=
          TaniguchiMul.ext_iff.mpr h2
        have h1' := DFunLike.congr_fun hL₀ (b₂ * y ^ (p ^ t₂.val), 0)
        simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
          LinearMap.zero_apply, monomialLinearMap_apply,
          zero_pow (pow_ne_zero t₁.val (Fact.out : Nat.Prime p).ne_zero), mul_zero,
          add_zero] at h1'
        change (g₀.1.left (g.1.1.left ⟨(0, y)⟩)).toProd.1 = 0
        rw [h2']
        exact congrArg Prod.fst h1'
      · exact Subtype.ext (mul_right_injective g₀ (congrArg Subtype.val h))
    have hdiag_le : Nat.card C_diag ≤ Nat.card C_anti := by
      refine Nat.card_le_card_of_injective (fun d : C_diag ↦
        (⟨g₀ * d.1, ?_⟩ : C_anti)) (fun d₁ d₂ h ↦ ?_)
      · have hd_zero : isDiag d.1 := d.2
        obtain ⟨a₁, d₁, a₂, d₂, a₃, d₃, t₂, _, _, _, hd₂, _, _, _, hL₂, _⟩ |
          ⟨_, _, _, _, b₂, _, _, _, t₂, _, _, hb₂, _, _, _, _, hL₂, _⟩ :=
          centralizerZR_first_step hp hk hzsig d.1.1 d.1.2
        · intro hzero
          have hy : (g₀.1.left (d.1.1.left ⟨(0, (1 : F))⟩)).toProd.1 = 0 := by
            have h0 := DFunLike.congr_fun hzero (1 : F)
            change (g₀.1.left (d.1.1.left ⟨(0, (1 : F))⟩)).toProd.1 = 0 at h0
            exact h0
          have h2 := DFunLike.congr_fun hL₂ (0, (1 : F))
          simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
            LinearMap.zero_apply, monomialLinearMap_apply,
            zero_pow (pow_ne_zero t₂.val (Fact.out : Nat.Prime p).ne_zero), mul_zero,
            one_pow, mul_one, add_zero, zero_add] at h2
          have h2' : d.1.1.left ⟨(0, (1 : F))⟩ = ⟨(0, d₂)⟩ := TaniguchiMul.ext_iff.mpr h2
          rw [h2'] at hy
          have h1' := DFunLike.congr_fun hL₀ (0, d₂)
          simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
            LinearMap.zero_apply, monomialLinearMap_apply,
            zero_pow (pow_ne_zero t₁.val (Fact.out : Nat.Prime p).ne_zero), mul_zero,
            add_zero, zero_add] at h1'
          have h1_fst : (g₀.1.left ⟨(0, d₂)⟩).toProd.1 = b₀ * d₂ ^ (p ^ t₁.val) :=
            congrArg Prod.fst h1'
          rw [h1_fst] at hy
          exact mul_ne_zero hb₀ (pow_ne_zero _ hd₂) hy
        · exfalso
          have h1 := DFunLike.congr_fun hd_zero (1 : F)
          rw [hL₂, subfn12_blockLinearMap, monomialLinearMap_apply, one_pow, mul_one] at h1
          exact hb₂ h1
      · exact Subtype.ext (mul_right_injective g₀ (congrArg Subtype.val h))
    have htot : Nat.card C = 2 * N₀ := by
      rw [hsum_card, le_antisymm hanti_le hdiag_le, hC_diag_card]; ring
    refine ⟨fun _ ↦ Or.inr ⟨hm4, ?_⟩, fun hne ↦ absurd ha0 hne⟩
    simpa [N₀, ha0] using htot

/-- Verification of Condition `(C)` (`\eqref{eq:condition}` in `Theorem thm:tani_isotopy`):
for any Zsigmondy prime `p'` of `(p, m)` and `0 < k < m / 2`, `p'` does not divide the index
`[C_{q, α, a, b} : Z^{(q)}]`. -/
theorem not_dvd_relIndex_centralizerZR {p m k p' : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime p')]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b : F}
    (hp : IsTaniguchiParam p m k F α a b) (hk : 2 * k < m)
    (hzsig : p.IsZsigmondyPrime m p') :
    ¬ p' ∣ (ZSubgroup (p := p) (k := k) α a b).relIndex
      (centralizerZR (p := p) (k := k) α a b p') := by
  classical
  have hm : 0 < m := hp.pos_m
  have hm2 : 2 ≤ m := by have := hp.one_le_k; omega
  have hk_pos : 0 < k := hp.one_le_k
  have hle : ZSubgroup (p := p) (k := k) α a b ≤ centralizerZR (p := p) (k := k) α a b p' :=
    ZSubgroup_le_centralizerZR α a b p'
  have hZ_card : Nat.card ↥(ZSubgroup (p := p) (k := k) α a b) = p ^ m - 1 := by
    have heqv : Fˣ ≃ ↥(ZSubgroup (p := p) (k := k) α a b) :=
      Equiv.ofBijective (fun r ↦ ⟨gammaHom α a b r, ⟨r, rfl⟩⟩)
        ⟨fun r₁ r₂ h ↦ gammaHom_injective α a b (congrArg Subtype.val h),
          fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩
    rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_units, hp.card_eq]
  have hrel_mul : Nat.card ↥(ZSubgroup (p := p) (k := k) α a b) *
      (ZSubgroup (p := p) (k := k) α a b).relIndex
        (centralizerZR (p := p) (k := k) α a b p') =
      Nat.card ↥(centralizerZR (p := p) (k := k) α a b p') := by
    have hsub : ((ZSubgroup (p := p) (k := k) α a b).subgroupOf
        (centralizerZR (p := p) (k := k) α a b p')).index =
        (ZSubgroup (p := p) (k := k) α a b).relIndex
          (centralizerZR (p := p) (k := k) α a b p') := rfl
    rw [← hsub]
    have hcard_sub : Nat.card ↥((ZSubgroup (p := p) (k := k) α a b).subgroupOf
        (centralizerZR (p := p) (k := k) α a b p')) =
        Nat.card ↥(ZSubgroup (p := p) (k := k) α a b) := by
      refine Nat.card_congr (Equiv.ofBijective
        (fun x ↦ ⟨x.1.1, x.2⟩)
        ⟨fun x y h ↦ Subtype.ext (Subtype.ext
            (congrArg (fun u : ↥(ZSubgroup (p := p) (k := k) α a b) ↦ u.val) h)),
          fun ⟨z, hz⟩ ↦ ⟨⟨⟨z, hle hz⟩, hz⟩, rfl⟩⟩)
    rw [← hcard_sub]
    exact Subgroup.card_mul_index _
  have hZ_pos : 0 < p ^ m - 1 := by
    have : 2 ≤ p ^ m := by
      calc
        2 ≤ p := (Fact.out : Nat.Prime p).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ m := Nat.pow_le_pow_right (Fact.out : Nat.Prime p).pos hm
    omega
  obtain ⟨hC_zero, hC_nz⟩ := card_centralizerZR hp hk hzsig
  rw [hZ_card] at hrel_mul
  have hnot1 : ¬ p' ∣ p ^ Nat.gcd k m - 1 :=
    hzsig.not_dvd_of_lt (Nat.gcd_pos_of_pos_left m hk_pos)
      (lt_of_le_of_lt (Nat.gcd_le_left m hk_pos) (by omega))
  have hnot2 : ¬ p' ∣ Nat.gcd (p ^ m - 1) (p ^ k + 1) := by
    intro hdvd
    have hdvd_plus : p' ∣ p ^ k + 1 := Nat.dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    have hdvd_2k : p' ∣ p ^ (2 * k) - 1 := by
      have hfac : p ^ (2 * k) - 1 = (p ^ k - 1) * (p ^ k + 1) := by
        have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : Nat.Prime p).pos
        have h2 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow (2 * k) p (Fact.out : Nat.Prime p).pos
        zify [h1, h2]
        rw [show 2 * k = k + k by omega, pow_add]; ring
      rw [hfac]
      exact dvd_mul_of_dvd_right hdvd_plus _
    exact hzsig.not_dvd_of_lt (by omega) hk hdvd_2k
  have hnot_two : ¬ p' ∣ 2 := fun hdvd ↦ by
    have hgt2 := hzsig.two_lt_of_two_le hm2
    have := Nat.le_of_dvd (by decide) hdvd; omega
  by_cases ha0 : a = 0
  · rcases hC_zero ha0 with hC1 | ⟨_, hC2⟩
    · rw [hC1] at hrel_mul
      have hidx : (ZSubgroup (p := p) (k := k) α a b).relIndex
          (centralizerZR (p := p) (k := k) α a b p') =
          (p ^ Nat.gcd k m - 1) * Nat.gcd (p ^ m - 1) (p ^ k + 1) := by
        apply Nat.eq_of_mul_eq_mul_left hZ_pos; linarith
      rw [hidx]
      intro hdvd
      rcases (Fact.out : Nat.Prime p').dvd_mul.mp hdvd with h1 | h2
      · exact hnot1 h1
      · exact hnot2 h2
    · rw [hC2] at hrel_mul
      have hidx : (ZSubgroup (p := p) (k := k) α a b).relIndex
          (centralizerZR (p := p) (k := k) α a b p') =
          2 * ((p ^ Nat.gcd k m - 1) * Nat.gcd (p ^ m - 1) (p ^ k + 1)) := by
        apply Nat.eq_of_mul_eq_mul_left hZ_pos; linarith
      rw [hidx]
      intro hdvd
      rcases (Fact.out : Nat.Prime p').dvd_mul.mp hdvd with h2 | hrest
      · exact hnot_two h2
      · rcases (Fact.out : Nat.Prime p').dvd_mul.mp hrest with h1 | h2
        · exact hnot1 h1
        · exact hnot2 h2
  · rw [hC_nz ha0] at hrel_mul
    have hidx : (ZSubgroup (p := p) (k := k) α a b).relIndex
        (centralizerZR (p := p) (k := k) α a b p') = p ^ Nat.gcd k m - 1 := by
      apply Nat.eq_of_mul_eq_mul_left hZ_pos; linarith
    rw [hidx]; exact hnot1

/-- Normalized dual parameter existence (`Proposition prop:minus` + `a ∈ {0, 1}` normalization):
every Taniguchi pre-semifield `T(p^k, α, a, b)` is Albert isotopic over `ZMod p` to some admissible
Taniguchi pre-semifield `T(p^(m - k), α₁, a₁, b₁)` with `a₁ ∈ {0, 1}`. -/
theorem taniguchi_exists_normalized_dual {p m k : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b : F}
    (hp : IsTaniguchiParam p m k F α a b) :
    ∃ α₁ a₁ b₁ : F, IsTaniguchiParam p m (m - k) F α₁ a₁ b₁ ∧
      NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p k α a b)
        (TaniguchiMul F p (m - k) α₁ a₁ b₁) := by
  let αd := 1 / α ^ (p ^ (2 * k))
  let ad := a * (α ^ (p ^ k - 1) / b)
  let bd := α ^ (p ^ (2 * k) - 1) / b
  have hpd : IsTaniguchiParam p m (m - k) F αd ad bd := hp.dual
  have hisod : NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p k α a b)
      (TaniguchiMul F p (m - k) αd ad bd) := taniguchi_areIsotopic_dual hp
  by_cases had0 : ad = 0
  · rw [had0] at hpd hisod
    exact ⟨αd, 0, bd, hpd, hisod⟩
  · exact ⟨αd, 1, bd / (ad ^ (p ^ (m - (m - k)))) ^ (p ^ (m - k) + 1),
      isTaniguchiParam_one_of_ne_zero hpd had0,
      hisod.trans (taniguchi_areIsotopic_one_of_ne_zero hpd had0)⟩

/-- First part of `Theorem thm:tani_isotopy`: if `k₁ + k₂ = m` (i.e. `k₂ ≡ -k₁ (mod m)`), then
for fixed `α', a', b'` (`IsTaniguchiParam p m k₂ F α' a' b'`), there exist `α, a, b` with
`IsTaniguchiParam p m k₁ F α a b` such that `T(p^{k₁}, α, a, b)` and `T(p^{k₂}, α', a', b')`
are Albert isotopic. -/
theorem taniguchi_isotopy_dual_exists {p m k₁ k₂ : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α' a' b' : F}
    (hp₂ : IsTaniguchiParam p m k₂ F α' a' b') (hsum : k₁ + k₂ = m) :
    ∃ α a b : F, IsTaniguchiParam p m k₁ F α a b ∧
      NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p k₁ α a b)
        (TaniguchiMul F p k₂ α' a' b') := by
  have hk_eq : m - k₂ = k₁ := by omega
  obtain ⟨α₁, a₁, b₁, hp₁, hiso⟩ := taniguchi_exists_normalized_dual hp₂
  rw [hk_eq] at hp₁ hiso
  exact ⟨α₁, a₁, b₁, hp₁, hiso.symm⟩

/-- Complete Albert isotopy classification of Taniguchi pre-semifields (`Theorem thm:tani_isotopy`)
when `0 < k₁ < m / 2`, `0 < k₂ ≤ m / 2`, and `a, a' ∈ {0, 1}` (under the paper's standing
assumption `m > 2` and `(p, m) ≠ (2, 6)` so a Zsigmondy prime exists). -/
theorem taniguchi_isotopy_classification_lt {p m k₁ k₂ : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k₁ F α a b) (hp₂ : IsTaniguchiParam p m k₂ F α' a' b')
    (hk₁ : 2 * k₁ < m) (hk₂ : 2 * k₂ ≤ m)
    (ha : a = 0 ∨ a = 1) (ha' : a' = 0 ∨ a' = 1)
    (hnot_exc : ¬ p.IsZsigmondyException m) :
    NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p k₁ α a b)
        (TaniguchiMul F p k₂ α' a' b') ↔
      (k₁ = k₂ ∧ ∃ t : Fin m,
        (a = 0 ∧ a' = 0 ∧
          (∃ u : Fˣ, (u : F) ^ (p ^ k₁ - 1) = α ^ (p ^ t.val) / α') ∧
          (∃ w : Fˣ, (w : F) ^ (p ^ k₁ + 1) = b ^ (p ^ t.val) / b')) ∨
        (a = 1 ∧ a' = 1 ∧
          (∃ u : Fˣ, (u : F) ^ (p ^ k₁ - 1) = α ^ (p ^ t.val) / α') ∧
          b' = b ^ (p ^ t.val))) := by
  constructor
  · intro hiso
    have hm2 : 2 ≤ m := by have := hp₁.one_le_k; omega
    obtain ⟨p', hzsig⟩ :=
      Nat.exists_isZsigmondyPrime_of_not_isZsigmondyException
        (Fact.out : Nat.Prime p).two_le hm2 hnot_exc
    have : Fact (Nat.Prime p') := ⟨hzsig.prime⟩
    have hC := not_dvd_relIndex_centralizerZR hp₁ hk₁ hzsig
    obtain ⟨γ, hL, hM⟩ :=
      exists_monomial_isotopism hp₁.card_eq hm2 hzsig hC hiso
    exact taniguchi_diagonal_isotopy_imp hp₁ hp₂ hk₁ hk₂ ha ha' γ hL hM
  · rintro ⟨rfl, t, hcond⟩
    obtain ⟨γ, _, _⟩ := taniguchi_diagonal_isotopy_of_params hp₁ hp₂ t hcond
    exact ⟨γ⟩

/-- Second part of `Theorem thm:tani_isotopy`: for all `1 ≤ k₁, k₂ < m` with `k₁ ≠ m / 2`
(`2 * k₁ ≠ m`) and `(p, m) ≠ (2, 6)`, if `k₁ ≠ k₂` and `k₁ + k₂ ≠ m`
(i.e. `k₁ ≢ ±k₂ (mod m)`), then `T(p^{k₁}, α, a, b)` and `T(p^{k₂}, α', a', b')`
are not Albert isotopic over `ZMod p`. -/
theorem taniguchi_not_areIsotopic_of_k_ne {p m k₁ k₂ : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k₁ F α a b) (hp₂ : IsTaniguchiParam p m k₂ F α' a' b')
    (hk₁_ne : 2 * k₁ ≠ m) (hk_ne : k₁ ≠ k₂) (hsum_ne : k₁ + k₂ ≠ m)
    (hnot_exc : ¬ p.IsZsigmondyException m) :
    ¬ NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p k₁ α a b)
      (TaniguchiMul F p k₂ α' a' b') := by
  have hk₁_lt_m : k₁ < m := hp₁.k_lt_m
  have hk₂_lt_m : k₂ < m := hp₂.k_lt_m
  have hk₁_pos : 1 ≤ k₁ := hp₁.one_le_k
  have hk₂_pos : 1 ≤ k₂ := hp₂.one_le_k
  have hnorm : ∀ {j : ℕ} {α₀ a₀ b₀ : F},
      IsTaniguchiParam p m j F α₀ a₀ b₀ →
      ∃ a₁ b₁ : F, (a₁ = 0 ∨ a₁ = 1) ∧ IsTaniguchiParam p m j F α₀ a₁ b₁ ∧
        NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p j α₀ a₀ b₀)
          (TaniguchiMul F p j α₀ a₁ b₁) := by
    intro j α₀ a₀ b₀ hq
    by_cases ha0 : a₀ = 0
    · rw [ha0] at hq ⊢
      exact ⟨0, b₀, Or.inl rfl, hq, NonAssocRing.AreIsotopic.refl (ZMod p) _⟩
    · exact ⟨1, b₀ / (a₀ ^ (p ^ (m - j))) ^ (p ^ j + 1), Or.inr rfl,
        isTaniguchiParam_one_of_ne_zero hq ha0, taniguchi_areIsotopic_one_of_ne_zero hq ha0⟩
  suffices hmain : ∀ {j₁ j₂ : ℕ} {α₁ a₁ b₁ α₂ a₂ b₂ : F},
      IsTaniguchiParam p m j₁ F α₁ a₁ b₁ → IsTaniguchiParam p m j₂ F α₂ a₂ b₂ →
      2 * j₁ < m → 1 ≤ j₂ → j₂ < m → j₁ ≠ j₂ → j₁ + j₂ ≠ m →
      ¬ NonAssocRing.AreIsotopic (ZMod p) (TaniguchiMul F p j₁ α₁ a₁ b₁)
        (TaniguchiMul F p j₂ α₂ a₂ b₂) by
    rcases lt_or_gt_of_ne hk₁_ne with hk₁_lt | hk₁_gt
    · exact hmain hp₁ hp₂ hk₁_lt hk₂_pos hk₂_lt_m hk_ne hsum_ne
    · obtain ⟨α₁, a₁, b₁, hp₁', hiso₁⟩ := taniguchi_exists_normalized_dual hp₁
      intro hiso
      exact hmain hp₁' hp₂ (by omega) hk₂_pos hk₂_lt_m (by omega) (by omega)
        (hiso₁.symm.trans hiso)
  intro j₁ j₂ α₁ a₁ b₁ α₂ a₂ b₂ hq₁ hq₂ hj₁ hj₂_pos hj₂_lt hj_ne hj_sum hiso
  obtain ⟨a₁', b₁', ha₁', hq₁', hiso₁'⟩ := hnorm hq₁
  rcases le_or_gt (2 * j₂) m with hj₂_le | hj₂_gt
  · obtain ⟨a₂', b₂', ha₂', hq₂', hiso₂'⟩ := hnorm hq₂
    obtain ⟨rfl, _⟩ :=
      (taniguchi_isotopy_classification_lt hq₁' hq₂' hj₁ hj₂_le ha₁' ha₂' hnot_exc).mp
        ((hiso₁'.symm.trans hiso).trans hiso₂')
    exact hj_ne rfl
  · obtain ⟨α₂', a₂', b₂', hq₂', hiso₂⟩ := taniguchi_exists_normalized_dual hq₂
    obtain ⟨a₂'', b₂'', ha₂'', hq₂'', hiso₂''⟩ := hnorm hq₂'
    obtain ⟨heq, _⟩ :=
      (taniguchi_isotopy_classification_lt hq₁' hq₂'' hj₁ (by omega) ha₁' ha₂'' hnot_exc).mp
        ((hiso₁'.symm.trans hiso).trans (hiso₂.trans hiso₂''))
    omega

end CentralizerAndClassification

end Papers.arxiv_2207_13497

