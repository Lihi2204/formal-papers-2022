module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.SemilinearActions

import Mathlib.FieldTheory.Finite.Basic

/-!
# Section 2 CMPZ Subspace Equivalence Criterion (`lem:s_1,s_2`)

Formalization of `cmpzMap` ($x \mapsto x^{q^s} + \delta x^{q^{s+m}}$) and the
$\Gamma\mathrm{L}(2, q^{2m})$-equivalence characterization `cmpz_gammaEquiv_iff` (`lem:s_1,s_2`,
`main.tex` lines 182--193, citing Csajbók--Marino--Polverino--Zanella, *Linear Algebra Appl.*
548 (2018), Proposition 5.1) of Wei Tang and Yue Zhou, *Equivalence and automorphism groups of
two families of maximum scattered linear sets* (`arXiv:2212.13037`).

## Main declarations

* `Papers.arxiv_2212_13037.cmpzMap`: the $q$-polynomial map
  $x \mapsto x^{q^s} + \delta x^{q^{s+m}}$.
* `Papers.arxiv_2212_13037.cmpz_gammaEquiv_iff` (`lem:s_1,s_2`):
  `U_{δ, s₁}` and `U_{θ, s₂}` are `ΓL(2, q^{2m})`-equivalent iff `s₁ = s₂ ∧ N(δ) = σ (N(θ))` or
  `s₁ + s₂ = m ∧ N(δ) * σ (N(θ)) = 1` for some `σ : RingAut (frobeniusPow F E m)`.

## Formalization Notes

* `main.tex` line 183: missing `q^` in `x^{s_2+m}` (`U_{\theta, s_2}`); formalized with
  `x^{q^{s_2+m}}`. Note also that `cmpz_gammaEquiv_iff` requires only `1 ≤ s₁, s₂ < m` without
  needing `gcd(m, sᵢ) = 1`.

## Source correspondence

* `main.tex` lines 182--193: Lemma `lem:s_1,s_2`.
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators

section CMPZSubspaceEquiv

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

variable (F) in
/-- The $q$-polynomial map $x \mapsto x^{q^s} + \delta x^{q^{s+m}}$ over `E / F` with
`Module.finrank F E = 2 * m` and `1 ≤ s < m`. -/
@[expose]
noncomputable def cmpzMap
    (s m : ℕ) (_hsm : s + m < Module.finrank F E) (δ : E) : E →ₗ[F] E :=
  qPolyEval F (fun i ↦ if i.1 = s then 1 else if i.1 = s + m then δ else 0)

/-- Evaluation formula for `cmpzMap` when `0 < m`. -/
@[simp]
theorem cmpzMap_apply {s m : ℕ} (hm : 0 < m) (hsm : s + m < Module.finrank F E) (δ x : E) :
    cmpzMap F s m hsm δ x = x ^ (Nat.card F ^ s) + δ * x ^ (Nat.card F ^ (s + m)) := by
  rw [cmpzMap, qPolyEval_apply]
  have hs_lt : s < Module.finrank F E := by omega
  have hne : (⟨s, hs_lt⟩ : Fin (Module.finrank F E)) ≠ ⟨s + m, hsm⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  rw [Finset.sum_eq_add ⟨s, hs_lt⟩ ⟨s + m, hsm⟩ hne]
  · simp [hm.ne']
  · intro i _ ⟨his, hism⟩
    have h1 : i.1 ≠ s := fun h ↦ his (Fin.ext h)
    have h2 : i.1 ≠ s + m := fun h ↦ hism (Fin.ext h)
    simp [h1, h2]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- `qCoeffs` formula for `cmpzMap`. -/
@[simp]
theorem qCoeffs_cmpzMap {s m : ℕ} (hsm : s + m < Module.finrank F E) (δ : E) :
    qCoeffs F (cmpzMap F s m hsm δ) =
      fun i ↦ if i.1 = s then 1 else if i.1 = s + m then δ else 0 := by
  rw [cmpzMap, qCoeffs_qPolyEval]

private lemma ringAut_conj_cmpzMap {s m : ℕ} (hsm : s + m < Module.finrank F E) (δ : E)
    (τ : RingAut E) :
    conjRingAut F τ (cmpzMap F s m hsm δ) = cmpzMap F s m hsm (τ δ) := by
  rw [cmpzMap, cmpzMap, conjRingAut_qPolyEval]
  congr 1
  ext i
  split_ifs <;> simp

private lemma exists_units_pow_sub_one_mul_eq_norm [Finite F] {m : ℕ} (hm : 0 < m)
    (hn : Module.finrank F E = 2 * m) {δ θ : E}
    (hnorm : Algebra.norm (IntermediateField.frobeniusPow F E m) δ =
      Algebra.norm (IntermediateField.frobeniusPow F E m) θ) (hθ : θ ≠ 0) :
    ∃ a : Eˣ, (a : E) ^ (Nat.card F ^ m - 1) = δ / θ := by
  rw [← pow_add_one_eq_one_iff_exists_units_pow_sub_one hm hn]
  have h1 : δ ^ (Nat.card F ^ m + 1) = θ ^ (Nat.card F ^ m + 1) := by
    rw [← algebraMap_norm_frobeniusPow_half hm hn δ,
      ← algebraMap_norm_frobeniusPow_half hm hn θ, hnorm]
  rw [div_pow, h1, div_self (pow_ne_zero _ hθ)]

private lemma ringAut_algebraNorm_frobeniusPow [Finite F] {m : ℕ} (hm : 0 < m)
    (hn : Module.finrank F E = 2 * m) (τ : RingAut E) (x : E) :
    Algebra.norm (IntermediateField.frobeniusPow F E m) (τ x) =
      restrictFrobeniusPowRingAut (F := F) m τ
        (Algebra.norm (IntermediateField.frobeniusPow F E m) x) := by
  let K := IntermediateField.frobeniusPow F E m
  apply K.subtype.injective
  change algebraMap K E (Algebra.norm K (τ x)) =
    τ (algebraMap K E (Algebra.norm K x))
  rw [algebraMap_norm_frobeniusPow_half hm hn, algebraMap_norm_frobeniusPow_half hm hn,
    map_pow]

/-- `lem:s_1,s_2` (`main.tex` lines 182--193, citing Csajbók--Marino--Polverino--Zanella,
*Linear Algebra Appl.* 548 (2018), Proposition 5.1):
for `δ, θ ≠ 0` with `N_{q^{2m}/q^m}(δ) ≠ 1` and `1 ≤ s₁, s₂ < m`, `U_{δ, s₁}` and `U_{θ, s₂}` are
`ΓL(2, q^{2m})`-equivalent iff for some `σ : RingAut (frobeniusPow F E m)`, either
`s₁ = s₂ ∧ N(δ) = σ (N(θ))` or `s₁ + s₂ = m ∧ N(δ) * σ (N(θ)) = 1`.
(Generalizes the source by requiring only `1 ≤ s₁, s₂ < m` without `gcd(m, sᵢ) = 1`, and only
`N_{q^{2m}/q^m}(δ) ≠ 1`, which implies `N_{q^{2m}/q^m}(θ) ≠ 1` whenever the RHS holds.) -/
theorem cmpz_gammaEquiv_iff [Finite F] {m s₁ s₂ : ℕ} (hm : 0 < m)
    (hn : Module.finrank F E = 2 * m) (hs1_pos : 1 ≤ s₁) (hs1_lt : s₁ < m)
    (hs2_pos : 1 ≤ s₂) (hs2_lt : s₂ < m)
    {δ θ : E} (hδ0 : δ ≠ 0) (hθ0 : θ ≠ 0)
    (hNδ : Algebra.norm (IntermediateField.frobeniusPow F E m) δ ≠ 1) :
    let hm1 : s₁ + m < Module.finrank F E := by omega
    let hm2 : s₂ + m < Module.finrank F E := by omega
    gammaEquiv F (graphSubmodule F (cmpzMap F s₁ m hm1 δ))
        (graphSubmodule F (cmpzMap F s₂ m hm2 θ)) ↔
      ∃ σ : RingAut (IntermediateField.frobeniusPow F E m),
        (s₁ = s₂ ∧ Algebra.norm (IntermediateField.frobeniusPow F E m) δ =
          σ (Algebra.norm (IntermediateField.frobeniusPow F E m) θ)) ∨
        (s₁ + s₂ = m ∧ Algebra.norm (IntermediateField.frobeniusPow F E m) δ *
          σ (Algebra.norm (IntermediateField.frobeniusPow F E m) θ) = 1) := by
  intro hm1 hm2
  set n := Module.finrank F E
  set q := Nat.card F
  let K := IntermediateField.frobeniusPow F E m
  have hqpow_add : ∀ (t : ℕ) (x y : E), (x + y) ^ (q ^ t) = x ^ (q ^ t) + y ^ (q ^ t) := by
    intro t x y
    rw [← Projectivization.qFrob_pow_apply F E t, map_add,
      Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]
  have hnorm_half : ∀ u : E,
      algebraMap K E (Algebra.norm K u) = u ^ (q ^ m + 1) :=
    algebraMap_norm_frobeniusPow_half hm hn
  have hpow_mod : ∀ (t : ℕ) (y : E), y ^ (q ^ t) = y ^ (q ^ (t % n)) := fun t y ↦
    pow_natCard_pow_mod (F := F) t y
  let qFrob : RingAut K := restrictFrobeniusPowRingAut (F := F) m
    (Projectivization.qFrob F E).toRingEquiv
  have hpow_qFrob : ∀ (t : ℕ) (z : K), (qFrob ^ t) z = z ^ (q ^ t) := by
    intro t z
    apply K.subtype.injective
    induction t generalizing z with
    | zero => simp [qFrob]
    | succ t ih =>
      rw [pow_succ']
      have hpt : ((qFrob * qFrob ^ t) z : E) =
          (Projectivization.qFrob F E) ((qFrob ^ t) z : E) := rfl
      have hih : ((qFrob ^ t) z : E) = (z : E) ^ (q ^ t) := ih z
      change ((qFrob * qFrob ^ t) z : E) = (z : E) ^ (q ^ (t + 1))
      rw [hpt, hih, Projectivization.qFrob_apply, ← pow_mul]
      change (z : E) ^ (q ^ t * q) = (z : E) ^ (q ^ (t + 1))
      rw [← pow_succ]
  have hnorm_period : ∀ (t : ℕ) (w : E),
      (w ^ (q ^ (t + m))) ^ (q ^ m + 1) = (w ^ (q ^ t)) ^ (q ^ m + 1) := by
    intro t w
    have hmul1 : q ^ (t + m) * q ^ m = q ^ (t + m + m) := (pow_add q (t + m) m).symm
    have hmul2 : q ^ t * q ^ m = q ^ (t + m) := (pow_add q t m).symm
    calc
      (w ^ (q ^ (t + m))) ^ (q ^ m + 1)
        = w ^ (q ^ (t + m) * (q ^ m + 1)) := by rw [← pow_mul]
      _ = w ^ (q ^ (t + m) * q ^ m + q ^ (t + m)) := by rw [mul_add, mul_one]
      _ = w ^ (q ^ (t + m + m)) * w ^ (q ^ (t + m)) := by rw [hmul1, pow_add]
      _ = w ^ (q ^ t) * w ^ (q ^ (t + m)) := by
            rw [show t + m + m = t + n by omega, hpow_mod (t + n), Nat.add_mod_right,
              ← hpow_mod t w]
      _ = w ^ (q ^ (t + m)) * w ^ (q ^ t) := mul_comm _ _
      _ = w ^ (q ^ t * q ^ m) * w ^ (q ^ t) := by rw [hmul2]
      _ = w ^ (q ^ t * q ^ m + q ^ t) := by rw [← pow_add]
      _ = w ^ (q ^ t * (q ^ m + 1)) := by rw [mul_add, mul_one]
      _ = (w ^ (q ^ t)) ^ (q ^ m + 1) := by rw [pow_mul]
  constructor
  · rintro ⟨⟨M, τ⟩, hγ⟩
    have hfn := (gammaLinearMapSubmoduleF_graphSubmodule_eq_iff M τ _ _).mp hγ
    rw [ringAut_conj_cmpzMap] at hfn
    set δ' := τ δ
    have hδ'0 : δ' ≠ 0 := (map_ne_zero τ).mpr hδ0
    have hNδ' : Algebra.norm K δ' ≠ 1 := by
      intro h1
      apply hNδ
      have h2 := ringAut_algebraNorm_frobeniusPow hm hn τ δ
      rw [h1] at h2
      exact (restrictFrobeniusPowRingAut (F := F) m τ).injective (h2.symm.trans (map_one _).symm)
    let a := M.val 0 0
    let b := M.val 0 1
    let c := M.val 1 0
    let d := M.val 1 1
    let cL : Fin n → E := fun i ↦
      if i.1 = 0 then c else if i.1 = s₁ then d else if i.1 = s₁ + m then d * δ' else 0
    let p_sum : ℕ := s₁ + s₂
    let p_diff : ℕ := (s₁ + s₂ + m) % n
    let v_sum : E := b ^ (q ^ s₂) + θ * (b * δ') ^ (q ^ (s₂ + m))
    let v_diff : E := (b * δ') ^ (q ^ s₂) + θ * b ^ (q ^ (s₂ + m))
    let cR : Fin n → E := fun i ↦
      (if i.1 = s₂ then a ^ (q ^ s₂) else 0) +
      (if i.1 = s₂ + m then θ * a ^ (q ^ (s₂ + m)) else 0) +
      (if i.1 = p_sum then v_sum else 0) +
      (if i.1 = p_diff then v_diff else 0)
    have hc_eq : cL = cR := by
      apply qPolyEval_injective F
      ext y
      have hy := hfn y
      simp only [cmpzMap_apply hm hm1, cmpzMap_apply hm hm2] at hy
      have hL : qPolyEval F cL y = c * y + d * (y ^ (q ^ s₁) + δ' * y ^ (q ^ (s₁ + m))) := by
        rw [qPolyEval_apply]
        have h0s : (⟨0, by omega⟩ : Fin n) ≠ ⟨s₁, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have h0sm : (⟨0, by omega⟩ : Fin n) ≠ ⟨s₁ + m, hm1⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hssm : (⟨s₁, by omega⟩ : Fin n) ≠ ⟨s₁ + m, hm1⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
        have hsub : ({⟨0, by omega⟩, ⟨s₁, by omega⟩, ⟨s₁ + m, hm1⟩} : Finset (Fin n)) ⊆
            Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_sdiff hsub]
        have hz : ∑ i ∈ Finset.univ \
            ({⟨0, by omega⟩, ⟨s₁, by omega⟩, ⟨s₁ + m, hm1⟩} : Finset (Fin n)),
            cL i * y ^ (q ^ i.1) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, not_or, true_and] at hi
          have h1 : i.1 ≠ 0 := fun h ↦ hi.1 (Fin.ext h)
          have h2 : i.1 ≠ s₁ := fun h ↦ hi.2.1 (Fin.ext h)
          have h3 : i.1 ≠ s₁ + m := fun h ↦ hi.2.2 (Fin.ext h)
          simp [cL, h1, h2, h3]
        rw [hz, zero_add, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · simp only [cL, ite_true, show s₁ ≠ 0 by omega, show s₁ + m ≠ 0 by omega,
            show s₁ + m ≠ s₁ by omega, ite_false, pow_zero, pow_one]
          ring
        · simp [hssm]
        · simp [h0s, h0sm]
      have hR : qPolyEval F cR y =
          (a * y + b * (y ^ (q ^ s₁) + δ' * y ^ (q ^ (s₁ + m)))) ^ (q ^ s₂) +
            θ * (a * y + b * (y ^ (q ^ s₁) + δ' * y ^ (q ^ (s₁ + m)))) ^ (q ^ (s₂ + m)) := by
        have h1exp : (a * y + b * (y ^ (q ^ s₁) + δ' * y ^ (q ^ (s₁ + m)))) ^ (q ^ s₂) =
            a ^ (q ^ s₂) * y ^ (q ^ s₂) + b ^ (q ^ s₂) * y ^ (q ^ p_sum) +
              (b * δ') ^ (q ^ s₂) * y ^ (q ^ p_diff) := by
          rw [hqpow_add, mul_pow, mul_pow, hqpow_add, mul_pow, mul_pow, ← pow_mul, ← pow_add,
            ← pow_mul, ← pow_add]
          have hs12m : (s₁ + m + s₂) % n = p_diff := by
            dsimp [p_diff]
            rw [show s₁ + m + s₂ = s₁ + s₂ + m by ring]
          rw [hpow_mod (s₁ + m + s₂), hs12m, show s₁ + s₂ = p_sum by rfl]
          ring
        have h2exp : (a * y + b * (y ^ (q ^ s₁) + δ' * y ^ (q ^ (s₁ + m)))) ^ (q ^ (s₂ + m)) =
            a ^ (q ^ (s₂ + m)) * y ^ (q ^ (s₂ + m)) +
              b ^ (q ^ (s₂ + m)) * y ^ (q ^ p_diff) +
              (b * δ') ^ (q ^ (s₂ + m)) * y ^ (q ^ p_sum) := by
          rw [hqpow_add, mul_pow, mul_pow, hqpow_add, mul_pow, mul_pow, ← pow_mul, ← pow_add,
            ← pow_mul, ← pow_add]
          have hm1' : (s₁ + (s₂ + m)) % n = p_diff := by
            dsimp [p_diff]; ring_nf
          have hm2' : (s₁ + m + (s₂ + m)) % n = p_sum % n := by
            have heq : s₁ + m + (s₂ + m) = p_sum + n := by dsimp [p_sum]; omega
            rw [heq, Nat.add_mod_right]
          rw [hpow_mod (s₁ + (s₂ + m)), hm1', hpow_mod (s₁ + m + (s₂ + m)), hm2',
            ← hpow_mod p_sum y]
          ring
        rw [h1exp, h2exp]
        have hsum_piece : ∀ (k : ℕ) (hk : k < n) (w : E),
            ∑ i : Fin n, (if i.1 = k then w else 0) * y ^ (q ^ i.1) = w * y ^ (q ^ k) := by
          intro k hk w
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro i _ hne
            have hne' : i.1 ≠ k := fun h ↦ hne (Fin.ext h)
            simp [hne']
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [qPolyEval_apply]
        dsimp only [cR]
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [hsum_piece s₂ (by omega), hsum_piece (s₂ + m) hm2,
          hsum_piece p_sum (by dsimp [p_sum]; omega),
          hsum_piece p_diff (Nat.mod_lt _ (by omega))]
        dsimp [v_sum, v_diff]
        ring
      rw [hL, hR]
      exact hy
    have hp_sum_ne_0 : p_sum ≠ 0 := by dsimp [p_sum]; omega
    have hp_sum_ne_s1 : p_sum ≠ s₁ := by dsimp [p_sum]; omega
    have hp_sum_ne_s1m : p_sum ≠ s₁ + m := by dsimp [p_sum]; omega
    have hp_sum_ne_s2 : p_sum ≠ s₂ := by dsimp [p_sum]; omega
    have hp_sum_ne_s2m : p_sum ≠ s₂ + m := by dsimp [p_sum]; omega
    have hp_sum_ne_diff : p_sum ≠ p_diff := by
      dsimp [p_sum, p_diff]
      by_cases hlt : s₁ + s₂ + m < 2 * m
      · rw [hn, Nat.mod_eq_of_lt hlt]; omega
      · have hlt2 : s₁ + s₂ + m - 2 * m < 2 * m := by omega
        have hmod : (s₁ + s₂ + m) % n = s₁ + s₂ + m - 2 * m := by
          rw [hn, Nat.mod_eq_sub_mod (by omega : 2 * m ≤ s₁ + s₂ + m), Nat.mod_eq_of_lt hlt2]
        rw [hmod]; omega
    have hp_diff_ne_s1 : p_diff ≠ s₁ := by
      dsimp [p_diff]; intro heq
      by_cases hlt : s₁ + s₂ + m < 2 * m
      · rw [hn, Nat.mod_eq_of_lt hlt] at heq; omega
      · have hmod : (s₁ + s₂ + m) % n = s₁ + s₂ - m := by
          have hlt2 : s₁ + s₂ - m < 2 * m := by omega
          rw [hn, show s₁ + s₂ + m = s₁ + s₂ - m + 2 * m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hlt2]
        rw [hmod] at heq; omega
    have hp_diff_ne_s1m : p_diff ≠ s₁ + m := by
      dsimp [p_diff]; intro heq
      by_cases hlt : s₁ + s₂ + m < 2 * m
      · rw [hn, Nat.mod_eq_of_lt hlt] at heq; omega
      · have hmod : (s₁ + s₂ + m) % n = s₁ + s₂ - m := by
          have hlt2 : s₁ + s₂ - m < 2 * m := by omega
          rw [hn, show s₁ + s₂ + m = s₁ + s₂ - m + 2 * m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hlt2]
        rw [hmod] at heq; omega
    have hp_diff_ne_s2 : p_diff ≠ s₂ := by
      dsimp [p_diff]; intro heq
      by_cases hlt : s₁ + s₂ + m < 2 * m
      · rw [hn, Nat.mod_eq_of_lt hlt] at heq; omega
      · have hmod : (s₁ + s₂ + m) % n = s₁ + s₂ - m := by
          have hlt2 : s₁ + s₂ - m < 2 * m := by omega
          rw [hn, show s₁ + s₂ + m = s₁ + s₂ - m + 2 * m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hlt2]
        rw [hmod] at heq; omega
    have hp_diff_ne_s2m : p_diff ≠ s₂ + m := by
      dsimp [p_diff]; intro heq
      by_cases hlt : s₁ + s₂ + m < 2 * m
      · rw [hn, Nat.mod_eq_of_lt hlt] at heq; omega
      · have hmod : (s₁ + s₂ + m) % n = s₁ + s₂ - m := by
          have hlt2 : s₁ + s₂ - m < 2 * m := by omega
          rw [hn, show s₁ + s₂ + m = s₁ + s₂ - m + 2 * m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hlt2]
        rw [hmod] at heq; omega
    by_cases hb0 : b = 0
    · have ha0 : a ≠ 0 := by
        intro ha
        have hdet := gl2_det_ne_zero M
        have : a * d - b * c = 0 := by rw [ha, hb0, zero_mul, zero_mul, sub_zero]
        exact hdet this
      have hs12 : s₁ = s₂ := by
        by_contra hne
        have hcL_s2 : cL ⟨s₂, by omega⟩ = 0 := by
          simp [cL, show s₂ ≠ 0 by omega, show s₂ ≠ s₁ by exact Ne.symm hne,
            show s₂ ≠ s₁ + m by omega]
        have hcR_s2 := congrFun hc_eq ⟨s₂, by omega⟩
        rw [hcL_s2] at hcR_s2
        simp only [cR, ite_true, show s₂ ≠ s₂ + m by omega, hp_sum_ne_s2.symm,
          hp_diff_ne_s2.symm, ite_false, add_zero] at hcR_s2
        exact pow_ne_zero (q ^ s₂) ha0 hcR_s2.symm
      subst hs12
      have h_s1 := congrFun hc_eq ⟨s₁, by omega⟩
      have h_s1m := congrFun hc_eq ⟨s₁ + m, hm1⟩
      simp only [cL, cR, show s₁ ≠ 0 by omega, show s₁ + m ≠ 0 by omega,
        show s₁ + m ≠ s₁ by omega, hp_sum_ne_s1.symm, hp_sum_ne_s1m.symm,
        hp_diff_ne_s1.symm, hp_diff_ne_s1m.symm, ite_true, ite_false, add_zero, zero_add]
        at h_s1 h_s1m
      have hnorm_δ' : algebraMap K E (Algebra.norm K δ') =
          algebraMap K E (Algebra.norm K θ) := by
        rw [hnorm_half δ', hnorm_half θ]
        have h1pow : (d * δ') ^ (q ^ m + 1) = (θ * a ^ (q ^ (s₁ + m))) ^ (q ^ m + 1) := by
          rw [h_s1m]
        have h2pow : d ^ (q ^ m + 1) = (a ^ (q ^ s₁)) ^ (q ^ m + 1) := by
          have hs_eq : d = a ^ (q ^ s₁) := by
            simpa [hm.ne'] using h_s1
          rw [hs_eq]
        rw [mul_pow, mul_pow, h2pow, hnorm_period s₁ a, mul_comm (θ ^ (q ^ m + 1))] at h1pow
        exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ ha0)) h1pow
      have hK_norm : Algebra.norm K δ' = Algebra.norm K θ := K.subtype.injective hnorm_δ'
      rw [ringAut_algebraNorm_frobeniusPow hm hn] at hK_norm
      let σ₁ : RingAut K := (restrictFrobeniusPowRingAut (F := F) m τ)⁻¹
      have hinv : Algebra.norm K δ = σ₁ (Algebra.norm K θ) := by
        apply (restrictFrobeniusPowRingAut (F := F) m τ).injective
        change restrictFrobeniusPowRingAut (F := F) m τ (Algebra.norm K δ) =
          (restrictFrobeniusPowRingAut (F := F) m τ)
            ((restrictFrobeniusPowRingAut (F := F) m τ).symm (Algebra.norm K θ))
        rw [RingEquiv.apply_symm_apply]
        exact hK_norm
      exact ⟨σ₁, Or.inl ⟨rfl, hinv⟩⟩
    · have hv_sum_zero : v_sum = 0 := by
        have h := congrFun hc_eq ⟨p_sum, by dsimp [p_sum]; omega⟩
        simp only [cL, cR, hp_sum_ne_0, hp_sum_ne_s1, hp_sum_ne_s1m, hp_sum_ne_s2,
          hp_sum_ne_s2m, hp_sum_ne_diff, ite_true, ite_false, add_zero, zero_add] at h
        exact h.symm
      have h_b : b ^ (q ^ s₂) = -(θ * (b * δ') ^ (q ^ (s₂ + m))) :=
        eq_neg_of_add_eq_zero_left hv_sum_zero
      have hv_diff_ne : v_diff ≠ 0 := by
        have hmul : v_diff = θ * b ^ (q ^ (s₂ + m)) *
            (1 - (algebraMap K E (Algebra.norm K δ')) ^ (q ^ s₂)) := by
          dsimp [v_diff]
          rw [mul_pow, h_b]
          have hpow_m : (algebraMap K E (Algebra.norm K δ')) ^ (q ^ s₂) =
              δ' ^ (q ^ (s₂ + m)) * δ' ^ (q ^ s₂) := by
            rw [hnorm_half δ', ← pow_mul, add_mul, one_mul, mul_comm (q ^ m), ← pow_add,
              pow_add, add_comm s₂ m]
          change -(θ * (b * δ') ^ (q ^ (s₂ + m))) * δ' ^ (q ^ s₂) + θ * b ^ (q ^ (s₂ + m)) =
            θ * b ^ (q ^ (s₂ + m)) * (1 - (algebraMap K E (Algebra.norm K δ')) ^ (q ^ s₂))
          rw [hpow_m, mul_pow]
          ring
        rw [hmul]
        refine mul_ne_zero (mul_ne_zero hθ0 (pow_ne_zero _ hb0)) ?_
        rw [sub_ne_zero]
        intro heq1
        have heq_norm : (Algebra.norm K δ') ^ (q ^ s₂) = 1 := by
          apply K.subtype.injective
          change (algebraMap K E (Algebra.norm K δ')) ^ (q ^ s₂) = 1
          exact heq1.symm
        have hpow_1 : Algebra.norm K δ' = 1 := by
          have heq_frob : (qFrob ^ s₂) (Algebra.norm K δ') = (qFrob ^ s₂) 1 := by
            rw [hpow_qFrob, heq_norm, map_one]
          exact (qFrob ^ s₂).injective heq_frob
        exact hNδ' hpow_1
      have hp_diff_eq_0 : p_diff = 0 := by
        by_contra hne0
        have hcL_d : cL ⟨p_diff, Nat.mod_lt _ (by omega)⟩ = 0 := by
          simp [cL, hne0, hp_diff_ne_s1, hp_diff_ne_s1m]
        have hcR_d := congrFun hc_eq ⟨p_diff, Nat.mod_lt _ (by omega)⟩
        rw [hcL_d] at hcR_d
        simp only [cR, hp_diff_ne_s2, hp_diff_ne_s2m, hp_sum_ne_diff.symm, ite_true, ite_false,
          add_zero, zero_add] at hcR_d
        exact hv_diff_ne hcR_d.symm
      have hs12 : s₁ + s₂ = m := by
        dsimp [p_diff] at hp_diff_eq_0
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hp_diff_eq_0
        rcases t with _ | _ | t
        · omega
        · rw [hn] at ht; omega
        · have : 2 * n ≤ n * (t + 1 + 1) := by
            have := Nat.mul_le_mul_left n (by omega : 2 ≤ t + 1 + 1)
            omega
          omega
      have hnorm_prod : algebraMap K E (Algebra.norm K θ) *
          (algebraMap K E (Algebra.norm K δ')) ^ (q ^ s₂) = 1 := by
        have hpow := congrArg (· ^ (q ^ m + 1)) h_b
        have hneg1 : (-1 : E) ^ (q ^ m + 1) = 1 := neg_one_pow_natCard_pow_add_one (F := F) m
        rw [neg_eq_neg_one_mul, mul_pow, hneg1, one_mul, mul_pow, mul_pow, ← hnorm_half θ,
          mul_pow, hnorm_period s₂ b] at hpow
        have hpow_d : (δ' ^ (q ^ (s₂ + m))) ^ (q ^ m + 1) =
            (algebraMap K E (Algebra.norm K δ')) ^ (q ^ s₂) := by
          rw [hnorm_period s₂ δ', ← pow_mul, mul_comm (q ^ s₂), pow_mul, ← hnorm_half δ']
        rw [hpow_d] at hpow
        have hne_b : (b ^ (q ^ s₂)) ^ (q ^ m + 1) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hb0)
        have hpow' : (b ^ (q ^ s₂)) ^ (q ^ m + 1) * 1 =
            (b ^ (q ^ s₂)) ^ (q ^ m + 1) *
              (algebraMap K E (Algebra.norm K θ) *
                (algebraMap K E (Algebra.norm K δ')) ^ (q ^ s₂)) := by
          calc (b ^ (q ^ s₂)) ^ (q ^ m + 1) * 1
              = (b ^ (q ^ s₂)) ^ (q ^ m + 1) := mul_one _
            _ = algebraMap K E (Algebra.norm K θ) *
                  ((b ^ (q ^ s₂)) ^ (q ^ m + 1) *
                    (algebraMap K E (Algebra.norm K δ')) ^ (q ^ s₂)) := hpow
            _ = (b ^ (q ^ s₂)) ^ (q ^ m + 1) *
                  (algebraMap K E (Algebra.norm K θ) *
                    (algebraMap K E (Algebra.norm K δ')) ^ (q ^ s₂)) := by ring
        exact (mul_left_cancel₀ hne_b hpow').symm
      have hK_prod : Algebra.norm K θ * (Algebra.norm K δ') ^ (q ^ s₂) = 1 := by
        apply K.subtype.injective
        change algebraMap K E (Algebra.norm K θ * (Algebra.norm K δ') ^ (q ^ s₂)) = 1
        rw [map_mul, map_pow]
        exact hnorm_prod
      let σ₁ : RingAut K := (restrictFrobeniusPowRingAut (F := F) m τ)⁻¹ * (qFrob ^ s₂)⁻¹
      have hprod_fin : Algebra.norm K δ * σ₁ (Algebra.norm K θ) = 1 := by
        have h1 : (qFrob ^ s₂) (Algebra.norm K δ') = (Algebra.norm K δ') ^ (q ^ s₂) :=
          hpow_qFrob s₂ _
        have h2 : (Algebra.norm K θ) * (qFrob ^ s₂) (Algebra.norm K δ') = 1 := by
          rw [h1]; exact hK_prod
        have h3 := congrArg (qFrob ^ s₂).symm h2
        rw [map_mul, map_one, RingEquiv.symm_apply_apply, mul_comm] at h3
        have h4 := congrArg (restrictFrobeniusPowRingAut (F := F) m τ).symm h3
        rw [map_mul, map_one, ringAut_algebraNorm_frobeniusPow hm hn,
          RingEquiv.symm_apply_apply] at h4
        change Algebra.norm K δ *
            ((restrictFrobeniusPowRingAut (F := F) m τ)⁻¹
              ((qFrob ^ s₂)⁻¹ (Algebra.norm K θ))) = 1 at h4
        exact h4
      exact ⟨σ₁, Or.inr ⟨hs12, hprod_fin⟩⟩
  · rintro ⟨σ, ⟨rfl, hnorm⟩ | ⟨hsum, hnorm⟩⟩
    · obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_eq (F := F) (E := E) m σ⁻¹
      have hnorm_eq : Algebra.norm K (τ δ) = Algebra.norm K θ := by
        rw [ringAut_algebraNorm_frobeniusPow hm hn, hτ]
        have h1 := congrArg σ.symm hnorm
        change σ.symm (Algebra.norm K δ) = σ.symm (σ (Algebra.norm K θ)) at h1
        rw [RingEquiv.symm_apply_apply] at h1
        exact h1
      obtain ⟨u, hu⟩ := exists_units_pow_sub_one_mul_eq_norm hm hn hnorm_eq hθ0
      let a : E := (u : E) ^ (q ^ (2 * m - s₁))
      let d : E := (u : E)
      have ha0 : a ≠ 0 := pow_ne_zero _ u.ne_zero
      have ha_s1 : a ^ (q ^ s₁) = (u : E) := by
        dsimp [a]
        rw [← pow_mul, ← pow_add, show 2 * m - s₁ + s₁ = 2 * m by omega, ← hn,
          pow_natCard_pow_finrank]
      have ha_s1m : a ^ (q ^ (s₁ + m)) = (u : E) ^ (q ^ m) := by
        dsimp [a]
        rw [← pow_mul, ← pow_add, show 2 * m - s₁ + (s₁ + m) = 2 * m + m by omega,
          pow_add, pow_mul, ← hn, pow_natCard_pow_finrank]
      let M := gl2Of a 0 0 d (by rw [mul_zero, sub_zero]; exact mul_ne_zero ha0 u.ne_zero)
      refine ⟨⟨M, τ⟩, ?_⟩
      rw [gammaLinearMapSubmoduleF_graphSubmodule_eq_iff, ringAut_conj_cmpzMap]
      intro y
      simp only [M, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
        gl2Of_val_one_one, zero_mul, add_zero, zero_add, cmpzMap_apply hm hm1]
      change d * (y ^ (q ^ s₁) + τ δ * y ^ (q ^ (s₁ + m))) =
        (a * y) ^ (q ^ s₁) + θ * (a * y) ^ (q ^ (s₁ + m))
      rw [mul_pow, mul_pow]
      have hu_mul : d * τ δ = θ * (u : E) ^ (q ^ m) := by
        dsimp [d]
        have hqpos : 1 ≤ q ^ m := Nat.one_le_pow m q Finite.card_pos
        have hu1 : (u : E) ^ (q ^ m) = (u : E) * (u : E) ^ (q ^ m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hqpos, pow_add, pow_one, mul_comm]
        rw [hu1, hu]
        calc
          (u : E) * τ δ = θ * (u : E) * (τ δ / θ) := by
              rw [mul_comm θ, mul_assoc, mul_div_cancel₀ _ hθ0]
          _ = θ * ((u : E) * (τ δ / θ)) := by ring
      rw [ha_s1, ha_s1m, mul_add, ← mul_assoc d, hu_mul]
      ring
    · obtain ⟨τ, hτ⟩ := exists_ringAut_restrict_eq (F := F) (E := E) m ((qFrob ^ (m - s₂)) * σ⁻¹)
      have hτ_apply : ∀ z : K, restrictFrobeniusPowRingAut (F := F) m τ z =
          (σ⁻¹ z) ^ (q ^ (m - s₂)) := by
        intro z
        rw [hτ]
        change (qFrob ^ (m - s₂)) (σ⁻¹ z) = _
        rw [hpow_qFrob]
      have hnorm_prod_tau : Algebra.norm K (τ δ) * (Algebra.norm K θ) ^ (q ^ (m - s₂)) = 1 := by
        have h1 := congrArg (fun z : K ↦ ((σ⁻¹ z) ^ (q ^ (m - s₂)) : K)) hnorm
        rw [map_mul, mul_pow, map_one, one_pow] at h1
        have hid : σ⁻¹ (σ (Algebra.norm K θ)) = Algebra.norm K θ :=
          RingEquiv.symm_apply_apply σ (Algebra.norm K θ)
        rw [hid, ← hτ_apply (Algebra.norm K δ), ← ringAut_algebraNorm_frobeniusPow hm hn] at h1
        exact h1
      have hNθm : Algebra.norm K (τ δ) * (Algebra.norm K θ) ^ (q ^ s₁) = 1 := by
        rwa [show m - s₂ = s₁ by omega] at hnorm_prod_tau
      have hNδ_pow : (Algebra.norm K (τ δ)) ^ (q ^ s₂) * Algebra.norm K θ = 1 := by
        have h1 := congrArg (· ^ (q ^ s₂)) hNθm
        rw [mul_pow, ← pow_mul, ← pow_add, hsum, one_pow] at h1
        have hK_frob : (Algebra.norm K θ) ^ (q ^ m) = Algebra.norm K θ := by
          apply K.subtype.injective
          change (algebraMap K E (Algebra.norm K θ)) ^ (q ^ m) = algebraMap K E (Algebra.norm K θ)
          exact (IntermediateField.mem_frobeniusPow).mp (Algebra.norm K θ).2
        rwa [hK_frob] at h1
      have hinv : Algebra.norm K (τ δ ^ (q ^ s₂)) * Algebra.norm K θ = 1 := by
        have hpow_norm : Algebra.norm K (τ δ ^ (q ^ s₂)) = (Algebra.norm K (τ δ)) ^ (q ^ s₂) := by
          apply K.subtype.injective
          change algebraMap K E (Algebra.norm K (τ δ ^ (q ^ s₂))) =
            (algebraMap K E (Algebra.norm K (τ δ))) ^ (q ^ s₂)
          rw [hnorm_half, hnorm_half, ← pow_mul, mul_comm (q ^ s₂), pow_mul]
        rwa [hpow_norm]
      let w : E := (τ δ) ^ (q ^ (s₂ + m))
      have hw0 : w ≠ 0 := pow_ne_zero _ ((map_ne_zero τ).mpr hδ0)
      have hw_norm : w ^ (q ^ m + 1) * θ ^ (q ^ m + 1) = 1 := by
        have hw_eq : w ^ (q ^ m + 1) = ((τ δ) ^ (q ^ s₂)) ^ (q ^ m + 1) := by
          dsimp [w]
          exact hnorm_period s₂ (τ δ)
        rw [hw_eq, ← hnorm_half, ← hnorm_half, ← map_mul, hinv, map_one]
      have hwθ_norm : Algebra.norm K (-(θ * w)⁻¹) = 1 := by
        apply K.subtype.injective
        change algebraMap K E (Algebra.norm K (-(θ * w)⁻¹)) = 1
        rw [hnorm_half, neg_eq_neg_one_mul, mul_pow, neg_one_pow_natCard_pow_add_one (F := F) m,
          one_mul, inv_pow, mul_pow, mul_comm (θ ^ _), hw_norm, inv_one]
      obtain ⟨u, hu⟩ := (pow_add_one_eq_one_iff_exists_units_pow_sub_one hm hn (-(θ * w)⁻¹)).mp
        ((norm_frobeniusPow_half_eq_one_iff hm hn (-(θ * w)⁻¹)).mp hwθ_norm)
      have h_b_val : θ * ((u : E) ^ (q ^ m) * w) = -(u : E) := by
        have hqpos : 1 ≤ q ^ m := Nat.one_le_pow m q Finite.card_pos
        have hu1 : (u : E) ^ (q ^ m) = (u : E) * (u : E) ^ (q ^ m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hqpos, pow_add, pow_one, mul_comm]
        rw [hu1, hu]
        calc
          θ * ((u : E) * -((θ * w)⁻¹) * w) = -((u : E) * ((θ * w) * (θ * w)⁻¹)) := by ring
          _ = -(u : E) := by rw [mul_inv_cancel₀ (mul_ne_zero hθ0 hw0), mul_one]
      let b : E := (u : E) ^ (q ^ (2 * m - s₂))
      have hb0 : b ≠ 0 := pow_ne_zero _ u.ne_zero
      have hb_s2 : b ^ (q ^ s₂) = (u : E) := by
        dsimp [b]
        rw [← pow_mul, ← pow_add, show 2 * m - s₂ + s₂ = 2 * m by omega, ← hn,
          pow_natCard_pow_finrank]
      have hb_s2m : b ^ (q ^ (s₂ + m)) = (u : E) ^ (q ^ m) := by
        dsimp [b]
        rw [← pow_mul, ← pow_add, show 2 * m - s₂ + (s₂ + m) = 2 * m + m by omega,
          pow_add, pow_mul, ← hn, pow_natCard_pow_finrank]
      have h_b_theta : θ * (b ^ (q ^ (s₂ + m)) * (τ δ) ^ (q ^ (s₂ + m))) = -(b ^ (q ^ s₂)) := by
        rw [hb_s2, hb_s2m]
        exact h_b_val
      let c : E := b ^ (q ^ s₂) * (τ δ) ^ (q ^ s₂) + θ * b ^ (q ^ (s₂ + m))
      have hNτδ_ne1 : (algebraMap K E (Algebra.norm K (τ δ))) ^ (q ^ s₂) ≠ 1 := by
        intro h1
        have h1K : (Algebra.norm K (τ δ)) ^ (q ^ s₂) = 1 := by
          apply K.subtype.injective
          change (algebraMap K E (Algebra.norm K (τ δ))) ^ (q ^ s₂) = 1
          exact h1
        have hpow_1 : Algebra.norm K (τ δ) = 1 := by
          have heq_frob : (qFrob ^ s₂) (Algebra.norm K (τ δ)) = (qFrob ^ s₂) 1 := by
            rw [hpow_qFrob, h1K, map_one]
          exact (qFrob ^ s₂).injective heq_frob
        apply hNδ
        have h2 := ringAut_algebraNorm_frobeniusPow hm hn τ δ
        rw [hpow_1] at h2
        exact (restrictFrobeniusPowRingAut (F := F) m τ).injective (h2.symm.trans (map_one _).symm)
      have hc0 : c ≠ 0 := by
        have hcw : c = θ * b ^ (q ^ (s₂ + m)) *
            (1 - (algebraMap K E (Algebra.norm K (τ δ))) ^ (q ^ s₂)) := by
          have hb_neg : b ^ (q ^ s₂) = -(θ * (b ^ (q ^ (s₂ + m)) * (τ δ) ^ (q ^ (s₂ + m)))) := by
            rw [← neg_neg (b ^ (q ^ s₂)), ← h_b_theta]
          have hpow_m : (algebraMap K E (Algebra.norm K (τ δ))) ^ (q ^ s₂) =
              (τ δ) ^ (q ^ (s₂ + m)) * (τ δ) ^ (q ^ s₂) := by
            rw [hnorm_half (τ δ), ← pow_mul, add_mul, one_mul, mul_comm (q ^ m), ← pow_add,
              pow_add, add_comm s₂ m]
          dsimp [c]
          rw [hb_neg]
          change -(θ * (b ^ (q ^ (s₂ + m)) * (τ δ) ^ (q ^ (s₂ + m)))) * (τ δ) ^ (q ^ s₂) +
              θ * b ^ (q ^ (s₂ + m)) =
            θ * b ^ (q ^ (s₂ + m)) * (1 - (algebraMap K E (Algebra.norm K (τ δ))) ^ (q ^ s₂))
          rw [hpow_m]
          ring
        rw [hcw]
        exact mul_ne_zero (mul_ne_zero hθ0 (pow_ne_zero _ hb0)) (sub_ne_zero.mpr hNτδ_ne1.symm)
      let M := gl2Of 0 b c 0 (by rw [zero_mul, zero_sub, neg_ne_zero]; exact mul_ne_zero hb0 hc0)
      refine ⟨⟨M, τ⟩, ?_⟩
      rw [gammaLinearMapSubmoduleF_graphSubmodule_eq_iff, ringAut_conj_cmpzMap]
      intro y
      simp only [M, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
        gl2Of_val_one_one, zero_mul, add_zero, zero_add, cmpzMap_apply hm hm1,
        cmpzMap_apply hm hm2]
      change c * y =
        (b * (y ^ (q ^ s₁) + τ δ * y ^ (q ^ (s₁ + m)))) ^ (q ^ s₂) +
          θ * (b * (y ^ (q ^ s₁) + τ δ * y ^ (q ^ (s₁ + m)))) ^ (q ^ (s₂ + m))
      rw [mul_pow, mul_pow, hqpow_add, hqpow_add, mul_pow, mul_pow]
      have h_exp1 : (y ^ (q ^ s₁)) ^ (q ^ s₂) = y ^ (q ^ m) := by
        rw [← pow_mul, ← pow_add, hsum]
      have h_exp2 : (y ^ (q ^ (s₁ + m))) ^ (q ^ s₂) = y := by
        rw [← pow_mul, ← pow_add, show s₁ + m + s₂ = 2 * m by omega, ← hn, pow_natCard_pow_finrank]
      have h_exp3 : (y ^ (q ^ s₁)) ^ (q ^ (s₂ + m)) = y := by
        rw [← pow_mul, ← pow_add, show s₁ + (s₂ + m) = 2 * m by omega, ← hn,
          pow_natCard_pow_finrank]
      have h_exp4 : (y ^ (q ^ (s₁ + m))) ^ (q ^ (s₂ + m)) = y ^ (q ^ m) := by
        rw [← pow_mul, ← pow_add, show s₁ + m + (s₂ + m) = 2 * m + m by omega, pow_add,
          pow_mul, ← hn, pow_natCard_pow_finrank]
      rw [h_exp1, h_exp2, h_exp3, h_exp4]
      have hprod_eq :
          θ * b ^ (q ^ (s₂ + m)) * ((τ δ) ^ (q ^ (s₂ + m)) * y ^ (q ^ m)) =
            -(b ^ (q ^ s₂) * y ^ (q ^ m)) := by
        rw [← mul_assoc (θ * b ^ (q ^ (s₂ + m))), mul_assoc θ (b ^ (q ^ (s₂ + m))), h_b_theta,
          neg_mul]
      calc
        c * y
          = b ^ (q ^ s₂) * y ^ (q ^ m) +
              (b ^ (q ^ s₂) * (τ δ ^ (q ^ s₂) * y) +
                (θ * (b ^ (q ^ (s₂ + m)) * y) +
                  θ * b ^ (q ^ (s₂ + m)) * ((τ δ) ^ (q ^ (s₂ + m)) * y ^ (q ^ m)))) := by
              dsimp [c]
              rw [hprod_eq]
              ring
        _ = b ^ (q ^ s₂) * (y ^ (q ^ m) + τ δ ^ (q ^ s₂) * y) +
              θ * (b ^ (q ^ (s₂ + m)) * (y + (τ δ) ^ (q ^ (s₂ + m)) * y ^ (q ^ m))) := by
              ring

end CMPZSubspaceEquiv

end Papers.arxiv_2212_13037
