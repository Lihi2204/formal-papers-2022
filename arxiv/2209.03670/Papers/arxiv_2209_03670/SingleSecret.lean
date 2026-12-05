module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. K. Sharma, Ritumoni Sarma, Neha Arora,
   Vidya Sagar, "Multisecret-sharing scheme with two-level security and its applications in
   Blockchain", arXiv:2209.03670, https://arxiv.org/abs/2209.03670. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03670.Defs

import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Single-Secret Two-Level Shamir Scheme (`arXiv:2209.03670`)

This module proves threshold correctness, cheating detection, level-2 perfection, and the exact
characterization of level-1 perfection for the single-secret two-level secret-sharing scheme of
Section 3.1 (`main.tex:263-350`) and its Section 5.1 security analysis (`main.tex:648-687`).

## Main results

- `singleSecret_level1_recover_poly`, `singleSecret_level1_recover_hash`,
  `singleSecret_level1_verify`, `singleSecret_level1_rejects_cheater`: level-1 Lagrange recovery
  and honesty verification (`main.tex:322-344`).
- `singleSecret_level2_recover_poly`, `singleSecret_level2_recover_secret`,
  `singleSecret_twoLevel_correct`: level-2 secret recovery and end-to-end protocol correctness
  (`main.tex:345-348`).
- `singleSecretLevel2Scheme`, `singleSecretLevel2_perfectlyPrivate`: level-2 scheme coincides with
  Shamir's `(t, m)`-threshold scheme and is perfectly private.
- `singleSecretLevel1_viewIndist_iff`: exact characterization showing that level-1 view
  indistinguishability holds if and only if `H : ZMod p → ZMod p` is bijective or constant
  (proving both the sharp bijective repair `singleSecretLevel1SchemeOfBijective` and refuting
  unrestricted perfection for non-bijective one-way maps such as `H(n) = n^2` and
  `H(n) = 3^n mod 199`).
-/

public section

namespace Papers.arxiv_2209_03670

open Polynomial
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF

/-! ### Correctness and Cheating Detection (Section 3.1.3, `main.tex:322-350`) -/

section Correctness

variable {p t m : ℕ}

/-- Any coalition of at least `t` honest participants recovers the level-1 verification
polynomial `h(x)` identically by Lagrange interpolation (`main.tex:323, 338`). -/
theorem singleSecret_level1_recover_poly (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (s : ZMod p) (r : Fin (t - 1) → ZMod p)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    recoverPoly setup S (fun i : S => singleSecretLevel1Share setup H s r i) =
      singleSecretHashPoly t H s r := by
  have hdeg : (singleSecretHashPoly t H s r).degree < S.card :=
    lt_of_lt_of_le (degree_singleSecretHashPoly_lt setup.t_pos H s r) (by exact_mod_cast hS)
  simpa only [singleSecretLevel1Share_eq_eval] using recoverPoly_eq_of_degree_lt setup S hdeg

/-- Any honest coalition of at least `t` participants passes the system's level-1 honesty
verification (`main.tex:339-344`). -/
theorem singleSecret_level1_verify (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (s : ZMod p) (r : Fin (t - 1) → ZMod p)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    verifyLevel1Poly setup (singleSecretHashPoly t H s r) S
      (fun i : S => singleSecretLevel1Share setup H s r i) :=
  (verifyLevel1Poly_iff _ _ _ _).mpr (singleSecret_level1_recover_poly setup H s r hS)

/-- Any coalition of at least `t` honest participants recovers `H(s)` as the constant term of
`h(x)` (`main.tex:323`). -/
theorem singleSecret_level1_recover_hash (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (s : ZMod p) (r : Fin (t - 1) → ZMod p)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    recoverSecret setup S (fun i : S => singleSecretLevel1Share setup H s r i) = H s := by
  rw [recoverSecret_eq_constantCoeff, singleSecret_level1_recover_poly setup H s r hS,
    constantCoeff_singleSecretHashPoly]

/-- If any participant in a coalition submits an altered level-1 share, the interpolated
polynomial cannot match `h(x)`, so level-1 verification rejects (`main.tex:339-342`). -/
theorem singleSecret_level1_rejects_cheater (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (s : ZMod p) (r : Fin (t - 1) → ZMod p)
    (S : Finset (Fin m)) (submitted : S → ZMod p)
    (hcheat : ∃ i : S, submitted i ≠ singleSecretLevel1Share setup H s r i) :
    ¬ verifyLevel1Poly setup (singleSecretHashPoly t H s r) S submitted := by
  intro hver
  rcases hcheat with ⟨i, hi⟩
  have hpoly : recoverPoly setup S submitted = singleSecretHashPoly t H s r :=
    (verifyLevel1Poly_iff _ _ _ _).mp hver
  have heval := congrArg (fun q : Polynomial (ZMod p) => q.eval (setup.a i)) hpoly
  rw [eval_recoverPoly_at_node, ← singleSecretLevel1Share_eq_eval] at heval
  exact hi heval

/-- Any coalition of at least `t` verified participants recovers the level-2 polynomial `f(x)`
identically by Lagrange interpolation (`main.tex:325, 346`). -/
theorem singleSecret_level2_recover_poly (setup : TwoLevelSetup p t m)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    recoverPoly setup S (fun i : S => singleSecretLevel2Share setup s r i) =
      singleSecretPoly t s r := by
  have hdeg : (singleSecretPoly t s r).degree < S.card :=
    lt_of_lt_of_le (degree_singleSecretPoly_lt setup.t_pos s r) (by exact_mod_cast hS)
  simpa only [singleSecretLevel2Share_eq_eval] using recoverPoly_eq_of_degree_lt setup S hdeg

/-- Any coalition of at least `t` verified participants recovers the secret `s`
(`main.tex:325, 347`). -/
theorem singleSecret_level2_recover_secret (setup : TwoLevelSetup p t m)
    (s : ZMod p) (r : Fin (t - 1) → ZMod p)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    recoverSecret setup S (fun i : S => singleSecretLevel2Share setup s r i) = s := by
  rw [recoverSecret_eq_constantCoeff, singleSecret_level2_recover_poly setup s r hS,
    constantCoeff_singleSecretPoly]

/-- End-to-end two-level correctness of Section 3.1: any coalition of size at least `t`
passes level-1 verification (recovering `h` and `H s`) and then recovers `f` and `s` at
level 2 (`main.tex:322-350`). -/
theorem singleSecret_twoLevel_correct (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (s : ZMod p) (r : Fin (t - 1) → ZMod p)
    {S : Finset (Fin m)} (hS : t ≤ S.card) :
    verifyLevel1Poly setup (singleSecretHashPoly t H s r) S
        (fun i : S => singleSecretLevel1Share setup H s r i) ∧
      recoverSecret setup S (fun i : S => singleSecretLevel1Share setup H s r i) = H s ∧
      recoverSecret setup S (fun i : S => singleSecretLevel2Share setup s r i) = s :=
  ⟨singleSecret_level1_verify setup H s r hS,
    singleSecret_level1_recover_hash setup H s r hS,
    singleSecret_level2_recover_secret setup s r hS⟩

end Correctness

/-! ### Level-2 Perfect Privacy (`Cslib` Shamir Equivalence) -/

section Level2Privacy

variable {p t m : ℕ}

/-- The level-2 single-secret scheme packaged as a `Cslib.Crypto.Protocols.SecretSharing.Scheme`
(coinciding with `Shamir.scheme setup.toShamirParams`). -/
noncomputable def singleSecretLevel2Scheme (setup : TwoLevelSetup p t m) :
    SecretSharingScheme (ZMod p) (Fin (t - 1) → ZMod p) (Fin m) (ZMod p) :=
  let _ : Fact p.Prime := ⟨setup.prime_p⟩
  ShamirScheme setup.toShamirParams

/-- Level-2 shares of `singleSecretLevel2Scheme` equal `singleSecretLevel2Share`. -/
theorem singleSecretLevel2Scheme_share (setup : TwoLevelSetup p t m)
    (r : Fin (t - 1) → ZMod p) (s : ZMod p) (i : Fin m) :
    (singleSecretLevel2Scheme setup).share r s i = singleSecretLevel2Share setup s r i := by
  have : Fact p.Prime := ⟨setup.prime_p⟩
  exact (singleSecretLevel2Share_eq_shamir_share setup s r i).symm

/-- Level 2 of the single-secret scheme is perfectly private (`main.tex:147-149, 687`). -/
theorem singleSecretLevel2_perfectlyPrivate (setup : TwoLevelSetup p t m) :
    PerfectSecretSharing (singleSecretLevel2Scheme setup) :=
  Scheme.perfectlyPrivate (singleSecretLevel2Scheme setup)

end Level2Privacy

/-! ### Exact Characterization of Level-1 Perfect Privacy -/

section Level1Privacy

variable {p t m : ℕ}

/-- Uniform distribution on dealer tail randomness `Fin (t - 1) → ZMod p`. -/
noncomputable def uniformTailDist (setup : TwoLevelSetup p t m) :
    PMF (Fin (t - 1) → ZMod p) :=
  let _ : NeZero p := setup.zmod_neZero
  uniformOfFintype (Fin (t - 1) → ZMod p)

/-- When `H : ZMod p → ZMod p` is bijective, level 1 of the single-secret scheme is a
perfectly private `(t, m)`-threshold `Cslib` secret-sharing scheme (sharp repair of
Section 5.1 for Section 3.1, `main.tex:687`). -/
noncomputable def singleSecretLevel1SchemeOfBijective (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (hH : Function.Bijective H) :
    SecretSharingScheme (ZMod p) (Fin (t - 1) → ZMod p) (Fin m) (ZMod p) where
  gen := uniformTailDist setup
  share r s i := singleSecretLevel1Share setup H s r i
  reconstruct S vals := (Equiv.ofBijective H hH).symm (recoverSecret setup S vals)
  authorized S := t ≤ S.card
  authorized_mono _ _ hst hs := le_trans hs (Finset.card_le_card hst)
  correct r s S hS := by
    rw [singleSecret_level1_recover_hash setup H s r hS]
    exact (Equiv.ofBijective H hH).symm_apply_apply s
  view_indist S hS s₀ s₁ := by
    have : Fact p.Prime := ⟨setup.prime_p⟩
    let e : (Fin (t - 1) → ZMod p) ≃ (Fin (t - 1) → ZMod p) :=
      Equiv.piCongrRight fun _ => Equiv.ofBijective H hH
    have hmap (s : ZMod p) :
        viewDistOf (uniformTailDist setup)
            (fun r s' i => singleSecretLevel1Share setup H s' r i) S s =
          viewDistOf (uniformOfFintype (Fin (t - 1) → ZMod p))
            (Shamir.share setup.toShamirParams) S (H s) := by
      change PMF.map (fun r : Fin (t - 1) → ZMod p =>
            (fun i : S => singleSecretLevel1Share setup H s r i : S → ZMod p))
            (uniformOfFintype (Fin (t - 1) → ZMod p)) =
          PMF.map (fun r' : Fin (t - 1) → ZMod p =>
            (fun i : S => Shamir.share setup.toShamirParams r' (H s) i : S → ZMod p))
            (uniformOfFintype (Fin (t - 1) → ZMod p))
      have hfun :
          (fun r : Fin (t - 1) → ZMod p =>
              (fun i : S => singleSecretLevel1Share setup H s r i : S → ZMod p)) =
            (fun r' : Fin (t - 1) → ZMod p =>
              (fun i : S => Shamir.share setup.toShamirParams r' (H s) i : S → ZMod p)) ∘ e := by
        funext r i
        exact singleSecretLevel1Share_eq_shamir_share setup H s r i
      rw [hfun, ← PMF.map_comp, uniformOfFintype_map_equiv e]
    rw [hmap s₀, hmap s₁]
    have hS' : ¬ Shamir.authorized setup.toShamirParams S := by
      rwa [setup.toShamirParams_authorized_iff]
    exact Shamir.view_indist_of_tailSampler setup.toShamirParams
      (Shamir.uniformTailSampler setup.toShamirParams) S hS' (H s₀) (H s₁)

/-- When `H` is bijective, level 1 of the single-secret scheme is perfectly private. -/
theorem singleSecretLevel1_perfectlyPrivate_of_bijective (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (hH : Function.Bijective H) :
    PerfectSecretSharing (singleSecretLevel1SchemeOfBijective setup H hH) :=
  Scheme.perfectlyPrivate (singleSecretLevel1SchemeOfBijective setup H hH)

/-- When `H` is bijective, level 1 satisfies `ViewIndist` under uniform randomness. -/
theorem singleSecretLevel1_viewIndist_of_bijective (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (hH : Function.Bijective H) :
    AccessViewIndist (ThresholdAccessStructure (Fin m) t)
      (SourceClass.singleton (uniformTailDist setup))
      (fun r s i => singleSecretLevel1Share setup H s r i) := by
  intro P hP S hS s₀ s₁
  rw [Set.mem_singleton_iff.mp hP]
  exact (singleSecretLevel1SchemeOfBijective setup H hH).view_indist S hS s₀ s₁

/-- When `H` is bijective, level 1 satisfies `PosteriorPrivate` under uniform randomness. -/
theorem singleSecretLevel1_posteriorPrivate_of_bijective (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) (hH : Function.Bijective H) :
    AccessPosteriorPrivate (ThresholdAccessStructure (Fin m) t)
      (SourceClass.singleton (uniformTailDist setup))
      (fun r s i => singleSecretLevel1Share setup H s r i) :=
  (posteriorPrivate_iff_viewIndist _ _ _).mpr
    (singleSecretLevel1_viewIndist_of_bijective setup H hH)

/-! #### Cyclotomic Necessity Proof for Level-1 View Indistinguishability -/

private noncomputable def genPoly {α : Type*} [Fintype α] {p : ℕ}
    (f : α → ZMod p) : Polynomial ℚ :=
  ∑ x : α, X ^ (f x).val

private theorem dvd_X_pow_sub_X_pow_mod {p : ℕ} (n : ℕ) :
    (X ^ p - 1 : Polynomial ℚ) ∣ (X ^ n - X ^ (n % p)) := by
  have hdiv : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
  have hpow : (X ^ n - X ^ (n % p) : Polynomial ℚ) =
      X ^ (n % p) * ((X ^ p) ^ (n / p) - 1 ^ (n / p)) := by
    rw [one_pow, mul_sub, mul_one, ← pow_mul, ← pow_add, ← hdiv]
  rw [hpow]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (X ^ p : Polynomial ℚ) 1 (n / p)) _

private theorem dvd_X_pow_val_add_sub {p : ℕ} [Fact p.Prime] (u v : ZMod p) :
    (X ^ p - 1 : Polynomial ℚ) ∣ (X ^ (u + v).val - X ^ u.val * X ^ v.val) := by
  have hmod : (u + v).val = (u.val + v.val) % p := ZMod.val_add u v
  rw [hmod, ← pow_add]
  have hdvd := dvd_X_pow_sub_X_pow_mod (p := p) (u.val + v.val)
  simpa only [neg_sub] using hdvd.neg_right

private theorem dvd_X_pow_val_sum_sub {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ZMod p) :
    (X ^ p - 1 : Polynomial ℚ) ∣ (X ^ (∑ i ∈ s, f i).val - ∏ i ∈ s, X ^ (f i).val) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := dvd_X_pow_val_add_sub (f a) (∑ i ∈ s, f i)
    have h2 : (X ^ p - 1 : Polynomial ℚ) ∣
        X ^ (f a).val * (X ^ (∑ i ∈ s, f i).val - ∏ i ∈ s, X ^ (f i).val) :=
      dvd_mul_of_dvd_right ih _
    have hsum := dvd_add h1 h2
    convert hsum using 1
    ring

private theorem genPoly_eq_of_uniform_map_eq {α : Type*} [Fintype α] [Nonempty α]
    {p : ℕ} [Fact p.Prime] {f g : α → ZMod p}
    (h : (uniformOfFintype α).map f = (uniformOfFintype α).map g) :
    genPoly f = genPoly g := by
  classical
  have hcount (u : ZMod p) :
      (Finset.univ.filter fun x : α => f x = u).card =
        (Finset.univ.filter fun x : α => g x = u).card := by
    have hu := congrArg (fun d : PMF (ZMod p) => d u) h
    simp only [PMF.map_apply, uniformOfFintype_apply, tsum_fintype] at hu
    have hsum (k : α → ZMod p) :
        (∑ a : α, if u = k a then (Fintype.card α : ENNReal)⁻¹ else 0) =
          ((Finset.univ.filter fun x : α => k x = u).card : ENNReal) *
            (Fintype.card α : ENNReal)⁻¹ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 3
      ext x
      simp [eq_comm]
    rw [hsum f, hsum g] at hu
    have hinv_ne_zero : (Fintype.card α : ENNReal)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hinv_ne_top : (Fintype.card α : ENNReal)⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hnat := (ENNReal.mul_left_inj hinv_ne_zero hinv_ne_top).mp hu
    exact Nat.cast_injective hnat
  have hdecomp (k : α → ZMod p) :
      genPoly k = ∑ u : ZMod p,
        ((Finset.univ.filter fun x : α => k x = u).card : ℚ) • (X ^ u.val : Polynomial ℚ) := by
    unfold genPoly
    rw [← Finset.sum_fiberwise_of_maps_to (g := k) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc ∑ x ∈ Finset.univ.filter (fun x : α => k x = u), (X ^ (k x).val : Polynomial ℚ)
        = ∑ _x ∈ Finset.univ.filter (fun x : α => k x = u), (X ^ u.val : Polynomial ℚ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
      _ = ((Finset.univ.filter fun x : α => k x = u).card : ℚ) • (X ^ u.val : Polynomial ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, smul_eq_C_mul, map_natCast]
  rw [hdecomp f, hdecomp g]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hcount u]

private theorem cyclotomic_not_dvd_X_pow_sub_X_pow {p : ℕ} [Fact p.Prime]
    {a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    ¬ cyclotomic p ℚ ∣ (X ^ a - X ^ b : Polynomial ℚ) := by
  intro ⟨q, hq⟩
  have hp : p.Prime := Fact.out
  have hne : (X ^ a - X ^ b : Polynomial ℚ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun P : Polynomial ℚ => P.coeff a) h0
    simp [coeff_X_pow, hab] at hc
  have hqne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hne hq
  have hcyc_ne : cyclotomic p ℚ ≠ 0 := cyclotomic_ne_zero p ℚ
  have hdeg_lhs : (X ^ a - X ^ b : Polynomial ℚ).natDegree ≤ p - 1 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp only [natDegree_X_pow]
    exact max_le (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  have hdeg_cyc : (cyclotomic p ℚ).natDegree = p - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hp]
  have hdeg_mul : (X ^ a - X ^ b : Polynomial ℚ).natDegree =
      (cyclotomic p ℚ).natDegree + q.natDegree := by
    rw [hq, natDegree_mul hcyc_ne hqne]
  have hqdeg : q.natDegree = 0 := by omega
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqdeg
  have hq0ne : q.coeff 0 ≠ 0 := by
    intro h0
    apply hqne
    rw [hqC, h0, map_zero]
  have hev := congrArg (eval (1 : ℚ)) hq
  rw [eval_sub, eval_pow, eval_pow, eval_X, one_pow, one_pow, sub_self,
    eval_mul, eval_one_cyclotomic_prime, hqC, eval_C] at hev
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact (mul_ne_zero hp0 hq0ne) hev.symm

private theorem bijective_of_cyclotomic_dvd_genPoly {p : ℕ} [Fact p.Prime]
    {g : ZMod p → ZMod p} (hdvd : cyclotomic p ℚ ∣ genPoly g) :
    Function.Bijective g := by
  classical
  rcases hdvd with ⟨q, hq⟩
  have hp : p.Prime := Fact.out
  have hcyc_ne : cyclotomic p ℚ ≠ 0 := cyclotomic_ne_zero p ℚ
  have hev_gen : (genPoly g).eval 1 = (p : ℚ) := by
    have hsum : (genPoly g).eval 1 = ∑ x : ZMod p, (X ^ (g x).val : Polynomial ℚ).eval 1 := by
      change (evalRingHom (1 : ℚ)) (∑ x : ZMod p, (X ^ (g x).val : Polynomial ℚ)) = _
      rw [map_sum]
      rfl
    rw [hsum]
    simp [ZMod.card p]
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hgen_ne : genPoly g ≠ 0 := by
    intro h0
    rw [h0, eval_zero] at hev_gen
    exact hp0 hev_gen.symm
  have hqne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hgen_ne hq
  have hdeg_gen : (genPoly g).natDegree ≤ p - 1 := by
    unfold genPoly
    refine (natDegree_sum_le Finset.univ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun x _ => ?_⟩
    simp only [Function.comp_apply, natDegree_X_pow]
    exact Nat.le_sub_one_of_lt (ZMod.val_lt (g x))
  have hdeg_cyc : (cyclotomic p ℚ).natDegree = p - 1 := by
    rw [natDegree_cyclotomic, Nat.totient_prime hp]
  have hdeg_mul : (genPoly g).natDegree = (cyclotomic p ℚ).natDegree + q.natDegree := by
    rw [hq, natDegree_mul hcyc_ne hqne]
  have hqdeg : q.natDegree = 0 := by omega
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqdeg
  have hq1 : q.coeff 0 = 1 := by
    have hev := congrArg (eval (1 : ℚ)) hq
    rw [hev_gen, eval_mul, eval_one_cyclotomic_prime, hqC, eval_C] at hev
    exact mul_left_cancel₀ hp0 (by simpa using hev.symm)
  have hgen_eq : genPoly g = ∑ i ∈ Finset.range p, (X ^ i : Polynomial ℚ) := by
    rw [hq, hqC, hq1, map_one, mul_one, cyclotomic_prime]
  have hsurj : Function.Surjective g := by
    intro u
    have hcoeff := congrArg (fun P : Polynomial ℚ => P.coeff u.val) hgen_eq
    have hlhs : (genPoly g).coeff u.val =
        ((Finset.univ.filter fun x : ZMod p => g x = u).card : ℚ) := by
      have hsum : (genPoly g).coeff u.val =
          ∑ x : ZMod p, (X ^ (g x).val : Polynomial ℚ).coeff u.val := by
        change (lcoeff ℚ u.val) (∑ x : ZMod p, (X ^ (g x).val : Polynomial ℚ)) = _
        rw [map_sum]
        rfl
      rw [hsum]
      simp only [coeff_X_pow]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => ZMod.val_injective p hx.symm, fun hx => by rw [hx]⟩
    have hrhs : (∑ i ∈ Finset.range p, (X ^ i : Polynomial ℚ)).coeff u.val = 1 := by
      have hsum : (∑ i ∈ Finset.range p, (X ^ i : Polynomial ℚ)).coeff u.val =
          ∑ i ∈ Finset.range p, (X ^ i : Polynomial ℚ).coeff u.val := by
        change (lcoeff ℚ u.val) (∑ i ∈ Finset.range p, (X ^ i : Polynomial ℚ)) = _
        rw [map_sum]
        rfl
      rw [hsum]
      rw [Finset.sum_eq_single u.val]
      · simp [coeff_X_pow]
      · intro i _ hi
        simp [coeff_X_pow, hi.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (ZMod.val_lt u)) hnot
    rw [hlhs, hrhs] at hcoeff
    have hcard : (Finset.univ.filter fun x : ZMod p => g x = u).card = 1 := by
      exact_mod_cast hcoeff
    have hne : (Finset.univ.filter fun x : ZMod p => g x = u).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨x, hx⟩
    exact ⟨x, (Finset.mem_filter.mp hx).2⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

/-- **Exact characterization of level-1 perfection for Section 3.1**: under uniform dealer
randomness on `Fin (t - 1) → ZMod p`, level-1 view indistinguishability holds if and only if
the map `H : ZMod p → ZMod p` is either bijective or constant (`main.tex:292, 687`). -/
theorem singleSecretLevel1_viewIndist_iff (setup : TwoLevelSetup p t m)
    (H : ZMod p → ZMod p) :
    AccessViewIndist (ThresholdAccessStructure (Fin m) t)
        (SourceClass.singleton (uniformTailDist setup))
        (fun r s i => singleSecretLevel1Share setup H s r i) ↔
      Function.Bijective H ∨ ∃ c : ZMod p, ∀ x : ZMod p, H x = c := by
  classical
  have : Fact p.Prime := ⟨setup.prime_p⟩
  constructor
  · intro hpriv
    by_cases hconst : ∃ c : ZMod p, ∀ x : ZMod p, H x = c
    · exact Or.inr hconst
    · left
      push Not at hconst
      obtain ⟨s₁, hs₁⟩ := hconst (H 0)
      have hHs : H 0 ≠ H s₁ := hs₁.symm
      let i₀ : Fin m := ⟨0, lt_of_lt_of_le setup.t_pos setup.t_le_m⟩
      let S : Finset (Fin m) := {i₀}
      have hSunauth : ¬ (ThresholdAccessStructure (Fin m) t).authorized S := by
        change ¬ t ≤ S.card
        have ht := setup.one_lt_t
        simp only [S, Finset.card_singleton]
        omega
      have hdist := hpriv (uniformTailDist setup) (Set.mem_singleton _) S hSunauth 0 s₁
      have hpt :
          (uniformOfFintype (Fin (t - 1) → ZMod p)).map
              (fun r => singleSecretLevel1Share setup H 0 r i₀) =
            (uniformOfFintype (Fin (t - 1) → ZMod p)).map
              (fun r => singleSecretLevel1Share setup H s₁ r i₀) := by
        have hproj := congrArg (PMF.map fun v : S → ZMod p => v ⟨i₀, Finset.mem_singleton_self i₀⟩)
          hdist
        simpa only [AccessStructure.viewDistOf, uniformTailDist, PMF.map_comp,
          Function.comp_def] using hproj
      have hgen_eq := genPoly_eq_of_uniform_map_eq hpt
      let a₀ : ZMod p := setup.a i₀
      have ha₀ : a₀ ≠ 0 := setup.a_nonzero i₀
      let term (j : Fin (t - 1)) (x : ZMod p) : ZMod p := H x * a₀ ^ ((j : ℕ) + 1)
      have hcong (s : ZMod p) :
          (X ^ p - 1 : Polynomial ℚ) ∣
            (genPoly (fun r : Fin (t - 1) → ZMod p => singleSecretLevel1Share setup H s r i₀) -
              X ^ (H s).val * ∏ j : Fin (t - 1), genPoly (term j)) := by
        have hprod :
            (X ^ (H s).val : Polynomial ℚ) * ∏ j : Fin (t - 1), genPoly (term j) =
              ∑ r : Fin (t - 1) → ZMod p,
                (X ^ (H s).val * ∏ j : Fin (t - 1), X ^ (term j (r j)).val) := by
          unfold genPoly
          rw [Fintype.prod_sum, Finset.mul_sum]
        rw [hprod]
        unfold genPoly
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun r _ => ?_
        have heval : singleSecretLevel1Share setup H s r i₀ =
            H s + ∑ j : Fin (t - 1), term j (r j) := by
          rw [singleSecretLevel1Share_eq_eval, eval_singleSecretHashPoly]
        dsimp only
        rw [heval]
        have h1 := dvd_X_pow_val_add_sub (H s) (∑ j : Fin (t - 1), term j (r j))
        have h2 : (X ^ p - 1 : Polynomial ℚ) ∣
            X ^ (H s).val *
              (X ^ (∑ j : Fin (t - 1), term j (r j)).val -
                ∏ j : Fin (t - 1), X ^ (term j (r j)).val) :=
          dvd_mul_of_dvd_right (dvd_X_pow_val_sum_sub Finset.univ (fun j => term j (r j))) _
        convert dvd_add h1 h2 using 1
        ring
      have hdiff :
          (X ^ p - 1 : Polynomial ℚ) ∣
            (X ^ (H 0).val - X ^ (H s₁).val) * ∏ j : Fin (t - 1), genPoly (term j) := by
        have hsub := dvd_sub (hcong s₁) (hcong 0)
        rw [hgen_eq] at hsub
        convert hsub using 1
        ring
      have hcyc_dvd :
          cyclotomic p ℚ ∣
            (X ^ (H 0).val - X ^ (H s₁).val) * ∏ j : Fin (t - 1), genPoly (term j) := by
        have hmul : cyclotomic p ℚ * (X - 1) = X ^ p - 1 :=
          cyclotomic_prime_mul_X_sub_one ℚ p
        exact dvd_trans ⟨X - 1, hmul.symm⟩ hdiff
      have hprime : Prime (cyclotomic p ℚ) :=
        (cyclotomic.irreducible_rat setup.prime_p.pos).prime
      have hval_ne : (H 0).val ≠ (H s₁).val := fun h => hHs (ZMod.val_injective p h)
      have hnot_first : ¬ cyclotomic p ℚ ∣ (X ^ (H 0).val - X ^ (H s₁).val : Polynomial ℚ) :=
        cyclotomic_not_dvd_X_pow_sub_X_pow (ZMod.val_lt _) (ZMod.val_lt _) hval_ne
      have hdvd_prod : cyclotomic p ℚ ∣ ∏ j : Fin (t - 1), genPoly (term j) :=
        (hprime.dvd_or_dvd hcyc_dvd).resolve_left hnot_first
      have hexists : ∃ j ∈ (Finset.univ : Finset (Fin (t - 1))),
          cyclotomic p ℚ ∣ genPoly (term j) := by
        revert hdvd_prod
        induction (Finset.univ : Finset (Fin (t - 1))) using Finset.induction_on with
        | empty =>
          intro h1
          exact absurd (isUnit_of_dvd_one h1) hprime.not_isUnit
        | insert b s hb ih =>
          intro hprod
          rw [Finset.prod_insert hb] at hprod
          rcases hprime.dvd_or_dvd hprod with hb_dvd | hs_dvd
          · exact ⟨b, Finset.mem_insert_self b s, hb_dvd⟩
          · rcases ih hs_dvd with ⟨j, hj, hjdvd⟩
            exact ⟨j, Finset.mem_insert_of_mem hj, hjdvd⟩
      obtain ⟨j, _, hj⟩ := hexists
      have hbij_term : Function.Bijective (term j) := bijective_of_cyclotomic_dvd_genPoly hj
      have hpow_ne : a₀ ^ ((j : ℕ) + 1) ≠ 0 := pow_ne_zero _ ha₀
      have hmul_bij : Function.Bijective (fun y : ZMod p => y * a₀ ^ ((j : ℕ) + 1)) :=
        (Equiv.mulRight₀ (a₀ ^ ((j : ℕ) + 1)) hpow_ne).bijective
      have hcomp : term j = (fun y : ZMod p => y * a₀ ^ ((j : ℕ) + 1)) ∘ H := rfl
      rw [hcomp] at hbij_term
      exact ⟨Function.Injective.of_comp hbij_term.1,
        Function.Surjective.of_comp_left hbij_term.2 hmul_bij.1⟩
  · rintro (hbij | ⟨c, hc⟩)
    · exact singleSecretLevel1_viewIndist_of_bijective setup H hbij
    · intro P _ S _ s₀ s₁
      change P.map (fun r (i : S) => singleSecretLevel1Share setup H s₀ r i.1) =
        P.map (fun r (i : S) => singleSecretLevel1Share setup H s₁ r i.1)
      congr 1
      funext r i
      rw [singleSecretLevel1Share_eq_eval, singleSecretLevel1Share_eq_eval,
        eval_singleSecretHashPoly, eval_singleSecretHashPoly, hc s₀, hc s₁]

/-- For every odd prime `p` and every `(t, m)` setup, squaring `H(n) = n^2` (as used in
Example 3.2, `main.tex:515`) violates level-1 view indistinguishability. -/
theorem singleSecretLevel1_squaring_not_viewIndist
    (hp : 2 < p) (setup : TwoLevelSetup p t m) :
    ¬ AccessViewIndist (ThresholdAccessStructure (Fin m) t)
        (SourceClass.singleton (uniformTailDist setup))
        (fun r s i => singleSecretLevel1Share setup (fun x => x ^ 2) s r i) := by
  have : Fact p.Prime := ⟨setup.prime_p⟩
  rw [singleSecretLevel1_viewIndist_iff]
  rintro (hbij | ⟨c, hc⟩)
  · have h1 : (1 : ZMod p) ^ 2 = (-1 : ZMod p) ^ 2 := by ring
    have heq : (1 : ZMod p) = -1 := hbij.1 h1
    have h2 : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by ring
        _ = 1 + (-1) := by nth_rw 2 [heq]
        _ = 0 := add_neg_cancel 1
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
    omega
  · have h0 := hc 0
    have h1 := hc 1
    have h01 : (0 : ZMod p) = 1 := by simpa using h0.trans h1.symm
    exact zero_ne_one h01

end Level1Privacy

/-! #### Concrete Refutations and Non-Degenerate Witnesses (`main.tex:444, 515, 687`) -/

section ConcreteExamples

/-- Concrete `(2, 3)` setup over `ZMod 5` with public keys `a = (1, 2, 3)` serving as an
unconditional non-degenerate witness for `TwoLevelSetup`. -/
def setupP5T2M3 : TwoLevelSetup 5 2 3 where
  prime_p := by decide
  one_lt_t := by decide
  t_le_m := by decide
  a := ![1, 2, 3]
  a_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  a_nonzero := by
    intro i
    fin_cases i <;> decide

/-- Concrete attack on Section 3.1 with `p = 5`, `(t, m) = (2, 3)`, `a = (1, 2, 3)`, and
`H(x) = x^2`: a single participant (`1 < t = 2`) observing level-1 share `h(1) = 2` uniquely
determines `H(s) = 1` and `H(r_1) = 1`, hence uniquely recovers `h(x) = 1 + x` and rules out
secrets `s ∈ {0, 2, 3}` (`main.tex:649, 687`). -/
theorem singleSecretLevel1_squaring_p5_unique_level1_recovery
    (s : ZMod 5) (r : Fin 1 → ZMod 5)
    (hobs : singleSecretLevel1Share setupP5T2M3 (fun x => x ^ 2) s r 0 = 2) :
    s ^ 2 = 1 ∧ (r 0) ^ 2 = 1 ∧ s ≠ 0 := by
  have heval : s ^ 2 + (r 0) ^ 2 = 2 := by
    rw [singleSecretLevel1Share_eq_eval, eval_singleSecretHashPoly] at hobs
    simpa [setupP5T2M3] using hobs
  have hfin : ∀ a b : ZMod 5, a ^ 2 + b ^ 2 = 2 → a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a ≠ 0 := by decide
  exact hfin s (r 0) heval

/-- For `p = 199` and `H(n) = 3^n mod 199` (the hash map of Example 3.1, `main.tex:444`),
`0` is outside the image of `H` and `H` is non-constant, so level-1 view indistinguishability
fails for every `(t, m)` setup over `ZMod 199`. -/
theorem singleSecretLevel1_exp3_p199_not_viewIndist {t m : ℕ}
    (setup : TwoLevelSetup 199 t m) :
    ¬ AccessViewIndist (ThresholdAccessStructure (Fin m) t)
        (SourceClass.singleton (uniformTailDist setup))
        (fun r s i => singleSecretLevel1Share setup (fun x => (3 : ZMod 199) ^ x.val) s r i) := by
  have h3 : (3 : ZMod 199) ≠ 0 := by decide
  have h0' : (3 : ZMod 199) ^ (0 : ZMod 199).val = 1 := by decide
  have h1' : (3 : ZMod 199) ^ (1 : ZMod 199).val = 3 := by decide
  have h13 : (1 : ZMod 199) ≠ 3 := by decide
  rw [singleSecretLevel1_viewIndist_iff]
  rintro (hbij | ⟨c, hc⟩)
  · obtain ⟨x, hx⟩ := hbij.2 0
    have : Fact (Nat.Prime 199) := ⟨setup.prime_p⟩
    exact pow_ne_zero x.val h3 hx
  · have h0 := hc 0
    have h1 := hc 1
    exact h13 (h0'.symm.trans (h0.trans (h1.symm.trans h1')))

end ConcreteExamples

end Papers.arxiv_2209_03670
