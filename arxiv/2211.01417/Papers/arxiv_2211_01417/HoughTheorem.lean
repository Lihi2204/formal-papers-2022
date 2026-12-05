module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Balister, Béla Bollobás, Robert Morris,
   Julian Sahasrabudhe, and Marius Tiba, "Erdős covering systems", arXiv:2211.01417v1
   (Acta Math. Hungar. 161 (2020), 540-549), https://arxiv.org/abs/2211.01417. Original paper
   copyright (c) 2020-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Data.Int.CoveringSystem
public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_01417.Moments
import Papers.arxiv_2211_01417.PrimeTailBounds

/-!
# Hough's Minimum-Modulus Theorem via the Distortion Method

Unconditional formalization of Hough's theorem (`\label{thm:Hough}`) under standard Lean axioms,
proving that every covering system of `ℤ` with distinct moduli has minimum modulus at most
`10 ^ 16`. The proof embeds an arbitrary covering system into a block-flattened prime-power
product box using base-`p` digits and the Chinese Remainder Theorem, applies the round-dependent
distortion method (`BoxCover.not_coversBox_of_sum_roundCoveredPrefix_lt_one`) with distortion `0`
on the first `100` primes and `6 / 25` on larger primes, and closes the union bound via the
certified Rankin and Rosser tail estimates in `PrimeTailBounds`.

## Main declarations

- `Papers.«arxiv-2211.01417».hough_min_modulus_le`: every covering system of `ℤ` with distinct
  moduli contains a congruence class of modulus at most `10 ^ 16`.
- `Papers.«arxiv-2211.01417».erdosCoveringSystem12` and its verified properties
  `isCoveringSystem_erdosCoveringSystem12`, `nodup_moduli_erdosCoveringSystem12`,
  `two_le_modulus_erdosCoveringSystem12`, `not_all_squarefree_erdosCoveringSystem12`.

## Source correspondence

- `main.tex` (`arXiv:2211.01417v1`, Section 1, lines 89–91,
  `\label{thm:Hough}`).
-/

public section

namespace Papers.arxiv_2211_01417

/-! ### 1. Base-`p` Digits and Block-Flattened Coordinates -/

section BaseDigitsAndBlocks

private noncomputable abbrev nthP (k : ℕ) : ℕ := Nat.nth Nat.Prime k

private def ofDigits (p e : ℕ) (d : Fin e → Fin p) : ℕ :=
  ∑ r : Fin e, (d r).1 * p ^ r.1

private lemma digit_ofDigits {p : ℕ} (hp : 2 ≤ p) :
    ∀ (e : ℕ) (d : Fin e → Fin p) (r : Fin e), (ofDigits p e d / p ^ r.1) % p = (d r).1
  | 0, _, r => Fin.elim0 r
  | e + 1, d, r => by
      have hsucc : ofDigits p (e + 1) d = (d 0).1 + p * ofDigits p e (fun i ↦ d i.succ) := by
        unfold ofDigits; rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsucc]
      refine Fin.cases ?_ (fun i ↦ ?_) r
      · simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (d 0).2]
      · simp only [Fin.val_succ]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega : 0 < p),
          Nat.div_eq_of_lt (d 0).2, zero_add]
        exact digit_ofDigits hp e (fun j ↦ d j.succ) i

private lemma mod_mul_eq (u p m : ℕ) : u % (p * m) = u % p + p * ((u / p) % m) := by
  rcases eq_or_ne p 0 with rfl | hp; · simp
  rcases eq_or_ne m 0 with rfl | hm; · simp [Nat.mod_add_div]
  have h1 : u % p < p := Nat.mod_lt u (Nat.pos_of_ne_zero hp)
  have h2 : (u / p) % m + 1 ≤ m := Nat.mod_lt (u / p) (Nat.pos_of_ne_zero hm)
  have hlt : u % p + p * ((u / p) % m) < p * m := by nlinarith
  have heq : u = u % p + p * ((u / p) % m) + (p * m) * ((u / p) / m) := by
    have := Nat.mod_add_div u p; have := Nat.mod_add_div (u / p) m; nlinarith
  conv_lhs => rw [heq]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma digit_eq_of_mod_pow_eq {p : ℕ} (hp : 2 ≤ p) :
    ∀ (f u b : ℕ), u % p ^ f = b % p ^ f → ∀ r < f, (u / p ^ r) % p = (b / p ^ r) % p
  | 0, _, _, _, _, hr => by omega
  | f + 1, u, b, hmod, r, hr => by
      rw [pow_succ', mod_mul_eq, mod_mul_eq] at hmod
      have hp0 : 0 < p := by omega
      have h0 : u % p = b % p := by
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)] using
          congrArg (· % p) hmod
      have htail : (u / p) % p ^ f = (b / p) % p ^ f := by
        simpa [Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt (Nat.mod_lt _ hp0)] using
          congrArg (· / p) hmod
      rcases r with _ | r
      · simpa using h0
      · rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        exact digit_eq_of_mod_pow_eq hp f (u / p) (b / p) htail r (by omega)

private lemma finSigmaFinEquiv_fst_le_of_le {N : ℕ} {e : Fin N → ℕ}
    {x y : (j : Fin N) × Fin (e j)}
    (h : (finSigmaFinEquiv x : ℕ) ≤ (finSigmaFinEquiv y : ℕ)) : x.1 ≤ y.1 := by
  by_contra hlt
  have hxy : y.1 < x.1 := lt_of_not_ge hlt
  have hsum_eq : ∀ j : Fin N,
      (∑ i : Fin j.1, e (Fin.castLE j.2.le i)) = ∑ i ∈ Finset.univ.filter (· < j), e i := fun j ↦
    Finset.sum_bij (fun i _ ↦ Fin.castLE j.2.le i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ heq ↦ Fin.castLE_injective j.2.le heq)
      (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply, hsum_eq, hsum_eq] at h
  have hsub : insert y.1 (Finset.univ.filter (· < y.1)) ⊆ Finset.univ.filter (· < x.1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.elim (fun h1 ↦ h1 ▸ hxy) (fun h1 ↦ lt_trans h1 hxy)
  have hsum := Finset.sum_le_sum_of_subset (f := e) hsub
  rw [Finset.sum_insert (by simp)] at hsum
  have hr : y.2.1 < e y.1 := y.2.2; omega

private lemma finSigmaFinEquiv_snd_le_of_le {N : ℕ} {e : Fin N → ℕ} {j : Fin N}
    {r₁ r₂ : Fin (e j)} (h : (finSigmaFinEquiv (⟨j, r₁⟩ : (k : Fin N) × Fin (e k)) : ℕ) ≤
      (finSigmaFinEquiv (⟨j, r₂⟩ : (k : Fin N) × Fin (e k)) : ℕ)) : r₁.1 ≤ r₂.1 := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply] at h; dsimp only at h; omega

private lemma prod_fin_ite_lt (m k : ℕ) (hkm : k ≤ m) (x : ℝ) :
    (∏ u : Fin m, if u.1 < k then x else 1) = x ^ k := by
  rw [← Finset.prod_filter, Finset.prod_const]
  have heq : (Finset.univ.filter fun u : Fin m ↦ u.1 < k) =
      (Finset.univ : Finset (Fin k)).image (Fin.castLE hkm) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, rfl⟩, fun ⟨v, hv⟩ ↦ hv ▸ v.2⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hkm), Finset.card_univ,
    Fintype.card_fin]

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) : ∀ k : ℕ, Real.sqrt (x ^ k) = Real.sqrt x ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx _), sqrt_pow_nat hx k]

private lemma sum_image_le {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β) (f : β → ℝ)
    (hf : ∀ b, 0 ≤ f b) : (∑ b ∈ s.image g, f b) ≤ ∑ a ∈ s, f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]; linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]; linarith

private lemma prod_fin_nth_prime_factorization {N m : ℕ} (hm : m ≠ 0)
    (hbound : ∀ q ∈ m.factorization.support, q < nthP N) :
    (∏ j : Fin N, nthP j.1 ^ m.factorization (nthP j.1)) = m := by
  have hmono : StrictMono nthP := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm, Finsupp.prod]
  let suppJ := Finset.univ.filter fun j : Fin N ↦ m.factorization (nthP j.1) ≠ 0
  rw [← Finset.prod_subset (s₁ := suppJ) (Finset.subset_univ _) fun j _ hj ↦ by
    rw [show m.factorization (nthP j.1) = 0 by
      simpa only [suppJ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hj, pow_zero]]
  refine Finset.prod_bij (fun j _ ↦ nthP j.1)
    (fun j hj ↦ Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ heq ↦ Fin.ext (hmono.injective heq)) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by rwa [← Nat.support_factorization])
  have hcnt : nthP (Nat.count Nat.Prime q) = q := Nat.nth_count hqp
  refine ⟨⟨Nat.count Nat.Prime q, hmono.lt_iff_lt.mp (by rw [hcnt]; exact hbound q hq)⟩, ?_, hcnt⟩
  simp only [suppJ, Finset.mem_filter, Finset.mem_univ, true_and, hcnt]
  exact Finsupp.mem_support_iff.mp hq

private lemma eq_of_nodup_map {α β : Type*} {L : List α} {f : α → β} (hnod : (L.map f).Nodup)
    {x y : α} (hx : x ∈ L) (hy : y ∈ L) (hf : f x = f y) : x = y := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
  have hget : (L.map f).get (i.cast (List.length_map f).symm) =
      (L.map f).get (j.cast (List.length_map f).symm) := by
    simpa only [List.get_eq_getElem, List.getElem_map, Fin.val_cast] using hf
  have hij : i = j := Fin.ext (by
    simpa only [Fin.val_cast] using congrArg Fin.val (List.nodup_iff_injective_get.mp hnod hget))
  subst hij; rfl

end BaseDigitsAndBlocks

/-! ### 2. Prime-Power Product Box Embedding and Distortion Bounds -/

section PrimePowerBox

open BoxCover PrimeTail

private abbrev blockEquiv {N : ℕ} (e : Fin N → ℕ) :
    Fin (∑ j : Fin N, e j) ≃ (j : Fin N) × Fin (e j) :=
  (finSigmaFinEquiv (n := e)).symm

private lemma blockEquiv_symm_fst {N : ℕ} (e : Fin N → ℕ) (j : Fin N) (r : Fin (e j)) :
    (blockEquiv e ((blockEquiv e).symm ⟨j, r⟩)).1 = j := by simp

private lemma blockEquiv_symm_snd_val {N : ℕ} (e : Fin N → ℕ) (j : Fin N) (r : Fin (e j)) :
    (blockEquiv e ((blockEquiv e).symm ⟨j, r⟩)).2.1 = r.1 :=
  congrArg (fun p : (k : Fin N) × Fin (e k) ↦ p.2.1) (Equiv.apply_symm_apply (blockEquiv e) ⟨j, r⟩)

private abbrev PrimeBox {N : ℕ} (e : Fin N → ℕ) : Fin (∑ j : Fin N, e j) → Type :=
  fun t ↦ Fin (nthP (blockEquiv e t).1.1)

private noncomputable def primeHyperplane {N : ℕ} (e : Fin N → ℕ) (c : Int.CongruenceClass) :
    Hyperplane (PrimeBox e) where
  coord t :=
    let j := (blockEquiv e t).1; let r := (blockEquiv e t).2
    if r.1 < c.modulus.factorization (nthP j.1) then
      some ⟨(c.canonicalResidue / nthP j.1 ^ r.1) % nthP j.1,
        Nat.mod_lt _ (Nat.prime_nth_prime j.1).pos⟩
    else none

private lemma mem_fixedCoords_primeHyperplane {N : ℕ} (e : Fin N → ℕ)
    (c : Int.CongruenceClass) (t : Fin (∑ j : Fin N, e j)) :
    t ∈ (primeHyperplane e c).fixedCoords ↔
      (blockEquiv e t).2.1 < c.modulus.factorization (nthP (blockEquiv e t).1.1) := by
  rw [Hyperplane.mem_fixedCoords_iff]; dsimp only [primeHyperplane]
  split_ifs with h
  · simp only [Option.isSome_some, h]
  · simp only [Option.isSome_none, Bool.false_eq_true, h]

private lemma mem_fixedCoords_primeHyperplane_symm {N : ℕ} (e : Fin N → ℕ)
    (c : Int.CongruenceClass) (j : Fin N) (r : Fin (e j)) :
    (blockEquiv e).symm ⟨j, r⟩ ∈ (primeHyperplane e c).fixedCoords ↔
      r.1 < c.modulus.factorization (nthP j.1) := by
  rw [mem_fixedCoords_primeHyperplane, blockEquiv_symm_snd_val, blockEquiv_symm_fst]

private noncomputable def primeSchedule {N : ℕ} (e : Fin N → ℕ) : Fin (∑ j : Fin N, e j) → ℝ :=
  fun t ↦ houghSchedule (blockEquiv e t).1.1

private noncomputable abbrev nuB {N : ℕ} (e : Fin N → ℕ) := nu (PrimeBox e) (primeSchedule e)

private lemma two_le_card_primeBox {N : ℕ} (e : Fin N → ℕ) (t : Fin (∑ j : Fin N, e j)) :
    2 ≤ Fintype.card (PrimeBox e t) := by
  simpa only [PrimeBox, Fintype.card_fin] using (Nat.prime_nth_prime _).two_le

private lemma primeSchedule_bounds {N : ℕ} (e : Fin N → ℕ) (t : Fin (∑ j : Fin N, e j)) :
    0 ≤ primeSchedule e t ∧ primeSchedule e t < 1 :=
  ⟨houghSchedule_nonneg _, houghSchedule_lt_one _⟩

private lemma nuB_eq_prod_sigma {N : ℕ} (e : Fin N → ℕ)
    (J : Finset (Fin (∑ j : Fin N, e j))) :
    nuB e J = ∏ j : Fin N, ∏ u : Fin (e j),
      if (blockEquiv e).symm ⟨j, u⟩ ∈ J then houghWeight j.1 else 1 := by
  have hnu : nuB e J = ∏ s ∈ J, houghWeight (blockEquiv e s).1.1 := by
    rw [nuB, nu_def]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fintype.card_fin, primeSchedule, houghWeight_apply]
  rw [hnu, show (∏ s ∈ J, houghWeight (blockEquiv e s).1.1) =
      ∏ s : Fin (∑ j : Fin N, e j), if s ∈ J then houghWeight (blockEquiv e s).1.1 else 1 by
    rw [← Finset.prod_filter]; exact Finset.prod_congr (by ext s; simp) fun _ _ ↦ rfl,
    ← Equiv.prod_comp (blockEquiv e).symm, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun u _ ↦ by
    rw [blockEquiv_symm_fst]

private lemma coversBox_primeHyperplanes {S : List Int.CongruenceClass} {N : ℕ} {e : Fin N → ℕ}
    (hS : Int.CongruenceClass.IsCoveringSystem S)
    (hf_le : ∀ c ∈ S, ∀ j : Fin N, c.modulus.factorization (nthP j.1) ≤ e j) :
    CoversBox (S.map (primeHyperplane e)).toFinset := by
  have hp_mono : StrictMono nthP := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  intro x
  let a : Fin N → ℕ := fun j ↦ ofDigits (nthP j.1) (e j) fun r ↦
    (x ((blockEquiv e).symm ⟨j, r⟩)).cast (congrArg (fun k : Fin N ↦ nthP k.1)
      (blockEquiv_symm_fst e j r))
  let m : Fin N → ℕ := fun j ↦ nthP j.1 ^ e j
  have hm_ne : ∀ j ∈ (Finset.univ : Finset (Fin N)), m j ≠ 0 :=
    fun j _ ↦ pow_ne_zero _ (Nat.prime_nth_prime j.1).ne_zero
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin N)) (Function.onFun Nat.Coprime m) :=
    fun i _ j _ hij ↦ ((Nat.coprime_primes (Nat.prime_nth_prime i.1) (Nat.prime_nth_prime j.1)).mpr
      (fun h ↦ hij (Fin.ext (hp_mono.injective h)))).pow (e i) (e j)
  let z : ℕ := (Nat.chineseRemainderOfFinset a m Finset.univ hm_ne hcop).1
  have hz_mod : ∀ j : Fin N, z ≡ a j [MOD nthP j.1 ^ e j] := fun j ↦
    (Nat.chineseRemainderOfFinset a m Finset.univ hm_ne hcop).2 j (Finset.mem_univ j)
  obtain ⟨idx, hidx⟩ := hS.2 (z : ℤ)
  let c := S.get idx; have hc : c ∈ S := S.get_mem idx
  refine ⟨primeHyperplane e c, List.mem_toFinset.mpr (List.mem_map_of_mem hc), fun t y hy ↦ ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := (blockEquiv e).symm.surjective t
  rw [Option.mem_def] at hy; dsimp only [primeHyperplane] at hy
  split_ifs at hy with hr
  have hr' : r.1 < c.modulus.factorization (nthP j.1) := by
    rwa [blockEquiv_symm_snd_val, blockEquiv_symm_fst] at hr
  have hy_val : y.1 = (c.canonicalResidue / nthP j.1 ^ r.1) % nthP j.1 := by
    simpa only [blockEquiv_symm_snd_val, blockEquiv_symm_fst] using
      congrArg Fin.val (Option.some.inj hy).symm
  have hz_c : z ≡ c.canonicalResidue [MOD c.modulus] := by
    rw [Nat.ModEq, (Int.CongruenceClass.covers_natCast_iff_mod_eq (hS.1 c hc) z).mp hidx,
      Nat.mod_eq_of_lt (Int.CongruenceClass.canonicalResidue_lt (hS.1 c hc))]
  have ha_eq : a j % nthP j.1 ^ c.modulus.factorization (nthP j.1) =
      c.canonicalResidue % nthP j.1 ^ c.modulus.factorization (nthP j.1) :=
    ((hz_mod j).of_dvd (Nat.pow_dvd_pow _ (hf_le c hc j))).symm.trans
      (hz_c.of_dvd (Nat.ordProj_dvd c.modulus (nthP j.1)))
  have hdig := digit_eq_of_mod_pow_eq (Nat.prime_nth_prime j.1).two_le _ (a j)
    c.canonicalResidue ha_eq r.1 hr'
  have hx_dig : (a j / nthP j.1 ^ r.1) % nthP j.1 = (x ((blockEquiv e).symm ⟨j, r⟩)).1 := by
    simpa only [a, Fin.val_cast] using digit_ofDigits (Nat.prime_nth_prime j.1).two_le (e j)
      (fun u ↦ (x ((blockEquiv e).symm ⟨j, u⟩)).cast
        (congrArg (fun k : Fin N ↦ nthP k.1) (blockEquiv_symm_fst e j u))) r
  exact Fin.ext (hx_dig.symm.trans (hdig.trans hy_val.symm))

private lemma noParallel_primeHyperplanes {S : List Int.CongruenceClass} {N : ℕ} {e : Fin N → ℕ}
    (hdist : (Int.CongruenceClass.moduli S).Nodup)
    (hf_le : ∀ c ∈ S, ∀ j : Fin N, c.modulus.factorization (nthP j.1) ≤ e j)
    (hprod : ∀ c ∈ S, (∏ j : Fin N, nthP j.1 ^ c.modulus.factorization (nthP j.1)) = c.modulus) :
    NoParallel (S.map (primeHyperplane e)).toFinset := by
  intro A₁ h₁ A₂ h₂ hneA hpar
  rcases List.mem_map.mp (List.mem_toFinset.mp h₁) with ⟨c₁, hc₁, rfl⟩
  rcases List.mem_map.mp (List.mem_toFinset.mp h₂) with ⟨c₂, hc₂, rfl⟩
  have hf_eq : ∀ j : Fin N,
      c₁.modulus.factorization (nthP j.1) = c₂.modulus.factorization (nthP j.1) := fun j ↦ by
    have hiff : ∀ r : Fin (e j),
        r.1 < c₁.modulus.factorization (nthP j.1) ↔ r.1 < c₂.modulus.factorization (nthP j.1) :=
      fun r ↦ by rw [← mem_fixedCoords_primeHyperplane_symm e c₁ j r,
        ← mem_fixedCoords_primeHyperplane_symm e c₂ j r, hpar]
    have h12 : c₁.modulus.factorization (nthP j.1) ≤ c₂.modulus.factorization (nthP j.1) := by
      by_contra h; exact (lt_irrefl _)
        ((hiff ⟨_, lt_of_lt_of_le (lt_of_not_ge h) (hf_le c₁ hc₁ j)⟩).mp (lt_of_not_ge h))
    have h21 : c₂.modulus.factorization (nthP j.1) ≤ c₁.modulus.factorization (nthP j.1) := by
      by_contra h; exact (lt_irrefl _)
        ((hiff ⟨_, lt_of_lt_of_le (lt_of_not_ge h) (hf_le c₂ hc₂ j)⟩).mpr (lt_of_not_ge h))
    exact le_antisymm h12 h21
  have hmod_eq : c₁.modulus = c₂.modulus := by
    rw [← hprod c₁ hc₁, ← hprod c₂ hc₂]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hf_eq j]
  exact hneA (congrArg (primeHyperplane e) (eq_of_nodup_map hdist hc₁ hc₂ hmod_eq))

private lemma hough_part1_bound {S : List Int.CongruenceClass} {N : ℕ} {e : Fin N → ℕ}
    (h100N : 100 ≤ N) (hS : Int.CongruenceClass.IsCoveringSystem S)
    (hdist : (Int.CongruenceClass.moduli S).Nodup) (hmin : ∀ c ∈ S, 10 ^ 16 < c.modulus)
    (hf_le : ∀ c ∈ S, ∀ j : Fin N, c.modulus.factorization (nthP j.1) ≤ e j)
    (hprod : ∀ c ∈ S, (∏ j : Fin N, nthP j.1 ^ c.modulus.factorization (nthP j.1)) = c.modulus) :
    let 𝒜 := (S.map (primeHyperplane e)).toFinset
    (∑ t ∈ Finset.univ.filter (fun t : Fin (∑ j : Fin N, e j) ↦ (blockEquiv e t).1.1 < 100),
      ∑ z ∈ roundCoveredPrefix 𝒜 t.2, distortionMeasure 𝒜 (primeSchedule e) (t.1 + 1) t.2 z) ≤
      (10 ^ 8 : ℝ)⁻¹ * ∏ i : Fin 100, (1 - (Real.sqrt (nthP i.1 : ℝ))⁻¹)⁻¹ := by
  classical
  intro 𝒜
  let Tsmall := Finset.univ.filter fun t : Fin (∑ j : Fin N, e j) ↦ (blockEquiv e t).1.1 < 100
  let Ssmall := S.toFinset.filter fun c ↦
    ∀ j : Fin N, 100 ≤ j.1 → c.modulus.factorization (nthP j.1) = 0
  have hnu_nn : ∀ J, 0 ≤ nuB e J := nu_nonneg _ fun i ↦ (primeSchedule_bounds e i).2.le
  have hstep1 : (∑ t ∈ Tsmall, ∑ z ∈ roundCoveredPrefix 𝒜 t.2,
      distortionMeasure 𝒜 (primeSchedule e) (t.1 + 1) t.2 z) ≤
      ∑ t ∈ Tsmall, ∑ A ∈ roundHyperplanes 𝒜 t.1, nuB e A.fixedCoords :=
    Finset.sum_le_sum fun t ht ↦ by
      have hδt0 : primeSchedule e t = 0 := houghSchedule_of_lt (Finset.mem_filter.mp ht).2
      refine (distortionMeasure_roundCoveredPrefix_eq_of_zero
        (two_le_card_primeBox e) 𝒜 (primeSchedule_bounds e) t.2 hδt0).trans_le
        ((distortionExpectation_alphaRound_le
          (two_le_card_primeBox e) 𝒜 (primeSchedule_bounds e) t.2).trans_eq ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [show (Fintype.card (PrimeBox e t) : ℝ)⁻¹ =
          ((1 - primeSchedule e t) * (Fintype.card (PrimeBox e t) : ℝ))⁻¹ by
            rw [hδt0, sub_zero, one_mul],
        nu_erase_mul (PrimeBox e) (primeSchedule e) (roundHyperplanes_mem_fixedCoords t.2 hA)]
  have hbi_sub :
      Tsmall.biUnion (fun t ↦ roundHyperplanes 𝒜 t.1) ⊆ Ssmall.image (primeHyperplane e) := by
    intro A hA; rcases Finset.mem_biUnion.mp hA with ⟨t, ht, hAt⟩
    have ht_lt : (blockEquiv e t).1.1 < 100 := (Finset.mem_filter.mp ht).2
    have hAt' := mem_roundHyperplanes_iff.mp hAt
    rcases List.mem_map.mp (List.mem_toFinset.mp hAt'.1) with ⟨c, hc, rfl⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hc, ?_⟩, rfl⟩
    intro j hj; by_contra hne0
    have hpos : 0 < c.modulus.factorization (nthP j.1) := Nat.pos_of_ne_zero hne0
    let s := (blockEquiv e).symm ⟨j, ⟨0, lt_of_lt_of_le hpos (hf_le c hc j)⟩⟩
    have hs_le : (finSigmaFinEquiv (blockEquiv e s) : ℕ) ≤
        (finSigmaFinEquiv (blockEquiv e t) : ℕ) := by
      simpa only [blockEquiv, Equiv.apply_symm_apply] using
        hAt'.2.2 s ((mem_fixedCoords_primeHyperplane_symm e c j _).mpr hpos)
    have hfst : j.1 ≤ (blockEquiv e t).1.1 := by
      have := finSigmaFinEquiv_fst_le_of_le hs_le; rwa [blockEquiv_symm_fst] at this
    omega
  let f100 : Int.CongruenceClass → Fin 100 → ℕ := fun c i ↦ c.modulus.factorization (nthP i.1)
  have hnu_small : ∀ c ∈ Ssmall, nuB e (primeHyperplane e c).fixedCoords ≤
      (10 ^ 8 : ℝ)⁻¹ * ∏ i : Fin 100, (Real.sqrt (nthP i.1 : ℝ))⁻¹ ^ f100 c i := by
    intro c hcS
    have hc : c ∈ S := List.mem_toFinset.mp (Finset.mem_filter.mp hcS).1
    have hzero := (Finset.mem_filter.mp hcS).2
    have hmod100 : (∏ i : Fin 100, nthP i.1 ^ f100 c i) = c.modulus := by
      rw [← hprod c hc, ← Finset.prod_subset (s₁ := Finset.univ.filter fun j : Fin N ↦ j.1 < 100)
        (Finset.subset_univ _) fun j _ hj ↦ by
          rw [hzero j (Nat.le_of_not_lt (by simpa using hj)), pow_zero]]
      exact Finset.prod_bij (fun i _ ↦ (⟨i.1, lt_of_lt_of_le i.2 h100N⟩ : Fin N))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hnu_mod : nuB e (primeHyperplane e c).fixedCoords = (c.modulus : ℝ)⁻¹ := by
      rw [nuB_eq_prod_sigma]
      conv_rhs => rw [← hprod c hc, Nat.cast_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp_rw [mem_fixedCoords_primeHyperplane_symm]
      rw [prod_fin_ite_lt (e j) _ (hf_le c hc j)]
      by_cases hj : j.1 < 100
      · rw [houghWeight_apply, houghSchedule_of_lt hj, sub_zero, one_mul, Nat.cast_pow, inv_pow]
      · rw [hzero j (Nat.le_of_not_lt hj), pow_zero, pow_zero, Nat.cast_one, inv_one]
    have hcm_pos : (0 : ℝ) < (c.modulus : ℝ) := by exact_mod_cast hS.1 c hc
    have hsqrt_gt : (10 ^ 8 : ℝ) < Real.sqrt (c.modulus : ℝ) := by
      have : (10 ^ 16 : ℝ) < (c.modulus : ℝ) := by exact_mod_cast hmin c hc
      rw [show (10 ^ 8 : ℝ) = Real.sqrt ((10 ^ 8 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hsqrt_prod : (Real.sqrt (c.modulus : ℝ))⁻¹ =
        ∏ i : Fin 100, (Real.sqrt (nthP i.1 : ℝ))⁻¹ ^ f100 c i := by
      rw [← hmod100, Nat.cast_prod, Real.sqrt_prod _ (fun _ _ ↦ by positivity),
        ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [Nat.cast_pow, sqrt_pow_nat (Nat.cast_nonneg _), inv_pow]
    rw [hnu_mod, ← hsqrt_prod, ← mul_inv]
    exact inv_anti₀ (by positivity) ((mul_le_mul_of_nonneg_right hsqrt_gt.le
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hcm_pos.le))
  let e100 : Fin 100 → ℕ := fun i ↦ e ⟨i.1, lt_of_lt_of_le i.2 h100N⟩
  have hinj : Set.InjOn f100 (Ssmall : Set Int.CongruenceClass) := fun c₁ h₁ c₂ h₂ heq ↦ by
    have hc₁ := List.mem_toFinset.mp (Finset.mem_filter.mp h₁).1
    have hc₂ := List.mem_toFinset.mp (Finset.mem_filter.mp h₂).1
    refine eq_of_nodup_map hdist hc₁ hc₂ ?_
    rw [← hprod c₁ hc₁, ← hprod c₂ hc₂]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < 100
    · exact congrArg (nthP j.1 ^ ·) (congrFun heq ⟨j.1, hj⟩)
    · rw [(Finset.mem_filter.mp h₁).2 j (Nat.le_of_not_lt hj),
        (Finset.mem_filter.mp h₂).2 j (Nat.le_of_not_lt hj)]
  have hsub_pi : Ssmall.image f100 ⊆
      Fintype.piFinset (fun i : Fin 100 ↦ Finset.range (e100 i + 1)) := fun f hf ↦ by
    rcases Finset.mem_image.mp hf with ⟨c, hcS, rfl⟩
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hf_le c (List.mem_toFinset.mp (Finset.mem_filter.mp hcS).1) ⟨i.1, lt_of_lt_of_le i.2 h100N⟩))
  calc _ ≤ ∑ A ∈ Tsmall.biUnion (fun t ↦ roundHyperplanes 𝒜 t.1), nuB e A.fixedCoords :=
        hstep1.trans_eq (Finset.sum_biUnion fun _ _ _ _ hne_t ↦
          roundHyperplanes_pairwiseDisjoint 𝒜 fun h ↦ hne_t (Fin.ext h)).symm
    _ ≤ ∑ c ∈ Ssmall, nuB e (primeHyperplane e c).fixedCoords :=
        (Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun _ _ _ ↦ hnu_nn _).trans
          (sum_image_le Ssmall (primeHyperplane e) (fun A ↦ nuB e A.fixedCoords) fun _ ↦ hnu_nn _)
    _ ≤ (10 ^ 8 : ℝ)⁻¹ * ∑ f ∈ Ssmall.image f100,
          ∏ i : Fin 100, (Real.sqrt (nthP i.1 : ℝ))⁻¹ ^ f i := by
        rw [Finset.sum_image hinj, Finset.mul_sum]; exact Finset.sum_le_sum hnu_small
    _ ≤ (10 ^ 8 : ℝ)⁻¹ * ∏ i : Fin 100, (1 - (Real.sqrt (nthP i.1 : ℝ))⁻¹)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hsub_pi
          fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity).trans
          (sum_piFinset_prod_pow_le e100 (fun _ ↦ by positivity) fun i ↦ ?_)) (by positivity)
        have hp2 : (2 : ℝ) ≤ (nthP i.1 : ℝ) := by exact_mod_cast (Nat.prime_nth_prime i.1).two_le
        exact inv_lt_one_of_one_lt₀ (by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith))

private def blockPrefSet {N : ℕ} (e : Fin N → ℕ) (j : Fin N) (r : Fin (e j))
    (f : Fin j.1 → ℕ) : Finset (Fin (∑ k : Fin N, e k)) :=
  Finset.univ.filter fun s ↦
    let b := blockEquiv e s
    (b.1 = j ∧ b.2.1 < r.1) ∨ (∃ hi : b.1.1 < j.1, b.2.1 < f ⟨b.1.1, hi⟩)

private lemma mem_blockPrefSet_symm {N : ℕ} (e : Fin N → ℕ) (j : Fin N) (r : Fin (e j))
    (f : Fin j.1 → ℕ) (k : Fin N) (u : Fin (e k)) :
    (blockEquiv e).symm ⟨k, u⟩ ∈ blockPrefSet e j r f ↔
      (k = j ∧ u.1 < r.1) ∨ (∃ hi : k.1 < j.1, u.1 < f ⟨k.1, hi⟩) := by
  simp only [blockPrefSet, Finset.mem_filter, Finset.mem_univ, true_and,
    blockEquiv_symm_snd_val, blockEquiv_symm_fst]

private lemma nuB_blockPrefSet {N : ℕ} (e : Fin N → ℕ) (j : Fin N) (r : Fin (e j))
    (g : Fin j.1 → ℕ) (hg : ∀ i : Fin j.1, g i ≤ e ⟨i.1, lt_trans i.2 j.2⟩) :
    nuB e (blockPrefSet e j r g) =
      houghWeight j.1 ^ r.1 * ∏ i : Fin j.1, houghWeight i.1 ^ g i := by
  rw [nuB_eq_prod_sigma]
  have hinner : ∀ k : Fin N,
      (∏ u : Fin (e k), if (blockEquiv e).symm ⟨k, u⟩ ∈ blockPrefSet e j r g then
        houghWeight k.1 else 1) =
      if k = j then houghWeight j.1 ^ r.1
      else if hk : k.1 < j.1 then houghWeight k.1 ^ g ⟨k.1, hk⟩ else 1 := by
    intro k; simp_rw [mem_blockPrefSet_symm]
    rcases lt_trichotomy k.1 j.1 with hlt | heq | hgt
    · have hne : k ≠ j := fun h ↦ by subst h; omega
      simp only [hne, ↓reduceIte, hlt, ↓reduceDIte, false_and, false_or, exists_true_left]
      exact prod_fin_ite_lt (e k) (g ⟨k.1, hlt⟩) (hg ⟨k.1, hlt⟩) _
    · have hkj : k = j := Fin.ext heq; subst hkj
      simp only [↓reduceIte, true_and, lt_irrefl, IsEmpty.exists_iff, or_false]
      exact prod_fin_ite_lt (e k) r.1 r.2.le _
    · have hne : k ≠ j := fun h ↦ by subst h; omega
      have hnot : ¬ k.1 < j.1 := by omega
      simp only [hne, ↓reduceIte, hnot, ↓reduceDIte, false_and, IsEmpty.exists_iff, or_false,
        Finset.prod_const_one]
  simp_rw [hinner]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ite_eq_left_iff.mpr (by simp)]
  congr 1
  have hsub_er : Finset.univ.filter (fun k : Fin N ↦ k.1 < j.1) ⊆ Finset.univ.erase j :=
    fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ by subst h; exact (lt_irrefl _) (Finset.mem_filter.mp hk).2, Finset.mem_univ _⟩
  rw [← Finset.prod_subset hsub_er fun k hk hnot ↦ by
    simp only [(Finset.mem_erase.mp hk).1, ↓reduceIte,
      show ¬ k.1 < j.1 by simpa using hnot, ↓reduceDIte]]
  refine (Finset.prod_bij (fun i _ ↦ (⟨i.1, lt_trans i.2 j.2⟩ : Fin N))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun i _ ↦ ?_).symm
  have hne : (⟨i.1, lt_trans i.2 j.2⟩ : Fin N) ≠ j := fun h ↦ by
    have := congrArg Fin.val h; dsimp only at this; omega
  simp only [hne, ↓reduceIte, i.2, ↓reduceDIte]

private lemma hough_part2_round_bound {S : List Int.CongruenceClass} {N : ℕ} {e : Fin N → ℕ}
    (hnp : NoParallel (S.map (primeHyperplane e)).toFinset)
    (hf_le : ∀ c ∈ S, ∀ j : Fin N, c.modulus.factorization (nthP j.1) ≤ e j)
    (j : Fin N) (hj : 100 ≤ j.1) (r : Fin (e j)) :
    let 𝒜 := (S.map (primeHyperplane e)).toFinset
    let t := (blockEquiv e).symm ⟨j, r⟩
    (∑ z ∈ roundCoveredPrefix 𝒜 t.2, distortionMeasure 𝒜 (primeSchedule e) (t.1 + 1) t.2 z) ≤
      (4 * houghDelta * (1 - houghDelta))⁻¹ *
        (((nthP j.1 : ℝ) ^ 2)⁻¹ * houghWeight j.1 ^ r.1 *
          ∏ i ∈ Finset.range j.1, (1 + houghWeight i) / (1 - houghWeight i) ^ 2) := by
  classical
  intro 𝒜 t
  have hδt : primeSchedule e t = houghDelta := by
    dsimp only [primeSchedule, t]; rw [blockEquiv_symm_fst]; exact houghSchedule_of_ge hj
  have h1 := distortionMeasure_roundCoveredPrefix_le
    (two_le_card_primeBox e) 𝒜 (primeSchedule_bounds e) t.2 (hδt ▸ houghDelta_pos)
  rw [hδt] at h1
  let ej : Fin j.1 → ℕ := fun i ↦ e ⟨i.1, lt_trans i.2 j.2⟩
  let PiJ := Fintype.piFinset (fun i : Fin j.1 ↦ Finset.range (ej i + 1))
  let ℱ := PiJ.image (blockPrefSet e j r)
  have hℱ : ∀ A ∈ roundHyperplanes 𝒜 t.1, A.fixedCoords.erase t ∈ ℱ := by
    intro A hA
    have hA' := mem_roundHyperplanes_iff.mp hA
    rcases List.mem_map.mp (List.mem_toFinset.mp hA'.1) with ⟨c, hc, rfl⟩
    have hr_lt : r.1 < c.modulus.factorization (nthP j.1) :=
      (mem_fixedCoords_primeHyperplane_symm e c j r).mp (roundHyperplanes_mem_fixedCoords t.2 hA)
    have hfj_eq : c.modulus.factorization (nthP j.1) = r.1 + 1 := by
      by_contra hne_eq
      have hr1_lt : r.1 + 1 < c.modulus.factorization (nthP j.1) := by omega
      have hr1_e : r.1 + 1 < e j := lt_of_lt_of_le hr1_lt (hf_le c hc j)
      have := finSigmaFinEquiv_snd_le_of_le
        (hA'.2.2 _ ((mem_fixedCoords_primeHyperplane_symm e c j ⟨r.1 + 1, hr1_e⟩).mpr hr1_lt))
      dsimp only at this; omega
    have hgt_zero : ∀ k : Fin N, j.1 < k.1 → c.modulus.factorization (nthP k.1) = 0 := by
      intro k hk; by_contra hne0
      have hpos : 0 < c.modulus.factorization (nthP k.1) := Nat.pos_of_ne_zero hne0
      have hkj : k.1 ≤ j.1 := finSigmaFinEquiv_fst_le_of_le
        (hA'.2.2 _ ((mem_fixedCoords_primeHyperplane_symm e c k
          ⟨0, lt_of_lt_of_le hpos (hf_le c hc k)⟩).mpr hpos))
      omega
    let f : Fin j.1 → ℕ := fun i ↦ c.modulus.factorization (nthP i.1)
    refine Finset.mem_image.mpr ⟨f, Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hf_le c hc ⟨i.1, lt_trans i.2 j.2⟩)), ?_⟩
    ext s; obtain ⟨⟨k, u⟩, rfl⟩ := (blockEquiv e).symm.surjective s
    rw [mem_blockPrefSet_symm, Finset.mem_erase, mem_fixedCoords_primeHyperplane_symm]
    rcases lt_trichotomy k.1 j.1 with hlt | heq | hgt
    · have hne_kj : k ≠ j := fun h ↦ by subst h; omega
      have hne_s : (blockEquiv e).symm ⟨k, u⟩ ≠ t :=
        fun h ↦ hne_kj (congrArg Sigma.fst ((blockEquiv e).symm.injective h))
      simp only [hne_kj, false_and, false_or, hlt, exists_true_left, f]
      exact ⟨fun h ↦ ⟨hne_s, h⟩, fun h ↦ h.2⟩
    · have hkj : k = j := Fin.ext heq; subst hkj
      simp only [true_and, lt_irrefl, IsEmpty.exists_iff, or_false, hfj_eq]
      exact ⟨fun hu ↦ ⟨fun h ↦ by
        have hv := congrArg (fun p : (l : Fin N) × Fin (e l) ↦ p.2.1)
          ((blockEquiv e).symm.injective h)
        dsimp only at hv; omega, by omega⟩, fun ⟨hne_s, hu⟩ ↦ by
        have : u.1 ≠ r.1 := fun huv ↦
          hne_s (congrArg (blockEquiv e).symm (by congr 1; exact Fin.ext huv))
        omega⟩
    · have hne_kj : k ≠ j := fun h ↦ by subst h; omega
      have hnotlt : ¬ k.1 < j.1 := by omega
      simp only [hne_kj, false_and, hnotlt, IsEmpty.exists_iff, or_false, hgt_zero k hgt,
        Nat.not_lt_zero, and_false]
  have h2 := distortionExpectation_alphaRound_sq_le_of_subset
    (two_le_card_primeBox e) 𝒜 hnp (primeSchedule_bounds e) t.2 hℱ
  rw [show Fintype.card (PrimeBox e t) = nthP j.1 by
    rw [Fintype.card_fin]; exact congrArg (fun k : Fin N ↦ nthP k.1) (blockEquiv_symm_fst e j r)]
    at h2
  have hunion : ∀ f₁ f₂ : Fin j.1 → ℕ,
      blockPrefSet e j r f₁ ∪ blockPrefSet e j r f₂ =
        blockPrefSet e j r (fun i ↦ max (f₁ i) (f₂ i)) := fun f₁ f₂ ↦ by
    ext s; simp only [Finset.mem_union, blockPrefSet, Finset.mem_filter, Finset.mem_univ, true_and,
      lt_max_iff]
    constructor
    · rintro ((h | ⟨hi, h⟩) | (h | ⟨hi, h⟩))
      · exact Or.inl h
      · exact Or.inr ⟨hi, Or.inl h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hi, Or.inr h⟩
    · rintro (h | ⟨hi, h | h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨hi, h⟩)
      · exact Or.inr (Or.inr ⟨hi, h⟩)
  have hnu_nn : ∀ J, 0 ≤ nuB e J := nu_nonneg _ fun i ↦ (primeSchedule_bounds e i).2.le
  have hsum_ℱ : (∑ F₁ ∈ ℱ, ∑ F₂ ∈ ℱ, nuB e (F₁ ∪ F₂)) ≤
      houghWeight j.1 ^ r.1 *
        ∏ i ∈ Finset.range j.1, (1 + houghWeight i) / (1 - houghWeight i) ^ 2 := by
    have hle1 : (∑ F₁ ∈ ℱ, ∑ F₂ ∈ ℱ, nuB e (F₁ ∪ F₂)) ≤
        ∑ f₁ ∈ PiJ, ∑ f₂ ∈ PiJ, nuB e (blockPrefSet e j r f₁ ∪ blockPrefSet e j r f₂) :=
      (sum_image_le PiJ (blockPrefSet e j r) (fun F₁ ↦ ∑ F₂ ∈ ℱ, nuB e (F₁ ∪ F₂))
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hnu_nn _)).trans
        (Finset.sum_le_sum fun f₁ _ ↦ sum_image_le PiJ (blockPrefSet e j r)
          (fun F₂ ↦ nuB e (blockPrefSet e j r f₁ ∪ F₂)) fun _ ↦ hnu_nn _)
    have hterm : (∑ f₁ ∈ PiJ, ∑ f₂ ∈ PiJ, nuB e (blockPrefSet e j r f₁ ∪ blockPrefSet e j r f₂)) =
        houghWeight j.1 ^ r.1 *
          ∑ f₁ ∈ PiJ, ∑ f₂ ∈ PiJ, ∏ i : Fin j.1, houghWeight i.1 ^ max (f₁ i) (f₂ i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f₁ hf₁ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f₂ hf₂ ↦ ?_
      rw [Fintype.mem_piFinset] at hf₁ hf₂
      rw [hunion, nuB_blockPrefSet e j r _ fun i ↦ max_le
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hf₁ i)))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hf₂ i)))]
    refine (hle1.trans_eq hterm).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (houghWeight_nonneg j.1) _))
    exact (sum_piFinset_prod_pow_max_le ej (x := fun i : Fin j.1 ↦ houghWeight i.1)
      (fun i ↦ houghWeight_nonneg i.1) (fun i ↦ houghWeight_lt_one i.1)).trans_eq
      (Fin.prod_univ_eq_prod_range (fun i ↦ (1 + houghWeight i) / (1 - houghWeight i) ^ 2) j.1)
  have hden_pos : 0 < 4 * houghDelta * (1 - houghDelta) :=
    mul_pos (mul_pos (by norm_num) houghDelta_pos) (sub_pos.mpr houghDelta_lt_one)
  have hexp_le := (h2.trans (mul_le_mul_of_nonneg_left hsum_ℱ
    (inv_nonneg.mpr (sq_nonneg _)))).trans_eq (mul_assoc _ _ _).symm
  exact h1.trans ((div_le_div_of_nonneg_right hexp_le hden_pos.le).trans_eq (div_eq_inv_mul _ _))

private lemma hough_part2_bound {S : List Int.CongruenceClass} {N : ℕ} {e : Fin N → ℕ}
    (hnp : NoParallel (S.map (primeHyperplane e)).toFinset)
    (hf_le : ∀ c ∈ S, ∀ j : Fin N, c.modulus.factorization (nthP j.1) ≤ e j) :
    let 𝒜 := (S.map (primeHyperplane e)).toFinset
    (∑ t ∈ Finset.univ.filter (fun t : Fin (∑ j : Fin N, e j) ↦ ¬ (blockEquiv e t).1.1 < 100),
      ∑ z ∈ roundCoveredPrefix 𝒜 t.2, distortionMeasure 𝒜 (primeSchedule e) (t.1 + 1) t.2 z) ≤
      (4 * houghDelta * (1 - houghDelta))⁻¹ *
        ∑ j ∈ Finset.Ico 100 N, ((nthP j : ℝ) ^ 2)⁻¹ * (1 - houghWeight j)⁻¹ *
          ∏ i ∈ Finset.range j, (1 + houghWeight i) / (1 - houghWeight i) ^ 2 := by
  intro 𝒜
  let roundVal : Fin (∑ j : Fin N, e j) → ℝ := fun t ↦
    ∑ z ∈ roundCoveredPrefix 𝒜 t.2, distortionMeasure 𝒜 (primeSchedule e) (t.1 + 1) t.2 z
  have hreindex :
      (∑ t ∈ Finset.univ.filter (fun t ↦ ¬ (blockEquiv e t).1.1 < 100), roundVal t) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 100 ≤ j.1),
          ∑ r : Fin (e j), roundVal ((blockEquiv e).symm ⟨j, r⟩) := by
    rw [Finset.sum_filter, ← Equiv.sum_comp (blockEquiv e).symm, Fintype.sum_sigma,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [blockEquiv_symm_fst]
    by_cases hj : 100 ≤ j.1 <;> simp [hj, Nat.lt_of_not_ge]
  have hfac_nn : 0 ≤ (4 * houghDelta * (1 - houghDelta))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (mul_nonneg (by norm_num) houghDelta_pos.le)
      (sub_pos.mpr houghDelta_lt_one).le)
  change (∑ t ∈ Finset.univ.filter (fun t ↦ ¬ (blockEquiv e t).1.1 < 100), roundVal t) ≤ _
  rw [hreindex]
  calc _ ≤ (4 * houghDelta * (1 - houghDelta))⁻¹ *
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ 100 ≤ j.1),
              ((nthP j.1 : ℝ) ^ 2)⁻¹ * (1 - houghWeight j.1)⁻¹ *
                ∏ i ∈ Finset.range j.1, (1 + houghWeight i) / (1 - houghWeight i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
          have hgeom : (∑ r : Fin (e j), houghWeight j.1 ^ r.1) ≤ (1 - houghWeight j.1)⁻¹ := by
            rw [Fin.sum_univ_eq_sum_range]
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ (e j)))
              fun _ _ _ ↦ pow_nonneg (houghWeight_nonneg j.1) _).trans
              (sum_pow_le (e j) (houghWeight_nonneg j.1) (houghWeight_lt_one j.1))
          have hprod_nn : 0 ≤ ∏ i ∈ Finset.range j.1,
              (1 + houghWeight i) / (1 - houghWeight i) ^ 2 :=
            Finset.prod_nonneg fun i _ ↦
              div_nonneg (by linarith [houghWeight_nonneg i]) (sq_nonneg _)
          calc (∑ r : Fin (e j), roundVal ((blockEquiv e).symm ⟨j, r⟩))
              ≤ ∑ r : Fin (e j), (4 * houghDelta * (1 - houghDelta))⁻¹ *
                  (((nthP j.1 : ℝ) ^ 2)⁻¹ * houghWeight j.1 ^ r.1 *
                    ∏ i ∈ Finset.range j.1, (1 + houghWeight i) / (1 - houghWeight i) ^ 2) :=
                Finset.sum_le_sum fun r _ ↦
                  hough_part2_round_bound hnp hf_le j (Finset.mem_filter.mp hj).2 r
            _ = (4 * houghDelta * (1 - houghDelta))⁻¹ *
                  (((nthP j.1 : ℝ) ^ 2)⁻¹ * (∑ r : Fin (e j), houghWeight j.1 ^ r.1) *
                    ∏ i ∈ Finset.range j.1, (1 + houghWeight i) / (1 - houghWeight i) ^ 2) := by
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
            _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr (sq_nonneg _))) hprod_nn) hfac_nn
    _ = _ := by
          congr 1
          exact Finset.sum_bij (fun j _ ↦ j.1)
            (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
            (fun _ _ ↦ rfl)

end PrimePowerBox

/-! ### 3. Main Theorem (`\label{thm:Hough}`) -/

section MainTheorem

/-- **Hough's minimum-modulus theorem**: in any covering system of `ℤ` with distinct moduli, at
least one congruence class has modulus at most `10 ^ 16`. -/
theorem hough_min_modulus_le {S : List Int.CongruenceClass}
    (hS : Int.CongruenceClass.IsCoveringSystem S)
    (hdist : (Int.CongruenceClass.moduli S).Nodup) :
    ∃ c ∈ S, c.modulus ≤ 10 ^ 16 := by
  by_contra hmin; push Not at hmin
  let L : ℕ := Int.CongruenceClass.lcmModuli S
  have hL_pos : 0 < L := Int.CongruenceClass.lcmModuli_pos hS.1
  let N : ℕ := max 100 L
  have hLN : L < nthP N := by
    have h1 : L ≤ N := le_max_right 100 L
    have h2 : N + 2 ≤ nthP N := Nat.add_two_le_nth_prime N
    omega
  let e : Fin N → ℕ := fun j ↦ L.factorization (nthP j.1)
  have hf_le : ∀ c ∈ S, ∀ j : Fin N, c.modulus.factorization (nthP j.1) ≤ e j :=
    fun c hc j ↦ (Nat.factorization_le_iff_dvd (hS.1 c hc).ne' hL_pos.ne').mpr
      (Int.CongruenceClass.dvd_lcmModuli hc) (nthP j.1)
  have hprod : ∀ c ∈ S, (∏ j : Fin N, nthP j.1 ^ c.modulus.factorization (nthP j.1)) = c.modulus :=
    fun c hc ↦ prod_fin_nth_prime_factorization (hS.1 c hc).ne' fun q hq ↦ by
      have hq_le : q ≤ L := Nat.le_of_dvd hL_pos
        ((Nat.dvd_of_mem_primeFactors (by rwa [← Nat.support_factorization])).trans
          (Int.CongruenceClass.dvd_lcmModuli hc))
      omega
  let 𝒜 := (S.map (primeHyperplane e)).toFinset
  have hne : ∀ A ∈ 𝒜, A.fixedCoords.Nonempty := by
    have hp_mono : StrictMono nthP := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    intro A hA; rcases List.mem_map.mp (List.mem_toFinset.mp hA) with ⟨c, hc, rfl⟩
    have hcm_gt : 10 ^ 16 < c.modulus := hmin c hc
    obtain ⟨q, hqp, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : c.modulus ≠ 1)
    have hq_le : q ≤ L :=
      Nat.le_of_dvd hL_pos (hqdvd.trans (Int.CongruenceClass.dvd_lcmModuli hc))
    have hcnt : nthP (Nat.count Nat.Prime q) = q := Nat.nth_count hqp
    let j : Fin N := ⟨Nat.count Nat.Prime q, hp_mono.lt_iff_lt.mp (by rw [hcnt]; omega)⟩
    have hf_pos : 0 < c.modulus.factorization (nthP j.1) := by
      dsimp only [j]; rw [hcnt]
      exact Nat.Prime.factorization_pos_of_dvd hqp (hS.1 c hc).ne' hqdvd
    exact ⟨(blockEquiv e).symm ⟨j, ⟨0, lt_of_lt_of_le hf_pos (hf_le c hc j)⟩⟩,
      (mem_fixedCoords_primeHyperplane_symm e c j _).mpr hf_pos⟩
  have hnp : BoxCover.NoParallel 𝒜 := noParallel_primeHyperplanes hdist hf_le hprod
  have htotal : (∑ t : Fin (∑ j : Fin N, e j),
      ∑ z ∈ BoxCover.roundCoveredPrefix 𝒜 t.2,
        BoxCover.distortionMeasure 𝒜 (primeSchedule e) (t.1 + 1) t.2 z) < 1 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin (∑ j : Fin N, e j) ↦ (blockEquiv e t).1.1 < 100)]
    have htot := PrimeTail.hough_total_bound_lt_one N
    rw [PrimeTail.houghPart1Bound_def] at htot
    exact lt_of_le_of_lt
      (add_le_add (hough_part1_bound (le_max_left 100 L) hS hdist hmin hf_le hprod)
        (hough_part2_bound hnp hf_le))
      htot
  exact BoxCover.not_coversBox_of_sum_roundCoveredPrefix_lt_one
    (two_le_card_primeBox e) 𝒜 hne (primeSchedule_bounds e) htotal
    (coversBox_primeHyperplanes hS hf_le)

end MainTheorem

/-! ### 4. Concrete Non-Vacuity Witness (Erdős's Covering System) -/

section NonVacuity

/-- Erdős's classic covering system of `ℤ` with five distinct moduli `{2, 3, 4, 6, 12}` (including
non-square-free moduli `4` and `12`). -/
def erdosCoveringSystem12 : List Int.CongruenceClass :=
  [⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 4⟩, ⟨5, 6⟩, ⟨7, 12⟩]

/-- Definitional equation for `erdosCoveringSystem12`. -/
lemma erdosCoveringSystem12_def :
    erdosCoveringSystem12 = [⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 4⟩, ⟨5, 6⟩, ⟨7, 12⟩] := by
  unfold erdosCoveringSystem12; rfl

/-- `erdosCoveringSystem12` is a covering system of `ℤ`. -/
theorem isCoveringSystem_erdosCoveringSystem12 :
    Int.CongruenceClass.IsCoveringSystem erdosCoveringSystem12 := by
  rw [erdosCoveringSystem12_def, Int.CongruenceClass.isCoveringSystem_iff]
  refine ⟨by decide, fun z ↦ ?_⟩
  let E : List Int.CongruenceClass := [⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 4⟩, ⟨5, 6⟩, ⟨7, 12⟩]
  have hfin : ∀ r : Fin 12, ∃ i : Fin E.length, (E.get i).Covers (r.1 : ℤ) := by decide
  have hlt : (z % (12 : ℤ)).toNat < 12 :=
    (Int.toNat_lt (Int.emod_nonneg z (by norm_num))).mpr (Int.emod_lt_of_pos z (by norm_num))
  obtain ⟨i, hi⟩ := hfin ⟨(z % (12 : ℤ)).toNat, hlt⟩
  have hdvd : (E.get i).modulus ∣ 12 := by fin_cases i <;> decide
  exact ⟨i, (Int.CongruenceClass.covers_emod_toNat_iff (by norm_num : 0 < 12) hdvd z).mp hi⟩

/-- The moduli of `erdosCoveringSystem12` are pairwise distinct. -/
theorem nodup_moduli_erdosCoveringSystem12 :
    (Int.CongruenceClass.moduli erdosCoveringSystem12).Nodup := by
  rw [erdosCoveringSystem12_def]; decide

/-- Every congruence class in `erdosCoveringSystem12` has modulus at least `2`. -/
theorem two_le_modulus_erdosCoveringSystem12 :
    ∀ c ∈ erdosCoveringSystem12, 2 ≤ c.modulus := by
  rw [erdosCoveringSystem12_def]; decide

/-- `erdosCoveringSystem12` contains non-square-free moduli (e.g., `4`). -/
theorem not_all_squarefree_erdosCoveringSystem12 :
    ¬ ∀ c ∈ erdosCoveringSystem12, Squarefree c.modulus := by
  rw [erdosCoveringSystem12_def]
  intro h
  have hu : IsUnit (2 : ℕ) := (h ⟨1, 4⟩ (by simp)) 2 (by norm_num)
  rw [Nat.isUnit_iff] at hu; omega

end NonVacuity

end Papers.arxiv_2211_01417
