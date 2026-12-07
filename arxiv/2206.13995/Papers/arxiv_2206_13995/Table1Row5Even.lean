module

public import Papers.arxiv_2206_13995.Table1Row5Odd

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Table 1 Row 5 MDS EAQEC Codes: Small `q` and Even Dimensions (`n = (q ^ 2 + 1) / 5`)

This module completes Row 5 of Table 1 in Hao Chen, *"New MDS Entanglement-Assisted Quantum Codes
from MDS Hermitian Self-Orthogonal Codes"* (`arXiv:2206.13995v5`, `main.tex:253`), covering block
lengths `n = (q ^ 2 + 1) / 5` for prime powers `q = 20 * m + 3` or `q = 20 * m + 7`, under standard
Lean axioms:

1. **`q = 3, k = 1`** (`table1_row5_q3_k1`): `[2, 1, 2]_9` Hermitian self-orthogonal MDS GRS code
   yielding `[[2, 1 - h, 2, 1 - h]]_3` MDS EAQEC codes for `h ≤ 1` (while `k = 2, 3` at `q = 3` are
   disproved in `Errata.lean`).
2. **Even `k` (`2 ≤ k ≤ (q + 1) / 2`, `7 ≤ q`)** (`table1_row5_even`, `table1_row5_k_eq_two`):
   for `q = 7`, via `table1_row5_q7`; for `q ≥ 23`, taking the `𝔽_{q^2}`-rational hyperplane
   subcode `C' = {c ∈ C_{k+1} : P_c(x_*) = 0}` inside the `(k + 1)`-dimensional `(q + 1)`-
   constacyclic MDS Hermitian self-orthogonal code `C_{k+1}` from `Table1Row5Odd`, where
   `x_* ∈ 𝔽_{q^4}` is a primitive `(q ^ 2 + 1)`-th root of unity (`x_* ^ n ≠ 1`). Because every
   nonzero codeword `c ∈ C'` gives a nonzero degree-`≤ k` polynomial vanishing at `x_*` outside
   the `n`-th roots of unity, `C'` retains distance `n - k + 1` and Hermitian self-orthogonality.
3. **Full Table 1 Row 5 (`table1_row5`)**: unified theorem for all valid `(q, k, h)`, combining
   `table1_row5_q3_k1`, `table1_row5_odd`, and `table1_row5_even`.

## Source correspondence

* `main.tex`:
  * Section 3, Table 1, Row 5 (line 253) -> `table1_row5_q3_k1`, `table1_row5_even`,
    `table1_row5_k_eq_two`, `table1_row5`.
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

open Polynomial

/-! ### 1. Table 1, Row 5 at `q = 3, k = 1` -/

section Table1Row5Q3K1

private lemma sq_sub_one_eq {q : ℕ} (hq : 1 ≤ q) : q ^ 2 - 1 = (q + 1) * (q - 1) := by
  zify [hq, show 1 ≤ q ^ 2 by nlinarith]; ring

private lemma exists_unit_orderOf_eq {F : Type*} [Field F] [Finite F] {d : ℕ}
    (hd : d ∣ Nat.card Fˣ) : ∃ β : Fˣ, orderOf β = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ); obtain ⟨k, hk⟩ := hd
  have hcard_pos : 0 < Nat.card Fˣ := Nat.card_pos
  have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk; omega
  exact ⟨g ^ k, by rw [orderOf_pow' g hk0, hg, hk, Nat.gcd_eq_right (dvd_mul_left k d),
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]⟩

private lemma sum_fin_pow_eq_zero {F : Type*} [Field F] {γ : F} {n : ℕ}
    (hγn : γ ^ n = 1) (hγ1 : γ ≠ 1) : ∑ i : Fin n, γ ^ i.1 = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul γ n; rw [hγn, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hγ1)

private lemma exists_prime_pow_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    ∃ p e : ℕ, Nat.Prime p ∧ 0 < e ∧ q = p ^ e ∧ CharP F p := by
  let := Fintype.ofFinite F; obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  obtain ⟨e, _, hqe⟩ := (Nat.dvd_prime_pow hp).mp
    ⟨q, by rw [← Nat.card_eq_fintype_card.trans hcard, hq, sq]⟩
  exact ⟨ringChar F, e, hp, Nat.pos_of_ne_zero fun h0 ↦ by
    have h1 := FiniteField.one_lt_of_natCard_eq_sq hq; simp [hqe, h0] at h1,
    hqe, ringChar.charP F⟩

private lemma fin_eq_of_int_dvd {n : ℕ} (i j : Fin n)
    (hdvd : (n : ℤ) ∣ (i.1 : ℤ) - j.1) : i = j := by
  obtain ⟨t, ht⟩ := hdvd
  have hi : (0 : ℤ) ≤ i.1 ∧ (i.1 : ℤ) < n := ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr i.2⟩
  have hj : (0 : ℤ) ≤ j.1 ∧ (j.1 : ℤ) < n := ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr j.2⟩
  have ht0 : t = 0 := by rcases show t ≤ -1 ∨ t = 0 ∨ 1 ≤ t by omega with h | rfl | h <;> nlinarith
  exact Fin.ext (by exact_mod_cast show (i.1 : ℤ) = j.1 by rw [ht0] at ht; linarith)

private lemma grs_eaqecc_mds {F : Type*} [Field F] [Finite F] [DecidableEq F] {q n k h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q) {α : Fin n → F} (hα : Function.Injective α)
    (v : Fin n → Fˣ) (hk1 : 1 ≤ k) (hk_lt : k < n) (hh : h ≤ k)
    (hso : (TauCeti.grsCode α v k).IsHermitianSelfOrthogonal q hq) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin n → fixedSubfield q hq) × (Fin n → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = n - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h :=
  have hk_le : k ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  eaqecc_of_hermitianSO_mds hq hq3 hso (TauCeti.isMDS_grsCode hα v hk1 hk_le)
    (TauCeti.finrank_grsCode hα v hk_le) hk_lt hh

/-- **Table 1, Row 5 (`q = 3`, `k = 1`)** (`main.tex:253`): for any field `F` of cardinality
`3 ^ 2` (`n = (3 ^ 2 + 1) / 5 = 2`) and `h ≤ 1`, there exists an MDS EAQEC
`[[2, 1 - h, 2, 1 - h]]_3` code over `fixedSubfield 3 hq` (while `k = 2, 3` are impossible at
`q = 3`; see `Errata.lean`). -/
theorem table1_row5_q3_k1 {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hq : Nat.card F = 3 ^ 2) {h : ℕ} (hh : h ≤ 1) :
    ∃ S : Submodule (fixedSubfield 3 hq)
        ((Fin ((3 ^ 2 + 1) / 5) → fixedSubfield 3 hq) ×
          (Fin ((3 ^ 2 + 1) / 5) → fixedSubfield 3 hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = (3 ^ 2 + 1) / 5 - 1 - h ∧
        TauCeti.eaqeccMinDist S = 1 + 1 ∧ TauCeti.eaqeccEbits S = 1 - h := by
  rw [show (3 ^ 2 + 1) / 5 = 2 by norm_num]
  obtain ⟨u, hu⟩ := exists_unit_orderOf_eq (F := F) (by rw [Nat.card_units, hq]; norm_num :
    8 ∣ Nat.card Fˣ)
  have hu8 : (u : F) ^ 8 = 1 := by
    have h1 : u ^ 8 = 1 := hu ▸ pow_orderOf_eq_one u
    simpa using congrArg Units.val h1
  have hu4_ne : (u : F) ^ 4 ≠ 1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one (Units.ext (by push_cast; exact h1))
    rw [hu] at hdvd; omega
  have hu4_sq : ((u : F) ^ 4) ^ 2 = 1 := by
    rw [← pow_mul]; exact hu8
  have hu4 : (u : F) ^ 4 = -1 := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.mp (by linear_combination hu4_sq)).resolve_left (sub_ne_zero.mpr hu4_ne))
  let α : Fin 2 → F := ![0, 1]
  have hα : Function.Injective α := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ Fin.ext <| by
    rcases i with _ | _ <;> rcases j with _ | _ <;> simp_all [α]; omega
  let v : Fin 2 → Fˣ := ![1, u]
  have hso : (TauCeti.grsCode α v 1).IsHermitianSelfOrthogonal 3 hq := by
    rw [grsCode_isHermitianSelfOrthogonal_iff]
    intro a b ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    rw [Fin.sum_univ_two]
    simp [α, v, hu4]
  exact grs_eaqecc_mds hq (by decide) hα v le_rfl (by decide) hh hso

end Table1Row5Q3K1

/-! ### 2. Table 1, Row 5 for even `k` (`2 ≤ k ≤ (q + 1) / 2`, `q ≥ 7`) -/

section Table1Row5Even

private lemma dvd_of_map_dvd_map {F K : Type*} [Field F] [Field K] (ι : F →+* K)
    (hι : Function.Injective ι) {g p : F[X]} (hg : g ≠ 0) (hdvd : g.map ι ∣ p.map ι) :
    g ∣ p := by
  let a : F := g.leadingCoeff⁻¹
  have hgc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg
  let gm : F[X] := C a * g
  have hgm_mon : gm.Monic := by
    rw [Polynomial.Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hgc]
  have hgm_dvd_K : gm.map ι ∣ p.map ι := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨C (ι g.leadingCoeff) * q, ?_⟩
    calc p.map ι = (g.map ι) * q := hq
      _ = (C (ι a) * g.map ι) * (C (ι g.leadingCoeff) * q) := by
          rw [← mul_assoc (C (ι a) * g.map ι), mul_right_comm (C (ι a)) (g.map ι),
            ← Polynomial.C_mul, ← map_mul, inv_mul_cancel₀ hgc, map_one, C_1, one_mul]
      _ = gm.map ι * (C (ι g.leadingCoeff) * q) := by simp [gm, Polynomial.map_mul]
  have hmod_K : (p.map ι) %ₘ (gm.map ι) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (hgm_mon.map ι)).mpr hgm_dvd_K
  have hmod_F : (p %ₘ gm).map ι = 0 := (Polynomial.map_modByMonic ι hgm_mon).trans hmod_K
  have hmod0 : p %ₘ gm = 0 :=
    Polynomial.map_injective ι hι (hmod_F.trans (Polynomial.map_zero ι).symm)
  obtain ⟨q, hq⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hgm_mon).mp hmod0
  exact ⟨C a * q, by rw [hq]; dsimp only [gm]; ring⟩

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma table1_row5_even_of_roots {F K : Type*} [Field F] [Finite F] [DecidableEq F]
    [Field K] [Algebra F K] {q k h : ℕ} (hq : Nat.card F = q ^ 2) (hq23 : 23 ≤ q)
    (hqmod : q % 20 = 3 ∨ q % 20 = 7) (hk_even : Even k) (hk2 : 2 ≤ k) (hk_ub : k ≤ (q + 1) / 2)
    (hh : h ≤ k) {ζ xStar : K} (hζ : IsPrimitiveRoot ζ ((q + 1) * ((q ^ 2 + 1) / 5)))
    (hxStar : IsPrimitiveRoot xStar (q ^ 2 + 1)) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = (q ^ 2 + 1) / 5 - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨h5, _, hq1_lt_n, h4q1, _⟩ := row5_n_props (by omega) hqmod
  let n : ℕ := (q ^ 2 + 1) / 5
  have hn_pos : 0 < n := by
    have h50 : 50 ≤ q ^ 2 + 1 := by nlinarith
    dsimp [n]; omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  let r : ℕ := q + 1
  have hr_pos : 0 < r := Nat.succ_pos q
  let M : ℕ := r * n
  have hM_pos : 0 < M := mul_pos hr_pos hn_pos
  have hn_F : (n : F) ≠ 0 := row5_n_cast_ne_zero hq (by omega) hqmod
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM_pos.ne'
  have hζM : ζ ^ M = 1 := hζ.pow_eq_one
  have hζ_n : IsPrimitiveRoot (ζ ^ r) n := by
    have hgcd : M.gcd r = r := Nat.gcd_eq_right (dvd_mul_right r n)
    have h1 := hζ.pow_div_gcd r (by rw [hgcd]; exact hr_pos.ne')
    rwa [hgcd, Nat.mul_div_cancel_left _ hr_pos] at h1
  have hζ_zpow_mod : ∀ a b : ℤ, (M : ℤ) ∣ a - b → ζ ^ a = ζ ^ b := fun a b ⟨c, hc⟩ ↦ by
    rw [show a = b + (M : ℤ) * c by linarith, zpow_add₀ hζ0, zpow_mul, zpow_natCast, hζM,
      one_zpow, mul_one]
  have hxStar_ne0 : xStar ≠ 0 := hxStar.ne_zero (by positivity)
  have hxStar_pow : xStar ^ (q ^ 2 + 1) = 1 := hxStar.pow_eq_one
  have hxStar_q2 : xStar ^ (q ^ 2) = xStar⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hxStar_pow])
  have hxStar_n : xStar ^ n ≠ 1 := fun h1 ↦ by
    have hdvd := hxStar.dvd_of_pow_eq_one n h1
    have hle := Nat.le_of_dvd hn_pos hdvd
    have h5n : 5 * n = q ^ 2 + 1 := Nat.mul_div_cancel' h5
    omega
  let l : ℕ := k / 2
  have hk_eq : k = 2 * l := by obtain ⟨m, hm⟩ := hk_even; omega
  let kOdd : ℕ := 2 * l + 1
  have hkOdd_eq : kOdd = k + 1 := by dsimp [kOdd]; omega
  have hkOdd_odd : Odd kOdd := ⟨l, rfl⟩
  have hkOdd_ub : kOdd ≤ (q + 3) / 2 := by dsimp [kOdd]; omega
  have hne75 : ¬ (q = 7 ∧ kOdd = 5) := fun ⟨hq7, _⟩ ↦ by omega
  obtain ⟨gF, hgF, hfinOdd, hsoOdd, _⟩ :=
    row5_constacyclic_genPoly hq (by omega) hqmod hkOdd_odd (by omega) hkOdd_ub hne75 hζ
  let code : TauCeti.LinearCode F (Fin n) := TauCeti.cyclicCodeOfGenPoly n gF
  let i₀ : ℕ := (q - 1) / 2
  have hi₀_2 : 2 * i₀ = q - 1 := by obtain ⟨m, hm⟩ := h4q1; omega
  have hl_le_i₀ : l ≤ i₀ := by omega
  have hi₀l_lt_n : i₀ + l < n := by dsimp [n]; omega
  have hi₀_lt_n : i₀ < n := by omega
  let α : Fin n → K := fun i ↦ ζ ^ (1 + r * i.1)
  have hα0 : ∀ i : Fin n, α i ≠ 0 := fun i ↦ pow_ne_zero _ hζ0
  have hα_inj : Function.Injective α := fun i j hij ↦ Fin.ext (by
    have hlt : ∀ t : Fin n, 1 + r * t.1 < M := fun t ↦ by
      have ht := t.2; have hr8 : 8 ≤ r := by dsimp [r]; omega
      dsimp [M]; nlinarith
    have := hζ.pow_inj (hlt i) (hlt j) hij; dsimp [r] at this; nlinarith)
  have hα_n_eq : ∀ i j : Fin n, (α i * (α j)⁻¹) ^ n = 1 := fun i j ↦ by
    have hpow : ∀ t : Fin n, (α t) ^ n = ζ ^ n := fun t ↦ by
      dsimp only [α]
      rw [← pow_mul, show (1 + r * t.1) * n = n + M * t.1 by dsimp [M]; ring, pow_add,
        pow_mul ζ M t.1, hζM, one_pow, mul_one]
    rw [mul_pow, inv_pow, hpow i, hpow j, mul_inv_cancel₀ (pow_ne_zero n hζ0)]
  let Nfin : Finset (Fin n) := Finset.univ.filter fun i ↦ i₀ - l ≤ i.1 ∧ i.1 ≤ i₀ + l
  let Rfin : Finset (Fin n) := Finset.univ \ Nfin
  let idx : Fin kOdd → Fin n := fun d ↦ ⟨i₀ - l + d.1, by omega⟩
  have hidx_inj : Function.Injective idx := fun a b hab ↦ Fin.ext (by
    have := congrArg Fin.val hab; dsimp [idx] at this; omega)
  have hN_eq : Nfin = Finset.univ.map ⟨idx, hidx_inj⟩ := by
    ext i; simp only [Nfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨i.1 - (i₀ - l), by omega⟩, Fin.ext (by dsimp [idx]; omega)⟩,
      fun ⟨d, hd⟩ ↦ by rw [← hd]; dsimp [idx]; omega⟩
  let rev : Fin kOdd → Fin kOdd := fun d ↦ ⟨2 * l - d.1, by omega⟩
  have hrev_inv : Function.Involutive rev := fun d ↦ Fin.ext (by dsimp [rev]; omega)
  let σK : K →ₐ[F] K := FiniteField.frobeniusAlgHom F K
  have hσK_pow : ∀ x : K, σK x = x ^ (q ^ 2) := fun x ↦ by
    rw [FiniteField.coe_frobeniusAlgHom, ← Nat.card_eq_fintype_card, hq]
  have hα_σ_symm : ∀ (i j : Fin n), i.1 + j.1 = 2 * i₀ → σK (α i) = α j := fun i j hij ↦ by
    rw [hσK_pow]
    dsimp only [α]
    rw [← pow_mul, ← zpow_natCast, ← zpow_natCast]
    refine hζ_zpow_mod _ _ ?_
    have hq2_eq : q ^ 2 + 1 = 5 * n := (Nat.mul_div_cancel' h5).symm
    have h2i0 : r * (i.1 + j.1) = q ^ 2 - 1 := by
      rw [hij, hi₀_2]; dsimp [r]; exact (sq_sub_one_eq (by omega)).symm
    have h2i0_z : (r : ℤ) * (i.1 + j.1) = (q : ℤ) ^ 2 - 1 := by
      have h1 : 1 ≤ q ^ 2 := by nlinarith
      zify [h1] at h2i0; exact h2i0
    have h5n_z : (q : ℤ) ^ 2 + 1 = 5 * (n : ℤ) := by exact_mod_cast hq2_eq
    refine ⟨5 * (i.1 : ℤ), ?_⟩
    dsimp only [M]; push_cast
    linear_combination -h2i0_z + (r * i.1 : ℤ) * h5n_z
  have hα_σ_idx : ∀ d : Fin kOdd, σK (α (idx d)) = α (idx (rev d)) := fun d ↦
    hα_σ_symm (idx d) (idx (rev d)) (by dsimp [idx, rev]; omega)
  have hα_σ_i0 : σK (α ⟨i₀, hi₀_lt_n⟩) = α ⟨i₀, hi₀_lt_n⟩ :=
    hα_σ_symm ⟨i₀, hi₀_lt_n⟩ ⟨i₀, hi₀_lt_n⟩ (by dsimp; ring)
  have hn_K : (n : K) ≠ 0 := fun h0 ↦
    hn_F ((RingHom.injective (algebraMap F K)) (by simpa using h0))
  let bFun : (Fin n → F) → Fin n → K := fun c i ↦
    (n : K)⁻¹ * ((TauCeti.codewordToPoly c).map (algebraMap F K)).eval (α i)
  have hb_eval : ∀ (c : Fin n → F) (i : Fin n),
      bFun c i = (n : K)⁻¹ * ∑ s : Fin n, algebraMap F K (c s) * (α i) ^ s.1 := fun c i ↦ by
    dsimp only [bFun]
    rw [Polynomial.eval_map, ← Polynomial.aeval_def, TauCeti.aeval_codewordToPoly]
  have hb_add : ∀ c₁ c₂ i, bFun (c₁ + c₂) i = bFun c₁ i + bFun c₂ i := fun c₁ c₂ i ↦ by
    simp only [hb_eval, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]
  have hb_smul : ∀ (a : F) (c : Fin n → F) (i : Fin n),
      bFun (a • c) i = algebraMap F K a * bFun c i := fun a c i ↦ by
    simp only [hb_eval, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]
    ring
  have hb_Rfin : ∀ c ∈ code, ∀ i ∈ Rfin, bFun c i = 0 := fun c hc i hi ↦ by
    dsimp only [bFun]
    obtain ⟨q₀, hq₀⟩ := TauCeti.mem_cyclicCodeOfGenPoly.mp hc
    have hi' : i ∈ Finset.univ \
        (Finset.univ.filter fun j : Fin n ↦
          (q - 1) / 2 - (kOdd - 1) / 2 ≤ (j : ℕ) ∧
            (j : ℕ) ≤ (q - 1) / 2 + (kOdd - 1) / 2) := by
      simpa only [Rfin, Nfin, i₀, show (kOdd - 1) / 2 = l by dsimp [kOdd]; omega] using hi
    have h1 : gF.map (algebraMap F K) ∣ (TauCeti.codewordToPoly c).map (algebraMap F K) :=
      ⟨q₀.map (algebraMap F K), by rw [hq₀, Polynomial.map_mul]⟩
    rw [hgF] at h1
    have hdvd_prod := Finset.dvd_prod_of_mem
      (fun j : Fin n ↦ X - C ((fun j : Fin n ↦ ζ ^ (1 + (q + 1) * (j : ℕ))) j)) hi'
    have hα_eq : α i = (fun j : Fin n ↦ ζ ^ (1 + (q + 1) * (j : ℕ))) i := rfl
    have hdvd : (X - C (α i)) ∣ (TauCeti.codewordToPoly c).map (algebraMap F K) :=
      hα_eq ▸ dvd_trans hdvd_prod h1
    have hrt : ((TauCeti.codewordToPoly c).map (algebraMap F K)).eval (α i) = 0 :=
      IsRoot.def.mp (dvd_iff_isRoot.mp hdvd)
    rw [hrt, mul_zero]
  have hb_σ_idx : ∀ (c : Fin n → F) (d : Fin kOdd),
      σK (bFun c (idx d)) = bFun c (idx (rev d)) := fun c d ↦ by
    rw [hb_eval, hb_eval, map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, AlgHom.commutes, map_pow, hα_σ_idx d]
  have hc_recon : ∀ c ∈ code, ∀ t : Fin n,
      algebraMap F K (c t) = ∑ i ∈ Nfin, bFun c i * (α i)⁻¹ ^ t.1 := fun c hc t ↦ by
    have hfull : ∑ i : Fin n, bFun c i * (α i)⁻¹ ^ t.1 =
        ∑ i ∈ Nfin, bFun c i * (α i)⁻¹ ^ t.1 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Nfin)]
      have hzero : ∑ i ∈ Rfin, bFun c i * (α i)⁻¹ ^ t.1 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [hb_Rfin c hc i hi, zero_mul]
      change (∑ i ∈ Rfin, _) + _ = _
      rw [hzero, zero_add]
    rw [← hfull]
    simp_rw [hb_eval, mul_assoc]
    rw [← Finset.mul_sum]
    have hswap : ∑ i : Fin n, (∑ s : Fin n, algebraMap F K (c s) * α i ^ s.1) * (α i)⁻¹ ^ t.1 =
        ∑ s : Fin n, algebraMap F K (c s) * ∑ i : Fin n, α i ^ s.1 * (α i)⁻¹ ^ t.1 := by
      calc ∑ i : Fin n, (∑ s : Fin n, algebraMap F K (c s) * α i ^ s.1) * (α i)⁻¹ ^ t.1
          = ∑ i : Fin n, ∑ s : Fin n,
              algebraMap F K (c s) * (α i ^ s.1 * (α i)⁻¹ ^ t.1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    have hinner : ∀ s : Fin n,
        ∑ i : Fin n, α i ^ s.1 * (α i)⁻¹ ^ t.1 = if s = t then (n : K) else 0 := fun s ↦ by
      have hterm : ∀ i : Fin n, α i ^ s.1 * (α i)⁻¹ ^ t.1 =
          ζ ^ ((s.1 : ℤ) - t.1) * ((ζ ^ r) ^ ((s.1 : ℤ) - t.1)) ^ i.1 := fun i ↦ by
        have h1 : α i ^ s.1 * (α i)⁻¹ ^ t.1 =
            (ζ ^ (1 + r * i.1)) ^ ((s.1 : ℤ) - t.1) := by
          rw [← zpow_natCast (α i) s.1, inv_pow, ← zpow_natCast (α i) t.1, ← zpow_neg,
            ← zpow_add₀ (hα0 i)]; rfl
        rw [h1, ← zpow_natCast ζ (1 + r * i.1), ← zpow_mul, ← zpow_natCast ζ r,
          ← zpow_mul ζ (r : ℤ) _, ← zpow_natCast (_ ^ _) i.1, ← zpow_mul, ← zpow_add₀ hζ0]
        congr 1; push_cast; ring
      simp_rw [hterm, ← Finset.mul_sum]
      let γ : K := (ζ ^ r) ^ ((s.1 : ℤ) - t.1)
      by_cases hst : s = t
      · subst hst; simp
      · simp only [hst, ↓reduceIte]
        have hγn : γ ^ n = 1 := by
          dsimp [γ]; rw [← zpow_natCast, ← zpow_mul, mul_comm _ (n : ℤ), zpow_mul, zpow_natCast,
            hζ_n.pow_eq_one, one_zpow]
        have hγ1 : γ ≠ 1 := fun h1 ↦ by
          have hdvd : (n : ℤ) ∣ (s.1 : ℤ) - t.1 := (hζ_n.zpow_eq_one_iff_dvd _).mp h1
          exact hst (fin_eq_of_int_dvd s t hdvd)
        rw [sum_fin_pow_eq_zero hγn hγ1, mul_zero]
    rw [hswap]
    have hsum_t : ∑ s : Fin n, algebraMap F K (c s) *
        ∑ i : Fin n, α i ^ s.1 * (α i)⁻¹ ^ t.1 = algebraMap F K (c t) * (n : K) := by
      rw [Finset.sum_eq_single t]
      · rw [hinner t]; simp
      · intro s _ hst; rw [hinner s, ite_eq_right_iff.mpr fun h ↦ absurd h hst, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ t) hm
    rw [hsum_t, mul_left_comm, inv_mul_cancel₀ hn_K, mul_one]
  let α₀ : K := α ⟨i₀ - l, by omega⟩
  let β : K := (ζ ^ r)⁻¹
  have hβ_prim : IsPrimitiveRoot β n := IsPrimitiveRoot.inv hζ_n
  have hβ_inj : Function.Injective (fun t : Fin n ↦ β ^ t.1) := fun t₁ t₂ ht ↦
    Fin.ext (hβ_prim.pow_inj t₁.2 t₂.2 ht)
  have hβ_ne_xStar : ∀ t : Fin n, β ^ t.1 ≠ xStar := fun t ht ↦ by
    have h1 : (β ^ t.1) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hβ_prim.pow_eq_one, one_pow]
    exact hxStar_n (ht ▸ h1)
  let P : (Fin n → F) → K[X] := fun c ↦ ∑ d : Fin kOdd, C (bFun c (idx d)) * X ^ d.1
  have hP_deg : ∀ c : Fin n → F, (P c).natDegree ≤ k := fun c ↦
    (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun d _ ↦
      (natDegree_mul_le).trans (by simp; have := d.2; dsimp [kOdd] at this; omega)
  have hPeval : ∀ (c : Fin n → F) (x : K),
      (P c).eval x = ∑ d : Fin kOdd, bFun c (idx d) * x ^ d.1 := fun c x ↦ by
    dsimp only [P]
    rw [eval_finset_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp
  have hc_eval : ∀ c ∈ code, ∀ t : Fin n,
      algebraMap F K (c t) = α₀⁻¹ ^ t.1 * (P c).eval (β ^ t.1) := fun c hc t ↦ by
    rw [hc_recon c hc t, hN_eq, Finset.sum_map, Function.Embedding.coeFn_mk, hPeval,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hα_idx : α (idx d) = α₀ * (ζ ^ r) ^ d.1 := by
      dsimp only [α, α₀, idx]
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hinv_idx : (α (idx d))⁻¹ ^ t.1 = α₀⁻¹ ^ t.1 * (β ^ t.1) ^ d.1 := by
      rw [hα_idx, mul_inv, mul_pow]
      congr 1
      dsimp only [β]
      rw [inv_pow, inv_pow, inv_pow, pow_right_comm (ζ ^ r) d.1 t.1]
    rw [hinv_idx]; ring
  let L : code →ₗ[F] K :=
    { toFun := fun c ↦ xStar⁻¹ ^ l * (P c.1).eval xStar
      map_add' := fun c₁ c₂ ↦ by
        rw [hPeval, hPeval, hPeval]
        simp_rw [Submodule.coe_add, hb_add, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun a c ↦ by
        rw [hPeval, hPeval]
        simp_rw [SetLike.val_smul, hb_smul, mul_assoc, ← Finset.mul_sum]
        rw [RingHom.id_apply, Algebra.smul_def]
        ring }
  have hL_fixed : ∀ c : code, (L c) ^ (q ^ 2) = L c := fun c ↦ by
    rw [← hσK_pow]
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_mul, map_pow, map_inv₀, hσK_pow xStar, hxStar_q2, inv_inv, hPeval, map_sum,
      Finset.mul_sum]
    have hterm : ∀ d : Fin kOdd, xStar ^ l * σK (bFun c.1 (idx d) * xStar ^ d.1) =
        xStar⁻¹ ^ l * (bFun c.1 (idx (rev d)) * xStar ^ (rev d).1) := fun d ↦ by
      rw [map_mul, map_pow, hσK_pow xStar, hxStar_q2, hb_σ_idx]
      have hpow : xStar ^ l * (xStar⁻¹) ^ d.1 = xStar⁻¹ ^ l * xStar ^ (rev d).1 := by
        rw [inv_pow, inv_pow, ← zpow_natCast xStar l, ← zpow_natCast xStar d.1,
          ← zpow_natCast xStar (rev d).1, ← zpow_neg, ← zpow_neg, ← zpow_add₀ hxStar_ne0,
          ← zpow_add₀ hxStar_ne0]
        congr 1; dsimp [rev]; omega
      calc xStar ^ l * (bFun c.1 (idx (rev d)) * (xStar⁻¹) ^ d.1)
          = bFun c.1 (idx (rev d)) * (xStar ^ l * (xStar⁻¹) ^ d.1) := by ring
        _ = bFun c.1 (idx (rev d)) * (xStar⁻¹ ^ l * xStar ^ (rev d).1) := by rw [hpow]
        _ = _ := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    let revEquiv : Fin kOdd ≃ Fin kOdd := ⟨rev, rev, hrev_inv, hrev_inv⟩
    exact Fintype.sum_equiv revEquiv _ _ fun _ ↦ rfl
  choose φ_fun hφ_eq using fun c : code ↦
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := F) (L c)).mp
      (hq ▸ hL_fixed c)
  let φ : code →ₗ[F] F :=
    { toFun := φ_fun
      map_add' := fun c₁ c₂ ↦ (RingHom.injective (algebraMap F K)) <| by
        rw [map_add, hφ_eq, hφ_eq, hφ_eq, map_add]
      map_smul' := fun a c ↦ (RingHom.injective (algebraMap F K)) <| by
        simp only [smul_eq_mul, map_mul, RingHom.id_apply]
        rw [hφ_eq, hφ_eq, ← Algebra.smul_def, map_smul] }
  let w₀ : Fin n → K := fun t ↦ (α ⟨i₀, hi₀_lt_n⟩)⁻¹ ^ t.1
  have hw₀_fixed : ∀ t : Fin n, (w₀ t) ^ (q ^ 2) = w₀ t := fun t ↦ by
    rw [← hσK_pow]
    dsimp only [w₀]
    rw [map_pow, map_inv₀, hα_σ_i0]
  choose c₀ hc₀_alg using fun t : Fin n ↦
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := F) (w₀ t)).mp
      (hq ▸ hw₀_fixed t)
  have hc₀_mem : c₀ ∈ code := by
    rw [TauCeti.mem_cyclicCodeOfGenPoly]
    refine dvd_of_map_dvd_map (algebraMap F K) (RingHom.injective _) ?_ ?_
    · intro h0
      have h1 : gF.map (algebraMap F K) = 0 := by rw [h0, Polynomial.map_zero]
      rw [hgF] at h1
      exact Polynomial.monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _) |>.ne_zero h1
    · rw [hgF]
      refine Finset.prod_dvd_of_coprime
        (fun i _ j _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
          (sub_ne_zero.mpr fun heq ↦ hij (hα_inj heq))))
        fun j hj ↦ dvd_iff_isRoot.mpr ?_
      change IsRoot ((TauCeti.codewordToPoly c₀).map (algebraMap F K)) (α j)
      rw [IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, TauCeti.aeval_codewordToPoly]
      have hterm : ∀ t : Fin n,
          algebraMap F K (c₀ t) * (α j) ^ (t : ℕ) = (α j * (α ⟨i₀, hi₀_lt_n⟩)⁻¹) ^ (t : ℕ) :=
        fun t ↦ by
          rw [hc₀_alg t]
          dsimp only [w₀]
          rw [mul_pow, mul_comm ((α ⟨i₀, hi₀_lt_n⟩)⁻¹ ^ (t : ℕ))]
      simp_rw [hterm]
      have hj_ne : j ≠ ⟨i₀, hi₀_lt_n⟩ := fun h ↦ by
        rw [h] at hj
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
          not_and, not_le] at hj
        exact absurd hj (by push Not; constructor <;> omega)
      have hrat_ne : α j * (α ⟨i₀, hi₀_lt_n⟩)⁻¹ ≠ 1 := fun h1 ↦
        hj_ne (hα_inj (mul_inv_eq_one₀ (hα0 ⟨i₀, hi₀_lt_n⟩) |>.mp h1))
      exact sum_fin_pow_eq_zero (hα_n_eq j ⟨i₀, hi₀_lt_n⟩) hrat_ne
  have hb_c₀ : ∀ d : Fin kOdd, bFun c₀ (idx d) = if d.1 = l then 1 else 0 := fun d ↦ by
    rw [hb_eval]
    have hterm : ∀ s : Fin n, algebraMap F K (c₀ s) * (α (idx d)) ^ s.1 =
        (α (idx d) * (α ⟨i₀, hi₀_lt_n⟩)⁻¹) ^ s.1 := fun s ↦ by
      rw [hc₀_alg s]; dsimp only [w₀]; rw [mul_pow, mul_comm ((α ⟨i₀, hi₀_lt_n⟩)⁻¹ ^ s.1)]
    simp_rw [hterm]
    by_cases hdl : d.1 = l
    · have hidx_eq : idx d = ⟨i₀, hi₀_lt_n⟩ := Fin.ext (by dsimp [idx]; omega)
      simp only [hdl, ↓reduceIte, hidx_eq, mul_inv_cancel₀ (hα0 _), one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn_K]
    · have hidx_ne : idx d ≠ ⟨i₀, hi₀_lt_n⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [idx] at this; omega
      have hrat_ne : α (idx d) * (α ⟨i₀, hi₀_lt_n⟩)⁻¹ ≠ 1 := fun h1 ↦
        hidx_ne (hα_inj (mul_inv_eq_one₀ (hα0 ⟨i₀, hi₀_lt_n⟩) |>.mp h1))
      simp only [hdl, ↓reduceIte, sum_fin_pow_eq_zero (hα_n_eq (idx d) ⟨i₀, hi₀_lt_n⟩) hrat_ne,
        mul_zero]
  have hL_c₀ : L ⟨c₀, hc₀_mem⟩ = 1 := by
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hPeval]
    simp_rw [hb_c₀]
    let d₀ : Fin kOdd := ⟨l, by dsimp [kOdd]; omega⟩
    have hsum1 : ∑ d : Fin kOdd, (if d.1 = l then (1 : K) else 0) * xStar ^ d.1 = xStar ^ l := by
      rw [Finset.sum_eq_single d₀]
      · simp [d₀]
      · intro d _ hd
        have hdl : d.1 ≠ l := fun h ↦ hd (Fin.ext h)
        simp [hdl]
      · intro hm; exact absurd (Finset.mem_univ d₀) hm
    rw [hsum1, inv_pow, inv_mul_cancel₀ (pow_ne_zero l hxStar_ne0)]
  have hφ_c₀_ne : φ ⟨c₀, hc₀_mem⟩ ≠ 0 := fun h0 ↦ by
    have h1 := hφ_eq ⟨c₀, hc₀_mem⟩
    change algebraMap F K (φ ⟨c₀, hc₀_mem⟩) = L ⟨c₀, hc₀_mem⟩ at h1
    rw [h0, map_zero, hL_c₀] at h1
    exact zero_ne_one h1
  let C' : TauCeti.LinearCode F (Fin n) := (LinearMap.ker φ).map code.subtype
  have hC'_le : C' ≤ code := Submodule.map_subtype_le _ _
  have hfin_C' : Module.finrank F C' = k := by
    have hrange_top : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr fun y ↦
      ⟨(y * (φ ⟨c₀, hc₀_mem⟩)⁻¹) • ⟨c₀, hc₀_mem⟩, by
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφ_c₀_ne, mul_one]⟩
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_top, finrank_top, Module.finrank_self, hfinOdd, hkOdd_eq] at hsum
    rw [Submodule.finrank_map_subtype_eq]
    omega
  have hbot' : C' ≠ ⊥ := fun h0 ↦ by
    have := hfin_C'; rw [h0, finrank_bot] at this; omega
  have hso' : C'.IsHermitianSelfOrthogonal q hq := hsoOdd.mono hC'_le
  have hmds' : TauCeti.IsMDS C' := by
    have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hbot'
    rw [hfin_C', Fintype.card_fin] at hsing
    have hge : n - k + 1 ≤ (C' : Set (Fin n → F)).hammingMinDist := by
      have hC'_add : C'.toAddSubgroup ≠ ⊥ := fun h ↦ hbot' (Submodule.toAddSubgroup_injective h)
      change n - k + 1 ≤ (C'.toAddSubgroup : Set (Fin n → F)).hammingMinDist
      rw [Set.le_hammingMinDist_iff_hammingNorm hC'_add]
      intro c hc hc0
      obtain ⟨⟨c₁, hc₁⟩, hker, hceq⟩ := Submodule.mem_map.mp hc
      change c₁ = c at hceq
      subst hceq
      change c₁ ∈ code at hc₁
      have hc₁_ne0 : c₁ ≠ 0 := hc0
      have hφ0 : φ ⟨c₁, hc₁⟩ = 0 := LinearMap.mem_ker.mp hker
      have hL0 : L ⟨c₁, hc₁⟩ = 0 := by
        have h1 := hφ_eq ⟨c₁, hc₁⟩
        change algebraMap F K (φ ⟨c₁, hc₁⟩) = L ⟨c₁, hc₁⟩ at h1
        rw [hφ0, map_zero] at h1; exact h1.symm
      have hPx : (P c₁).eval xStar = 0 :=
        (mul_eq_zero.mp (show xStar⁻¹ ^ l * (P c₁).eval xStar = 0 from hL0)).resolve_left
          (pow_ne_zero l (inv_ne_zero hxStar_ne0))
      have hP_ne0 : P c₁ ≠ 0 := fun h0 ↦ hc₁_ne0 <| funext fun t ↦
        (RingHom.injective (algebraMap F K)) <| by
          rw [hc_eval c₁ hc₁ t, h0, eval_zero, mul_zero, Pi.zero_apply, map_zero]
      let Z : Finset (Fin n) := Finset.univ.filter fun t ↦ c₁ t = 0
      let Rset : Finset K := insert xStar (Z.image fun t ↦ β ^ t.1)
      have hR_sub : Rset ⊆ (P c₁).roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, IsRoot.def]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hPx
        · rw [Finset.mem_image] at hz'
          obtain ⟨t, ht, rfl⟩ := hz'
          have hct : c₁ t = 0 := (Finset.mem_filter.mp ht).2
          have hev := hc_eval c₁ hc₁ t
          rw [hct, map_zero] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left
            (pow_ne_zero t.1 (inv_ne_zero (hα0 ⟨i₀ - l, by omega⟩)))
      have hR_card : Rset.card = Z.card + 1 := by
        have hnot : xStar ∉ Z.image (fun t ↦ β ^ t.1) := by
          rw [Finset.mem_image]; rintro ⟨t, _, ht⟩; exact hβ_ne_xStar t ht
        rw [Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ hβ_inj h)]
      have hZ_le : Z.card + 1 ≤ k := by
        rw [← hR_card]
        exact (Finset.card_le_card hR_sub).trans ((Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' (P c₁)).trans (hP_deg c₁)))
      have hZ_norm : Z.card + hammingNorm c₁ = n := by
        have hdisj : Disjoint Z (Finset.univ.filter fun t : Fin n ↦ c₁ t ≠ 0) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
        have hunion : Z ∪ (Finset.univ.filter fun t : Fin n ↦ c₁ t ≠ 0) = Finset.univ := by
          ext t; simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_true_intro (eq_or_ne (c₁ t) 0)
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_fin] at hsum; simpa [hammingNorm] using hsum.symm
      omega
    rw [TauCeti.isMDS_iff_of_ne_bot hbot', hfin_C', Fintype.card_fin]; omega
  exact eaqecc_of_hermitianSO_mds hq (by omega) hso' hmds' hfin_C' (by omega) hh

private lemma table1_row5_even_ge_23 {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {q k h : ℕ} (hq : Nat.card F = q ^ 2) (hq23 : 23 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7)
    (hk_even : Even k) (hk2 : 2 ≤ k) (hk_ub : k ≤ (q + 1) / 2) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = (q ^ 2 + 1) / 5 - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨h5, _⟩ := row5_n_props (by omega) hqmod
  let n : ℕ := (q ^ 2 + 1) / 5
  have h5n : 5 * n = q ^ 2 + 1 := Nat.mul_div_cancel' h5
  let M : ℕ := (q + 1) * n
  let N : ℕ := q ^ 4 - 1
  have hq2_ge : 2 ≤ q ^ 2 := by nlinarith
  have hq4_ge : 2 ≤ q ^ 4 := by nlinarith
  have hN_pos : 0 < N := by dsimp [N]; omega
  have hN_mul_M : N = M * (5 * (q - 1)) := by
    dsimp only [N, M]
    zify [show 1 ≤ q ^ 4 by omega, show 1 ≤ q by omega]
    have h5n_z : 5 * (n : ℤ) = (q : ℤ) ^ 2 + 1 := by exact_mod_cast h5n
    linear_combination -((q : ℤ) ^ 2 - 1) * h5n_z
  have hN_mul_q : N = (q ^ 2 + 1) * (q ^ 2 - 1) := by
    dsimp only [N]
    zify [show 1 ≤ q ^ 4 by omega, show 1 ≤ q ^ 2 by omega]
    ring
  obtain ⟨p, e, hp, he0, hqp, _⟩ := exists_prime_pow_of_natCard_eq_sq hq
  have hN_ne : (N : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p N]
    intro hdiv
    have hpq4 : p ∣ q ^ 4 := by rw [hqp, ← pow_mul]; exact dvd_pow_self p (by omega)
    have hsum : N + 1 = q ^ 4 := Nat.sub_add_cancel (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_right hdiv).mp (hsum ▸ hpq4))
  let K := Polynomial.SplittingField (X ^ N - 1 : F[X])
  have : FiniteDimensional F K := Polynomial.IsSplittingField.finiteDimensional K (X ^ N - 1 : F[X])
  have : Finite K := Finite.of_equiv _ (Module.finBasis F K).equivFun.toEquiv.symm
  obtain ⟨ω, hω⟩ := exists_primitiveRoot_splittingField (F := F) hN_pos hN_ne
  let ζ : K := ω ^ (5 * (q - 1))
  have hζ : IsPrimitiveRoot ζ M := by
    have hgcd : N.gcd (5 * (q - 1)) = 5 * (q - 1) :=
      hN_mul_M ▸ Nat.gcd_eq_right (dvd_mul_left _ _)
    have h1 := hω.pow_div_gcd (5 * (q - 1)) (by rw [hgcd]; omega)
    have hdiv : N / (5 * (q - 1)) = M := by
      rw [hN_mul_M, Nat.mul_div_cancel _ (by omega)]
    rwa [hgcd, hdiv] at h1
  let xStar : K := ω ^ (q ^ 2 - 1)
  have hxStar : IsPrimitiveRoot xStar (q ^ 2 + 1) := by
    have hgcd : N.gcd (q ^ 2 - 1) = q ^ 2 - 1 :=
      hN_mul_q ▸ Nat.gcd_eq_right (dvd_mul_left _ _)
    have h1 := hω.pow_div_gcd (q ^ 2 - 1) (by rw [hgcd]; omega)
    have hdiv : N / (q ^ 2 - 1) = q ^ 2 + 1 := by
      rw [hN_mul_q, Nat.mul_div_cancel _ (by omega)]
    rwa [hgcd, hdiv] at h1
  exact table1_row5_even_of_roots hq hq23 hqmod hk_even hk2 hk_ub hh hζ hxStar

/-- **Table 1, Row 5 (even `k`, `q ≥ 7`)** (`main.tex:253`): for any finite field `F` of cardinality
`q ^ 2` with `7 ≤ q`, `q % 20 = 3 ∨ q % 20 = 7`, even `k` satisfying `2 ≤ k ≤ (q + 1) / 2`, and
`0 ≤ h ≤ k`, there exists an MDS EAQEC
`[[(q ^ 2 + 1) / 5, (q ^ 2 + 1) / 5 - k - h, k + 1, k - h]]_q` code over `fixedSubfield q hq`. -/
theorem table1_row5_even {F : Type*} [Field F] [Finite F] [DecidableEq F] {q k h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7)
    (hk_even : Even k) (hk2 : 2 ≤ k) (hk_ub : k ≤ (q + 1) / 2) (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = (q ^ 2 + 1) / 5 - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  by_cases hq_eq7 : q = 7
  · subst hq_eq7
    have h10 : (7 ^ 2 + 1) / 5 = 10 := by norm_num
    rw [h10]
    exact table1_row5_q7 hq (by omega) (by omega) hh
  · have hq23 : 23 ≤ q := by rcases hqmod with h3 | h7 <;> omega
    exact table1_row5_even_ge_23 hq hq23 hqmod hk_even hk2 hk_ub hh

/-- **Table 1, Row 5 (`k = 2`, `q ≥ 7`)** (`main.tex:253`): specialization of `table1_row5_even`
to `k = 2` (complementing `constacyclic_not_isMDS_hermitianSelfOrthogonal_k_eq_two`). -/
theorem table1_row5_k_eq_two {F : Type*} [Field F] [Finite F] [DecidableEq F] {q h : ℕ}
    (hq : Nat.card F = q ^ 2) (hq7 : 7 ≤ q) (hqmod : q % 20 = 3 ∨ q % 20 = 7) (hh : h ≤ 2) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = (q ^ 2 + 1) / 5 - 2 - h ∧
        TauCeti.eaqeccMinDist S = 2 + 1 ∧ TauCeti.eaqeccEbits S = 2 - h :=
  table1_row5_even hq hq7 hqmod ⟨1, rfl⟩ le_rfl (by omega) hh

/-- **Table 1, Row 5 (complete)** (`main.tex:253`): for any finite field `F` of cardinality `q ^ 2`
where `q % 20 = 3 ∨ q % 20 = 7` and either `(q = 3 ∧ k = 1)` or `(7 ≤ q ∧ 1 ≤ k ∧ k ≤ (q + 3) / 2)`,
and `0 ≤ h ≤ k`, there exists an MDS EAQEC
`[[(q ^ 2 + 1) / 5, (q ^ 2 + 1) / 5 - k - h, k + 1, k - h]]_q` code over `fixedSubfield q hq`
(the remaining `(q = 3, k ∈ {2, 3})` entries are disproved in `Errata.lean`). -/
theorem table1_row5 {F : Type*} [Field F] [Finite F] [DecidableEq F] {q k h : ℕ}
    (hq : Nat.card F = q ^ 2)
    (hvalid : (q = 3 ∧ k = 1) ∨
      (7 ≤ q ∧ (q % 20 = 3 ∨ q % 20 = 7) ∧ 1 ≤ k ∧ k ≤ (q + 3) / 2))
    (hh : h ≤ k) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq) ×
          (Fin ((q ^ 2 + 1) / 5) → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ TauCeti.eaqeccLogicalDim S = (q ^ 2 + 1) / 5 - k - h ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧ TauCeti.eaqeccEbits S = k - h := by
  rcases hvalid with ⟨rfl, rfl⟩ | ⟨hq7, hqmod, hk1, hk_ub⟩
  · exact table1_row5_q3_k1 hq hh
  · rcases Nat.even_or_odd k with hk_even | hk_odd
    · have hk2 : 2 ≤ k := by obtain ⟨m, hm⟩ := hk_even; omega
      have hk_even_ub : k ≤ (q + 1) / 2 := by
        obtain ⟨m, hm⟩ := hk_even
        rcases hqmod with h3 | h7 <;> omega
      exact table1_row5_even hq hq7 hqmod hk_even hk2 hk_even_ub hh
    · exact table1_row5_odd hq hq7 hqmod hk_odd hk1 hk_ub hh

end Table1Row5Even

end
end
end Papers.arxiv_2206_13995
