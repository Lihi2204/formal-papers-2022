module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bartoli, Giovanni Zini, Ferdinando
   Zullo, "Non-minimum tensor rank Gabidulin codes", arXiv:2201.08242,
   https://arxiv.org/abs/2201.08242, DOI: https://doi.org/10.1016/j.laa.2022.06.012. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08242.TableFields
public import PaperLib.InformationTheory.Coding.GeneralizedGabidulin

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit Table 1 Certificates and Printed Rows 5–7 Counterexamples

Spanning certificates, projective distinctness, and Remark 5.2 shift-distinctness certificates
for all eight rows of Table 1 in `arXiv:2201.08242` (using repaired generator sets on Rows 5–7),
plus dual-functional counterexamples showing printed Table 1 Rows 5–7 fail to span their target
Gabidulin codes for every primitive element of the ambient field, under standard Lean axioms.

## Main declarations

* Frobenius bridge: `frobCoeffEquiv_symm_traceRankOneEnd_pow`,
  `not_proportional_traceRankOneEnd_of_mod`, `traceEndPairs`, `traceEndPairs_def`,
  `traceEndPairs_apply`, `shiftPairs`.
* Table 1 certificates: `row1I`–`row8I`, `row1SpanWitness`–`row8SpanWitness`,
  `row1NonProp`–`row8NonProp`.
* Remark 5.2 shift-distinctness: `row1ShiftSpanWitness`–`row8ShiftSpanWitness`,
  `row1ShiftNonProp`–`row8ShiftNonProp`.
* Printed Rows 5–7 counterexamples: `row5PrintedI`–`row7PrintedI`, `row5Printed_not_span`–
  `row7Printed_not_span`, `row5PrintedCounterexample`–`row7PrintedCounterexample`.

## Source correspondence & errata

* `arXiv:2201.08242` (`main.tex`, Section 5, Table 1, Remark 5.2):
  printed Rows 5–7 (`main.tex:508–521`) fail to span for every primitive element; repaired sets
  `row5I`, `row6I`, and `row7I` are verified in `row5SpanWitness`–`row7SpanWitness`.
-/

public section

namespace Papers.arxiv_2201_08242

open Polynomial RankMetric

local instance instFactPrimeFiveWitness : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 1. Frobenius Coefficient Bridge and Distinctness Helpers -/

section PowerBridge

private lemma pow_mod_eq {M : Type*} [Monoid M] {x : M} {N : ℕ} (hpow : x ^ N = 1) (a : ℕ) :
    x ^ a = x ^ (a % N) := by
  conv_lhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, hpow, one_pow, one_mul]

/-- Frobenius coefficients of `traceRankOneEnd F E (ξ ^ i) (ξ ^ j)` reduced modulo `N` when
`ξ ^ N = 1`. -/
theorem frobCoeffEquiv_symm_traceRankOneEnd_pow {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {ξ : E} {N : ℕ} (hpow : ξ ^ N = 1)
    (i j : ℕ) (m : Fin (Module.finrank F E)) :
    (frobCoeffEquiv F E).symm (traceRankOneEnd F E (ξ ^ i) (ξ ^ j)) m =
      ξ ^ ((i + j * Fintype.card F ^ m.val) % N) := by
  rw [frobCoeffEquiv_symm_traceRankOneEnd, ← pow_mul, ← pow_add, pow_mod_eq hpow]

/-- Two rank-one trace endomorphisms `(ξ ^ i₁, ξ ^ j₁)` and `(ξ ^ i₂, ξ ^ j₂)` cannot be
`F`-scalar multiples of each other when `(q - 1) * i` or `(q - 1) * j` differ modulo `N = ord(ξ)`.
-/
theorem not_proportional_traceRankOneEnd_of_mod {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {ξ : E} {N : ℕ}
    (hξ : ξ ≠ 0) (hord : orderOf ξ = N) (hdim : 2 ≤ Module.finrank F E) {i₁ j₁ i₂ j₂ : ℕ}
    (hdiff : ((Fintype.card F - 1) * i₁) % N ≠ ((Fintype.card F - 1) * i₂) % N ∨
      ((Fintype.card F - 1) * j₁) % N ≠ ((Fintype.card F - 1) * j₂) % N) (c : F) :
    traceRankOneEnd F E (ξ ^ i₁) (ξ ^ j₁) ≠ c • traceRankOneEnd F E (ξ ^ i₂) (ξ ^ j₂) := by
  intro heq
  have hfc := congrArg (frobCoeffEquiv F E).symm heq
  have h0 := congrFun hfc ⟨0, by omega⟩
  have h1 := congrFun hfc ⟨1, by omega⟩
  rw [map_smul, Pi.smul_apply, Algebra.smul_def] at h0 h1
  simp only [frobCoeffEquiv_symm_traceRankOneEnd, pow_zero, pow_one] at h0 h1
  have hc0 : c ≠ 0 := by
    rintro rfl; simp only [map_zero, zero_mul] at h0
    exact mul_ne_zero (pow_ne_zero _ hξ) (pow_ne_zero _ hξ) h0
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hqsplit : ∀ z : E, z ^ q = z * z ^ (q - 1) := fun z ↦ by
    conv_lhs => rw [show q = 1 + (q - 1) by omega, pow_add, pow_one]
  have hcross : (ξ ^ i₁ * ξ ^ j₁) * (algebraMap F E c * (ξ ^ i₂ * (ξ ^ j₂) ^ q)) =
      (algebraMap F E c * (ξ ^ i₂ * ξ ^ j₂)) * (ξ ^ i₁ * (ξ ^ j₁) ^ q) := by rw [h0, ← h1]
  rw [hqsplit (ξ ^ j₂), hqsplit (ξ ^ j₁)] at hcross
  have hfact_j : (ξ ^ i₁ * (algebraMap F E c * ξ ^ i₂) * (ξ ^ j₁ * ξ ^ j₂)) *
      ((ξ ^ j₂) ^ (q - 1) - (ξ ^ j₁) ^ (q - 1)) = 0 := by linear_combination hcross
  have hbase_ne : ξ ^ i₁ * (algebraMap F E c * ξ ^ i₂) * (ξ ^ j₁ * ξ ^ j₂) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hξ)
      (mul_ne_zero ((map_ne_zero (algebraMap F E)).mpr hc0) (pow_ne_zero _ hξ)))
      (mul_ne_zero (pow_ne_zero _ hξ) (pow_ne_zero _ hξ))
  have hj_pow : (ξ ^ j₁) ^ (q - 1) = (ξ ^ j₂) ^ (q - 1) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hfact_j).resolve_left hbase_ne)).symm
  have hc_pow : c ^ (q - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc0
  have hpow0 := congrArg (fun z : E ↦ z ^ (q - 1)) h0
  simp only [mul_pow, ← map_pow, hc_pow, map_one, one_mul] at hpow0
  have hi_pow : (ξ ^ i₁) ^ (q - 1) = (ξ ^ i₂) ^ (q - 1) := by
    rw [hj_pow] at hpow0; exact mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hξ)) hpow0
  have hmod : ∀ a b : ℕ, ξ ^ a = ξ ^ b → a % N = b % N := fun a b hab ↦ by
    have hmod_u := pow_inj_mod.mp (Units.ext (by simpa using hab) :
      Units.mk0 ξ hξ ^ a = Units.mk0 ξ hξ ^ b)
    rwa [← orderOf_units, Units.val_mk0, hord] at hmod_u
  rcases hdiff with hdi | hdj
  · exact hdi (hmod _ _ (by simpa [← pow_mul, Nat.mul_comm] using hi_pow))
  · exact hdj (hmod _ _ (by simpa [← pow_mul, Nat.mul_comm] using hj_pow))

/-- The indexed family of rank-one trace endomorphisms associated with a list `I : List (ℕ × ℕ)`
of exponent pairs `(i, j)`. -/
noncomputable def traceEndPairs (F E : Type*) [CommRing F] [CommRing E] [Algebra F E] (ξ : E)
    (I : List (ℕ × ℕ)) : Fin I.length → (E →ₗ[F] E) :=
  fun r ↦ traceRankOneEnd F E (ξ ^ (I[r.val]).1) (ξ ^ (I[r.val]).2)

/-- Unfolding characterization of `traceEndPairs`. -/
theorem traceEndPairs_def (F E : Type*) [CommRing F] [CommRing E] [Algebra F E] (ξ : E)
    (I : List (ℕ × ℕ)) :
    traceEndPairs F E ξ I = fun r ↦ traceRankOneEnd F E (ξ ^ (I[r.val]).1) (ξ ^ (I[r.val]).2) :=
  by rfl

/-- Evaluation formula for `traceEndPairs`. -/
@[simp]
theorem traceEndPairs_apply {F E : Type*} [CommRing F] [CommRing E] [Algebra F E] (ξ : E)
    (I : List (ℕ × ℕ)) (r : Fin I.length) :
    traceEndPairs F E ξ I r = traceRankOneEnd F E (ξ ^ (I[r.val]).1) (ξ ^ (I[r.val]).2) := by
  rfl

/-- Shift `(i, j) ↦ ((i + 1) % N, j)` used to generate distinct perfect bases for Remark 5.2. -/
@[expose] def shiftPairs (N : ℕ) (I : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  I.map fun p ↦ ((p.1 + 1) % N, p.2)

private def pairListAllDisjointMod (q N : ℕ) (I₁ I₂ : List (ℕ × ℕ)) : Bool :=
  I₁.all fun p₁ ↦ I₂.all fun p₂ ↦
    ((q - 1) * p₁.1) % N != ((q - 1) * p₂.1) % N ||
      ((q - 1) * p₁.2) % N != ((q - 1) * p₂.2) % N

private def pairListSelfDisjointMod (q N : ℕ) (I : List (ℕ × ℕ)) : Bool :=
  (List.range I.length).all fun a ↦ (List.range I.length).all fun b ↦
    a == b || ((q - 1) * I[a]!.1) % N != ((q - 1) * I[b]!.1) % N ||
      ((q - 1) * I[a]!.2) % N != ((q - 1) * I[b]!.2) % N

private lemma not_proportional_of_pairListAllDisjointMod {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {ξ : E} {q N : ℕ} (hq : Fintype.card F = q)
    (hξ : ξ ≠ 0) (hord : orderOf ξ = N) (hdim : 2 ≤ Module.finrank F E)
    {I₁ I₂ : List (ℕ × ℕ)} (hcheck : pairListAllDisjointMod q N I₁ I₂ = true) :
    ∀ (r₁ : Fin I₁.length) (r₂ : Fin I₂.length) (c : F),
      traceEndPairs F E ξ I₁ r₁ ≠ c • traceEndPairs F E ξ I₂ r₂ := by
  intro r₁ r₂ c
  have h1 := List.all_eq_true.mp hcheck I₁[r₁.val] (List.getElem_mem r₁.isLt)
  have h2 := List.all_eq_true.mp h1 I₂[r₂.val] (List.getElem_mem r₂.isLt)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, ← hq] at h2
  exact not_proportional_traceRankOneEnd_of_mod hξ hord hdim h2 c

private lemma not_proportional_of_pairListSelfDisjointMod {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {ξ : E} {q N : ℕ} (hq : Fintype.card F = q)
    (hξ : ξ ≠ 0) (hord : orderOf ξ = N) (hdim : 2 ≤ Module.finrank F E)
    {I : List (ℕ × ℕ)} (hcheck : pairListSelfDisjointMod q N I = true) :
    ∀ {r₁ r₂ : Fin I.length}, r₁ ≠ r₂ → ∀ c : F,
      traceEndPairs F E ξ I r₁ ≠ c • traceEndPairs F E ξ I r₂ := by
  intro r₁ r₂ hne c
  have h1 := List.all_eq_true.mp hcheck r₁.val (List.mem_range.mpr r₁.isLt)
  have h2 := List.all_eq_true.mp h1 r₂.val (List.mem_range.mpr r₂.isLt)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_assoc] at h2
  rcases h2 with heq | hdiff
  · exact absurd (Fin.ext heq) hne
  · rw [getElem!_pos I r₁.val r₁.isLt, getElem!_pos I r₂.val r₂.isLt, ← hq] at hdiff
    exact not_proportional_traceRankOneEnd_of_mod hξ hord hdim hdiff c

private lemma genGabidulinEndSubmodule_le_span_shiftPairs {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {ξ : E} {N k : ℕ} (hξ : ξ ≠ 0) (hpow : ξ ^ N = 1)
    (I : List (ℕ × ℕ))
    (hspan : genGabidulinEndSubmodule F E 1 k ≤
      Submodule.span F (Set.range (traceEndPairs F E ξ I))) :
    genGabidulinEndSubmodule F E 1 k ≤
      Submodule.span F (Set.range (traceEndPairs F E ξ (shiftPairs N I))) := by
  intro f hf
  obtain ⟨a, rfl⟩ := mem_genGabidulinEndSubmodule_iff.mp hf
  let a' : Fin k → E := fun j ↦ ξ⁻¹ * a j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (hspan (mem_genGabidulinEndSubmodule_iff.mpr ⟨a', rfl⟩))
  let L : E →ₗ[F] E := LinearMap.mul F E ξ
  have hcongr := congrArg (fun g : E →ₗ[F] E ↦ L.comp g) hc
  have hleft : L.comp (genGabidulinEval F E 1 k a') = genGabidulinEval F E 1 k a := by
    ext x; simp only [L, LinearMap.comp_apply, LinearMap.mul_apply', genGabidulinEval_apply,
      Finset.mul_sum, a', ← mul_assoc, mul_inv_cancel₀ hξ, one_mul]
  have hsLen : (shiftPairs N I).length = I.length := List.length_map ..
  have hright : L.comp (∑ r : Fin I.length, c r • traceEndPairs F E ξ I r) =
      ∑ r : Fin I.length,
        c r • traceEndPairs F E ξ (shiftPairs N I) ⟨r.val, by rw [hsLen]; exact r.isLt⟩ := by
    ext x; simp only [L, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.mul_apply', Finset.mul_sum, traceEndPairs_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [traceRankOneEnd_apply, Algebra.smul_def, shiftPairs, List.getElem_map]
    rw [mul_left_comm ξ (algebraMap F E (c r)), ← mul_assoc ξ (ξ ^ (I[r.val]).1),
      ← pow_succ', pow_mod_eq hpow ((I[r.val]).1 + 1)]
  rw [hleft, hright] at hcongr; rw [← hcongr]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end PowerBridge

/-! ### 2. Generic Spanning and Counterexample Verification Bridges -/

section VerificationBridges

private lemma genGabidulinEndSubmodule_le_of_targetEnd {F E ι : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (k : ℕ) {b : ι → E} (hb : Submodule.span F (Set.range b) = ⊤)
    {S : Submodule F (E →ₗ[F] E)}
    (htarget : ∀ (r : Fin k) (l : ι),
      genGabidulinEval F E 1 k (fun j ↦ if j = r then b l else 0) ∈ S) :
    genGabidulinEndSubmodule F E 1 k ≤ S := by
  intro f hf; obtain ⟨a, rfl⟩ := mem_genGabidulinEndSubmodule_iff.mp hf
  have hsum : genGabidulinEval F E 1 k a =
      ∑ r : Fin k, genGabidulinEval F E 1 k (fun j ↦ if j = r then a r else 0) := by
    ext x; simp only [genGabidulinEval_apply, LinearMap.sum_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, Finset.sum_ite_eq Finset.univ j a]; simp
  rw [hsum]; refine S.sum_mem fun r _ ↦ ?_
  suffices hmem : ∀ y ∈ Submodule.span F (Set.range b),
      genGabidulinEval F E 1 k (fun j ↦ if j = r then y else 0) ∈ S from
    hmem (a r) (hb ▸ Submodule.mem_top)
  intro y hy; induction hy using Submodule.span_induction with
  | mem _ hy => rcases hy with ⟨l, rfl⟩; exact htarget r l
  | zero =>
    have h0 : genGabidulinEval F E 1 k (fun _ ↦ (0 : E)) = 0 := by ext x; simp
    simpa only [ite_self] using h0 ▸ S.zero_mem
  | add x y _ _ hx hy =>
    have hadd : genGabidulinEval F E 1 k (fun j ↦ if j = r then x + y else 0) =
        genGabidulinEval F E 1 k (fun j ↦ if j = r then x else 0) +
          genGabidulinEval F E 1 k (fun j ↦ if j = r then y else 0) := by
      rw [← map_add]; congr 1; ext j; by_cases hj : j = r <;> simp [hj]
    rw [hadd]; exact S.add_mem hx hy
  | smul c x _ hx =>
    have hsmul : genGabidulinEval F E 1 k (fun j ↦ if j = r then c • x else 0) =
        c • genGabidulinEval F E 1 k (fun j ↦ if j = r then x else 0) := by
      rw [← map_smul]; congr 1; ext j; by_cases hj : j = r <;> simp [hj]
    rw [hsmul]; exact S.smul_mem c hx

private lemma frobCoeffEquiv_symm_targetEnd {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {k : ℕ}
    (hk : k ≤ Module.finrank F E) (r : Fin k) (v : E) (m : Fin (Module.finrank F E)) :
    (frobCoeffEquiv F E).symm (genGabidulinEval F E 1 k (fun j ↦ if j = r then v else 0)) m =
      if m.val = r.val then v else 0 := by
  suffices h : (frobCoeffEquiv F E).symm
      (genGabidulinEval F E 1 k (fun j ↦ if j = r then v else 0)) =
      fun m : Fin (Module.finrank F E) ↦ if m.val = r.val then v else 0 from congrFun h m
  rw [LinearEquiv.symm_apply_eq, frobCoeffEquiv_apply]; ext x
  simp only [frobCoeffEval_apply, genGabidulinEval_apply, one_mul]
  let r' : Fin (Module.finrank F E) := ⟨r.val, r.isLt.trans_le hk⟩
  rw [Finset.sum_eq_single r'
    (fun m _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single r (fun j _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    zero_mul]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    Nat.mod_eq_of_lt (r.isLt.trans_le hk)]

private def allNatFuel (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 1 then f lo else true
  | fuel + 1, lo, len =>
    if len = 0 then true else if len = 1 then f lo else
      let half := len / 2
      allNatFuel f fuel lo half && allNatFuel f fuel (lo + half) (len - half)

private lemma allNatFuel_spec (f : ℕ → Bool) :
    ∀ (fuel lo len x : ℕ), len ≤ 2 ^ fuel → allNatFuel f fuel lo len = true →
      lo ≤ x → x < lo + len → f x = true
  | 0, lo, len, x, hpow, h, hlo, hhi => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hpow : len ≤ 1) with rfl | rfl
    · omega
    · have : x = lo := by omega
      subst this; simpa [allNatFuel] using h
  | fuel + 1, lo, len, x, hpow, h, hlo, hhi => by
    dsimp only [allNatFuel] at h
    split_ifs at h with h0 h1
    · subst h0; omega
    · subst h1
      have hxlo : x = lo := by omega
      rw [hxlo]; exact h
    · simp only [Bool.and_eq_true] at h
      have hpow2 : len ≤ 2 * 2 ^ fuel := calc len ≤ 2 ^ (fuel + 1) := hpow
        _ = 2 * 2 ^ fuel := by ring
      by_cases hx : x < lo + len / 2
      · exact allNatFuel_spec f fuel lo (len / 2) x (by omega) h.1 hlo hx
      · exact allNatFuel_spec f fuel (lo + len / 2) (len - len / 2) x
          (by omega) h.2 (by omega) (by omega)

private def unpackVec (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, w => (w % p) :: unpackVec p d (w / p)

private lemma unpackVec_length (p : ℕ) : ∀ d w, (unpackVec p d w).length = d
  | 0, _ => rfl
  | d + 1, w => by simp [unpackVec, unpackVec_length p d (w / p)]

private lemma unpackVec_zero (p : ℕ) : ∀ d, unpackVec p d 0 = List.replicate d 0
  | 0 => rfl
  | d + 1 => by simp [unpackVec, unpackVec_zero p d, List.replicate_succ]

private lemma unpackVec_one (p : ℕ) (hp : 1 < p) :
    ∀ d, 0 < d → unpackVec p d 1 = nvecOne d
  | 0, hd => by omega
  | d + 1, _ => by
    simp [unpackVec, nvecOne, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp, unpackVec_zero]

private def checkPowGrid (p d N B : ℕ) (mList : List ℕ) (tbl : List (List ℕ)) : Bool :=
  (tbl[0]!)[0]! == 1 &&
    allNatFuel (fun e ↦
      unpackVec p d ((tbl[(e + 1) / B]!)[(e + 1) % B]!) ==
        nvecShiftX p mList (unpackVec p d ((tbl[e / B]!)[e % B]!))) 10 0 (N - 1)

private lemma listToRoot_unpackVec_of_checkPowGrid {p d N B : ℕ} (hp : 1 < p) (hd : 0 < d)
    (hN : 0 < N) (hNlt : N - 1 ≤ 2 ^ 10) {f : (ZMod p)[X]} {mList : List ℕ}
    (hm : mList.length = d) (hroot : AdjoinRoot.root f ^ d = listToRoot f mList)
    (tbl : List (List ℕ)) (hcheck : checkPowGrid p d N B mList tbl = true) :
    ∀ e < N, listToRoot f (unpackVec p d ((tbl[e / B]!)[e % B]!)) = AdjoinRoot.root f ^ e := by
  simp only [checkPowGrid, Bool.and_eq_true, beq_iff_eq] at hcheck
  intro e he
  induction e with
  | zero =>
    simp only [Nat.zero_div, Nat.zero_mod, hcheck.1, unpackVec_one p hp d hd,
      listToRoot_one f hd, pow_zero]
  | succ e ih =>
    have hstep := allNatFuel_spec _ 10 0 (N - 1) e hNlt hcheck.2 (Nat.zero_le _) (by omega)
    simp only [beq_iff_eq] at hstep
    rw [hstep, listToRoot_shiftX hd hm (unpackVec_length p d _) hroot,
      ih (Nat.lt_of_succ_lt he), pow_succ']

private def checkSpanAllZMod (p d N q k : ℕ) (I : List (ℕ × ℕ)) (coeffs : List (List ℕ))
    (powVec : ℕ → List ℕ) : Bool :=
  coeffs.length == k * d && coeffs.all (·.length == I.length) &&
    (List.range d).all fun m ↦
      let vs := I.map fun ij ↦ powVec ((ij.1 + ij.2 * q ^ m) % N)
      (List.range k).all fun r ↦ (List.range d).all fun l ↦
        nvecLinComb p d (coeffs[r * d + l]!) vs == (if m == r then powVec l else nvecZero d)

private lemma span_of_checkSpanZMod {p d N k : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    [Fact (Irreducible f)] (hf : f.Monic) (hdeg : f.natDegree = d) (hd : 2 ≤ d)
    (hN : d ≤ N) (hpow : AdjoinRoot.root f ^ N = 1) (hk : k ≤ d) (I : List (ℕ × ℕ))
    (coeffs : List (List ℕ)) (powVec : ℕ → List ℕ)
    (hpowLen : ∀ e < N, (powVec e).length = d)
    (hpowSpec : ∀ e < N, listToRoot f (powVec e) = AdjoinRoot.root f ^ e)
    (hcheck : checkSpanAllZMod p d N p k I coeffs powVec = true) :
    genGabidulinEndSubmodule (ZMod p) (AdjoinRoot f) 1 k ≤
      Submodule.span (ZMod p) (Set.range (traceEndPairs (ZMod p) (AdjoinRoot f)
        (AdjoinRoot.root f) I)) := by
  have hN0 : 0 < N := by omega
  have hdim : Module.finrank (ZMod p) (AdjoinRoot f) = d := by
    rw [finrank_adjoinRoot_eq_natDegree hf, hdeg]
  have : Module.Finite (ZMod p) (AdjoinRoot f) := hf.finite_adjoinRoot
  refine genGabidulinEndSubmodule_le_of_targetEnd k
    (span_pow_adjoinRoot_eq_top hf hdeg) fun r l ↦ ?_
  simp only [checkSpanAllZMod, Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨hcoeffsLen, hcsAllLen⟩, hmAll⟩ := hcheck
  have hrl_lt : r.val * d + l.val < coeffs.length := by
    rw [hcoeffsLen]; calc r.val * d + l.val < r.val * d + d := Nat.add_lt_add_left l.isLt _
      _ = (r.val + 1) * d := by ring
      _ ≤ k * d := Nat.mul_le_mul_right d r.isLt
  have hcsLen : (coeffs[r.val * d + l.val]!).length = I.length := by
    rw [getElem!_pos coeffs _ hrl_lt]
    simpa using List.all_eq_true.mp hcsAllLen _ (List.getElem_mem hrl_lt)
  let cs := coeffs[r.val * d + l.val]!
  have hsum : ∑ s : Fin I.length, (cs[s.val]! : ZMod p) •
        traceEndPairs (ZMod p) (AdjoinRoot f) (AdjoinRoot.root f) I s =
      genGabidulinEval (ZMod p) (AdjoinRoot f) 1 k
        (fun j ↦ if j = r then AdjoinRoot.root f ^ l.val else 0) := by
    apply (frobCoeffEquiv (ZMod p) (AdjoinRoot f)).symm.injective; ext m
    have hm_lt : m.val < d := hdim ▸ m.isLt
    have hl_chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hmAll m.val
      (List.mem_range.mpr hm_lt)) r.val (List.mem_range.mpr r.isLt)) l.val
      (List.mem_range.mpr l.isLt)
    simp only [beq_iff_eq] at hl_chk
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, traceEndPairs_apply,
      frobCoeffEquiv_symm_traceRankOneEnd_pow hpow, ZMod.card]
    simp only [Algebra.smul_def, AdjoinRoot.algebraMap_eq]
    rw [frobCoeffEquiv_symm_targetEnd (hdim ▸ hk)]
    let vs := I.map fun ij ↦ powVec ((ij.1 + ij.2 * p ^ m.val) % N)
    have hvsLen : vs.length = I.length := by simp [vs]
    have hvsMem : ∀ v ∈ vs, v.length = d := by
      intro v hv; simp only [vs, List.mem_map] at hv
      rcases hv with ⟨_, _, rfl⟩; exact hpowLen _ (Nat.mod_lt _ hN0)
    have hlin := listToRoot_linComb (p := p) (d := d) f cs vs (hcsLen.trans hvsLen.symm) hvsMem
    rw [hl_chk] at hlin
    have hcast : ∑ s : Fin I.length, AdjoinRoot.of f (cs[s.val]! : ZMod p) *
          AdjoinRoot.root f ^ ((I[s.val].1 + I[s.val].2 * p ^ m.val) % N) =
        ∑ s : Fin cs.length, AdjoinRoot.of f (cs[s.val] : ZMod p) * listToRoot f (vs[s.val]!) := by
      have hrhs : ∑ s : Fin cs.length, AdjoinRoot.of f (cs[s.val] : ZMod p) *
            listToRoot f (vs[s.val]!) =
          ∑ s : Fin cs.length, AdjoinRoot.of f (cs[s.val]! : ZMod p) *
            listToRoot f (vs[s.val]!) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [getElem!_pos cs s.val s.isLt]
      rw [hrhs, ← Equiv.sum_comp (finCongr hcsLen.symm)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show (finCongr hcsLen.symm s).val = s.val from rfl,
        getElem!_pos vs s.val (by simp [vs, s.isLt])]
      dsimp only [vs]; rw [List.getElem_map, hpowSpec _ (Nat.mod_lt _ hN0)]
    rw [hcast, ← hlin]
    by_cases hmr : m.val = r.val
    · simp only [hmr, ↓reduceIte, hpowSpec l.val (lt_of_lt_of_le l.isLt hN)]
    · simp only [hmr, ↓reduceIte, listToRoot_zero]
  rw [← hsum]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

private lemma sum_fin_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (g : Fin (2 * n) → M) :
    ∑ u : Fin (2 * n), g u =
      ∑ s : Fin n, (g ⟨2 * s.val, by omega⟩ + g ⟨2 * s.val + 1, by omega⟩) := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun u ↦ (⟨u.val / 2, by omega⟩, ⟨u.val % 2, by omega⟩)
      left_inv := fun ⟨s, t⟩ ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      right_inv := fun u ↦ Fin.ext (by dsimp; omega) }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; simp [Fin.sum_univ_two, e]

private lemma flatMap_two_length {α β : Type*} (f : α → β × β) (I : List α) :
    (I.flatMap fun a ↦ [(f a).1, (f a).2]).length = 2 * I.length := by
  induction I with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]; omega

private lemma flatMap_two_getElem! {α β : Type*} [Inhabited α] [Inhabited β] (f : α → β × β) :
    ∀ (I : List α) (s : ℕ), s < I.length →
      (I.flatMap fun a ↦ [(f a).1, (f a).2])[2 * s]! = (f I[s]!).1 ∧
        (I.flatMap fun a ↦ [(f a).1, (f a).2])[2 * s + 1]! = (f I[s]!).2
  | [], _, hs => by simp at hs
  | x :: xs, 0, _ => by simp [List.flatMap_cons]
  | x :: xs, s + 1, hs => by
    have ih := flatMap_two_getElem! f xs s (by simpa using hs)
    simpa only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (s + 1) = (2 * s + 1) + 1 by omega,
      show 2 * (s + 1) + 1 = (2 * s + 1 + 1) + 1 by omega, List.getElem!_cons_succ] using ih

private def checkSpanAllF4 (k : ℕ) (I : List (ℕ × ℕ)) (coeffs : List (List ℕ))
    (powVec : ℕ → List ℕ) : Bool :=
  coeffs.length == k * 4 && coeffs.all (·.length == 2 * I.length) &&
    (List.range 4).all fun m ↦
      let vs := I.flatMap fun ij ↦
        [powVec ((ij.1 + ij.2 * 4 ^ m) % 255), powVec ((ij.1 + 85 + ij.2 * 4 ^ m) % 255)]
      (List.range k).all fun r ↦ (List.range 4).all fun l ↦
        nvecLinComb 2 8 (coeffs[r * 4 + l]!) vs == (if m == r then powVec l else nvecZero 8)

private lemma span_of_checkSpanF4 {k : ℕ} (hk : k ≤ 4) (I : List (ℕ × ℕ))
    (coeffs : List (List ℕ)) (powVec : ℕ → List ℕ)
    (hpowLen : ∀ e < 255, (powVec e).length = 8)
    (hpowSpec : ∀ e < 255, listToRoot polyF2_8 (powVec e) = xi4_4 ^ e)
    (hcheck : checkSpanAllF4 k I coeffs powVec = true) :
    genGabidulinEndSubmodule F4 E4_4 1 k ≤
      Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 xi4_4 I)) := by
  refine genGabidulinEndSubmodule_le_of_targetEnd k span_pow_xi4_4 fun r l ↦ ?_
  simp only [checkSpanAllF4, Bool.and_eq_true, beq_iff_eq] at hcheck
  obtain ⟨⟨hcoeffsLen, hcsAllLen⟩, hmAll⟩ := hcheck
  have hrl_lt : r.val * 4 + l.val < coeffs.length := by
    rw [hcoeffsLen]; have := r.isLt; have := l.isLt; omega
  have hcsLen : (coeffs[r.val * 4 + l.val]!).length = 2 * I.length := by
    rw [getElem!_pos coeffs _ hrl_lt]
    simpa using List.all_eq_true.mp hcsAllLen _ (List.getElem_mem hrl_lt)
  let cs := coeffs[r.val * 4 + l.val]!
  let cF4 : Fin I.length → F4 := fun s ↦
    algebraMap (ZMod 2) F4 (cs[2 * s.val]! : ZMod 2) +
      algebraMap (ZMod 2) F4 (cs[2 * s.val + 1]! : ZMod 2) * omegaF4
  have hsum : ∑ s : Fin I.length, cF4 s • traceEndPairs F4 E4_4 xi4_4 I s =
      genGabidulinEval F4 E4_4 1 k (fun j ↦ if j = r then xi4_4 ^ l.val else 0) := by
    apply (frobCoeffEquiv F4 E4_4).symm.injective; ext m
    have hm_lt : m.val < 4 := finrank_E4_4 ▸ m.isLt
    have hl_chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hmAll m.val
      (List.mem_range.mpr hm_lt)) r.val (List.mem_range.mpr r.isLt)) l.val
      (List.mem_range.mpr l.isLt)
    simp only [beq_iff_eq] at hl_chk
    rw [map_sum, Finset.sum_apply, frobCoeffEquiv_symm_targetEnd (finrank_E4_4 ▸ hk)]
    let gPair : ℕ × ℕ → List ℕ × List ℕ := fun ij ↦
      (powVec ((ij.1 + ij.2 * 4 ^ m.val) % 255), powVec ((ij.1 + 85 + ij.2 * 4 ^ m.val) % 255))
    let vs := I.flatMap fun ij ↦ [(gPair ij).1, (gPair ij).2]
    have hvsMem : ∀ v ∈ vs, v.length = 8 := by
      intro v hv; simp only [vs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hv
      rcases hv with ⟨ij, _, hv | hv⟩ <;> rw [hv] <;> exact hpowLen _ (Nat.mod_lt _ (by omega))
    have hlin := listToRoot_linComb (p := 2) (d := 8) polyF2_8 cs vs
      (hcsLen.trans (flatMap_two_length gPair I).symm) hvsMem
    rw [hl_chk] at hlin
    have hlhs : ∑ s : Fin I.length,
          (frobCoeffEquiv F4 E4_4).symm (cF4 s • traceEndPairs F4 E4_4 xi4_4 I s) m =
        ∑ u : Fin cs.length,
          AdjoinRoot.of polyF2_8 (cs[u.val] : ZMod 2) * listToRoot polyF2_8 (vs[u.val]!) := by
      have hrhs : ∑ u : Fin cs.length,
          AdjoinRoot.of polyF2_8 (cs[u.val] : ZMod 2) * listToRoot polyF2_8 (vs[u.val]!) =
        ∑ u : Fin cs.length,
          AdjoinRoot.of polyF2_8 (cs[u.val]! : ZMod 2) * listToRoot polyF2_8 (vs[u.val]!) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [getElem!_pos cs u.val u.isLt]
      rw [hrhs, ← Equiv.sum_comp (finCongr hcsLen.symm), sum_fin_two_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [show (finCongr hcsLen.symm ⟨2 * s.val, by omega⟩).val = 2 * s.val from rfl,
        show (finCongr hcsLen.symm ⟨2 * s.val + 1, by omega⟩).val = 2 * s.val + 1 from rfl]
      have hexp := flatMap_two_getElem! gPair I s.val s.isLt
      have hvs0 : listToRoot polyF2_8 (vs[2 * s.val]!) =
          xi4_4 ^ (((I[s.val]).1 + (I[s.val]).2 * 4 ^ m.val) % 255) := by
        rw [hexp.1, getElem!_pos I s.val s.isLt]; exact hpowSpec _ (Nat.mod_lt _ (by omega))
      have hvs1 : listToRoot polyF2_8 (vs[2 * s.val + 1]!) =
          xi4_4 ^ 85 * xi4_4 ^ (((I[s.val]).1 + (I[s.val]).2 * 4 ^ m.val) % 255) := by
        rw [hexp.2, getElem!_pos I s.val s.isLt]; dsimp only [gPair]
        rw [hpowSpec _ (Nat.mod_lt _ (by omega)),
          ← pow_mod_eq finiteField_pow_card_sub_one_xi4_4 (I[s.val].1 + I[s.val].2 * 4 ^ m.val),
          ← pow_mod_eq finiteField_pow_card_sub_one_xi4_4 (I[s.val].1 + 85 + _),
          show I[s.val].1 + 85 + I[s.val].2 * 4 ^ m.val =
            85 + (I[s.val].1 + I[s.val].2 * 4 ^ m.val) by omega, pow_add]
      rw [hvs0, hvs1]
      simp only [cF4, map_smul, Pi.smul_apply, traceEndPairs_apply,
        frobCoeffEquiv_symm_traceRankOneEnd_pow finiteField_pow_card_sub_one_xi4_4, card_F4]
      simp only [Algebra.smul_def, map_add, map_mul, algebraMap_omegaF4]
      simp only [← IsScalarTower.algebraMap_apply (ZMod 2) F4 E4_4]
      simp only [AdjoinRoot.algebraMap_eq]
      ring
    rw [hlhs, ← hlin]
    by_cases hmr : m.val = r.val
    · simp only [hmr, ↓reduceIte, hpowSpec l.val (by have := l.isLt; omega)]
    · simp only [hmr, ↓reduceIte, listToRoot_zero]
  rw [← hsum]
  exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

private def matDotZero (p : ℕ) (ds vs : List (List ℕ)) : Bool :=
  (List.zipWith (fun u w ↦ (List.zipWith (fun x y : ℕ ↦ x * y) u w).sum) ds vs).sum % p == 0

private lemma sum_zipWith_mul_cast {p : ℕ} :
    ∀ (d : ℕ) (u v : List ℕ), u.length = d → v.length = d →
      (((List.zipWith (fun x y : ℕ ↦ x * y) u v).sum : ℕ) : ZMod p) =
        ∑ j : Fin d, (u[j.val]! : ZMod p) * (v[j.val]! : ZMod p)
  | 0, [], [], _, _ => by simp
  | d + 1, a :: as, b :: bs, hu, hv => by
    have ih := sum_zipWith_mul_cast (p := p) d as bs (by simpa using hu) (by simpa using hv)
    rw [List.zipWith_cons_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih, Fin.sum_univ_succ]
    simp
  | 0, _ :: _, _, hu, _ | _ + 1, [], _, hu, _ => by simp at hu
  | 0, _, _ :: _, _, hv | _ + 1, _, [], _, hv => by simp at hv

private lemma matDot_cast {p d : ℕ} :
    ∀ (n : ℕ) (ds vs : List (List ℕ)), ds.length = n → vs.length = n →
      (∀ u ∈ ds, u.length = d) → (∀ w ∈ vs, w.length = d) →
      (((List.zipWith (fun u w ↦ (List.zipWith (fun x y : ℕ ↦ x * y) u w).sum) ds vs).sum :
          ℕ) : ZMod p) =
        ∑ m : Fin n, ∑ j : Fin d,
          ((ds[m.val]!)[j.val]! : ZMod p) * ((vs[m.val]!)[j.val]! : ZMod p)
  | 0, [], [], _, _, _, _ => by simp
  | n + 1, u :: ds, w :: vs, hds, hvs, hdu, hdw => by
    have h1 := sum_zipWith_mul_cast (p := p) d u w
      (hdu u (List.mem_cons_self ..)) (hdw w (List.mem_cons_self ..))
    have ih := matDot_cast (p := p) n ds vs (by simpa using hds) (by simpa using hvs)
      (fun x hx ↦ hdu x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hdw x (List.mem_cons_of_mem _ hx))
    rw [List.zipWith_cons_cons, List.sum_cons, Nat.cast_add, h1, ih, Fin.sum_univ_succ]; simp
  | 0, _ :: _, _, hds, _, _, _ | _ + 1, [], _, hds, _, _, _ => by simp at hds
  | 0, _, _ :: _, _, hvs, _, _ | _ + 1, _, [], _, hvs, _, _ => by simp at hvs

private noncomputable def dualEval {p d : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    [Fact (Irreducible f)] (hf : f.Monic) (hdeg : f.natDegree = d) (n : ℕ)
    (ds : List (List ℕ)) : (Fin n → AdjoinRoot f) →ₗ[ZMod p] ZMod p :=
  let bPow := (AdjoinRoot.powerBasis' hf).basis
  let hdim : (AdjoinRoot.powerBasis' hf).dim = d := (AdjoinRoot.powerBasis'_dim hf).trans hdeg
  { toFun := fun c ↦ ∑ m : Fin n, ∑ j : Fin d,
      ((ds[m.val]!)[j.val]! : ZMod p) * bPow.coord (j.cast hdim.symm) (c m)
    map_add' := fun _ _ ↦ by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    map_smul' := fun r c ↦ by
      simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring }

private lemma dualEval_listToRoot {p d n : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    [Fact (Irreducible f)] (hf : f.Monic) (hdeg : f.natDegree = d) {ds vs : List (List ℕ)}
    (hds : ds.length = n) (hvs : vs.length = n)
    (hdu : ∀ u ∈ ds, u.length = d) (hdw : ∀ w ∈ vs, w.length = d)
    {c : Fin n → AdjoinRoot f} (hc : ∀ m : Fin n, c m = listToRoot f (vs[m.val]!)) :
    dualEval hf hdeg n ds c =
      (((List.zipWith (fun u w ↦ (List.zipWith (fun x y : ℕ ↦ x * y) u w).sum) ds vs).sum :
          ℕ) : ZMod p) := by
  let bPow := (AdjoinRoot.powerBasis' hf).basis
  let hdim : (AdjoinRoot.powerBasis' hf).dim = d := (AdjoinRoot.powerBasis'_dim hf).trans hdeg
  have hmul : ∀ (c : ℕ) (k : Fin d), AdjoinRoot.of f (c : ZMod p) * AdjoinRoot.root f ^ k.val =
      (c : ZMod p) • bPow (k.cast hdim.symm) := fun c k ↦ by
    simp [bPow, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Algebra.smul_def,
      AdjoinRoot.algebraMap_eq]
  have hcoord : ∀ (w : List ℕ), w.length = d → ∀ j : Fin d,
      bPow.coord (j.cast hdim.symm) (listToRoot f w) = (w[j.val]! : ZMod p) := by
    intro w hw j; rw [listToRoot_eq_sum f w hw, map_sum, Finset.sum_eq_single j]
    · rw [hmul, map_smul, bPow.coord_apply, bPow.repr_self, Finsupp.single_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul, mul_one]
    · intro i _ hne
      rw [hmul, map_smul, bPow.coord_apply, bPow.repr_self, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simpa [Fin.ext_iff] using h)) hne,
        smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  rw [matDot_cast n ds vs hds hvs hdu hdw]; dsimp only [dualEval, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hwm : vs[m.val]!.length = d := by
    rw [getElem!_pos vs m.val (hvs ▸ m.isLt)]
    exact hdw vs[m.val] (List.getElem_mem (hvs ▸ m.isLt))
  rw [hc m, hcoord _ hwm j]

private lemma dualEval_target {p d n : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    [Fact (Irreducible f)] (hf : f.Monic) (hdeg : f.natDegree = d) (ds : List (List ℕ))
    (r₀ : Fin n) (l₀ : Fin d) {c : Fin n → AdjoinRoot f}
    (hc : ∀ m : Fin n, c m = if m.val = r₀.val then AdjoinRoot.root f ^ l₀.val else 0) :
    dualEval hf hdeg n ds c = ((ds[r₀.val]!)[l₀.val]! : ZMod p) := by
  let bPow := (AdjoinRoot.powerBasis' hf).basis
  let hdim : (AdjoinRoot.powerBasis' hf).dim = d := (AdjoinRoot.powerBasis'_dim hf).trans hdeg
  have hbPow : AdjoinRoot.root f ^ l₀.val = bPow (l₀.cast hdim.symm) := by
    simp [bPow, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  dsimp only [dualEval, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single r₀ (fun m _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [hc m, ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hne, map_zero, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ r₀) h)]
  rw [Finset.sum_eq_single l₀ (fun j _ hne ↦ by
    rw [hc r₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hbPow, bPow.coord_apply, bPow.repr_self,
      Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simpa [Fin.ext_iff] using h.symm)) hne,
      mul_zero]) (fun h ↦ absurd (Finset.mem_univ l₀) h)]
  rw [hc r₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hbPow, bPow.coord_apply, bPow.repr_self,
    Finsupp.single_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]

private noncomputable def conjEnd {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σF : F ≃+* F) (σE : E ≃+* E)
    (hcomm : ∀ c : F, σE (algebraMap F E c) = algebraMap F E (σF c))
    (f : E →ₗ[F] E) : E →ₗ[F] E where
  toFun x := σE (f (σE.symm x))
  map_add' x y := by simp [map_add]
  map_smul' c x := by
    have hsymm : σE.symm (algebraMap F E c) = algebraMap F E (σF.symm c) := by
      apply σE.injective; rw [σE.apply_symm_apply, hcomm, σF.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hsymm]
    rw [← Algebra.smul_def, f.map_smul, Algebra.smul_def, map_mul, hcomm, σF.apply_symm_apply,
      RingHom.id_apply, ← Algebra.smul_def]

private lemma conjEnd_smul {F E : Type*} [Field F] [Field E] [Algebra F E]
    (σF : F ≃+* F) (σE : E ≃+* E)
    (hcomm : ∀ c : F, σE (algebraMap F E c) = algebraMap F E (σF c))
    (c : F) (f : E →ₗ[F] E) :
    conjEnd σF σE hcomm (c • f) = σF c • conjEnd σF σE hcomm f := by
  ext x; simp [conjEnd, Algebra.smul_def, hcomm]

private lemma conjEnd_traceRankOneEnd {F E : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (σF : F ≃+* F) (σE : E ≃+* E)
    (hcomm : ∀ c : F, σE (algebraMap F E c) = algebraMap F E (σF c)) (α β : E) :
    conjEnd σF σE hcomm (traceRankOneEnd F E α β) = traceRankOneEnd F E (σE α) (σE β) := by
  have : Finite E := Module.finite_of_finite F
  ext x; simp only [conjEnd, LinearMap.coe_mk, AddHom.coe_mk, traceRankOneEnd_apply,
    FiniteField.algebraMap_trace_eq_sum_pow F E, map_mul, map_sum, map_pow, σE.apply_symm_apply]

private lemma not_span_traceEndPairs_of_conj {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (σF : F ≃+* F) (σE : E ≃+* E)
    (hcomm : ∀ c : F, σE (algebraMap F E c) = algebraMap F E (σF c))
    {s k : ℕ} {η : E} {I : List (ℕ × ℕ)}
    (hnot : ¬ (genGabidulinEndSubmodule F E s k ≤
      Submodule.span F (Set.range (traceEndPairs F E η I)))) :
    ¬ (genGabidulinEndSubmodule F E s k ≤
      Submodule.span F (Set.range (traceEndPairs F E (σE η) I))) := by
  intro hspan; apply hnot; intro f hf
  obtain ⟨a, rfl⟩ := mem_genGabidulinEndSubmodule_iff.mp hf
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
    (hspan (mem_genGabidulinEndSubmodule_iff.mpr ⟨fun j ↦ σE (a j), rfl⟩))
  have hcomm_symm : ∀ r : F, σE.symm (algebraMap F E r) = algebraMap F E (σF.symm r) := fun r ↦ by
    apply σE.injective; rw [σE.apply_symm_apply, hcomm, σF.apply_symm_apply]
  let Ψ : (E →ₗ[F] E) →+ (E →ₗ[F] E) :=
    { toFun := conjEnd σF.symm σE.symm hcomm_symm
      map_zero' := by ext x; simp [conjEnd]
      map_add' := fun _ _ ↦ by ext x; simp [conjEnd] }
  have hcongr := congrArg Ψ hc
  have hsum : Ψ (∑ r : Fin I.length, c r • traceEndPairs F E (σE η) I r) =
      ∑ r : Fin I.length, σF.symm (c r) • traceEndPairs F E η I r := by
    rw [map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    change conjEnd σF.symm σE.symm hcomm_symm (c r • traceEndPairs F E (σE η) I r) = _
    rw [conjEnd_smul, traceEndPairs_apply, conjEnd_traceRankOneEnd]
    simp [← map_pow]
  have hrhs : Ψ (genGabidulinEval F E s k (fun j ↦ σE (a j))) = genGabidulinEval F E s k a := by
    ext x; simp [Ψ, conjEnd, genGabidulinEval_apply, map_sum, map_mul, map_pow]
  rw [hsum, hrhs] at hcongr; rw [← hcongr]
  exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

private lemma not_span_traceEndPairs_of_conj_iter {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (σF : F ≃+* F) (σE : E ≃+* E)
    (hcomm : ∀ c : F, σE (algebraMap F E c) = algebraMap F E (σF c))
    {s k : ℕ} {η : E} {I : List (ℕ × ℕ)}
    (hnot : ¬ (genGabidulinEndSubmodule F E s k ≤
      Submodule.span F (Set.range (traceEndPairs F E η I)))) :
    ∀ t : ℕ, ¬ (genGabidulinEndSubmodule F E s k ≤
      Submodule.span F (Set.range (traceEndPairs F E (σE^[t] η) I)))
  | 0 => hnot
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact not_span_traceEndPairs_of_conj σF σE hcomm
      (not_span_traceEndPairs_of_conj_iter σF σE hcomm hnot t)

private noncomputable def frobRingEquiv (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Finite E]
    [Algebra (ZMod p) E] : E ≃+* E :=
  RingEquiv.ofBijective (FiniteField.frobeniusAlgHom (ZMod p) E).toRingHom
    (Finite.injective_iff_bijective.mp
      (FiniteField.frobeniusAlgHom (ZMod p) E).toRingHom.injective)

private lemma frobRingEquiv_iter {p : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod p) E] (x : E) : ∀ t : ℕ, (frobRingEquiv p E)^[t] x = x ^ (p ^ t)
  | 0 => by simp
  | t + 1 => by
    have h1 : frobRingEquiv p E (x ^ (p ^ t)) = (x ^ (p ^ t)) ^ p := by
      change FiniteField.frobeniusAlgHom (ZMod p) E (x ^ (p ^ t)) = (x ^ (p ^ t)) ^ p
      rw [FiniteField.frobeniusAlgHom_apply, ZMod.card]
    rw [Function.iterate_succ_apply', frobRingEquiv_iter x t, h1, ← pow_mul, ← pow_succ]

private lemma exists_pow_of_primitive {E : Type*} [Field E] [Fintype E] {ξ : E} {N : ℕ}
    (hcard : Fintype.card E = N + 1) (hξ : ξ ≠ 0) (hord : orderOf ξ = N) (η : Eˣ)
    (hη : orderOf η = N) :
    ∃ e : Fin N, Nat.Coprime e.val N ∧ (η : E) = ξ ^ e.val := by
  classical
  let ξ₀ : Eˣ := Units.mk0 ξ hξ
  have hord₀ : orderOf ξ₀ = N := by rwa [← orderOf_units, Units.val_mk0]
  have hinj : Function.Injective (fun k : Fin N ↦ ξ₀ ^ k.val) := fun a b hab ↦ by
    have hmod := pow_inj_mod.mp hab
    rw [hord₀, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod; exact Fin.ext hmod
  obtain ⟨e, he⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_units, hcard, Nat.add_sub_cancel]⟩).2 η
  have hgcd : N.gcd e.val = 1 := by
    have hord_e : N = N / N.gcd e.val := by
      have h := orderOf_pow (n := e.val) ξ₀; dsimp only at he; rwa [he, hη, hord₀] at h
    have hpos : 0 < N := by have : 1 < Fintype.card E := Fintype.one_lt_card; omega
    have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left N e.val)
    conv_lhs at hmul => rw [← hord_e, mul_comm]
    exact (Nat.mul_right_cancel hpos (by simpa [mul_one, mul_comm] using hmul.symm)).symm
  refine ⟨e, Nat.coprime_iff_gcd_eq_one.mpr (by rw [Nat.gcd_comm]; exact hgcd), ?_⟩
  dsimp only at he; rw [← he, Units.val_pow_eq_pow_val, Units.val_mk0]

private def checkOrbitCover (p N T : ℕ) (orbits : List (ℕ × ℕ × ℕ × List (List ℕ))) : Bool :=
  allNatFuel (fun e ↦
    Nat.gcd e N != 1 || orbits.any fun row ↦ (List.range T).any fun t ↦ e == (row.1 * p ^ t) % N)
    10 0 N

private lemma orbit_rep_of_cover {E : Type*} [Field E] [Fintype E] {ξ : E} {p N T : ℕ}
    (hcard : Fintype.card E = N + 1) (hξ : ξ ≠ 0) (hord : orderOf ξ = N) (hNlt : N < 2 ^ 10)
    (orbits : List (ℕ × ℕ × ℕ × List (List ℕ))) (hcov : checkOrbitCover p N T orbits = true)
    (η : Eˣ) (hη : orderOf η = N) :
    ∃ row ∈ orbits, ∃ t : ℕ, (η : E) = ξ ^ (row.1 * p ^ t % N) := by
  obtain ⟨e, hcop, hηeq⟩ := exists_pow_of_primitive hcard hξ hord η hη
  have hcov_e := allNatFuel_spec _ 10 0 N e hNlt.le hcov (Nat.zero_le _) (by simp)
  simp only [Bool.or_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq] at hcov_e
  rcases hcov_e with hgcd_ne | ⟨row, hrow_mem, t, _, he_eq⟩
  · exact absurd hcop.gcd_eq_one hgcd_ne
  · exact ⟨row, hrow_mem, t, by rw [hηeq, he_eq]⟩

private lemma orbit_dual_zero {p d N n : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    [Fact (Irreducible f)] (hf : f.Monic) (hdeg : f.natDegree = d) (hN0 : 0 < N)
    {ds : List (List ℕ)} (hdsLen : ds.length = n) (hdsMem : ∀ u ∈ ds, u.length = d)
    (powVec : ℕ → List ℕ) (hpowLen : ∀ e < N, (powVec e).length = d)
    (hpowSpec : ∀ e < N, listToRoot f (powVec e) = AdjoinRoot.root f ^ e) (expFn : ℕ → ℕ)
    (hmat : matDotZero p ds ((List.range n).map fun m ↦ powVec (expFn m % N)) = true)
    (c : Fin n → AdjoinRoot f) (hc : ∀ m : Fin n, c m = AdjoinRoot.root f ^ (expFn m.val % N)) :
    dualEval hf hdeg n ds c = 0 := by
  let vs := (List.range n).map fun m ↦ powVec (expFn m % N)
  have hvsLen : vs.length = n := by simp [vs]
  have hvsMem : ∀ w ∈ vs, w.length = d := by
    intro w hw; simp only [vs, List.mem_map] at hw; rcases hw with ⟨_, _, rfl⟩
    exact hpowLen _ (Nat.mod_lt _ hN0)
  have hdot := dualEval_listToRoot hf hdeg hdsLen hvsLen hdsMem hvsMem (c := c) fun m ↦ by
    rw [hc m, getElem!_pos vs m.val (by simp [vs, m.isLt])]
    dsimp only [vs]; rw [List.getElem_map, List.getElem_range, hpowSpec _ (Nat.mod_lt _ hN0)]
  rw [hdot, ← ZMod.natCast_mod]; simp only [matDotZero, beq_iff_eq] at hmat
  rw [hmat, Nat.cast_zero]

private def checkOneOrbitZMod (p d N k : ℕ) (I : List (ℕ × ℕ)) (powVec : ℕ → List ℕ)
    (row : ℕ × ℕ × ℕ × List (List ℕ)) : Bool :=
  let r0 := row.2.1; let l0 := row.2.2.1; let ds := row.2.2.2
  r0 < k && l0 < d && ds.length == d && ds.all (·.length == d) && (ds[r0]!)[l0]! % p != 0 &&
    I.all fun ij ↦
      matDotZero p ds ((List.range d).map fun m ↦
        powVec ((row.1 * ij.1 + row.1 * ij.2 * p ^ m) % N))

private lemma not_span_of_checkOrbitsZMod {p d N k T : ℕ} [hp : Fact p.Prime] {f : (ZMod p)[X]}
    [Fact (Irreducible f)] (hf : f.Monic) (hdeg : f.natDegree = d) (hd : 2 ≤ d)
    (hcard : Fintype.card (ZMod p) ^ d = N + 1) (hNlt : N < 2 ^ 10)
    (hpow : AdjoinRoot.root f ^ N = 1) (hord : orderOf (AdjoinRoot.root f) = N)
    (hne : AdjoinRoot.root f ≠ 0) (hk : k ≤ d) (I : List (ℕ × ℕ)) (powVec : ℕ → List ℕ)
    (hpowLen : ∀ e < N, (powVec e).length = d)
    (hpowSpec : ∀ e < N, listToRoot f (powVec e) = AdjoinRoot.root f ^ e)
    (orbits : List (ℕ × ℕ × ℕ × List (List ℕ))) (hcov : checkOrbitCover p N T orbits = true)
    (horb : orbits.all (checkOneOrbitZMod p d N k I powVec) = true) :
    ∀ η : (AdjoinRoot f)ˣ, orderOf η = N →
      ¬ (genGabidulinEndSubmodule (ZMod p) (AdjoinRoot f) 1 k ≤
        Submodule.span (ZMod p) (Set.range (traceEndPairs (ZMod p) (AdjoinRoot f)
          (η : AdjoinRoot f) I))) := by
  have hN0 : 0 < N := by
    have : 4 ≤ Fintype.card (ZMod p) ^ d := by
      rw [ZMod.card]; exact le_trans (by decide)
        ((Nat.pow_le_pow_right (by omega) hd).trans (Nat.pow_le_pow_left hp.out.two_le d))
    omega
  have hdim : Module.finrank (ZMod p) (AdjoinRoot f) = d := by
    rw [finrank_adjoinRoot_eq_natDegree hf, hdeg]
  have : Module.Finite (ZMod p) (AdjoinRoot f) := hf.finite_adjoinRoot
  have : Fintype (AdjoinRoot f) :=
    let _ : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod p); Fintype.ofFinite _
  have hcardE : Fintype.card (AdjoinRoot f) = N + 1 := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), hdim, hcard]
  intro η hη
  obtain ⟨row, hrow_mem, t, he_eq⟩ := orbit_rep_of_cover hcardE hne hord hNlt orbits hcov η hη
  have hrow_chk := List.all_eq_true.mp horb row hrow_mem
  simp only [checkOneOrbitZMod, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne] at hrow_chk
  rcases hrow_chk with ⟨⟨⟨⟨⟨hr0, hl0⟩, hdsLen⟩, hdsRowLen⟩, htarget_nz⟩, hI_chk⟩
  have hnot_rep : ¬ (genGabidulinEndSubmodule (ZMod p) (AdjoinRoot f) 1 k ≤
      Submodule.span (ZMod p) (Set.range (traceEndPairs (ZMod p) (AdjoinRoot f)
        (AdjoinRoot.root f ^ row.1) I))) := by
    intro hspan
    let ds := row.2.2.2
    let φ : (AdjoinRoot f →ₗ[ZMod p] AdjoinRoot f) →ₗ[ZMod p] ZMod p :=
      (dualEval hf hdeg (Module.finrank (ZMod p) (AdjoinRoot f)) ds).comp
        (frobCoeffEquiv (ZMod p) (AdjoinRoot f)).symm.toLinearMap
    have hgens_zero : ∀ s : Fin I.length,
        φ (traceEndPairs (ZMod p) (AdjoinRoot f) (AdjoinRoot.root f ^ row.1) I s) = 0 := by
      intro s; have hs_chk := List.all_eq_true.mp hI_chk I[s.val] (List.getElem_mem s.isLt)
      exact orbit_dual_zero hf hdeg hN0 (hdsLen.trans hdim.symm)
        (fun u hu ↦ by simpa using List.all_eq_true.mp hdsRowLen u hu) powVec hpowLen hpowSpec
        (fun m ↦ row.1 * I[s.val].1 + row.1 * I[s.val].2 * p ^ m)
        (by rw [hdim]; exact hs_chk)
        ((frobCoeffEquiv (ZMod p) (AdjoinRoot f)).symm
          (traceEndPairs (ZMod p) (AdjoinRoot f) (AdjoinRoot.root f ^ row.1) I s))
        fun m ↦ by
          rw [traceEndPairs_apply, ← pow_mul, ← pow_mul,
            frobCoeffEquiv_symm_traceRankOneEnd_pow hpow, ZMod.card]
    have hspan_zero : ∀ g ∈ Submodule.span (ZMod p) (Set.range (traceEndPairs (ZMod p)
        (AdjoinRoot f) (AdjoinRoot.root f ^ row.1) I)), φ g = 0 := by
      intro g hg; obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).mp hg
      rw [map_sum]; exact Finset.sum_eq_zero fun s _ ↦ by rw [map_smul, hgens_zero s, smul_zero]
    let targ := genGabidulinEval (ZMod p) (AdjoinRoot f) 1 k
      (fun j ↦ if j = ⟨row.2.1, hr0⟩ then AdjoinRoot.root f ^ row.2.2.1 else 0)
    have htarg_zero := hspan_zero targ (hspan (mem_genGabidulinEndSubmodule_iff.mpr ⟨_, rfl⟩))
    have htarg_val : φ targ = ((ds[row.2.1]!)[row.2.2.1]! : ZMod p) := by
      change dualEval hf hdeg (Module.finrank (ZMod p) (AdjoinRoot f)) ds
        ((frobCoeffEquiv (ZMod p) (AdjoinRoot f)).symm targ) = _
      exact dualEval_target hf hdeg ds ⟨row.2.1, hdim ▸ (lt_of_lt_of_le hr0 hk)⟩
        ⟨row.2.2.1, hl0⟩ fun m ↦ frobCoeffEquiv_symm_targetEnd (hdim ▸ hk) ⟨row.2.1, hr0⟩ _ m
    rw [htarg_val] at htarg_zero; apply htarget_nz
    simpa [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val htarg_zero
  have hconj := not_span_traceEndPairs_of_conj_iter (RingEquiv.refl (ZMod p))
    (frobRingEquiv p (AdjoinRoot f))
    (fun c ↦ (FiniteField.frobeniusAlgHom (ZMod p) (AdjoinRoot f)).commutes c) hnot_rep t
  have heta_eq : ((frobRingEquiv p (AdjoinRoot f))^[t] (AdjoinRoot.root f ^ row.1)) =
      (η : AdjoinRoot f) := by rw [frobRingEquiv_iter, ← pow_mul, he_eq, ← pow_mod_eq hpow]
  rwa [heta_eq] at hconj

private def checkOneOrbitF4 (k : ℕ) (I : List (ℕ × ℕ)) (powVec : ℕ → List ℕ)
    (row : ℕ × ℕ × ℕ × List (List ℕ)) : Bool :=
  let r0 := row.2.1; let l0 := row.2.2.1; let ds := row.2.2.2
  r0 < k && l0 < 4 && ds.length == 4 && ds.all (·.length == 8) && (ds[r0]!)[l0]! % 2 != 0 &&
    I.all fun ij ↦
      matDotZero 2 ds ((List.range 4).map fun m ↦
        powVec ((row.1 * ij.1 + row.1 * ij.2 * 4 ^ m) % 255)) &&
      matDotZero 2 ds ((List.range 4).map fun m ↦
        powVec ((85 + row.1 * ij.1 + row.1 * ij.2 * 4 ^ m) % 255))

private lemma f4_decomp_zmod2 (c : F4) :
    ∃ a b : ZMod 2, c = algebraMap (ZMod 2) F4 a + algebraMap (ZMod 2) F4 b * omegaF4 := by
  let b2 := (AdjoinRoot.powerBasis' polyF2_2_monic).basis
  have hdim2 : (AdjoinRoot.powerBasis' polyF2_2_monic).dim = 2 := by
    rw [AdjoinRoot.powerBasis'_dim, polyF2_2_natDegree]
  refine ⟨b2.repr c (Fin.cast hdim2.symm 0), b2.repr c (Fin.cast hdim2.symm 1), ?_⟩
  have hrep := (b2.sum_repr c).symm
  rw [← Equiv.sum_comp (finCongr hdim2.symm), Fin.sum_univ_two] at hrep; conv_lhs => rw [hrep]
  simp [b2, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, Algebra.smul_def,
    AdjoinRoot.algebraMap_eq, omegaF4_def]

private lemma not_span_of_checkOrbitsF4 {k : ℕ} (hk : k ≤ 4) (I : List (ℕ × ℕ))
    (powVec : ℕ → List ℕ) (hpowLen : ∀ e < 255, (powVec e).length = 8)
    (hpowSpec : ∀ e < 255, listToRoot polyF2_8 (powVec e) = xi4_4 ^ e)
    (orbits : List (ℕ × ℕ × ℕ × List (List ℕ)))
    (hcov : checkOrbitCover 2 255 8 orbits = true)
    (horb : orbits.all (checkOneOrbitF4 k I powVec) = true) :
    ∀ η : E4_4ˣ, orderOf η = 255 →
      ¬ (genGabidulinEndSubmodule F4 E4_4 1 k ≤
        Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 (η : E4_4) I))) := by
  intro η hη
  obtain ⟨row, hrow_mem, t, he_eq⟩ :=
    orbit_rep_of_cover card_E4_4 xi4_4_ne_zero orderOf_xi4_4 (by decide) orbits hcov η hη
  have hrow_chk := List.all_eq_true.mp horb row hrow_mem
  simp only [checkOneOrbitF4, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne] at hrow_chk
  rcases hrow_chk with ⟨⟨⟨⟨⟨hr0, hl0⟩, hdsLen⟩, hdsRowLen⟩, htarget_nz⟩, hI_chk⟩
  have hnot_rep : ¬ (genGabidulinEndSubmodule F4 E4_4 1 k ≤
      Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 (xi4_4 ^ row.1) I))) := by
    intro hspan
    let ds := row.2.2.2
    let φ : (E4_4 →ₗ[F4] E4_4) →+ ZMod 2 :=
      (dualEval polyF2_8_monic polyF2_8_natDegree (Module.finrank F4 E4_4) ds).toAddMonoidHom.comp
        (frobCoeffEquiv F4 E4_4).symm.toLinearMap.toAddMonoidHom
    have hgens_zero : ∀ s : Fin I.length,
        φ (traceEndPairs F4 E4_4 (xi4_4 ^ row.1) I s) = 0 ∧
          φ (omegaF4 • traceEndPairs F4 E4_4 (xi4_4 ^ row.1) I s) = 0 := by
      intro s; have hs_chk := List.all_eq_true.mp hI_chk I[s.val] (List.getElem_mem s.isLt)
      simp only [Bool.and_eq_true] at hs_chk
      have hdsMem : ∀ u ∈ ds, u.length = 8 := fun u hu ↦ by
        simpa using List.all_eq_true.mp hdsRowLen u hu
      have hps : ∀ e < 255, listToRoot polyF2_8 (powVec e) = AdjoinRoot.root polyF2_8 ^ e :=
        fun e he ↦ by rw [← xi4_4_def]; exact hpowSpec e he
      refine ⟨orbit_dual_zero polyF2_8_monic polyF2_8_natDegree (by omega)
          (hdsLen.trans finrank_E4_4.symm) hdsMem powVec hpowLen hps _
          (by rw [finrank_E4_4]; exact hs_chk.1)
          ((frobCoeffEquiv F4 E4_4).symm (traceEndPairs F4 E4_4 (xi4_4 ^ row.1) I s))
          fun m ↦ ?_,
        orbit_dual_zero polyF2_8_monic polyF2_8_natDegree (by omega)
          (hdsLen.trans finrank_E4_4.symm) hdsMem powVec hpowLen hps _
          (by rw [finrank_E4_4]; exact hs_chk.2)
          ((frobCoeffEquiv F4 E4_4).symm (omegaF4 • traceEndPairs F4 E4_4 (xi4_4 ^ row.1) I s))
          fun m ↦ ?_⟩
      · rw [traceEndPairs_apply, ← pow_mul, ← pow_mul,
          frobCoeffEquiv_symm_traceRankOneEnd_pow finiteField_pow_card_sub_one_xi4_4, card_F4,
          xi4_4_def]
      · rw [map_smul, Pi.smul_apply, Algebra.smul_def, algebraMap_omegaF4, traceEndPairs_apply,
          ← pow_mul, ← pow_mul,
          frobCoeffEquiv_symm_traceRankOneEnd_pow finiteField_pow_card_sub_one_xi4_4, card_F4,
          ← pow_mod_eq finiteField_pow_card_sub_one_xi4_4, ← pow_add, ← add_assoc,
          pow_mod_eq finiteField_pow_card_sub_one_xi4_4, xi4_4_def]
    have hspan_zero : ∀ g ∈ Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 (xi4_4 ^ row.1) I)),
        φ g = 0 := by
      intro g hg; obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F4).mp hg
      rw [map_sum]; refine Finset.sum_eq_zero fun s _ ↦ ?_
      obtain ⟨a, b, hcs⟩ := f4_decomp_zmod2 (c s)
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have ⟨h1, h2⟩ := hgens_zero s; rw [hcs, add_smul, mul_smul, map_add]
      rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
        simp only [map_zero, map_one, zero_smul, one_smul, zero_add, add_zero]
      · exact h2
      · exact h1
      · rw [h1, h2, zero_add]
    let targ := genGabidulinEval F4 E4_4 1 k
      (fun j ↦ if j = ⟨row.2.1, hr0⟩ then xi4_4 ^ row.2.2.1 else 0)
    have htarg_zero := hspan_zero targ (hspan (mem_genGabidulinEndSubmodule_iff.mpr ⟨_, rfl⟩))
    have htarg_val : φ targ = ((ds[row.2.1]!)[row.2.2.1]! : ZMod 2) := by
      change dualEval polyF2_8_monic polyF2_8_natDegree (Module.finrank F4 E4_4) ds
        ((frobCoeffEquiv F4 E4_4).symm targ) = _
      exact dualEval_target polyF2_8_monic polyF2_8_natDegree ds
        ⟨row.2.1, finrank_E4_4 ▸ (lt_of_lt_of_le hr0 hk)⟩ ⟨row.2.2.1, lt_trans hl0 (by decide)⟩
        fun m ↦ by
          rw [frobCoeffEquiv_symm_targetEnd (finrank_E4_4 ▸ hk) ⟨row.2.1, hr0⟩ _ m, xi4_4_def]
    rw [htarg_val] at htarg_zero; apply htarget_nz
    simpa [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val htarg_zero
  have hcommF4 : ∀ c : F4,
      frobRingEquiv 2 E4_4 (algebraMap F4 E4_4 c) = algebraMap F4 E4_4 (frobRingEquiv 2 F4 c) :=
    fun c ↦ by
      change FiniteField.frobeniusAlgHom (ZMod 2) E4_4 (algebraMap F4 E4_4 c) =
        algebraMap F4 E4_4 (FiniteField.frobeniusAlgHom (ZMod 2) F4 c)
      rw [FiniteField.frobeniusAlgHom_apply, FiniteField.frobeniusAlgHom_apply, ZMod.card, map_pow]
  have hconj := not_span_traceEndPairs_of_conj_iter (frobRingEquiv 2 F4) (frobRingEquiv 2 E4_4)
    hcommF4 hnot_rep t
  have heta_eq : ((frobRingEquiv 2 E4_4)^[t] (xi4_4 ^ row.1)) = (η : E4_4) := by
    rw [frobRingEquiv_iter, ← pow_mul, he_eq, ← pow_mod_eq finiteField_pow_card_sub_one_xi4_4]
  rwa [heta_eq] at hconj

end VerificationBridges

/-! ### 3. Table 1 Pair Lists, Spanning Certificates, and Remark 5.2 Distinctness -/

section Table1Certificates

private def tbl7 : List (List ℕ) := [
  [1, 2, 4, 3, 6, 7, 5]]

private def tbl15 : List (List ℕ) := [
  [1, 2, 4, 8, 3, 6, 12, 11, 5, 10, 7, 14, 15, 13, 9]]

private def tbl80 : List (List ℕ) := [
  [1, 3, 9, 27, 28, 31, 40, 67, 14, 42, 73, 32, 43, 76, 41, 70],
  [23, 69, 20, 60, 74, 35, 52, 22, 66, 11, 33, 46, 4, 12, 36, 55],
  [59, 71, 26, 78, 47, 7, 21, 63, 2, 6, 18, 54, 56, 62, 80, 53],
  [25, 75, 38, 61, 77, 44, 79, 50, 16, 48, 10, 30, 37, 58, 68, 17],
  [51, 19, 57, 65, 8, 24, 72, 29, 34, 49, 13, 39, 64, 5, 15, 45]]

private def tbl255 : List (List ℕ) := [
  [1, 2, 4, 8, 16, 32, 64, 128, 29, 58, 116, 232, 205, 135, 19, 38],
  [76, 152, 45, 90, 180, 117, 234, 201, 143, 3, 6, 12, 24, 48, 96, 192],
  [157, 39, 78, 156, 37, 74, 148, 53, 106, 212, 181, 119, 238, 193, 159, 35],
  [70, 140, 5, 10, 20, 40, 80, 160, 93, 186, 105, 210, 185, 111, 222, 161],
  [95, 190, 97, 194, 153, 47, 94, 188, 101, 202, 137, 15, 30, 60, 120, 240],
  [253, 231, 211, 187, 107, 214, 177, 127, 254, 225, 223, 163, 91, 182, 113, 226],
  [217, 175, 67, 134, 17, 34, 68, 136, 13, 26, 52, 104, 208, 189, 103, 206],
  [129, 31, 62, 124, 248, 237, 199, 147, 59, 118, 236, 197, 151, 51, 102, 204],
  [133, 23, 46, 92, 184, 109, 218, 169, 79, 158, 33, 66, 132, 21, 42, 84],
  [168, 77, 154, 41, 82, 164, 85, 170, 73, 146, 57, 114, 228, 213, 183, 115],
  [230, 209, 191, 99, 198, 145, 63, 126, 252, 229, 215, 179, 123, 246, 241, 255],
  [227, 219, 171, 75, 150, 49, 98, 196, 149, 55, 110, 220, 165, 87, 174, 65],
  [130, 25, 50, 100, 200, 141, 7, 14, 28, 56, 112, 224, 221, 167, 83, 166],
  [81, 162, 89, 178, 121, 242, 249, 239, 195, 155, 43, 86, 172, 69, 138, 9],
  [18, 36, 72, 144, 61, 122, 244, 245, 247, 243, 251, 235, 203, 139, 11, 22],
  [44, 88, 176, 125, 250, 233, 207, 131, 27, 54, 108, 216, 173, 71, 142]]

private lemma powVec7_spec : ∀ e < 7,
    listToRoot polyF2_3 (unpackVec 2 3 ((tbl7[e / 16]!)[e % 16]!)) =
      AdjoinRoot.root polyF2_3 ^ e :=
  listToRoot_unpackVec_of_checkPowGrid (p := 2) (d := 3) (N := 7) (B := 16)
    (by omega) (by omega) (by omega) (by omega) rfl root_pow_m2_3 tbl7 (by decide)

private lemma powVec15_spec : ∀ e < 15,
    listToRoot polyF2_4 (unpackVec 2 4 ((tbl15[e / 16]!)[e % 16]!)) =
      AdjoinRoot.root polyF2_4 ^ e :=
  listToRoot_unpackVec_of_checkPowGrid (p := 2) (d := 4) (N := 15) (B := 16)
    (by omega) (by omega) (by omega) (by omega) rfl root_pow_m2_4 tbl15 (by decide)

private lemma powVec80_spec : ∀ e < 80,
    listToRoot polyF3_4 (unpackVec 3 4 ((tbl80[e / 16]!)[e % 16]!)) =
      AdjoinRoot.root polyF3_4 ^ e :=
  listToRoot_unpackVec_of_checkPowGrid (p := 3) (d := 4) (N := 80) (B := 16)
    (by omega) (by omega) (by omega) (by omega) rfl root_pow_m3_4 tbl80 (by decide)

private lemma powVec255_spec : ∀ e < 255,
    listToRoot polyF2_8 (unpackVec 2 8 ((tbl255[e / 16]!)[e % 16]!)) = xi4_4 ^ e := by
  intro e he; rw [xi4_4_def]
  exact listToRoot_unpackVec_of_checkPowGrid (p := 2) (d := 8) (N := 255) (B := 16)
    (by omega) (by omega) (by omega) (by omega) rfl root_pow_m2_8 tbl255 (by decide) e he

/-- Pair list `I` for Table 1 Row 1 (`n = 3, k = 2, q = 2`, 7 pairs). -/
@[expose] def row1I : List (ℕ × ℕ) :=
  [(2, 0), (3, 5), (1, 2), (0, 4), (6, 6), (5, 1), (4, 3)]

/-- Pair list `I` for Table 1 Row 2 (`n = 4, k = 1, q = 4`, 8 pairs). -/
@[expose] def row2I : List (ℕ × ℕ) :=
  [(73, 168), (22, 202), (0, 180), (69, 249), (80, 90), (1, 96), (33, 213), (67, 162)]

/-- Pair list `I` for Table 1 Row 3 (`n = 4, k = 1, q = 5`, 8 pairs). -/
@[expose] def row3I : List (ℕ × ℕ) :=
  [(16, 432), (135, 81), (21, 405), (10, 132), (56, 593), (24, 556), (74, 569), (54, 268)]

/-- Pair list `I` for Table 1 Row 4 (`n = 4, k = 2, q = 2`, 12 pairs). -/
@[expose] def row4I : List (ℕ × ℕ) := [(14, 12), (9, 14), (4, 0), (7, 5), (1, 13), (5, 10),
  (6, 3), (2, 1), (12, 7), (3, 2), (0, 4), (13, 6)]

/-- Repaired pair list `I` for Table 1 Row 5 (`n = 4, k = 2, q = 3`, 11 pairs). -/
@[expose] def row5I : List (ℕ × ℕ) := [(65, 20), (59, 12), (51, 28), (70, 0), (40, 0),
  (47, 36), (63, 4), (54, 32), (46, 8), (48, 24), (72, 16)]

/-- Repaired pair list `I` for Table 1 Row 6 (`n = 4, k = 2, q = 4`, 11 pairs). -/
@[expose] def row6I : List (ℕ × ℕ) := [(253, 40), (248, 55), (200, 80), (250, 15), (191, 5),
  (170, 0), (205, 65), (173, 25), (196, 75), (228, 30), (252, 60)]

/-- Repaired pair list `I` for Table 1 Row 7 (`n = 4, k = 3, q = 2`, 13 pairs). -/
@[expose] def row7I : List (ℕ × ℕ) := [(0, 0), (7, 1), (14, 2), (6, 3), (13, 4), (5, 5), (12, 6),
  (4, 7), (11, 8), (3, 9), (10, 10), (2, 11), (9, 12)]

/-- Pair list `I` for Table 1 Row 8 (`n = 4, k = 3, q = 3`, 13 pairs). -/
@[expose] def row8I : List (ℕ × ℕ) := [(31, 3), (29, 49), (0, 56), (25, 61), (7, 75), (26, 18),
  (22, 30), (20, 36), (39, 19), (18, 2), (13, 57), (32, 40), (3, 47)]

private def row1Coeffs : List (List ℕ) := [
  [1, 1, 0, 1, 0, 0, 1], [1, 1, 1, 0, 1, 0, 0], [1, 0, 1, 1, 0, 1, 0], [1, 0, 0, 1, 1, 1, 0],
  [1, 0, 1, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 1]]

private def row2Coeffs : List (List ℕ) := [
  [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0],
  [1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0],
  [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0],
  [1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0]]

private def row3Coeffs : List (List ℕ) := [
  [4, 0, 0, 2, 3, 3, 4, 0], [4, 1, 4, 0, 1, 1, 1, 0], [3, 0, 1, 0, 2, 3, 1, 2],
  [2, 1, 0, 1, 1, 0, 3, 1]]

private def row4Coeffs : List (List ℕ) := [
  [1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1], [1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1],
  [0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1], [1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0],
  [1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1], [0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1],
  [0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1], [1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0]]

private def row5Coeffs : List (List ℕ) := [
  [0, 0, 0, 1, 0, 2, 1, 1, 1, 0, 0], [1, 1, 0, 0, 1, 1, 1, 1, 2, 2, 0],
  [0, 0, 0, 1, 0, 2, 1, 2, 0, 1, 2], [0, 1, 1, 2, 2, 1, 2, 1, 0, 1, 0],
  [0, 2, 2, 0, 0, 2, 1, 0, 0, 1, 1], [1, 1, 0, 0, 0, 1, 2, 2, 2, 2, 1],
  [0, 0, 1, 0, 0, 0, 2, 1, 2, 2, 0], [0, 1, 0, 0, 0, 2, 2, 0, 2, 1, 0]]

private def row6Coeffs : List (List ℕ) := [
  [0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1],
  [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0],
  [0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1],
  [1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1],
  [1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1],
  [1, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1],
  [0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1]]

private def row7Coeffs : List (List ℕ) := [
  [0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1], [1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1],
  [1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0],
  [0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1], [0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1],
  [1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0], [1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1], [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1],
  [0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0], [0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0]]

private def row8Coeffs : List (List ℕ) := [
  [2, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 2], [1, 2, 1, 2, 2, 0, 0, 1, 0, 2, 2, 2, 0],
  [1, 0, 0, 2, 0, 2, 1, 2, 1, 1, 1, 0, 0], [2, 0, 2, 0, 0, 2, 2, 2, 0, 2, 2, 2, 1],
  [1, 2, 1, 2, 1, 1, 2, 1, 0, 0, 0, 2, 2], [2, 0, 2, 2, 0, 2, 2, 0, 1, 1, 1, 0, 1],
  [2, 2, 1, 1, 2, 2, 1, 1, 2, 0, 2, 2, 2], [2, 1, 1, 1, 2, 0, 2, 2, 2, 1, 2, 0, 1],
  [1, 2, 2, 1, 2, 2, 2, 2, 2, 1, 1, 2, 0], [2, 0, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 0],
  [2, 0, 0, 1, 0, 1, 1, 1, 2, 2, 2, 2, 0], [0, 2, 2, 0, 0, 0, 1, 2, 1, 0, 2, 1, 2]]

private lemma spanE2_4 (k : ℕ) (hk : k ≤ 4) (I : List (ℕ × ℕ)) (cs : List (List ℕ))
    (hc : checkSpanAllZMod 2 4 15 2 k I cs
      (fun e ↦ unpackVec 2 4 ((tbl15[e / 16]!)[e % 16]!)) = true) :
    genGabidulinEndSubmodule (ZMod 2) E2_4 1 k ≤
      Submodule.span (ZMod 2) (Set.range (traceEndPairs (ZMod 2) E2_4 xi2_4 I)) := by
  rw [xi2_4_def]
  exact span_of_checkSpanZMod polyF2_4_monic polyF2_4_natDegree (by omega) (by omega)
    (by rw [← xi2_4_def]; exact finiteField_pow_card_sub_one_xi2_4) hk I cs _
    (fun _ _ ↦ unpackVec_length 2 4 _) powVec15_spec hc

private lemma spanE3_4 (k : ℕ) (hk : k ≤ 4) (I : List (ℕ × ℕ)) (cs : List (List ℕ))
    (hc : checkSpanAllZMod 3 4 80 3 k I cs
      (fun e ↦ unpackVec 3 4 ((tbl80[e / 16]!)[e % 16]!)) = true) :
    genGabidulinEndSubmodule (ZMod 3) E3_4 1 k ≤
      Submodule.span (ZMod 3) (Set.range (traceEndPairs (ZMod 3) E3_4 xi3_4 I)) := by
  rw [xi3_4_def]
  exact span_of_checkSpanZMod polyF3_4_monic polyF3_4_natDegree (by omega) (by omega)
    (by rw [← xi3_4_def]; exact finiteField_pow_card_sub_one_xi3_4) hk I cs _
    (fun _ _ ↦ unpackVec_length 3 4 _) powVec80_spec hc

private lemma spanF4 (k : ℕ) (hk : k ≤ 4) (I : List (ℕ × ℕ)) (cs : List (List ℕ))
    (hc : checkSpanAllF4 k I cs (fun e ↦ unpackVec 2 8 ((tbl255[e / 16]!)[e % 16]!)) = true) :
    genGabidulinEndSubmodule F4 E4_4 1 k ≤
      Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 xi4_4 I)) :=
  span_of_checkSpanF4 hk I cs _ (fun _ _ ↦ unpackVec_length 2 8 _) powVec255_spec hc

private lemma npZMod {p d N : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} [Fact (Irreducible f)]
    (hf : f.Monic) (hdeg : f.natDegree = d) (hd : 2 ≤ d) (ξ : AdjoinRoot f) (hξ : ξ ≠ 0)
    (hord : orderOf ξ = N) {I : List (ℕ × ℕ)} (hc : pairListSelfDisjointMod p N I = true)
    {r₁ r₂ : Fin I.length} (hne : r₁ ≠ r₂) (c : ZMod p) :
    traceEndPairs (ZMod p) (AdjoinRoot f) ξ I r₁ ≠
      c • traceEndPairs (ZMod p) (AdjoinRoot f) ξ I r₂ :=
  have : Module.Finite (ZMod p) (AdjoinRoot f) := hf.finite_adjoinRoot
  not_proportional_of_pairListSelfDisjointMod (ZMod.card p) hξ hord
    (by rw [finrank_adjoinRoot_eq_natDegree hf, hdeg]; exact hd) hc hne c

private lemma npE2_4 {I : List (ℕ × ℕ)} (hc : pairListSelfDisjointMod 2 15 I = true)
    {r₁ r₂ : Fin I.length} (hne : r₁ ≠ r₂) (c : ZMod 2) :
    traceEndPairs (ZMod 2) E2_4 xi2_4 I r₁ ≠ c • traceEndPairs (ZMod 2) E2_4 xi2_4 I r₂ :=
  npZMod polyF2_4_monic polyF2_4_natDegree (by omega) xi2_4 xi2_4_ne_zero orderOf_xi2_4 hc hne c

private lemma npE3_4 {I : List (ℕ × ℕ)} (hc : pairListSelfDisjointMod 3 80 I = true)
    {r₁ r₂ : Fin I.length} (hne : r₁ ≠ r₂) (c : ZMod 3) :
    traceEndPairs (ZMod 3) E3_4 xi3_4 I r₁ ≠ c • traceEndPairs (ZMod 3) E3_4 xi3_4 I r₂ :=
  npZMod polyF3_4_monic polyF3_4_natDegree (by omega) xi3_4 xi3_4_ne_zero orderOf_xi3_4 hc hne c

private lemma npF4 {I : List (ℕ × ℕ)} (hc : pairListSelfDisjointMod 4 255 I = true)
    {r₁ r₂ : Fin I.length} (hne : r₁ ≠ r₂) (c : F4) :
    traceEndPairs F4 E4_4 xi4_4 I r₁ ≠ c • traceEndPairs F4 E4_4 xi4_4 I r₂ :=
  not_proportional_of_pairListSelfDisjointMod card_F4 xi4_4_ne_zero orderOf_xi4_4
    (finrank_E4_4 ▸ by omega) hc hne c

private lemma snpZMod {p d N : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} [Fact (Irreducible f)]
    (hf : f.Monic) (hdeg : f.natDegree = d) (hd : 2 ≤ d) (ξ : AdjoinRoot f) (hξ : ξ ≠ 0)
    (hord : orderOf ξ = N) {I : List (ℕ × ℕ)}
    (hc : pairListAllDisjointMod p N I (shiftPairs N I) = true)
    (r₁ : Fin I.length) (r₂ : Fin (shiftPairs N I).length) (c : ZMod p) :
    traceEndPairs (ZMod p) (AdjoinRoot f) ξ I r₁ ≠
      c • traceEndPairs (ZMod p) (AdjoinRoot f) ξ (shiftPairs N I) r₂ :=
  have : Module.Finite (ZMod p) (AdjoinRoot f) := hf.finite_adjoinRoot
  not_proportional_of_pairListAllDisjointMod (ZMod.card p) hξ hord
    (by rw [finrank_adjoinRoot_eq_natDegree hf, hdeg]; exact hd) hc r₁ r₂ c

private lemma snpE2_4 {I : List (ℕ × ℕ)}
    (hc : pairListAllDisjointMod 2 15 I (shiftPairs 15 I) = true)
    (r₁ : Fin I.length) (r₂ : Fin (shiftPairs 15 I).length) (c : ZMod 2) :
    traceEndPairs (ZMod 2) E2_4 xi2_4 I r₁ ≠
      c • traceEndPairs (ZMod 2) E2_4 xi2_4 (shiftPairs 15 I) r₂ :=
  snpZMod polyF2_4_monic polyF2_4_natDegree (by omega) xi2_4 xi2_4_ne_zero orderOf_xi2_4 hc r₁ r₂ c

private lemma snpE3_4 {I : List (ℕ × ℕ)}
    (hc : pairListAllDisjointMod 3 80 I (shiftPairs 80 I) = true)
    (r₁ : Fin I.length) (r₂ : Fin (shiftPairs 80 I).length) (c : ZMod 3) :
    traceEndPairs (ZMod 3) E3_4 xi3_4 I r₁ ≠
      c • traceEndPairs (ZMod 3) E3_4 xi3_4 (shiftPairs 80 I) r₂ :=
  snpZMod polyF3_4_monic polyF3_4_natDegree (by omega) xi3_4 xi3_4_ne_zero orderOf_xi3_4 hc r₁ r₂ c

private lemma snpF4 {I : List (ℕ × ℕ)}
    (hc : pairListAllDisjointMod 4 255 I (shiftPairs 255 I) = true)
    (r₁ : Fin I.length) (r₂ : Fin (shiftPairs 255 I).length) (c : F4) :
    traceEndPairs F4 E4_4 xi4_4 I r₁ ≠
      c • traceEndPairs F4 E4_4 xi4_4 (shiftPairs 255 I) r₂ :=
  not_proportional_of_pairListAllDisjointMod card_F4 xi4_4_ne_zero orderOf_xi4_4
    (finrank_E4_4 ▸ by omega) hc r₁ r₂ c

/-- Table 1 Row 1 spanning certificate (`n = 3, k = 2, q = 2`, 7 rank-one generators). -/
theorem row1SpanWitness : genGabidulinEndSubmodule (ZMod 2) E2_3 1 2 ≤
    Submodule.span (ZMod 2) (Set.range (traceEndPairs (ZMod 2) E2_3 xi2_3 row1I)) := by
  rw [xi2_3_def]
  exact span_of_checkSpanZMod polyF2_3_monic polyF2_3_natDegree (by omega) (by omega)
    (by rw [← xi2_3_def]; exact finiteField_pow_card_sub_one_xi2_3) (by omega) row1I row1Coeffs _
    (fun _ _ ↦ unpackVec_length 2 3 _) powVec7_spec (by decide)

/-- Table 1 Row 2 spanning certificate (`n = 4, k = 1, q = 4`, 8 rank-one generators). -/
theorem row2SpanWitness : genGabidulinEndSubmodule F4 E4_4 1 1 ≤
    Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 xi4_4 row2I)) :=
  spanF4 1 (by omega) row2I row2Coeffs (by decide)

/-- Table 1 Row 3 spanning certificate (`n = 4, k = 1, q = 5`, 8 rank-one generators). -/
theorem row3SpanWitness : genGabidulinEndSubmodule (ZMod 5) E5_4 1 1 ≤
    Submodule.span (ZMod 5) (Set.range (traceEndPairs (ZMod 5) E5_4 xi5_4 row3I)) := by
  rw [xi5_4_def]
  exact span_of_checkSpanZMod (d := 4) (N := 624) polyF5_4_monic polyF5_4_natDegree (by omega)
    (by omega) (by rw [← xi5_4_def]; exact finiteField_pow_card_sub_one_xi5_4) (by omega) row3I
    row3Coeffs (fun e ↦ nvecPow 5 m5_4 (xList 4) e)
    (fun e _ ↦ nvecPow_length 5 (d := 4) (by omega) rfl (xList_length (by omega)) e)
    (fun e he ↦ by
      rw [listToRoot_pow (d := 4) (by omega) rfl (xList_length (by omega)) root_pow_m5_4
        (lt_trans he (by omega)), listToRoot_xList])
    (by decide)

/-- Table 1 Row 4 spanning certificate (`n = 4, k = 2, q = 2`, 12 rank-one generators). -/
theorem row4SpanWitness : genGabidulinEndSubmodule (ZMod 2) E2_4 1 2 ≤
    Submodule.span (ZMod 2) (Set.range (traceEndPairs (ZMod 2) E2_4 xi2_4 row4I)) :=
  spanE2_4 2 (by omega) row4I row4Coeffs (by decide)

/-- Repaired Table 1 Row 5 spanning certificate (`n = 4, k = 2, q = 3`, 11 generators). -/
theorem row5SpanWitness : genGabidulinEndSubmodule (ZMod 3) E3_4 1 2 ≤
    Submodule.span (ZMod 3) (Set.range (traceEndPairs (ZMod 3) E3_4 xi3_4 row5I)) :=
  spanE3_4 2 (by omega) row5I row5Coeffs (by decide)

/-- Repaired Table 1 Row 6 spanning certificate (`n = 4, k = 2, q = 4`, 11 generators). -/
theorem row6SpanWitness : genGabidulinEndSubmodule F4 E4_4 1 2 ≤
    Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 xi4_4 row6I)) :=
  spanF4 2 (by omega) row6I row6Coeffs (by decide)

/-- Repaired Table 1 Row 7 spanning certificate (`n = 4, k = 3, q = 2`, 13 generators). -/
theorem row7SpanWitness : genGabidulinEndSubmodule (ZMod 2) E2_4 1 3 ≤
    Submodule.span (ZMod 2) (Set.range (traceEndPairs (ZMod 2) E2_4 xi2_4 row7I)) :=
  spanE2_4 3 (by omega) row7I row7Coeffs (by decide)

/-- Table 1 Row 8 spanning certificate (`n = 4, k = 3, q = 3`, 13 rank-one generators). -/
theorem row8SpanWitness : genGabidulinEndSubmodule (ZMod 3) E3_4 1 3 ≤
    Submodule.span (ZMod 3) (Set.range (traceEndPairs (ZMod 3) E3_4 xi3_4 row8I)) :=
  spanE3_4 3 (by omega) row8I row8Coeffs (by decide)

/-- Pairwise projective distinctness of generators in `row1I`. -/
theorem row1NonProp {r₁ r₂ : Fin row1I.length} (hne : r₁ ≠ r₂) (c : ZMod 2) :
    traceEndPairs (ZMod 2) E2_3 xi2_3 row1I r₁ ≠
      c • traceEndPairs (ZMod 2) E2_3 xi2_3 row1I r₂ :=
  npZMod polyF2_3_monic polyF2_3_natDegree (by omega) xi2_3 xi2_3_ne_zero orderOf_xi2_3
    (by decide) hne c

/-- Pairwise projective distinctness of generators in `row2I`. -/
theorem row2NonProp {r₁ r₂ : Fin row2I.length} (hne : r₁ ≠ r₂) (c : F4) :
    traceEndPairs F4 E4_4 xi4_4 row2I r₁ ≠ c • traceEndPairs F4 E4_4 xi4_4 row2I r₂ :=
  npF4 (by decide) hne c

/-- Pairwise projective distinctness of generators in `row3I`. -/
theorem row3NonProp {r₁ r₂ : Fin row3I.length} (hne : r₁ ≠ r₂) (c : ZMod 5) :
    traceEndPairs (ZMod 5) E5_4 xi5_4 row3I r₁ ≠
      c • traceEndPairs (ZMod 5) E5_4 xi5_4 row3I r₂ :=
  npZMod polyF5_4_monic polyF5_4_natDegree (by omega) xi5_4 xi5_4_ne_zero orderOf_xi5_4
    (by decide) hne c

/-- Pairwise projective distinctness of generators in `row4I`. -/
theorem row4NonProp {r₁ r₂ : Fin row4I.length} (hne : r₁ ≠ r₂) (c : ZMod 2) :
    traceEndPairs (ZMod 2) E2_4 xi2_4 row4I r₁ ≠
      c • traceEndPairs (ZMod 2) E2_4 xi2_4 row4I r₂ := npE2_4 (by decide) hne c

/-- Pairwise projective distinctness of generators in `row5I`. -/
theorem row5NonProp {r₁ r₂ : Fin row5I.length} (hne : r₁ ≠ r₂) (c : ZMod 3) :
    traceEndPairs (ZMod 3) E3_4 xi3_4 row5I r₁ ≠
      c • traceEndPairs (ZMod 3) E3_4 xi3_4 row5I r₂ := npE3_4 (by decide) hne c

/-- Pairwise projective distinctness of generators in `row6I`. -/
theorem row6NonProp {r₁ r₂ : Fin row6I.length} (hne : r₁ ≠ r₂) (c : F4) :
    traceEndPairs F4 E4_4 xi4_4 row6I r₁ ≠ c • traceEndPairs F4 E4_4 xi4_4 row6I r₂ :=
  npF4 (by decide) hne c

/-- Pairwise projective distinctness of generators in `row7I`. -/
theorem row7NonProp {r₁ r₂ : Fin row7I.length} (hne : r₁ ≠ r₂) (c : ZMod 2) :
    traceEndPairs (ZMod 2) E2_4 xi2_4 row7I r₁ ≠
      c • traceEndPairs (ZMod 2) E2_4 xi2_4 row7I r₂ := npE2_4 (by decide) hne c

/-- Pairwise projective distinctness of generators in `row8I`. -/
theorem row8NonProp {r₁ r₂ : Fin row8I.length} (hne : r₁ ≠ r₂) (c : ZMod 3) :
    traceEndPairs (ZMod 3) E3_4 xi3_4 row8I r₁ ≠
      c • traceEndPairs (ZMod 3) E3_4 xi3_4 row8I r₂ := npE3_4 (by decide) hne c

private lemma shiftW {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] {ξ : E}
    {N k : ℕ} {I : List (ℕ × ℕ)} (hξ : ξ ≠ 0) (hpow : ξ ^ N = 1)
    (hspan : genGabidulinEndSubmodule F E 1 k ≤
      Submodule.span F (Set.range (traceEndPairs F E ξ I))) :
    genGabidulinEndSubmodule F E 1 k ≤
      Submodule.span F (Set.range (traceEndPairs F E ξ (shiftPairs N I))) :=
  genGabidulinEndSubmodule_le_span_shiftPairs hξ hpow _ hspan

/-- Shifted Table 1 Row 1 perfect-basis spanning certificate (Remark 5.2). -/
theorem row1ShiftSpanWitness : genGabidulinEndSubmodule (ZMod 2) E2_3 1 2 ≤
    Submodule.span (ZMod 2) (Set.range (traceEndPairs (ZMod 2) E2_3 xi2_3 (shiftPairs 7 row1I)))
  := shiftW xi2_3_ne_zero finiteField_pow_card_sub_one_xi2_3 row1SpanWitness

/-- Shifted Table 1 Row 2 perfect-basis spanning certificate (Remark 5.2). -/
theorem row2ShiftSpanWitness : genGabidulinEndSubmodule F4 E4_4 1 1 ≤
    Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 xi4_4 (shiftPairs 255 row2I))) :=
  shiftW xi4_4_ne_zero finiteField_pow_card_sub_one_xi4_4 row2SpanWitness

/-- Shifted Table 1 Row 3 perfect-basis spanning certificate (Remark 5.2). -/
theorem row3ShiftSpanWitness : genGabidulinEndSubmodule (ZMod 5) E5_4 1 1 ≤
    Submodule.span (ZMod 5)
      (Set.range (traceEndPairs (ZMod 5) E5_4 xi5_4 (shiftPairs 624 row3I))) :=
  shiftW xi5_4_ne_zero finiteField_pow_card_sub_one_xi5_4 row3SpanWitness

/-- Shifted Table 1 Row 4 perfect-basis spanning certificate (Remark 5.2). -/
theorem row4ShiftSpanWitness : genGabidulinEndSubmodule (ZMod 2) E2_4 1 2 ≤
    Submodule.span (ZMod 2) (Set.range (traceEndPairs (ZMod 2) E2_4 xi2_4 (shiftPairs 15 row4I)))
  := shiftW xi2_4_ne_zero finiteField_pow_card_sub_one_xi2_4 row4SpanWitness

/-- Shifted Table 1 Row 5 perfect-basis spanning certificate (Remark 5.2). -/
theorem row5ShiftSpanWitness : genGabidulinEndSubmodule (ZMod 3) E3_4 1 2 ≤
    Submodule.span (ZMod 3) (Set.range (traceEndPairs (ZMod 3) E3_4 xi3_4 (shiftPairs 80 row5I)))
  := shiftW xi3_4_ne_zero finiteField_pow_card_sub_one_xi3_4 row5SpanWitness

/-- Shifted Table 1 Row 6 perfect-basis spanning certificate (Remark 5.2). -/
theorem row6ShiftSpanWitness : genGabidulinEndSubmodule F4 E4_4 1 2 ≤
    Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 xi4_4 (shiftPairs 255 row6I))) :=
  shiftW xi4_4_ne_zero finiteField_pow_card_sub_one_xi4_4 row6SpanWitness

/-- Shifted Table 1 Row 7 perfect-basis spanning certificate (Remark 5.2). -/
theorem row7ShiftSpanWitness : genGabidulinEndSubmodule (ZMod 2) E2_4 1 3 ≤
    Submodule.span (ZMod 2) (Set.range (traceEndPairs (ZMod 2) E2_4 xi2_4 (shiftPairs 15 row7I)))
  := shiftW xi2_4_ne_zero finiteField_pow_card_sub_one_xi2_4 row7SpanWitness

/-- Shifted Table 1 Row 8 perfect-basis spanning certificate (Remark 5.2). -/
theorem row8ShiftSpanWitness : genGabidulinEndSubmodule (ZMod 3) E3_4 1 3 ≤
    Submodule.span (ZMod 3) (Set.range (traceEndPairs (ZMod 3) E3_4 xi3_4 (shiftPairs 80 row8I)))
  := shiftW xi3_4_ne_zero finiteField_pow_card_sub_one_xi3_4 row8SpanWitness

/-- Remark 5.2 shift-distinctness for Row 1. -/
theorem row1ShiftNonProp (r₁ : Fin row1I.length) (r₂ : Fin (shiftPairs 7 row1I).length)
    (c : ZMod 2) :
    traceEndPairs (ZMod 2) E2_3 xi2_3 row1I r₁ ≠
      c • traceEndPairs (ZMod 2) E2_3 xi2_3 (shiftPairs 7 row1I) r₂ :=
  snpZMod polyF2_3_monic polyF2_3_natDegree (by omega) xi2_3 xi2_3_ne_zero orderOf_xi2_3
    (by decide) r₁ r₂ c

/-- Remark 5.2 shift-distinctness for Row 2. -/
theorem row2ShiftNonProp (r₁ : Fin row2I.length) (r₂ : Fin (shiftPairs 255 row2I).length)
    (c : F4) :
    traceEndPairs F4 E4_4 xi4_4 row2I r₁ ≠
      c • traceEndPairs F4 E4_4 xi4_4 (shiftPairs 255 row2I) r₂ := snpF4 (by decide) r₁ r₂ c

/-- Remark 5.2 shift-distinctness for Row 3. -/
theorem row3ShiftNonProp (r₁ : Fin row3I.length) (r₂ : Fin (shiftPairs 624 row3I).length)
    (c : ZMod 5) :
    traceEndPairs (ZMod 5) E5_4 xi5_4 row3I r₁ ≠
      c • traceEndPairs (ZMod 5) E5_4 xi5_4 (shiftPairs 624 row3I) r₂ :=
  snpZMod polyF5_4_monic polyF5_4_natDegree (by omega) xi5_4 xi5_4_ne_zero orderOf_xi5_4
    (by decide) r₁ r₂ c

/-- Remark 5.2 shift-distinctness for Row 4. -/
theorem row4ShiftNonProp (r₁ : Fin row4I.length) (r₂ : Fin (shiftPairs 15 row4I).length)
    (c : ZMod 2) :
    traceEndPairs (ZMod 2) E2_4 xi2_4 row4I r₁ ≠
      c • traceEndPairs (ZMod 2) E2_4 xi2_4 (shiftPairs 15 row4I) r₂ := snpE2_4 (by decide) r₁ r₂ c

/-- Remark 5.2 shift-distinctness for Row 5. -/
theorem row5ShiftNonProp (r₁ : Fin row5I.length) (r₂ : Fin (shiftPairs 80 row5I).length)
    (c : ZMod 3) :
    traceEndPairs (ZMod 3) E3_4 xi3_4 row5I r₁ ≠
      c • traceEndPairs (ZMod 3) E3_4 xi3_4 (shiftPairs 80 row5I) r₂ := snpE3_4 (by decide) r₁ r₂ c

/-- Remark 5.2 shift-distinctness for Row 6. -/
theorem row6ShiftNonProp (r₁ : Fin row6I.length) (r₂ : Fin (shiftPairs 255 row6I).length)
    (c : F4) :
    traceEndPairs F4 E4_4 xi4_4 row6I r₁ ≠
      c • traceEndPairs F4 E4_4 xi4_4 (shiftPairs 255 row6I) r₂ := snpF4 (by decide) r₁ r₂ c

/-- Remark 5.2 shift-distinctness for Row 7. -/
theorem row7ShiftNonProp (r₁ : Fin row7I.length) (r₂ : Fin (shiftPairs 15 row7I).length)
    (c : ZMod 2) :
    traceEndPairs (ZMod 2) E2_4 xi2_4 row7I r₁ ≠
      c • traceEndPairs (ZMod 2) E2_4 xi2_4 (shiftPairs 15 row7I) r₂ := snpE2_4 (by decide) r₁ r₂ c

/-- Remark 5.2 shift-distinctness for Row 8. -/
theorem row8ShiftNonProp (r₁ : Fin row8I.length) (r₂ : Fin (shiftPairs 80 row8I).length)
    (c : ZMod 3) :
    traceEndPairs (ZMod 3) E3_4 xi3_4 row8I r₁ ≠
      c • traceEndPairs (ZMod 3) E3_4 xi3_4 (shiftPairs 80 row8I) r₂ := snpE3_4 (by decide) r₁ r₂ c

end Table1Certificates

/-! ### 4. Counterexamples for Printed Table 1 Rows 5–7 Across All Primitive Elements -/

section PrintedCounterexamples

/-- Printed pair list `I` in Table 1 Row 5 (`main.tex:508–510`). -/
@[expose] def row5PrintedI : List (ℕ × ℕ) := [(23, 8), (0, 13), (28, 14), (32, 46), (2, 1),
  (19, 26), (1, 18), (6, 37), (7, 12), (36, 28), (21, 59)]

/-- Printed pair list `I` in Table 1 Row 6 (`main.tex:512–516`). -/
@[expose] def row6PrintedI : List (ℕ × ℕ) := [(13, 133), (56, 175), (20, 71), (30, 31), (81, 124),
  (0, 51), (3, 88), (76, 34), (70, 215), (29, 132), (9, 24)]

/-- Printed pair list `I` in Table 1 Row 7 (`main.tex:518–521`). -/
@[expose] def row7PrintedI : List (ℕ × ℕ) := [(12, 13), (8, 6), (4, 4), (9, 4), (1, 5), (3, 1),
  (14, 9), (11, 0), (10, 2), (0, 7), (6, 10), (7, 8), (5, 12)]

private def row5PrintedOrbits : List (ℕ × ℕ × ℕ × List (List ℕ)) := [
  (1, 1, 0, [[0, 0, 0, 0], [2, 2, 2, 2], [0, 0, 1, 0], [0, 0, 0, 0]]),
  (7, 0, 0, [[2, 2, 1, 2], [2, 1, 0, 2], [0, 2, 2, 1], [0, 0, 0, 0]]),
  (11, 0, 3, [[0, 0, 0, 2], [2, 0, 1, 0], [1, 1, 0, 0], [0, 0, 0, 0]]),
  (13, 0, 0, [[1, 1, 1, 2], [1, 1, 2, 2], [1, 0, 0, 0], [0, 0, 0, 0]]),
  (17, 0, 1, [[0, 1, 1, 1], [1, 0, 0, 2], [2, 0, 1, 1], [0, 0, 0, 0]]),
  (23, 0, 0, [[1, 2, 0, 0], [1, 2, 2, 2], [0, 2, 2, 1], [0, 0, 0, 0]]),
  (41, 1, 0, [[0, 0, 0, 0], [2, 2, 2, 2], [0, 0, 1, 0], [0, 0, 0, 0]]),
  (53, 0, 0, [[1, 1, 1, 2], [1, 1, 2, 2], [1, 0, 0, 0], [0, 0, 0, 0]])]

private def r6Orb (rep r0 l0 w0 w1 w2 w3 : ℕ) : ℕ × ℕ × ℕ × List (List ℕ) :=
  (rep, r0, l0, [unpackVec 2 8 w0, unpackVec 2 8 w1, unpackVec 2 8 w2, unpackVec 2 8 w3])

private def row6PrintedOrbits : List (ℕ × ℕ × ℕ × List (List ℕ)) := [
  r6Orb 1 0 1 94 0 9 69, r6Orb 7 0 2 236 132 73 0, r6Orb 11 0 0 99 104 56 0,
  r6Orb 13 0 1 114 107 6 0, r6Orb 19 0 0 69 148 86 0, r6Orb 23 0 0 55 130 33 0,
  r6Orb 29 0 1 90 4 10 0, r6Orb 31 1 1 32 102 4 0, r6Orb 37 0 1 150 233 0 1,
  r6Orb 43 0 1 126 0 38 36, r6Orb 47 0 1 102 177 78 0, r6Orb 53 0 0 91 225 120 0,
  r6Orb 59 0 0 161 7 25 0, r6Orb 61 0 0 95 37 35 1, r6Orb 91 0 0 183 44 34 0,
  r6Orb 127 0 0 173 156 14 0]

private def row7PrintedOrbits : List (ℕ × ℕ × ℕ × List (List ℕ)) := [
  (1, 0, 2, [[0, 0, 1, 1], [1, 0, 1, 1], [1, 0, 0, 0], [0, 0, 0, 0]]),
  (7, 0, 1, [[0, 1, 0, 1], [0, 1, 0, 1], [1, 1, 0, 0], [1, 0, 0, 0]])]

/-- Printed Table 1 Row 5 fails to span $\mathcal{G}_{1,2}$ for all primitive `E3_4` elements. -/
theorem row5Printed_not_span (η : E3_4ˣ) (hη : orderOf η = 80) :
    ¬ (genGabidulinEndSubmodule (ZMod 3) E3_4 1 2 ≤
      Submodule.span (ZMod 3) (Set.range (traceEndPairs (ZMod 3) E3_4 (η : E3_4)
        row5PrintedI))) :=
  not_span_of_checkOrbitsZMod (T := 4) polyF3_4_monic polyF3_4_natDegree (by omega)
    (by rw [ZMod.card]; norm_num) (by omega)
    (by rw [← xi3_4_def]; exact finiteField_pow_card_sub_one_xi3_4)
    (by rw [← xi3_4_def]; exact orderOf_xi3_4) (by rw [← xi3_4_def]; exact xi3_4_ne_zero)
    (by omega) row5PrintedI (fun e ↦ unpackVec 3 4 ((tbl80[e / 16]!)[e % 16]!))
    (fun _ _ ↦ unpackVec_length 3 4 _) powVec80_spec row5PrintedOrbits (by decide) (by decide)
    η hη

/-- Printed Table 1 Row 6 fails to span $\mathcal{G}_{1,2}$ for all primitive `E4_4` elements. -/
theorem row6Printed_not_span (η : E4_4ˣ) (hη : orderOf η = 255) :
    ¬ (genGabidulinEndSubmodule F4 E4_4 1 2 ≤
      Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 (η : E4_4) row6PrintedI))) :=
  not_span_of_checkOrbitsF4 (by omega) row6PrintedI
    (fun e ↦ unpackVec 2 8 ((tbl255[e / 16]!)[e % 16]!))
    (fun _ _ ↦ unpackVec_length 2 8 _) powVec255_spec row6PrintedOrbits (by decide) (by decide)
    η hη

/-- Printed Table 1 Row 7 fails to span $\mathcal{G}_{1,3}$ for all primitive `E2_4` elements. -/
theorem row7Printed_not_span (η : E2_4ˣ) (hη : orderOf η = 15) :
    ¬ (genGabidulinEndSubmodule (ZMod 2) E2_4 1 3 ≤
      Submodule.span (ZMod 2) (Set.range (traceEndPairs (ZMod 2) E2_4 (η : E2_4)
        row7PrintedI))) :=
  not_span_of_checkOrbitsZMod (T := 4) polyF2_4_monic polyF2_4_natDegree (by omega)
    (by rw [ZMod.card]; norm_num) (by omega)
    (by rw [← xi2_4_def]; exact finiteField_pow_card_sub_one_xi2_4)
    (by rw [← xi2_4_def]; exact orderOf_xi2_4) (by rw [← xi2_4_def]; exact xi2_4_ne_zero)
    (by omega) row7PrintedI (fun e ↦ unpackVec 2 4 ((tbl15[e / 16]!)[e % 16]!))
    (fun _ _ ↦ unpackVec_length 2 4 _) powVec15_spec row7PrintedOrbits (by decide) (by decide)
    η hη

/-- Counterexample at `xi3_4`: printed Table 1 Row 5 fails to span $\mathcal{G}_{1,2}$. -/
theorem row5PrintedCounterexample :
    ¬ (genGabidulinEndSubmodule (ZMod 3) E3_4 1 2 ≤
      Submodule.span (ZMod 3) (Set.range (traceEndPairs (ZMod 3) E3_4 xi3_4 row5PrintedI))) :=
  row5Printed_not_span (Units.mk0 xi3_4 xi3_4_ne_zero)
    (by rw [← orderOf_units, Units.val_mk0]; exact orderOf_xi3_4)

/-- Counterexample at `xi4_4`: printed Table 1 Row 6 fails to span $\mathcal{G}_{1,2}$. -/
theorem row6PrintedCounterexample :
    ¬ (genGabidulinEndSubmodule F4 E4_4 1 2 ≤
      Submodule.span F4 (Set.range (traceEndPairs F4 E4_4 xi4_4 row6PrintedI))) :=
  row6Printed_not_span (Units.mk0 xi4_4 xi4_4_ne_zero)
    (by rw [← orderOf_units, Units.val_mk0]; exact orderOf_xi4_4)

/-- Counterexample at `xi2_4`: printed Table 1 Row 7 fails to span $\mathcal{G}_{1,3}$. -/
theorem row7PrintedCounterexample :
    ¬ (genGabidulinEndSubmodule (ZMod 2) E2_4 1 3 ≤
      Submodule.span (ZMod 2) (Set.range (traceEndPairs (ZMod 2) E2_4 xi2_4 row7PrintedI))) :=
  row7Printed_not_span (Units.mk0 xi2_4 xi2_4_ne_zero)
    (by rw [← orderOf_units, Units.val_mk0]; exact orderOf_xi2_4)

end PrintedCounterexamples

end Papers.arxiv_2201_08242
