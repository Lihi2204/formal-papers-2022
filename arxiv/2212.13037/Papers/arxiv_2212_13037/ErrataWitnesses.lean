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

public import Papers.arxiv_2212_13037.CMMZAutGroup
public import Papers.arxiv_2212_13037.CMPZSubspaceEquiv
public import Papers.arxiv_2212_13037.PowerSumCriteria

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Formalization Notes Counterexamples and Concrete Finite-Field Non-Vacuity Witnesses

Concrete finite-field counterexamples on `ZMod p`, `GaloisField p n`, and
`IntermediateField.frobeniusPow` for every statement discrepancy in Wei Tang and Yue Zhou,
*Equivalence and automorphism groups of two families of maximum scattered linear sets*
(`arXiv:2212.13037`), together with joint-satisfiability witnesses for the repaired theorems.

## Main declarations

* `lem2_counterexample`, `lem2_counterexample_odd` (`lem2`, `main.tex` lines 207--216).
* `cmmz_gammaEquiv_mod_five_four_counterexample`, `cmmz_autGroup_mod_five_four_counterexample`
  (`le:U_equivalence_1` and `th:Aut` at `q = 9`, `main.tex` lines 289--292, 392--411).
* `cmpz_unlabelled_lemma_norm_one_counterexample`, `cmpz_unlabelled_lemma_zero_counterexample`,
  `cmpz_unlabelled_lemma_coprime_m5_counterexample` (Section 4 unlabelled lemma, lines 675--678).
* `lemma_d_eq_zero_norm_one_m3_counterexample`, `lemma_d_eq_zero_m2_counterexample`,
  `lemma_d_eq_zero_m2_proof_step_counterexample` (Lemma `d=0`, lines 751--763).
* `cmpz6_autGroup_norm_one_counterexample`, `cmpz8_autGroup_norm_one_counterexample`
  (`th:Aut_6`, `th:Aut_8` at `N(θ) = 1`, lines 936--956, 1134--1154).
* `cmmz_mod_five_three_witness`, `cmmz_mod_five_zero_witness`, `cmmz_mod_five_one_witness`,
  `cmpz6_non_vacuity_witness`, `cmpz6_scattered_witness`, `cmpz8_non_vacuity_witness`.
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators LinearAlgebra.Projectivization

section SharedHelpers

private lemma natCast_eq_zero_of_algebraMap_zmod {p n : ℕ} [Fact p.Prime] {E : Type*} [Field E]
    [Algebra (ZMod p) E] (h : ((n : ℕ) : E) = 0) : p ∣ n :=
  (ZMod.natCast_eq_zero_iff n p).mp
    ((algebraMap (ZMod p) E).injective (by rw [map_natCast, map_zero, h]))

private lemma cast_eq_zero_of_dvd_in_zmod_alg {p n : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod p) E] (hp : p ∣ n) : ((n : ℕ) : E) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) E), (ZMod.natCast_eq_zero_iff n p).mpr hp, map_zero]

private lemma exists_ne_zero_ne_one_of_two_lt_card {K : Type*} [Field K] [Finite K]
    (hcard : 2 < Nat.card K) : ∃ y : K, y ≠ 0 ∧ y ≠ 1 := by
  let _ : Fintype K := Fintype.ofFinite K
  let _ : DecidableEq K := Classical.typeDecidableEq K
  have hpos : 0 < ((Finset.univ.erase (0 : K)).erase 1).card := by
    have h1 := Finset.pred_card_le_card_erase (s := Finset.univ) (a := (0 : K))
    have h2 := Finset.pred_card_le_card_erase (s := Finset.univ.erase (0 : K)) (a := (1 : K))
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy; exact ⟨y, hy.2, hy.1⟩

private lemma natCard_frobeniusPow_zmod {p n d : ℕ} [Fact p.Prime] (hn0 : n ≠ 0) (hd : d ∣ n) :
    Nat.card (IntermediateField.frobeniusPow (ZMod p) (GaloisField p n) d) = p ^ d := by
  have hd' : d ∣ Module.finrank (ZMod p) (GaloisField p n) := by rwa [GaloisField.finrank p hn0]
  rw [IntermediateField.natCard_frobeniusPow_of_dvd hd', Nat.card_zmod]

private lemma exists_cmmz_root_zmod3 {n : ℕ} (hn0 : n ≠ 0) (hdvd : 2 ∣ n) :
    ∃ θ : GaloisField 3 n, θ ^ 2 + θ = 1 ∧ θ ≠ -1 - θ := by
  let E := GaloisField 3 n; let K₂ := IntermediateField.frobeniusPow (ZMod 3) E 2
  have hcardK : Nat.card K₂ = 9 := by
    rw [natCard_frobeniusPow_zmod (p := 3) (n := n) (d := 2) hn0 hdvd]; norm_num
  have hoddK : Odd (Nat.card K₂) := by rw [hcardK]; exact ⟨4, by norm_num⟩
  have hsq : IsSquare (5 : K₂) :=
    (isSquare_five_iff_natCard_mod_five (F := K₂) hoddK).mpr (Or.inr (Or.inr (by rw [hcardK])))
  obtain ⟨θ₀, hθ₀⟩ := (isSquare_five_iff_exists_sq_add_eq_one (F := K₂) hoddK).mp hsq
  let θ : E := algebraMap K₂ E θ₀
  have hθ : θ ^ 2 + θ = 1 := by
    calc θ ^ 2 + θ = algebraMap K₂ E (θ₀ ^ 2 + θ₀) := by simp [θ]
      _ = 1 := by rw [hθ₀, map_one]
  refine ⟨θ, hθ, fun heq ↦ ?_⟩
  have h2 : 2 * θ + 1 = 0 := by linear_combination heq
  have h5E : ((5 : ℕ) : E) = 0 := by norm_num; linear_combination (2 * θ + 1) * h2 - 4 * hθ
  exact (by norm_num : ¬ (3 ∣ 5)) (natCast_eq_zero_of_algebraMap_zmod h5E)

end SharedHelpers

/-! ### 1. Counterexamples to `lem2` (`main.tex` lines 207--216) -/

section Lem2Counterexamples

/-- Counterexample to `lem2` (`main.tex` lines 207--216) at `q = 2, n = 2, d = 1`. -/
theorem lem2_counterexample :
    Nat.card (ZMod 2) - 1 ∣ 1 ∧
      ∃ (_ : Fintype (GaloisField 2 2)ˣ),
        ∑ x : (GaloisField 2 2)ˣ, (x : GaloisField 2 2) ^ 1 ≠ -1 := by
  let _ : Fintype (GaloisField 2 2)ˣ := Fintype.ofFinite _
  refine ⟨by rw [Nat.card_zmod], inferInstance, ?_⟩
  rw [sum_units_pow_eq (GaloisField 2 2) 1, GaloisField.card 2 2 (by norm_num),
    ite_eq_right (by norm_num : ¬ (2 ^ 2 - 1 ∣ 1))]
  exact ne_comm.mp (neg_ne_zero.mpr one_ne_zero)

/-- Odd-characteristic counterexample to `lem2` (`main.tex` lines 207--216) at `q = 3, n = 2,
d = 2`. -/
theorem lem2_counterexample_odd :
    Nat.card (ZMod 3) - 1 ∣ 2 ∧
      ∃ (_ : Fintype (GaloisField 3 2)ˣ),
        ∑ x : (GaloisField 3 2)ˣ, (x : GaloisField 3 2) ^ 2 ≠ -1 := by
  let _ : Fintype (GaloisField 3 2)ˣ := Fintype.ofFinite _
  refine ⟨by rw [Nat.card_zmod], inferInstance, ?_⟩
  rw [sum_units_pow_eq (GaloisField 3 2) 2, GaloisField.card 3 2 (by norm_num),
    ite_eq_right (by norm_num : ¬ (3 ^ 2 - 1 ∣ 2))]
  exact ne_comm.mp (neg_ne_zero.mpr one_ne_zero)

end Lem2Counterexamples

/-! ### 2. Counterexamples to Full-`ΓL` `le:U_equivalence_1` and Full-`PΓL` `th:Aut` at `q = 9` -/

section CMMZQNineCounterexamples

private lemma cmmz_q9_setup :
    let F := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 12) 2
    Nat.card F = 9 ∧ Odd (Nat.card F) ∧ Nat.card F % 5 = 4 ∧
      Module.finrank F (GaloisField 3 12) = 6 ∧ ringChar F = 3 ∧
      ∃ θ : GaloisField 3 12, θ ^ 2 + θ = 1 ∧ θ ≠ -1 - θ := by
  let F := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 12) 2
  have hfinE : Module.finrank (ZMod 3) (GaloisField 3 12) = 12 :=
    GaloisField.finrank 3 (by norm_num)
  have hdvd : 2 ∣ Module.finrank (ZMod 3) (GaloisField 3 12) := by rw [hfinE]; norm_num
  have hcard : Nat.card F = 9 := by
    rw [natCard_frobeniusPow_zmod (p := 3) (n := 12) (d := 2) (by norm_num) (by norm_num)]; norm_num
  have hfin : Module.finrank F (GaloisField 3 12) = 6 := by
    have hmul := Module.finrank_mul_finrank (ZMod 3) F (GaloisField 3 12)
    rw [IntermediateField.finrank_frobeniusPow_of_dvd hdvd, hfinE] at hmul; omega
  have hch : CharP F 3 := (RingHom.charP_iff_charP (algebraMap (ZMod 3) F) 3).mp (ZMod.charP 3)
  exact ⟨hcard, by rw [hcard]; exact ⟨4, by norm_num⟩, by rw [hcard], hfin,
    CharP.eq F (ringChar.charP F) hch, exists_cmmz_root_zmod3 (by norm_num) (by norm_num)⟩

/-- Counterexample to full-`ΓL` `le:U_equivalence_1` (`main.tex` lines 289--292) at `q = 9`:
distinct roots `θ ≠ δ` of `X^2 + X - 1` give `gammaEquiv` yet `¬ galGammaEquiv` subspaces. -/
theorem cmmz_gammaEquiv_mod_five_four_counterexample :
    let F := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 12) 2
    Nat.card F = 9 ∧ Odd (Nat.card F) ∧ Nat.card F % 5 = 4 ∧
      ∃ (hn : Module.finrank F (GaloisField 3 12) = 6) (θ δ : GaloisField 3 12),
        θ ^ 2 + θ = 1 ∧ δ ^ 2 + δ = 1 ∧ θ ≠ δ ∧
          gammaEquiv F (graphSubmodule F (cmmzMap F hn θ))
            (graphSubmodule F (cmmzMap F hn δ)) ∧
          ¬ galGammaEquiv F (graphSubmodule F (cmmzMap F hn θ))
            (graphSubmodule F (cmmzMap F hn δ)) := by
  let F := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 12) 2
  obtain ⟨hcard, hodd, hmod, hfin, hchar0, θ, hθ, hne⟩ := cmmz_q9_setup
  let δ : GaloisField 3 12 := -1 - θ
  have hδ : δ ^ 2 + δ = 1 := by dsimp [δ]; linear_combination hθ
  obtain ⟨τ, hτ_mul⟩ := exists_ringAut_mul_eq_neg_one_of_char_mod_five (F := F) hodd
    (Or.inr (Or.inr (by rw [hchar0]))) hθ
  have hτ_eq : τ θ = δ :=
    (mul_eq_neg_one_iff_of_sq_add_eq_one hθ).mp (by rw [mul_comm]; exact hτ_mul)
  exact ⟨hcard, hodd, hmod, hfin, θ, δ, hθ, hδ, hne, ⟨⟨1, τ⟩, by
      rw [gammaLinearMapSubmoduleF_graphSubmodule_eq_iff, conjRingAut_cmmzMap, hτ_eq]
      intro y; simp⟩,
    fun hgal ↦ hne (cmmz_eq_of_galGammaEquiv_of_mod_five hfin hodd (Or.inr (Or.inr hmod))
      hθ hδ hgal)⟩

/-- Counterexample to full-`PΓL` `th:Aut` (`main.tex` lines 392--411) at `q = 9`:
`linearSetAutGroup` contains an anti-diagonal element `g ∈ cmmzAntiDiagAutSet` outside
`cmmzDiagAutSet`. -/
theorem cmmz_autGroup_mod_five_four_counterexample :
    let F := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 12) 2
    Nat.card F = 9 ∧ Odd (Nat.card F) ∧ Nat.card F % 5 = 4 ∧
      ∃ (hn : Module.finrank F (GaloisField 3 12) = 6) (θ : GaloisField 3 12),
        θ ^ 2 + θ = 1 ∧
          (linearSetAutGroup (GaloisField 3 12) (cmmzMap F hn θ) :
            Set (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField 3 12))) ≠
            cmmzDiagAutSet F θ ∧
          ∃ g ∈ linearSetAutGroup (GaloisField 3 12) (cmmzMap F hn θ),
            g ∈ cmmzAntiDiagAutSet F θ ∧ g ∉ cmmzDiagAutSet F θ := by
  let F := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 12) 2
  obtain ⟨hcard, hodd, hmod, hfin, hchar0, θ, hθ, _⟩ := cmmz_q9_setup
  obtain ⟨hunion, g, hgC⟩ := cmmz_autGroup_eq_union_of_char_mod_five hfin hodd
    (Or.inr (Or.inr (by rw [hchar0]))) hθ
  have hgAut : g ∈ linearSetAutGroup (GaloisField 3 12) (cmmzMap F hfin θ) := by
    rw [← SetLike.mem_coe, hunion]; exact Or.inr hgC
  have hg_notD : g ∉ cmmzDiagAutSet F θ := by
    rintro ⟨d, τ₁, _, _, hgd⟩; rcases hgC with ⟨c, τ₂, _, _, hgc⟩
    obtain ⟨_, u, hu⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp (hgc.symm.trans hgd)
    have h00 := congrArg (fun M : GL (Fin 2) (GaloisField 3 12) ↦ M.val 0 0) hu
    simp only [gl2Of_val_zero_zero, smul_gl2_val, mul_one] at h00; exact u.ne_zero h00.symm
  exact ⟨hcard, hodd, hmod, hfin, θ, hθ, fun heq ↦ hg_notD (heq ▸ hgAut), g, hgAut, hgC, hg_notD⟩

end CMMZQNineCounterexamples

/-! ### 3. Counterexamples to the Section 4 Unlabelled Lemma (`main.tex` lines 675--678) -/

section UnlabelledLemmaCounterexamples

private lemma qPolyEval_single {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (i : Fin (Module.finrank F E)) (a y : E) :
    qPolyEval F (Pi.single i a) y = a * y ^ (Nat.card F ^ i.1) := by
  rw [qPolyEval_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma cmpz_s2_s1_coeffs {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {m : ℕ} (hm : 3 ≤ m) (hn : Module.finrank F E = 2 * m) {b' b : E} {M : GL (Fin 2) E}
    {τ : RingAut E}
    (hγ : gammaLinearMapSubmoduleF F ⟨M, τ⟩
      (graphSubmodule F (cmpzMap F 2 m (by omega) b')) =
      graphSubmodule F (cmpzMap F 1 m (by omega) b)) :
    let q := Nat.card F; let b₀ := M.val 0 1; let δ' := τ b'
    M.val 0 0 = 0 ∧ M.val 1 1 = 0 ∧ b₀ ^ q + b * (b₀ * δ') ^ (q ^ (1 + m)) = 0 ∧
      (m = 3 → M.val 1 0 = (b₀ * δ') ^ q + b * b₀ ^ (q ^ (1 + m))) ∧
      (4 ≤ m → M.val 1 0 = 0) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F; have hq_def : Nat.card F = q := rfl
  set a := M.val 0 0; set b₀ := M.val 0 1; set c := M.val 1 0; set d := M.val 1 1; set δ' := τ b'
  have hfn := (gammaLinearMapSubmoduleF_graphSubmodule_eq_iff M τ _ _).mp hγ
  have hconj : conjRingAut F τ (cmpzMap F 2 m (by omega) b') = cmpzMap F 2 m (by omega) δ' := by
    ext x; simp [cmpzMap_apply (by omega : 0 < m), δ']
  rw [hconj] at hfn
  have hqpow_add : ∀ (t : ℕ) (u v : E), (u + v) ^ (q ^ t) = u ^ (q ^ t) + v ^ (q ^ t) := fun t u v ↦
    by rw [← Projectivization.qFrob_pow_apply F E t, map_add,
      Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]
  have hy_mod : ∀ (k : ℕ) (y : E), y ^ (q ^ k) = y ^ (q ^ (k % (2 * m))) := fun k y ↦ by
    simpa [hn] using pow_natCard_pow_mod (F := F) k y
  let p3m : Fin (Module.finrank F E) := ⟨(3 + m) % (2 * m), hn ▸ Nat.mod_lt _ (by omega)⟩
  let cL : Fin (Module.finrank F E) → E :=
    Pi.single ⟨0, by omega⟩ c + Pi.single ⟨2, by omega⟩ d + Pi.single ⟨2 + m, by omega⟩ (d * δ')
  let cR : Fin (Module.finrank F E) → E :=
    Pi.single ⟨1, by omega⟩ (a ^ q) +
      Pi.single ⟨3, by omega⟩ (b₀ ^ q + b * (b₀ * δ') ^ (q ^ (1 + m))) +
      Pi.single ⟨1 + m, by omega⟩ (b * a ^ (q ^ (1 + m))) +
      Pi.single p3m ((b₀ * δ') ^ q + b * b₀ ^ (q ^ (1 + m)))
  have hc_eq : cL = cR := by
    apply qPolyEval_injective F; ext y
    have hy := hfn y; simp only [cmpzMap_apply (by omega : 0 < m), hq_def, pow_one] at hy
    have hL : qPolyEval F cL y = c * y + d * (y ^ (q ^ 2) + δ' * y ^ (q ^ (2 + m))) := by
      simp only [cL, qPolyEval_add, LinearMap.add_apply, qPolyEval_single, hq_def, pow_zero,
        pow_one]; ring
    have hR : qPolyEval F cR y =
        (a * y + b₀ * (y ^ (q ^ 2) + δ' * y ^ (q ^ (2 + m)))) ^ q +
          b * (a * y + b₀ * (y ^ (q ^ 2) + δ' * y ^ (q ^ (2 + m)))) ^ (q ^ (1 + m)) := by
      simp only [cR, qPolyEval_add, LinearMap.add_apply, qPolyEval_single, hq_def, pow_one]
      have hq_add : ∀ u v : E, (u + v) ^ q = u ^ q + v ^ q := fun u v ↦ by
        simpa only [pow_one] using hqpow_add 1 u v
      have h1 : (a * y + b₀ * (y ^ (q ^ 2) + δ' * y ^ (q ^ (2 + m)))) ^ q =
          a ^ q * y ^ q + b₀ ^ q * y ^ (q ^ 3) + (b₀ * δ') ^ q * y ^ (q ^ p3m.1) := by
        rw [hq_add, mul_pow, mul_pow, hq_add, mul_pow, mul_pow, ← pow_mul, ← pow_succ,
          ← pow_mul, ← pow_succ, hy_mod (2 + m + 1) y, show 2 + m + 1 = 3 + m by omega]
        norm_num; ring
      have h2 : (a * y + b₀ * (y ^ (q ^ 2) + δ' * y ^ (q ^ (2 + m)))) ^ (q ^ (1 + m)) =
          a ^ (q ^ (1 + m)) * y ^ (q ^ (1 + m)) + b₀ ^ (q ^ (1 + m)) * y ^ (q ^ p3m.1) +
            (b₀ * δ') ^ (q ^ (1 + m)) * y ^ (q ^ 3) := by
        have h3mod : (3 + 2 * m) % (2 * m) = 3 := by
          rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
        rw [hqpow_add (1 + m), mul_pow, mul_pow, hqpow_add (1 + m), mul_pow, mul_pow, ← pow_mul,
          ← pow_add, ← pow_mul, ← pow_add, hy_mod (2 + (1 + m)) y, hy_mod (2 + m + (1 + m)) y,
          show 2 + (1 + m) = 3 + m by omega, show 2 + m + (1 + m) = 3 + 2 * m by omega, h3mod]
        ring
      rw [h1, h2]; ring
    rw [hL, hR]; exact hy
  have hp3m_gt : p3m.1 = 0 ∨ 4 ≤ p3m.1 := by
    rcases eq_or_lt_of_le hm with rfl | _ <;> [exact Or.inl (by norm_num [p3m]);
      exact Or.inr (by dsimp [p3m]; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
  have h1 := congrFun hc_eq ⟨1, by omega⟩; have h2 := congrFun hc_eq ⟨2, by omega⟩
  have h3 := congrFun hc_eq ⟨3, by omega⟩; have h0 := congrFun hc_eq ⟨0, by omega⟩
  simp only [cL, cR, Pi.add_apply, Pi.single_apply, Fin.ext_iff] at h1 h2 h3 h0
  norm_num at h1 h2 h3 h0
  rw [ite_eq_right (by omega : m ≠ 0), ite_eq_right (by omega : 1 ≠ 2 + m),
    ite_eq_right (by omega : 1 ≠ p3m.1)] at h1
  rw [ite_eq_right (by omega : m ≠ 0), ite_eq_right (by omega : 2 ≠ 1 + m),
    ite_eq_right (by omega : 2 ≠ p3m.1)] at h2
  rw [ite_eq_right (by omega : 3 ≠ 2 + m), ite_eq_right (by omega : 3 ≠ 1 + m),
    ite_eq_right (by omega : 3 ≠ p3m.1)] at h3
  rw [ite_eq_right (by omega : 0 ≠ 2 + m), ite_eq_right (by omega : 0 ≠ 1 + m)] at h0
  simp only [add_zero, zero_add] at h1 h2 h3 h0
  refine ⟨(pow_eq_zero_iff (Finite.card_pos (α := F)).ne').mp h1.symm, h2, h3.symm, ?_, ?_⟩
  · rintro rfl; have hp0 : p3m.1 = 0 := by norm_num [p3m]
    simpa [hp0] using h0
  · intro hm4; have hp0 : p3m.1 ≠ 0 := by dsimp [p3m]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa [hp0.symm] using h0

/-- Counterexample Part A to the Section 4 unlabelled lemma (`main.tex` lines 675--678) at
`m = 3, s = 2, b' = 1` (`N(b') = 1`). -/
theorem cmpz_unlabelled_lemma_norm_one_counterexample :
    ∃ hn : Module.finrank (ZMod 2) (GaloisField 2 6) = 6,
      Nat.Coprime 2 3 ∧ (1 : GaloisField 2 6) ≠ 0 ∧
      Algebra.norm (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3)
        (1 : GaloisField 2 6) = 1 ∧
      ∀ b : GaloisField 2 6,
        ¬ gammaEquiv (ZMod 2) (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 2 3 (by omega) 1))
            (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 1 3 (by omega) b)) ∧
          ∀ M : GL (Fin 2) (GaloisField 2 6),
            gammaLinearMapSubmoduleF (ZMod 2) ⟨M, 1⟩
              (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 2 3 (by omega) 1)) ≠
              graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 1 3 (by omega) b) := by
  have hn : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 := GaloisField.finrank 2 (by norm_num)
  refine ⟨hn, by decide, one_ne_zero, map_one _, fun b ↦ ?_⟩
  have hng : ¬ gammaEquiv (ZMod 2)
      (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 2 3 (by omega) 1))
      (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 1 3 (by omega) b)) := by
    rintro ⟨⟨M, τ⟩, hγ⟩
    obtain ⟨_, hd, h3, hm3, _⟩ := cmpz_s2_s1_coeffs (m := 3) (le_refl 3) hn hγ
    have hc0 : M.val 1 0 = 0 := by
      rw [hm3 rfl, map_one, mul_one]; rw [map_one, mul_one] at h3; exact h3
    have hdet := gl2_det_ne_zero M; rw [hd, hc0, mul_zero, mul_zero, sub_self] at hdet
    exact hdet rfl
  exact ⟨hng, fun M hM ↦ hng ⟨⟨M, 1⟩, hM⟩⟩

/-- Counterexample Part B to the Section 4 unlabelled lemma (`main.tex` lines 675--678) at
`m = 3, s = 2, b' = 0`. -/
theorem cmpz_unlabelled_lemma_zero_counterexample :
    ∃ hn : Module.finrank (ZMod 2) (GaloisField 2 6) = 6,
      Nat.Coprime 2 3 ∧
      ∀ b : GaloisField 2 6,
        ¬ gammaEquiv (ZMod 2) (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 2 3 (by omega) 0))
            (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 1 3 (by omega) b)) ∧
          ∀ M : GL (Fin 2) (GaloisField 2 6),
            gammaLinearMapSubmoduleF (ZMod 2) ⟨M, 1⟩
              (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 2 3 (by omega) 0)) ≠
              graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 1 3 (by omega) b) := by
  have hn : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 := GaloisField.finrank 2 (by norm_num)
  refine ⟨hn, by decide, fun b ↦ ?_⟩
  have hng : ¬ gammaEquiv (ZMod 2)
      (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 2 3 (by omega) 0))
      (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 1 3 (by omega) b)) := by
    rintro ⟨⟨M, τ⟩, hγ⟩
    obtain ⟨ha0, _, h3, _, _⟩ := cmpz_s2_s1_coeffs (m := 3) (le_refl 3) hn hγ
    rw [map_zero, mul_zero, zero_pow (by rw [Nat.card_zmod]; positivity), mul_zero,
      add_zero] at h3
    have hb0 : M.val 0 1 = 0 := (pow_eq_zero_iff (by rw [Nat.card_zmod]; norm_num)).mp h3
    have hdet := gl2_det_ne_zero M; rw [ha0, hb0, zero_mul, zero_mul, sub_self] at hdet
    exact hdet rfl
  exact ⟨hng, fun M hM ↦ hng ⟨⟨M, 1⟩, hM⟩⟩

/-- Counterexample Part C to the Section 4 unlabelled lemma (`main.tex` lines 675--678) at
`m = 5, s = 2` (`gcd(2, 5) = 1`, `b' ≠ 0`, `N(b') ≠ 1`). -/
theorem cmpz_unlabelled_lemma_coprime_m5_counterexample :
    ∃ (hn : Module.finrank (ZMod 2) (GaloisField 2 10) = 10) (b' : GaloisField 2 10),
      Nat.Coprime 2 5 ∧ b' ≠ 0 ∧
      Algebra.norm (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 10) 5) b' ≠ 1 ∧
      ∀ b : GaloisField 2 10,
        ¬ gammaEquiv (ZMod 2) (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 2 5 (by omega) b'))
            (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 1 5 (by omega) b)) ∧
          ∀ M : GL (Fin 2) (GaloisField 2 10),
            gammaLinearMapSubmoduleF (ZMod 2) ⟨M, 1⟩
              (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 2 5 (by omega) b')) ≠
              graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 1 5 (by omega) b) := by
  have hn : Module.finrank (ZMod 2) (GaloisField 2 10) = 10 := GaloisField.finrank 2 (by norm_num)
  let K := IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 10) 5
  have hcardK := natCard_frobeniusPow_zmod (p := 2) (n := 10) (d := 5) (by norm_num) (by norm_num)
  obtain ⟨y, hy0, hy1⟩ := exists_ne_zero_ne_one_of_two_lt_card (K := K) (by rw [hcardK]; norm_num)
  obtain ⟨b', hb'⟩ := FiniteField.norm_surjective K (GaloisField 2 10) y
  have hb'0 : b' ≠ 0 := by rintro rfl; rw [Algebra.norm_zero] at hb'; exact hy0 hb'.symm
  refine ⟨hn, b', by decide, hb'0, by rw [hb']; exact hy1, fun b ↦ ?_⟩
  have hng : ¬ gammaEquiv (ZMod 2)
      (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 2 5 (by omega) b'))
      (graphSubmodule (ZMod 2) (cmpzMap (ZMod 2) 1 5 (by omega) b)) := by
    rintro ⟨⟨M, τ⟩, hγ⟩
    obtain ⟨_, hd, _, _, hm4⟩ := cmpz_s2_s1_coeffs (m := 5) (by norm_num) hn hγ
    have hdet := gl2_det_ne_zero M
    rw [hd, hm4 (by norm_num), mul_zero, mul_zero, sub_self] at hdet; exact hdet rfl
  exact ⟨hng, fun M hM ↦ hng ⟨⟨M, 1⟩, hM⟩⟩

end UnlabelledLemmaCounterexamples

/-! ### 4. Counterexamples to Lemma `d=0`, `th:Aut_6`, and `th:Aut_8` -/

section LemmaDZeroAndAutCounterexamples

private lemma cmpz_char2_one_stabilizer {m : ℕ} (hm2 : 2 ≤ m) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] [Finite E] (hn : Module.finrank (ZMod 2) E = 2 * m) :
    let hsm : 1 + m < Module.finrank (ZMod 2) E := by omega
    let f := cmpzMap (ZMod 2) 1 m hsm (1 : E)
    let M : GL (Fin 2) E := gl2Of 1 1 0 1 (by norm_num)
    (∀ y : E, y ≠ 0 → M.val 0 0 * y + M.val 0 1 * f y ≠ 0) ∧
      ({z : E | ∃ y : E, y ≠ 0 ∧
        (M.val 1 0 * y + M.val 1 1 * f y) / (M.val 0 0 * y + M.val 0 1 * f y) = z} =
        slopeSet f) ∧
      Matrix.mkProjectiveGammaLinear 2 E ⟨M, 1⟩ ∈ linearSetAutGroup E f := by
  intro hsm f M
  have h2E : (2 : E) = 0 := by simpa using cast_eq_zero_of_dvd_in_zmod_alg (p := 2) (E := E) dvd_rfl
  have hadd_self : ∀ u : E, u + u = 0 := fun u ↦ by rw [← two_mul, h2E, zero_mul]
  have hadd_frob : ∀ (t : ℕ) (u v : E), (u + v) ^ (2 ^ t) = u ^ (2 ^ t) + v ^ (2 ^ t) := fun t u v ↦
    by rw [← Nat.card_zmod 2, ← Projectivization.qFrob_pow_apply (ZMod 2) E t, map_add,
      Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]
  have hf_apply : ∀ x : E, f x = x ^ 2 + x ^ (2 ^ (1 + m)) := fun x ↦ by
    dsimp [f]; rw [cmpzMap_apply (by omega : 0 < m), Nat.card_zmod 2, pow_one, one_mul]
  have hf_pow_m : ∀ x : E, (f x) ^ (2 ^ m) = f x := fun x ↦ by
    have hmod : (x ^ (2 ^ (1 + m))) ^ (2 ^ m) = x ^ 2 := by
      rw [← pow_mul, ← pow_add, ← Nat.card_zmod 2, show 1 + m + m = 2 * m + 1 by omega, ← hn]
      simpa [Nat.mod_eq_of_lt (by omega : 1 < Module.finrank (ZMod 2) E)] using
        pow_natCard_pow_mod (F := ZMod 2) (Module.finrank (ZMod 2) E + 1) x
    rw [hf_apply, hadd_frob m, show (x ^ 2) ^ (2 ^ m) = x ^ (2 ^ (1 + m)) by
      rw [← pow_mul, pow_add, pow_one], hmod, add_comm]
  have hf_inv : ∀ x : E, f (x + f x) = f x := fun x ↦ by
    have hf_pow_1m : (f x) ^ (2 ^ (1 + m)) = (f x) ^ 2 := by
      rw [show 1 + m = m + 1 by omega, pow_succ, pow_mul, hf_pow_m x]
    rw [hf_apply (x + f x), show (x + f x) ^ 2 = x ^ 2 + f x ^ 2 by
      simpa only [pow_one] using hadd_frob 1 x (f x), hadd_frob (1 + m), hf_pow_1m]
    calc (x ^ 2 + f x ^ 2) + (x ^ (2 ^ (1 + m)) + f x ^ 2)
        = (x ^ 2 + x ^ (2 ^ (1 + m))) + (f x ^ 2 + f x ^ 2) := by ring
      _ = f x := by rw [hf_apply, hadd_self, add_zero]
  let T : E → E := fun x ↦ x + f x
  have hTT : ∀ x : E, T (T x) = x := fun x ↦ by
    dsimp [T]; rw [hf_inv x, add_assoc, hadd_self, add_zero]
  have hT_ne0 : ∀ {x : E}, x ≠ 0 → T x ≠ 0 := fun {x} hx0 h0 ↦ by
    apply hx0; have hT0 : T 0 = 0 := by simp [T, map_zero]
    rw [← hTT x, h0, hT0]
  have hdenom : ∀ y : E, y ≠ 0 → M.val 0 0 * y + M.val 0 1 * f y ≠ 0 := fun y hy0 ↦ by
    simpa [M, T] using hT_ne0 hy0
  have hslope : {z : E | ∃ y : E, y ≠ 0 ∧
      (M.val 1 0 * y + M.val 1 1 * f y) / (M.val 0 0 * y + M.val 0 1 * f y) = z} = slopeSet f := by
    ext z; simp only [Set.mem_ofPred_eq, mem_slopeSet_iff, M, gl2Of_val_zero_zero,
      gl2Of_val_zero_one, gl2Of_val_one_zero, gl2Of_val_one_one, zero_mul, one_mul, zero_add]
    constructor
    · rintro ⟨y, hy0, rfl⟩; exact ⟨T y, hT_ne0 hy0, by rw [hf_inv y]⟩
    · rintro ⟨x, hx0, rfl⟩; refine ⟨T x, hT_ne0 hx0, ?_⟩
      change f (T x) / T (T x) = f x / x; rw [hf_inv x, hTT x]
  have hmem : Matrix.mkProjectiveGammaLinear 2 E ⟨M, 1⟩ ∈ linearSetAutGroup E f := by
    rw [mem_linearSetAutGroup_iff, pglAct_qLinearSet_eq_iff,
      show conjRingAut (ZMod 2) (1 : RingAut E) f = f from by ext x; rfl]
    exact ⟨hdenom, hslope⟩
  exact ⟨hdenom, hslope, hmem⟩

/-- Counterexample to Lemma `d=0` (`main.tex` lines 751--763) at `m = 3, N(δ) = N(θ) = 1`. -/
theorem lemma_d_eq_zero_norm_one_m3_counterexample :
    ∃ (hn : Module.finrank (ZMod 2) (GaloisField 2 6) = 6)
      (M : GL (Fin 2) (GaloisField 2 6)),
      Nat.Coprime 3 1 ∧ M.val 0 1 = 1 ∧
      Algebra.norm (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3)
        (1 : GaloisField 2 6) = 1 ∧
      (∀ x : GaloisField 2 6, x ≠ 0 →
        M.val 0 0 * x + M.val 0 1 * cmpzMap (ZMod 2) 1 3 (by omega) 1 x ≠ 0) ∧
      {z : GaloisField 2 6 | ∃ x : GaloisField 2 6, x ≠ 0 ∧
        x ^ (2 ^ 1 - 1) + 1 * x ^ (2 ^ (1 + 3) - 1) = z} =
        {z : GaloisField 2 6 | ∃ x : GaloisField 2 6, x ≠ 0 ∧
          (M.val 1 0 * x + M.val 1 1 * cmpzMap (ZMod 2) 1 3 (by omega) 1 x) /
            (M.val 0 0 * x + M.val 0 1 * cmpzMap (ZMod 2) 1 3 (by omega) 1 x) = z} ∧
      M.val 0 0 ≠ 0 ∧ M.val 1 1 ≠ 0 := by
  have hn : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨hdenom, hslope, _⟩ := cmpz_char2_one_stabilizer (m := 3) (by norm_num) hn
  refine ⟨hn, gl2Of 1 1 0 1 (by norm_num), by decide, rfl, map_one _, hdenom, ?_,
    one_ne_zero, one_ne_zero⟩
  have hfx : ∀ x : GaloisField 2 6, x ≠ 0 →
      cmpzMap (ZMod 2) 1 3 (by omega) (1 : GaloisField 2 6) x / x =
        x ^ (2 ^ 1 - 1) + 1 * x ^ (2 ^ (1 + 3) - 1) := fun x hx0 ↦ by
    rw [cmpzMap_apply (by norm_num : 0 < 3), Nat.card_zmod 2, one_mul, add_div]
    norm_num; congr 1 <;> exact div_eq_of_eq_mul hx0 (by ring)
  rw [hslope]; ext z; simp only [mem_slopeSet_iff, Set.mem_ofPred_eq]
  exact exists_congr fun x ↦ and_congr_right fun hx0 ↦ by rw [hfx x hx0]

/-- Counterexample to Lemma `d=0` (`main.tex` lines 751--763) at `m = 2`. -/
theorem lemma_d_eq_zero_m2_counterexample :
    ∃ (hn : Module.finrank (ZMod 2) (GaloisField 2 4) = 4)
      (M : GL (Fin 2) (GaloisField 2 4)),
      Nat.Coprime 2 1 ∧ M.val 0 1 = 1 ∧
      (∀ x : GaloisField 2 4, x ≠ 0 →
        M.val 0 0 * x + M.val 0 1 * cmpzMap (ZMod 2) 1 2 (by omega) 1 x ≠ 0) ∧
      pglAct (Matrix.mkProjectiveGammaLinear 2 (GaloisField 2 4) ⟨M, 1⟩) ''
        qLinearSet (GaloisField 2 4) (cmpzMap (ZMod 2) 1 2 (by omega) 1) =
        qLinearSet (GaloisField 2 4) (cmpzMap (ZMod 2) 1 2 (by omega) 1) ∧
      M.val 0 0 ≠ 0 ∧ M.val 1 1 ≠ 0 := by
  have hn : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨hdenom, _, hmem⟩ := cmpz_char2_one_stabilizer (m := 2) (le_refl 2) hn
  exact ⟨hn, gl2Of 1 1 0 1 (by norm_num), by decide, rfl, hdenom,
    (mem_linearSetAutGroup_iff _ _).mp hmem, one_ne_zero, one_ne_zero⟩

/-- Failure of the `k = s₂` proof equation `r_k * r_{2m-k}^{q^k} = 0` (`main.tex` line 795) at
`m = 2` (`F = ZMod 3`, `E = GaloisField 3 4`). -/
theorem lemma_d_eq_zero_m2_proof_step_counterexample :
    ∃ (hn : Module.finrank (ZMod 3) (GaloisField 3 4) = 4) (δ : GaloisField 3 4),
      δ ≠ 0 ∧
      Algebra.norm (IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2) δ ≠ 1 ∧
      qCoeffs (ZMod 3) (cmpzMap (ZMod 3) 1 2 (by omega) δ) ⟨1, by omega⟩ *
        qCoeffs (ZMod 3) (cmpzMap (ZMod 3) 1 2 (by omega) δ) ⟨4 - 1, by omega⟩ ^
          (Nat.card (ZMod 3) ^ 1) ≠ 0 := by
  have hn : Module.finrank (ZMod 3) (GaloisField 3 4) = 4 := GaloisField.finrank 3 (by norm_num)
  let K := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 4) 2
  have hcardK := natCard_frobeniusPow_zmod (p := 3) (n := 4) (d := 2) (by norm_num) (by norm_num)
  obtain ⟨y, hy0, hy1⟩ := exists_ne_zero_ne_one_of_two_lt_card (K := K) (by rw [hcardK]; norm_num)
  obtain ⟨δ, hδ⟩ := FiniteField.norm_surjective K (GaloisField 3 4) y
  have hδ0 : δ ≠ 0 := fun h0 ↦ hy0 (by rw [h0, Algebra.norm_zero] at hδ; exact hδ.symm)
  exact ⟨hn, δ, hδ0, by rw [hδ]; exact hy1, by simp only [qCoeffs_cmpzMap]; norm_num; exact hδ0⟩

private lemma mk_upper_triangular_not_diag_or_antidiag {E : Type*} [Field E] :
    let g := Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 1 0 1 (by norm_num), 1⟩
    (¬ ∃ (M' : GL (Fin 2) E) (τ : RingAut E), M'.val 0 1 = 0 ∧
      g = Matrix.mkProjectiveGammaLinear 2 E ⟨M', τ⟩) ∧
    (¬ ∃ (M' : GL (Fin 2) E) (τ : RingAut E), M'.val 0 0 = 0 ∧ M'.val 1 1 = 0 ∧
      g = Matrix.mkProjectiveGammaLinear 2 E ⟨M', τ⟩) := by
  intro g; constructor <;> rintro ⟨M', τ, h0, heq⟩
  · obtain ⟨_, u, hu⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp heq
    have h := congrArg (fun N : GL (Fin 2) E ↦ N.val 0 1) hu
    simp only [gl2Of_val_zero_one, smul_gl2_val, h0, mul_zero] at h; exact one_ne_zero h
  · obtain ⟨_, u, hu⟩ := (mkProjectiveGammaLinear_eq_iff _ _ _ _).mp heq.2
    have h := congrArg (fun N : GL (Fin 2) E ↦ N.val 0 0) hu
    simp only [gl2Of_val_zero_zero, smul_gl2_val, h0, mul_zero] at h; exact one_ne_zero h

/-- Counterexample to `th:Aut_6` (`main.tex` lines 936--956) at `N(θ) = 1`. -/
theorem cmpz6_autGroup_norm_one_counterexample :
    ∃ (hn : Module.finrank (ZMod 2) (GaloisField 2 6) = 6)
      (g : Matrix.ProjectiveGammaLinearGroup 2 (GaloisField 2 6)),
      (1 : GaloisField 2 6) ≠ 0 ∧
      Algebra.norm (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 6) 3)
        (1 : GaloisField 2 6) = 1 ∧
      g ∈ linearSetAutGroup (GaloisField 2 6) (cmpzMap (ZMod 2) 1 3 (by omega) 1) ∧
      (¬ ∃ (M' : GL (Fin 2) (GaloisField 2 6)) (τ : RingAut (GaloisField 2 6)),
        M'.val 0 1 = 0 ∧ g = Matrix.mkProjectiveGammaLinear 2 (GaloisField 2 6) ⟨M', τ⟩) ∧
      (¬ ∃ (M' : GL (Fin 2) (GaloisField 2 6)) (τ : RingAut (GaloisField 2 6)),
        M'.val 0 0 = 0 ∧ M'.val 1 1 = 0 ∧
          g = Matrix.mkProjectiveGammaLinear 2 (GaloisField 2 6) ⟨M', τ⟩) := by
  have hn : Module.finrank (ZMod 2) (GaloisField 2 6) = 6 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨_, _, hmem⟩ := cmpz_char2_one_stabilizer (m := 3) (by norm_num) hn
  obtain ⟨hnd, hna⟩ := mk_upper_triangular_not_diag_or_antidiag (E := GaloisField 2 6)
  exact ⟨hn, _, one_ne_zero, map_one _, hmem, hnd, hna⟩

/-- Counterexample to `th:Aut_8` (`main.tex` lines 1134--1154) at `N(θ) = 1`. -/
theorem cmpz8_autGroup_norm_one_counterexample :
    ∃ (hn : Module.finrank (ZMod 2) (GaloisField 2 8) = 8)
      (g : Matrix.ProjectiveGammaLinearGroup 2 (GaloisField 2 8)),
      (1 : GaloisField 2 8) ≠ 0 ∧
      Algebra.norm (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 8) 4)
        (1 : GaloisField 2 8) = 1 ∧
      g ∈ linearSetAutGroup (GaloisField 2 8) (cmpzMap (ZMod 2) 1 4 (by omega) 1) ∧
      (¬ ∃ (M' : GL (Fin 2) (GaloisField 2 8)) (τ : RingAut (GaloisField 2 8)),
        M'.val 0 1 = 0 ∧ g = Matrix.mkProjectiveGammaLinear 2 (GaloisField 2 8) ⟨M', τ⟩) ∧
      (¬ ∃ (M' : GL (Fin 2) (GaloisField 2 8)) (τ : RingAut (GaloisField 2 8)),
        M'.val 0 0 = 0 ∧ M'.val 1 1 = 0 ∧
          g = Matrix.mkProjectiveGammaLinear 2 (GaloisField 2 8) ⟨M', τ⟩) := by
  have hn : Module.finrank (ZMod 2) (GaloisField 2 8) = 8 := GaloisField.finrank 2 (by norm_num)
  obtain ⟨_, _, hmem⟩ := cmpz_char2_one_stabilizer (m := 4) (by norm_num) hn
  obtain ⟨hnd, hna⟩ := mk_upper_triangular_not_diag_or_antidiag (E := GaloisField 2 8)
  exact ⟨hn, _, one_ne_zero, map_one _, hmem, hnd, hna⟩

end LemmaDZeroAndAutCounterexamples

/-! ### 5. Non-Vacuity and Joint-Satisfiability Witnesses on `GaloisField` -/

section NonVacuityWitnesses

/-- CMMZ family joint-satisfiability witness for `q = 3` (`q % 5 = 3`). -/
theorem cmmz_mod_five_three_witness :
    Odd (Nat.card (ZMod 3)) ∧ Nat.card (ZMod 3) % 5 = 3 ∧ ringChar (ZMod 3) % 5 = 3 ∧
      ∃ (hn : Module.finrank (ZMod 3) (GaloisField 3 6) = 6) (θ δ : GaloisField 3 6),
        θ ^ 2 + θ = 1 ∧ δ ^ 2 + δ = 1 ∧ θ ≠ δ ∧
          galGammaEquiv (ZMod 3) (graphSubmodule (ZMod 3) (cmmzMap (ZMod 3) hn θ))
            (graphSubmodule (ZMod 3) (cmmzMap (ZMod 3) hn δ)) ∧
          (cmmzRelAntiDiagAutSet (ZMod 3) θ).Nonempty ∧
          (linearSetAutGroup (GaloisField 3 6) (cmmzMap (ZMod 3) hn θ) :
            Set (Matrix.ProjectiveGammaLinearGroup 2 (GaloisField 3 6))) =
            cmmzDiagAutSet (ZMod 3) θ ∪ cmmzAntiDiagAutSet (ZMod 3) θ := by
  have hodd : Odd (Nat.card (ZMod 3)) := by rw [Nat.card_zmod]; exact ⟨1, by norm_num⟩
  have hmod : Nat.card (ZMod 3) % 5 = 3 := by rw [Nat.card_zmod]
  have hn : Module.finrank (ZMod 3) (GaloisField 3 6) = 6 := GaloisField.finrank 3 (by norm_num)
  obtain ⟨θ, hθ, hne⟩ := exists_cmmz_root_zmod3 (n := 6) (by norm_num) (by norm_num)
  let δ : GaloisField 3 6 := -1 - θ
  have hδ : δ ^ 2 + δ = 1 := by dsimp [δ]; linear_combination hθ
  exact ⟨hodd, hmod, by rw [ZMod.ringChar_zmod_n], hn, θ, δ, hθ, hδ, hne,
    cmmz_galGammaEquiv_of_mod_five_two_three hn hodd (Or.inr hmod) hθ hδ,
    cmmzRelAntiDiagAutSet_nonempty_of_mod_five hodd (Or.inr (Or.inr hmod)) hθ,
    cmmz_autGroup_eq_union hn hodd hθ⟩

/-- CMMZ family joint-satisfiability witness for `q = 5` (`q % 5 = 0`, unique root `θ = 2`). -/
theorem cmmz_mod_five_zero_witness :
    ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite E)
      (hn : Module.finrank F E = 6),
      Odd (Nat.card F) ∧ Nat.card F % 5 = 0 ∧ ringChar F % 5 = 0 ∧
      ∃ θ : E, θ ^ 2 + θ = 1 ∧ (cmmzAntiDiagAutSet F θ).Nonempty ∧
        (linearSetAutGroup E (cmmzMap F hn θ) :
          Set (Matrix.ProjectiveGammaLinearGroup 2 E)) =
          cmmzDiagAutSet F θ ∪ cmmzAntiDiagAutSet F θ := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let E := GaloisField 5 6
  have hn : Module.finrank (ZMod 5) E = 6 := GaloisField.finrank 5 (by norm_num)
  have hodd : Odd (Nat.card (ZMod 5)) := by rw [Nat.card_zmod]; exact ⟨2, by norm_num⟩
  have hchar : ringChar (ZMod 5) % 5 = 0 := by rw [ZMod.ringChar_zmod_n]
  have h5E : (5 : E) = 0 := by simpa using cast_eq_zero_of_dvd_in_zmod_alg (p := 5) (E := E) dvd_rfl
  have hθ : (2 : E) ^ 2 + (2 : E) = 1 := by linear_combination h5E
  obtain ⟨haut, hanti⟩ := cmmz_autGroup_eq_union_of_char_mod_five hn hodd (Or.inl hchar) hθ
  exact ⟨ZMod 5, E, inferInstance, inferInstance, inferInstance, inferInstance, hn, hodd,
    by rw [Nat.card_zmod], hchar, 2, hθ, hanti, haut⟩

/-- CMMZ family joint-satisfiability witness for `q = 11` (`q % 5 = 1`, `θ = 3`, `δ = 7`). -/
theorem cmmz_mod_five_one_witness :
    ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite E)
      (hn : Module.finrank F E = 6),
      Odd (Nat.card F) ∧ Nat.card F % 5 = 1 ∧ ringChar F % 5 = 1 ∧
      ∃ θ δ : E, θ ^ 2 + θ = 1 ∧ δ ^ 2 + δ = 1 ∧ θ ≠ δ ∧
        ¬ gammaEquiv F (graphSubmodule F (cmmzMap F hn θ))
          (graphSubmodule F (cmmzMap F hn δ)) ∧
        pglEquiv (qLinearSet E (cmmzMap F hn θ)) (qLinearSet E (cmmzMap F hn δ)) ∧
        (linearSetAutGroup E (cmmzMap F hn θ) :
          Set (Matrix.ProjectiveGammaLinearGroup 2 E)) = cmmzDiagAutSet F θ := by
  have _ : Fact (Nat.Prime 11) := ⟨by decide⟩; let E := GaloisField 11 6
  have hn : Module.finrank (ZMod 11) E = 6 := GaloisField.finrank 11 (by norm_num)
  have hodd : Odd (Nat.card (ZMod 11)) := by rw [Nat.card_zmod]; exact ⟨5, by norm_num⟩
  have hchar : ringChar (ZMod 11) % 5 = 1 := by rw [ZMod.ringChar_zmod_n]
  have h11E : (11 : E) = 0 := by
    simpa using cast_eq_zero_of_dvd_in_zmod_alg (p := 11) (E := E) dvd_rfl
  have hθ : (3 : E) ^ 2 + (3 : E) = 1 := by linear_combination h11E
  have hδ : (7 : E) ^ 2 + (7 : E) = 1 := by linear_combination 5 * h11E
  have hne : (3 : E) ≠ 7 := fun heq ↦ (by norm_num : ¬ (11 ∣ 4))
    (natCast_eq_zero_of_algebraMap_zmod (p := 11) (n := 4) (by norm_num; linear_combination -heq))
  exact ⟨ZMod 11, E, inferInstance, inferInstance, inferInstance, inferInstance, hn, hodd,
    by rw [Nat.card_zmod], hchar, 3, 7, hθ, hδ, hne,
    fun hγ ↦ hne (cmmz_eq_of_gammaEquiv_of_char_mod_five hn hodd (Or.inr (Or.inl hchar)) hθ hδ hγ),
    cmmz_pglEquiv hn hodd hθ hδ,
    cmmz_autGroup_eq_diag_of_char_mod_five hn hodd (Or.inl hchar) hθ⟩

/-- CMPZ `m = 3` non-vacuity witness over `ZMod 3` and `GaloisField 3 6`. -/
theorem cmpz6_non_vacuity_witness :
    Module.finrank (ZMod 3) (GaloisField 3 6) = 2 * 3 ∧
      ∃ θ : GaloisField 3 6, θ ≠ 0 ∧
        Algebra.norm (IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 6) 3) θ ≠ 1 := by
  have hn : Module.finrank (ZMod 3) (GaloisField 3 6) = 2 * 3 := GaloisField.finrank 3 (by norm_num)
  let K := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 6) 3
  have hcardK := natCard_frobeniusPow_zmod (p := 3) (n := 6) (d := 3) (by norm_num) (by norm_num)
  obtain ⟨y, hy0, hy1⟩ := exists_ne_zero_ne_one_of_two_lt_card (K := K) (by rw [hcardK]; norm_num)
  obtain ⟨θ, hθ⟩ := FiniteField.norm_surjective K (GaloisField 3 6) y
  exact ⟨hn, θ, fun h0 ↦ hy0 (by rw [h0, Algebra.norm_zero] at hθ; exact hθ.symm),
    by rw [hθ]; exact hy1⟩

/-- CMPZ `m = 3` scattered-regime witness (`q = 5 > 4`, `θ ∈ F_{q^2}^*`, `N(θ) ≠ 1`). -/
theorem cmpz6_scattered_witness :
    ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite F) (_ : Finite E),
      Module.finrank F E = 2 * 3 ∧ 4 < Nat.card F ∧
      ∃ θ : E, θ ∈ IntermediateField.frobeniusPow F E 2 ∧ θ ≠ 0 ∧
        Algebra.norm (IntermediateField.frobeniusPow F E 3) θ ≠ 1 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩; let E := GaloisField 5 6
  have hn : Module.finrank (ZMod 5) E = 2 * 3 := GaloisField.finrank 5 (by norm_num)
  let K₂ := IntermediateField.frobeniusPow (ZMod 5) E 2
  let K₃ := IntermediateField.frobeniusPow (ZMod 5) E 3
  obtain ⟨θ₀, hθ₀⟩ := FiniteField.norm_surjective (ZMod 5) K₂ (2 : ZMod 5)
  let θ : E := (θ₀ : E)
  have hcardK₂ := natCard_frobeniusPow_zmod (p := 5) (n := 6) (d := 2) (by norm_num) (by norm_num)
  have hθ_norm2 : θ ^ 6 = (2 : E) := by
    have halg := congrArg (algebraMap K₂ E)
      (FiniteField.algebraMap_norm_eq_pow (K := ZMod 5) (K' := K₂) (x := θ₀))
    rw [hθ₀, hcardK₂, Nat.card_zmod, ← IsScalarTower.algebraMap_apply (ZMod 5) K₂ E,
      map_ofNat, map_pow] at halg
    norm_num at halg; exact halg.symm
  have h2E : (2 : E) ≠ 0 := fun h0 ↦ (by norm_num : ¬ (5 ∣ 2))
    (natCast_eq_zero_of_algebraMap_zmod (p := 5) (n := 2) (by simpa using h0))
  have h1E : (2 : E) ≠ 1 := fun h1 ↦ (by norm_num : ¬ (5 ∣ 1))
    (natCast_eq_zero_of_algebraMap_zmod (p := 5) (n := 1) (E := E)
      (by rw [Nat.cast_one]; linear_combination h1))
  have hθ_q2 : θ ^ (5 ^ 2) = θ := by
    simpa [Nat.card_zmod] using IntermediateField.mem_frobeniusPow.mp θ₀.2
  have hθ_norm3 : algebraMap K₃ E (Algebra.norm K₃ θ) = 2 := by
    rw [algebraMap_norm_frobeniusPow_half (F := ZMod 5) (E := E) (m := 3) (by norm_num) hn,
      Nat.card_zmod, pow_succ, show (5 ^ 3 : ℕ) = 5 ^ 2 * 5 by norm_num, pow_mul, hθ_q2, ← pow_succ]
    exact hθ_norm2
  exact ⟨ZMod 5, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hn,
    by rw [Nat.card_zmod]; norm_num, θ, θ₀.2, fun h0 ↦ h2E (by simpa [h0] using hθ_norm2.symm),
    fun h1 ↦ h1E (by rw [h1, map_one] at hθ_norm3; exact hθ_norm3.symm)⟩

/-- CMPZ `m = 4` scattered-regime witness (`ZMod 3`, `GaloisField 3 8`, `θ^2 = -1`, `N(θ) ≠ 1`). -/
theorem cmpz8_non_vacuity_witness :
    Module.finrank (ZMod 3) (GaloisField 3 8) = 2 * 4 ∧ Odd (Nat.card (ZMod 3)) ∧
      ∃ θ : GaloisField 3 8, θ ≠ 0 ∧ θ ^ 2 = -1 ∧
        Algebra.norm (IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 8) 4) θ ≠ 1 := by
  have hn : Module.finrank (ZMod 3) (GaloisField 3 8) = 2 * 4 := GaloisField.finrank 3 (by norm_num)
  let K₂ := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 8) 2
  let K₄ := IntermediateField.frobeniusPow (ZMod 3) (GaloisField 3 8) 4
  have hcardK₂ := natCard_frobeniusPow_zmod (p := 3) (n := 8) (d := 2) (by norm_num) (by norm_num)
  have hcharK₂ : ringChar K₂ ≠ 2 := by
    rw [CharP.eq K₂ (ringChar.charP K₂)
      ((RingHom.charP_iff_charP (algebraMap (ZMod 3) K₂) 3).mp (ZMod.charP 3))]; norm_num
  obtain ⟨u, hu⟩ : IsSquare (-1 : K₂) := by
    let _ : Fintype K₂ := Fintype.ofFinite K₂
    rw [FiniteField.isSquare_iff hcharK₂ (neg_ne_zero.mpr one_ne_zero),
      ← Nat.card_eq_fintype_card, hcardK₂]; norm_num
  let θ : GaloisField 3 8 := (u : GaloisField 3 8)
  have hθ_sq : θ ^ 2 = -1 := by
    have hu' : ((u * u : K₂) : GaloisField 3 8) = -1 := by rw [← hu]; simp
    simpa [θ, sq] using hu'
  have hnorm_val : algebraMap K₄ (GaloisField 3 8) (Algebra.norm K₄ θ) = -1 := by
    rw [algebraMap_norm_frobeniusPow_half (F := ZMod 3) (E := GaloisField 3 8) (m := 4)
      (by norm_num) hn, Nat.card_zmod, show 3 ^ 4 + 1 = 2 * 41 by norm_num, pow_mul, hθ_sq]
    norm_num
  exact ⟨hn, by rw [Nat.card_zmod]; exact ⟨1, by norm_num⟩, θ, fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero] at hθ_sq; exact one_ne_zero (neg_eq_zero.mp hθ_sq.symm),
    hθ_sq, fun h1 ↦ by
      rw [h1, map_one] at hnorm_val
      have h2E : ((2 : ℕ) : GaloisField 3 8) = 0 := by norm_num; linear_combination hnorm_val
      exact (by norm_num : ¬ (3 ∣ 2)) (natCast_eq_zero_of_algebraMap_zmod h2E)⟩

end NonVacuityWitnesses

end Papers.arxiv_2212_13037
