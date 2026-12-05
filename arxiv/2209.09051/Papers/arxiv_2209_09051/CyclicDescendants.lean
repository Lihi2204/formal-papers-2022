module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, Qin Huang, "Derivative
   Descendants and Ascendants of Binary Cyclic Codes, and Derivative Decoding", arXiv:2209.09051
   (v1), https://arxiv.org/abs/2209.09051. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09051.Defs
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Cyclic Derivative Descendants and Ascendants

Structural theory of cyclic derivative descendants and ascendants of extended binary cyclic codes
(`namespace Papers.«arxiv-2209.09051»`): characteristic-2 Mattson–Solomon expansion, exponent
sets and direction independence of cyclic descendants, and dimension and distance bounds for both
descendants and ascendants.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2209_09051

open InformationTheory.Coding

/-! ### 1. Characteristic-2 binomial expansion and MS expansion for minimal codes -/

section CharacteristicTwoAndMS

section
variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

private lemma two_eq_zero_zmod_two : (2 : K) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (algebraMap (ZMod 2) K) (by decide : (2 : ZMod 2) = 0)

private lemma add_pow_two_pow_zmod_two (x y : K) (j : ℕ) :
    (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, add_sq, two_eq_zero_zmod_two]; simp [← pow_mul]

private lemma sum_pow_two_pow_zmod_two {ι : Type*} (s : Finset ι) (f : ι → K) (j : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ j) = ∑ i ∈ s, (f i) ^ (2 ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [ha, add_pow_two_pow_zmod_two, ih]

/-- Binary-support binomial expansion in characteristic `2`. -/
theorem add_pow_sub_pow_eq_sum_ssubsets (s : ℕ) (z β : K) :
    (z + β) ^ s - z ^ s =
      ∑ V ∈ s.bitSupport.ssubsets, z ^ (∑ j ∈ V, 2 ^ j) * β ^ (s - ∑ j ∈ V, 2 ^ j) := by
  classical
  have pow_sum : ∀ (a : K) (T : Finset ℕ), a ^ (∑ j ∈ T, 2 ^ j) = ∏ j ∈ T, a ^ 2 ^ j :=
    fun a T ↦ by induction T using Finset.induction_on with
      | empty => simp | insert x T hx ih => simp [hx, pow_add, ih]
  have hpow : (z + β) ^ s =
      ∑ V ∈ s.bitSupport.powerset, z ^ (∑ j ∈ V, 2 ^ j) * β ^ (s - ∑ j ∈ V, 2 ^ j) := by
    conv_lhs => rw [← Nat.sum_two_pow_bitSupport s]
    rw [pow_sum, Finset.prod_congr rfl fun j _ ↦ add_pow_two_pow_zmod_two z β j, Finset.prod_add]
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    have hadd := Finset.sum_sdiff (Finset.mem_powerset.mp hV) (f := fun j ↦ 2 ^ j)
    rw [Nat.sum_two_pow_bitSupport] at hadd
    rw [← pow_sum, ← pow_sum, show ∑ j ∈ s.bitSupport \ V, 2 ^ j = s - ∑ j ∈ V, 2 ^ j by omega]
  rw [hpow, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr Subset.rfl), show
    s.bitSupport.powerset.erase s.bitSupport = s.bitSupport.ssubsets by
      ext V; simp [Finset.ssubset_iff_subset_ne, and_comm]]
  simp [Nat.sum_two_pow_bitSupport]

end

private lemma eval_finset_sum {ι K : Type*} [CommSemiring K] (s : Finset ι) (f : ι → K[X])
    (z : K) : (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  simpa only [Polynomial.coe_evalRingHom] using map_sum (Polynomial.evalRingHom z) f s

/-- Explicit Mattson–Solomon expansion polynomial for the derivative `Δ_β` of `T_{m_s}(c z^s)`. -/
noncomputable def minimalDerivMSPoly {K : Type*} [Field K] {n : ℕ} (s : ZMod n) (c β : K) :
    K[X] :=
  ∑ j ∈ Finset.range #(ZMod.cyclotomicCoset n 2 s),
    c ^ (2 ^ j) • ∑ V ∈ s.val.bitSupport.ssubsets,
      Polynomial.C (β ^ ((s.val - ∑ t ∈ V, 2 ^ t) * 2 ^ j)) *
        Polynomial.X ^ (((∑ t ∈ V, 2 ^ t : ℕ) : ZMod n) * (2 : ZMod n) ^ j).val

theorem minimalDerivMSPoly_def {K : Type*} [Field K] {n : ℕ} (s : ZMod n) (c β : K) :
    minimalDerivMSPoly s c β =
      ∑ j ∈ Finset.range #(ZMod.cyclotomicCoset n 2 s),
        c ^ (2 ^ j) • ∑ V ∈ s.val.bitSupport.ssubsets,
          Polynomial.C (β ^ ((s.val - ∑ t ∈ V, 2 ^ t) * 2 ^ j)) *
            Polynomial.X ^ (((∑ t ∈ V, 2 ^ t : ℕ) : ZMod n) * (2 : ZMod n) ^ j).val := (rfl)

theorem degree_minimalDerivMSPoly_lt {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (s : ZMod n) (c β : K) : (minimalDerivMSPoly s c β).degree < (n : WithBot ℕ) := by
  classical
  rw [minimalDerivMSPoly_def]
  exact (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
    fun _ _ ↦ (Polynomial.degree_smul_le _ _).trans_lt ((Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun _ _ ↦
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
          (WithBot.coe_lt_coe.mpr (ZMod.val_lt _)))))

theorem natDegree_minimalDerivMSPoly_lt {K : Type*} [Field K] {n : ℕ} [NeZero n]
    (s : ZMod n) (c β : K) : (minimalDerivMSPoly s c β).natDegree < n := by
  classical
  exact if h0 : minimalDerivMSPoly s c β = 0 then by simp [h0, NeZero.pos n]
  else (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (degree_minimalDerivMSPoly_lt s c β)

private lemma eq_of_eval_pow_eq {K : Type*} [Field K] {n : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) {p q : K[X]} (hp : p.degree < (n : WithBot ℕ))
    (hq : q.degree < (n : WithBot ℕ))
    (heval : ∀ i : Fin n, p.eval (α ^ (i : ℕ)) = q.eval (α ^ (i : ℕ))) : p = q := by
  classical
  by_contra hne; have hD0 := sub_ne_zero.mpr hne
  have hD_deg := (Polynomial.natDegree_lt_iff_degree_lt hD0).mpr
    ((Polynomial.degree_sub_le p q).trans_lt (max_lt hp hq))
  have hle := (Finset.card_le_card (s := Finset.univ.image (fun i : Fin n ↦ α ^ (i : ℕ)))
      (t := (p - q).roots.toFinset) fun _ hx ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ by simp [hD0, heval i]).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p - q)))
  rw [Finset.card_image_of_injective _ fun i j h ↦ Fin.ext (hα.pow_inj i.2 j.2 h),
    Finset.card_univ, Fintype.card_fin] at hle; omega

theorem mattsonSolomonPoly_directionalDeriv_of_minimalCyclicPoly {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) (s : ZMod n) (c β : K) {a : Option (Fin n) → ZMod 2}
    (ha_spc : a ∈ TauCeti.singleParityCheckCode (ZMod 2) (Option (Fin n)))
    (ha_ms : mattsonSolomonPoly (F := ZMod 2) α (a ∘ some) = minimalCyclicPoly 2 n s c) :
    mattsonSolomonPoly (F := ZMod 2) α ((directionalDeriv hcard hα β a) ∘ some) =
      minimalDerivMSPoly s c β := by
  have hcop : Nat.Coprime 2 n := by
    simpa [ZMod.card] using coprime_card_of_isPrimitiveRoot (F := ZMod 2) hα
  refine eq_of_eval_pow_eq hα (degree_mattsonSolomonPoly_lt α _)
    (degree_minimalDerivMSPoly_lt s c β) fun i ↦ ?_
  set y : K := α ^ (i : ℕ)
  have hy_pow : y ^ n = 1 := by
    dsimp [y]; rw [← pow_mul, mul_comm (i : ℕ) n, pow_mul, hα.pow_eq_one, one_pow]
  have hLHS : (mattsonSolomonPoly (F := ZMod 2) α
        ((directionalDeriv hcard hα β a) ∘ some)).eval y =
      (tracePoly 2 #(ZMod.cyclotomicCoset n 2 s) s.val c).eval (y + β) -
        (tracePoly 2 #(ZMod.cyclotomicCoset n 2 s) s.val c).eval y := by
    rw [eval_pow_mattsonSolomonPoly_of_natCast_eq_one hα (natCast_eq_one_of_card_eq_succ hcard)]
    change algebraMap (ZMod 2) K (directionalDeriv hcard hα β a (some i)) = _
    rw [eval_directionalDeriv_coordEquiv hcard hα β ha_spc (some i), coordEquiv_some, ha_ms,
      ← eval_tracePoly_of_pow_eq_one s c hy_pow]
    by_cases hyb : y + β = 0
    · rw [hyb, eval_tracePoly_zero hcop s c]
    · have hyb_pow : (y + β) ^ n = 1 := by simpa only [show Fintype.card K - 1 = n by omega]
        using FiniteField.pow_card_sub_one_eq_one (y + β) hyb
      rw [eval_tracePoly_of_pow_eq_one s c hyb_pow]
  have hneg : ∀ z : K, -z = z := fun z ↦
    neg_eq_of_add_eq_zero_right <| by rw [← two_mul, two_eq_zero_zmod_two, zero_mul]
  rw [hLHS, tracePoly_def, minimalDerivMSPoly_def, eval_finset_sum, eval_finset_sum,
    eval_finset_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [eval_finset_sum, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]
  rw [mul_pow, mul_pow, ← mul_sub, sub_eq_add_neg, hneg, ← add_pow_two_pow_zmod_two,
    ← hneg (y ^ s.val), ← sub_eq_add_neg, add_pow_sub_pow_eq_sum_ssubsets,
    sum_pow_two_pow_zmod_two]
  congr 1; refine Finset.sum_congr rfl fun V _ ↦ ?_
  have hval : y ^ (((∑ t ∈ V, 2 ^ t : ℕ) : ZMod n) * (2 : ZMod n) ^ j).val =
      y ^ ((∑ t ∈ V, 2 ^ t) * 2 ^ j) := by
    rw [show (((∑ t ∈ V, 2 ^ t : ℕ) : ZMod n) * (2 : ZMod n) ^ j) =
      (((∑ t ∈ V, 2 ^ t) * 2 ^ j : ℕ) : ZMod n) by push_cast; rfl, ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod ((∑ t ∈ V, 2 ^ t) * 2 ^ j) n, pow_add, pow_mul, hy_pow]
    simp
  rw [mul_pow, ← pow_mul y, ← pow_mul β, mul_comm (y ^ _), hval]

theorem mattsonSolomonPoly_directionalDeriv_extendedMinimalCode {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1) {α : K}
    (hα : IsPrimitiveRoot α n) (s : ZMod n) (β : K) {a : Option (Fin n) → ZMod 2}
    (ha : a ∈ extendedMinimalCode α s) :
    ∃ c : K, c ^ (2 ^ #(ZMod.cyclotomicCoset n 2 s)) = c ∧
      mattsonSolomonPoly (F := ZMod 2) α ((directionalDeriv hcard hα β a) ∘ some) =
        minimalDerivMSPoly s c β := by
  have ha_spc := (isExtendedCyclicCode_extendedMinimalCode hα s).le_singleParityCheckCode ha
  rw [extendedMinimalCode_def, TauCeti.mem_parityExtension] at ha
  obtain ⟨c, hc, hms⟩ := (mem_minimalCyclicCode_iff_trace hα s (a ∘ some)).mp ha.1
  rw [ZMod.card] at hc hms
  exact ⟨c, hc,
    mattsonSolomonPoly_directionalDeriv_of_minimalCyclicPoly hcard hα s c β ha_spc hms⟩

end CharacteristicTwoAndMS

/-! ### 2. Cyclic derivative descendants of extended minimal cyclic codes -/

section LemmaOne

private lemma one_le_of_neZero_two_pow_sub_one (m : ℕ) [h : NeZero (2 ^ m - 1)] : 1 ≤ m := by
  have hne := h.out; cases m with | zero => simp at hne | succ _ => omega

private lemma exists_mem_bitSupport_of_ne_zero {n : ℕ} [NeZero n] {s : ZMod n} (hs : s ≠ 0) :
    ∃ t, t ∈ s.val.bitSupport :=
  Nat.bitSupport_nonempty_iff.mpr fun h ↦ hs (ZMod.val_injective n (by simpa using h))

private lemma mul_two_pow_mem_of_closed {n : ℕ} {S : Finset (ZMod n)}
    (hS : ∀ x ∈ S, (2 : ZMod n) * x ∈ S) {k : ZMod n} (hk : k ∈ S) (r : ℕ) :
    k * ((2 : ℕ) : ZMod n) ^ r ∈ S := by
  induction r generalizing k with
  | zero => simpa using hk
  | succ r ih => rw [pow_succ', ← mul_assoc, mul_comm k _, Nat.cast_ofNat]; exact ih (hS k hk)

private lemma cosetClosure_properCovered_closed {m : ℕ} [NeZero (2 ^ m - 1)]
    (s : ZMod (2 ^ m - 1)) : ∀ x ∈ cosetClosure (2 ^ m - 1) 2 (properCoveredSet m s.val),
      (2 : ZMod (2 ^ m - 1)) * x ∈ cosetClosure (2 ^ m - 1) 2 (properCoveredSet m s.val) :=
  fun _ ↦ natCast_mul_mem_cosetClosure 2

private lemma card_cyclotomicCoset_dvd_of_neZero {m : ℕ} [NeZero (2 ^ m - 1)]
    (hcop : Nat.Coprime 2 (2 ^ m - 1)) (s : ZMod (2 ^ m - 1)) :
    #(ZMod.cyclotomicCoset (2 ^ m - 1) 2 s) ∣ m := by
  let m_s := #(ZMod.cyclotomicCoset (2 ^ m - 1) 2 s)
  have hm_pos : 0 < m_s := (ZMod.cyclotomicCoset_nonempty (2 ^ m - 1) 2 s).card_pos
  have hper : s * (2 : ZMod (2 ^ m - 1)) ^ m_s = s := by
    simpa [m_s, Nat.cast_ofNat] using natCast_pow_card_cyclotomicCoset_mul hcop s
  have hmul_q : ∀ q : ℕ, s * (2 : ZMod (2 ^ m - 1)) ^ (m_s * q) = s := fun q ↦ by
    induction q with
    | zero => simp | succ q ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hper]
  have h2m : (2 : ZMod (2 ^ m - 1)) ^ m = 1 := by
    simpa [Nat.cast_ofNat] using show ((2 ^ m : ℕ) : ZMod (2 ^ m - 1)) = 1 by
      rw [← Nat.sub_add_cancel (Nat.one_le_two_pow (n := m)), Nat.cast_add,
        ZMod.natCast_self, zero_add, Nat.cast_one]
  have hdiv : s * (2 : ZMod (2 ^ m - 1)) ^ (m % m_s) = s := by
    conv_lhs => arg 1; rw [← hmul_q (m / m_s)]
    rw [mul_assoc, ← pow_add, Nat.div_add_mod, h2m, mul_one]
  exact Nat.dvd_of_mod_eq_zero (pow_mul_injOn_range_card_cyclotomicCoset hcop s
    (Finset.mem_range.mpr (Nat.mod_lt m hm_pos)) (Finset.mem_range.mpr hm_pos)
    (by simpa [Nat.cast_ofNat] using hdiv))

section
variable {m : ℕ} [NeZero (2 ^ m - 1)] {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1))

/-- Forward inclusion: the minimal derivative descendant of `M_s` lies in
`extendedCode α (cc(P(s)))`. -/
theorem minimalDerivativeDescendant_extendedMinimalCode_le (s : ZMod (2 ^ m - 1)) (β : K) :
    minimalDerivativeDescendant hcard hα (extendedMinimalCode α s) β ≤
      extendedCode α (cosetClosure (2 ^ m - 1) 2 (properCoveredSet m s.val)) := by
  classical
  rintro w hw; rcases (mem_minimalDerivativeDescendant_iff hcard hα).mp hw with ⟨a, ha, rfl⟩
  rw [extendedCode_def, TauCeti.mem_parityExtension, mem_cyclicCodeOfExponentSet_iff]
  refine ⟨fun k hk ↦ ?_, (TauCeti.mem_singleParityCheckCode _ _).mp
    (directionalDeriv_mem_singleParityCheckCode hcard hα β a)⟩
  obtain ⟨c, _, hms⟩ := mattsonSolomonPoly_directionalDeriv_extendedMinimalCode hcard hα s β ha
  rw [hms, minimalDerivMSPoly_def]; change (Polynomial.lcoeff K k.val) _ = 0
  rw [map_sum, Finset.sum_eq_zero]; intro j _
  rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]; intro V hV
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  exact ite_eq_right_iff.mpr fun heq ↦ absurd (mem_cosetClosure_iff.mpr ⟨_,
    mem_properCoveredSet_iff.mpr ⟨V, Finset.mem_ssubsets.mp hV, rfl⟩,
    ZMod.mem_cyclotomicCoset.mpr ⟨j, rfl⟩⟩) (ZMod.val_injective (2 ^ m - 1) heq ▸ hk)

/-- Exact characterization of the cyclic derivative descendant of `M_s` for nonzero `β`. -/
theorem cyclicDerivativeDescendant_extendedMinimalCode (s : ZMod (2 ^ m - 1)) {β : K}
    (hβ : β ≠ 0) :
    cyclicDerivativeDescendant hcard hα (extendedMinimalCode α s) β =
      extendedCode α (cosetClosure (2 ^ m - 1) 2 (properCoveredSet m s.val)) := by
  classical
  refine le_antisymm (cyclicDerivativeDescendant_le_of_isExtendedCyclicCode hcard hα
    (isExtendedCyclicCode_extendedCode hα _)
    (minimalDerivativeDescendant_extendedMinimalCode_le hcard hα s β)) ?_
  have hD_cyc :=
    isExtendedCyclicCode_cyclicDerivativeDescendant hcard hα (extendedMinimalCode α s) β
  set S_D := extendedCodeExponentSet hα hD_cyc
  have hS_D_cl := extendedCodeExponentSet_closed hα hD_cyc
  rw [← extendedCode_extendedCodeExponentSet hα hD_cyc,
    extendedCode_le_iff hα (cosetClosure_properCovered_closed s) hS_D_cl]
  rintro x hx; rcases mem_cosetClosure_iff.mp hx with ⟨k, hk, hxk⟩
  rcases ZMod.mem_cyclotomicCoset.mp hxk with ⟨r, rfl⟩
  suffices hk_mem : k ∈ S_D by exact mul_two_pow_mem_of_closed hS_D_cl hk_mem r
  by_contra hk_not
  have hcop : Nat.Coprime 2 (2 ^ m - 1) := by
    simpa [ZMod.card] using coprime_card_of_isPrimitiveRoot (F := ZMod 2) hα
  set m_s := #(ZMod.cyclotomicCoset (2 ^ m - 1) 2 s)
  have hm_pos : 0 < m_s := (ZMod.cyclotomicCoset_nonempty (2 ^ m - 1) 2 s).card_pos
  have hpow : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  have hfinrank : Module.finrank (ZMod 2) K = m := Nat.pow_right_injective (by norm_num : 1 < 2)
    (hpow.symm.trans (hcard.trans (Nat.sub_add_cancel Nat.one_le_two_pow)))
  set P : K[X] := ∑ j ∈ Finset.range m_s,
    ∑ V ∈ s.val.bitSupport.ssubsets.filter (fun V ↦
        ((∑ t ∈ V, 2 ^ t : ℕ) : ZMod (2 ^ m - 1)) * (2 : ZMod (2 ^ m - 1)) ^ j = k),
      Polynomial.C (β ^ ((s.val - ∑ t ∈ V, 2 ^ t) * 2 ^ j)) * Polynomial.X ^ (2 ^ j)
  have hP_eval : ∀ c : K, c ^ (2 ^ m_s) = c → P.eval c = 0 := fun c hc ↦ by
    obtain ⟨a₀, ⟨ha₀_mem, ha₀_ms⟩, _⟩ := existsUnique_mem_minimalCyclicCode_of_pow_eq
      (F := ZMod 2) hα s (by simpa [ZMod.card] using hc)
    let a := TauCeti.parityExtend a₀
    have ha₀_comp : a ∘ some = a₀ := funext (TauCeti.parityExtend_some a₀)
    have ha_mem : a ∈ extendedMinimalCode α s := by
      rw [extendedMinimalCode_def, TauCeti.mem_parityExtension, ha₀_comp]
      exact ⟨ha₀_mem, TauCeti.sum_parityExtend a₀⟩
    have hd := minimalDerivativeDescendant_le_cyclicDerivativeDescendant hcard hα _ β
      ((mem_minimalDerivativeDescendant_iff hcard hα).mpr ⟨a, ha_mem, rfl⟩)
    rw [← extendedCode_extendedCodeExponentSet hα hD_cyc, extendedCode_def,
      TauCeti.mem_parityExtension, mem_cyclicCodeOfExponentSet_iff] at hd
    have hcoeff0 := hd.1 k hk_not
    rw [mattsonSolomonPoly_directionalDeriv_of_minimalCyclicPoly hcard hα s c β
      ((isExtendedCyclicCode_extendedMinimalCode hα s).le_singleParityCheckCode ha_mem)
      (ha₀_comp ▸ ha₀_ms)] at hcoeff0
    refine Eq.trans ?_ hcoeff0
    dsimp [P]; rw [minimalDerivMSPoly_def]; change _ = (Polynomial.lcoeff K k.val) _
    simp only [eval_finset_sum, map_sum, map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_filter,
      Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
    have hiff : (((∑ t ∈ V, 2 ^ t : ℕ) : ZMod (2 ^ m - 1)) * (2 : ZMod (2 ^ m - 1)) ^ j = k) ↔
        k.val = (((∑ t ∈ V, 2 ^ t : ℕ) : ZMod (2 ^ m - 1)) * (2 : ZMod (2 ^ m - 1)) ^ j).val :=
      eq_comm.trans (ZMod.val_injective (2 ^ m - 1)).eq_iff.symm
    simp only [hiff]; split_ifs <;> simp [mul_comm]
  have hP_coeff1 : P.coeff 1 ≠ 0 := by
    rcases mem_properCoveredSet_iff.mp hk with ⟨V₀, hV₀, hV₀_eq⟩
    suffices h : P.coeff 1 = β ^ (s.val - ∑ t ∈ V₀, 2 ^ t) from h ▸ pow_ne_zero _ hβ
    dsimp [P]; change (Polynomial.lcoeff K 1) _ = _; rw [map_sum, Finset.sum_eq_single 0]
    · rw [map_sum, Finset.sum_eq_single V₀]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]; simp
      · intro V hV hne; rw [Finset.mem_filter] at hV
        have hsum : ∑ t ∈ V, 2 ^ t = ∑ t ∈ V₀, 2 ^ t := by
          rw [← ZMod.val_natCast_of_lt (lt_trans (sum_two_pow_lt_of_ssubset
              (Finset.mem_ssubsets.mp hV.1)) s.val_lt),
            show ((∑ t ∈ V, 2 ^ t : ℕ) : ZMod (2 ^ m - 1)) = k by simpa using hV.2, ← hV₀_eq,
            ZMod.val_natCast_of_lt (lt_trans (sum_two_pow_lt_of_ssubset hV₀) s.val_lt)]
        exact absurd (by
          rw [← Nat.bitSupport_sum_two_pow V, hsum, Nat.bitSupport_sum_two_pow]) hne
      · exact fun hn ↦ absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_ssubsets.mpr hV₀, by simpa using hV₀_eq⟩) hn
    · intro j _ hne; rw [map_sum, Finset.sum_eq_zero]; exact fun V _ ↦ by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        simp [(Nat.one_lt_two_pow hne).ne]
    · exact fun hn ↦ absurd (Finset.mem_range.mpr hm_pos) hn
  have hP0 : P ≠ 0 := fun h0 ↦ hP_coeff1 (by simp [h0])
  have hP_natDeg : P.natDegree < 2 ^ m_s := (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr <|
    (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
      fun j hj ↦ (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff
        (WithBot.bot_lt_coe _)).mpr fun _ _ ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp hj)))))
  have hle := (Finset.card_le_card (s := Finset.univ.image
      (fun c : IntermediateField.frobeniusPow (ZMod 2) K m_s ↦ (c : K))) (t := P.roots.toFinset)
    fun _ hy ↦ let ⟨c, _, hc⟩ := Finset.mem_image.mp hy; hc ▸ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
      exact hP_eval c (by simpa [Nat.card_zmod] using IntermediateField.mem_frobeniusPow.mp c.2))
    |>.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  rw [Finset.card_image_of_injective _ Subtype.coe_injective, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IntermediateField.natCard_frobeniusPow_of_dvd
      (hfinrank ▸ card_cyclotomicCoset_dvd_of_neZero hcop s), Nat.card_zmod] at hle; omega

theorem extendedCodeExponentSet_cyclicDerivativeDescendant_extendedMinimalCode
    (s : ZMod (2 ^ m - 1)) {β : K} (hβ : β ≠ 0) :
    extendedCodeExponentSet hα
        (isExtendedCyclicCode_cyclicDerivativeDescendant hcard hα (extendedMinimalCode α s) β) =
      cosetClosure (2 ^ m - 1) 2 (properCoveredSet m s.val) :=
  (existsUnique_exponentSet_of_isExtendedCyclicCode hα
    (isExtendedCyclicCode_cyclicDerivativeDescendant hcard hα (extendedMinimalCode α s) β)).unique
    ⟨extendedCodeExponentSet_closed hα _, (extendedCode_extendedCodeExponentSet hα _).symm⟩
    ⟨cosetClosure_properCovered_closed s,
      cyclicDerivativeDescendant_extendedMinimalCode hcard hα s hβ⟩

end

end LemmaOne

/-! ### 3. Exponent sets and direction independence of cyclic descendants -/

section TheoremOne

/-- Exponent set `⋃_{s ∈ cr(S)} cc(P(s))` of the cyclic derivative descendant. -/
def cyclicDescendantExponentSet (m : ℕ) [NeZero (2 ^ m - 1)]
    (S : Finset (ZMod (2 ^ m - 1))) : Finset (ZMod (2 ^ m - 1)) :=
  (cosetReps (2 ^ m - 1) 2 S).biUnion
    (fun s ↦ cosetClosure (2 ^ m - 1) 2 (properCoveredSet m s.val))

theorem cyclicDescendantExponentSet_def (m : ℕ) [NeZero (2 ^ m - 1)]
    (S : Finset (ZMod (2 ^ m - 1))) :
    cyclicDescendantExponentSet m S = (cosetReps (2 ^ m - 1) 2 S).biUnion
      (fun s ↦ cosetClosure (2 ^ m - 1) 2 (properCoveredSet m s.val)) := (rfl)

theorem mem_cyclicDescendantExponentSet_iff {m : ℕ} [NeZero (2 ^ m - 1)]
    {S : Finset (ZMod (2 ^ m - 1))} {k : ZMod (2 ^ m - 1)} :
    k ∈ cyclicDescendantExponentSet m S ↔ ∃ s ∈ cosetReps (2 ^ m - 1) 2 S,
      k ∈ cosetClosure (2 ^ m - 1) 2 (properCoveredSet m s.val) :=
  Finset.mem_biUnion

theorem natCast_two_mul_mem_cyclicDescendantExponentSet {m : ℕ} [NeZero (2 ^ m - 1)]
    {S : Finset (ZMod (2 ^ m - 1))} {k : ZMod (2 ^ m - 1)}
    (hk : k ∈ cyclicDescendantExponentSet m S) :
    (2 : ZMod (2 ^ m - 1)) * k ∈ cyclicDescendantExponentSet m S :=
  let ⟨s, hs, hks⟩ := mem_cyclicDescendantExponentSet_iff.mp hk
  mem_cyclicDescendantExponentSet_iff.mpr ⟨s, hs, natCast_mul_mem_cosetClosure 2 hks⟩

theorem extendedCode_eq_iSup_extendedMinimalCode {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ s ∈ S, (2 : ZMod n) * s ∈ S) :
    extendedCode α S = ⨆ s ∈ cosetReps n 2 S, extendedMinimalCode α s := by
  simpa only [ZMod.card, extendedCode_def, extendedMinimalCode_def] using
    parityExtension_cyclicCodeOfExponentSet_eq_iSup (F := ZMod 2) hα
      (by simpa [ZMod.card] using hS)

theorem extendedMinimalCode_le_extendedCode_iff {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {n : ℕ} [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {S : Finset (ZMod n)}
    (hS : ∀ x ∈ S, (2 : ZMod n) * x ∈ S) (s : ZMod n) :
    extendedMinimalCode α s ≤ extendedCode α S ↔ s ∈ S := by
  rw [extendedMinimalCode_def, extendedCode_def, TauCeti.parityExtension_le_parityExtension_iff,
    minimalCyclicCode_le_cyclicCodeOfExponentSet_iff hα]
  simpa [ZMod.card] using hS

private lemma cyclicDerivativeDescendant_finset_sup {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [NeZero n] (hcard : Fintype.card K = n + 1) {α : K} (hα : IsPrimitiveRoot α n) {ι : Type*}
    (T : Finset ι) (f : ι → TauCeti.LinearCode (ZMod 2) (Option (Fin n))) (β : K) :
    cyclicDerivativeDescendant hcard hα (T.sup f) β =
      T.sup (fun s ↦ cyclicDerivativeDescendant hcard hα (f s) β) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [cyclicDerivativeDescendant_bot]
  | insert a T _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, cyclicDerivativeDescendant_sup, ih]

private lemma extendedCode_empty {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ} [NeZero n]
    {α : K} (hα : IsPrimitiveRoot α n) : extendedCode α (∅ : Finset (ZMod n)) = ⊥ := by
  rw [extendedCode_eq_iSup_extendedMinimalCode hα (by simp), cosetReps_def]; simp

private lemma finset_sup_extendedCode {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    [NeZero n] {α : K} (hα : IsPrimitiveRoot α n) {ι : Type*} (T : Finset ι)
    (G : ι → Finset (ZMod n)) (hG : ∀ i ∈ T, ∀ s ∈ G i, (2 : ZMod n) * s ∈ G i) :
    T.sup (fun i ↦ extendedCode α (G i)) = extendedCode α (T.biUnion G) := by
  have hU : ∀ s ∈ T.biUnion G, (2 : ZMod n) * s ∈ T.biUnion G := fun s hs ↦
    let ⟨i, hi, his⟩ := Finset.mem_biUnion.mp hs
    Finset.mem_biUnion.mpr ⟨i, hi, hG i hi s his⟩
  refine le_antisymm (Finset.sup_le fun i hi ↦ (extendedCode_le_iff hα (hG i hi) hU).mpr
    (Finset.subset_biUnion_of_mem G hi)) ?_
  rw [extendedCode_eq_iSup_extendedMinimalCode hα hU]; refine iSup₂_le fun s hs ↦ ?_
  rcases Finset.mem_biUnion.mp (cosetReps_subset_of_closed hU hs) with ⟨i, hi, his⟩
  exact ((extendedMinimalCode_le_extendedCode_iff hα (hG i hi) s).mpr his).trans
    (Finset.le_sup (f := fun i ↦ extendedCode α (G i)) hi)

private lemma coprime_two_two_pow_sub_one (m : ℕ) [NeZero (2 ^ m - 1)] :
    Nat.Coprime 2 (2 ^ m - 1) := by
  obtain ⟨k, hk⟩ := dvd_pow_self 2 (by have := one_le_of_neZero_two_pow_sub_one m; omega : m ≠ 0)
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow; rw [hk] at hpos ⊢
  exact Nat.coprime_two_left.mpr ⟨k - 1, by omega⟩

theorem cosetReps_cyclicDescendantExponentSet {m : ℕ} [NeZero (2 ^ m - 1)]
    (S : Finset (ZMod (2 ^ m - 1))) :
    cosetReps (2 ^ m - 1) 2 (cyclicDescendantExponentSet m S) =
      (cosetReps (2 ^ m - 1) 2 S).biUnion
        (fun s ↦ cosetReps (2 ^ m - 1) 2 (properCoveredSet m s.val)) := by
  have hcop := coprime_two_two_pow_sub_one m
  ext r; rw [mem_cosetReps_iff, Finset.mem_biUnion]; constructor
  · rintro ⟨x, hx, rfl⟩; rcases mem_cyclicDescendantExponentSet_iff.mp hx with ⟨s, hs, hxs⟩
    exact ⟨s, hs, by rw [← cosetReps_cosetClosure hcop, mem_cosetReps_iff]; exact ⟨x, hxs, rfl⟩⟩
  · rintro ⟨s, hs, hr⟩; rw [← cosetReps_cosetClosure hcop, mem_cosetReps_iff] at hr
    rcases hr with ⟨x, hxs, rfl⟩
    exact ⟨x, mem_cyclicDescendantExponentSet_iff.mpr ⟨s, hs, hxs⟩, rfl⟩

section
variable {m : ℕ} [NeZero (2 ^ m - 1)] {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1))

/-- For any extended cyclic code `C` and `β ≠ 0`, `D(C, β)` is the extended cyclic code with
exponent set `cyclicDescendantExponentSet m (extendedCodeExponentSet hα hC)`. -/
theorem cyclicDerivativeDescendant_eq_extendedCode
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))} (hC : IsExtendedCyclicCode C)
    {β : K} (hβ : β ≠ 0) :
    cyclicDerivativeDescendant hcard hα C β =
      extendedCode α (cyclicDescendantExponentSet m (extendedCodeExponentSet hα hC)) := by
  classical
  have hC_eq : C = (cosetReps (2 ^ m - 1) 2 (extendedCodeExponentSet hα hC)).sup
      (fun s ↦ extendedMinimalCode α s) := by
    conv_lhs => rw [← extendedCode_extendedCodeExponentSet hα hC]
    rw [extendedCode_eq_iSup_extendedMinimalCode hα (extendedCodeExponentSet_closed hα hC)]
    exact le_antisymm (iSup₂_le fun _ hs ↦ Finset.le_sup hs)
      (Finset.sup_le fun s hs ↦ le_iSup₂ (f := fun s _ ↦ extendedMinimalCode α s) s hs)
  conv_lhs => rw [hC_eq]
  rw [cyclicDerivativeDescendant_finset_sup, Finset.sup_congr rfl fun s _ ↦
      cyclicDerivativeDescendant_extendedMinimalCode hcard hα s hβ,
    finset_sup_extendedCode hα _ _ (fun s _ ↦ cosetClosure_properCovered_closed s)]
  rfl

/-- Direction independence of cyclic derivative descendants for nonzero directions. -/
theorem cyclicDerivativeDescendant_eq_of_ne_zero
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))} (hC : IsExtendedCyclicCode C)
    {β₁ β₂ : K} (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
    cyclicDerivativeDescendant hcard hα C β₁ = cyclicDerivativeDescendant hcard hα C β₂ :=
  (cyclicDerivativeDescendant_eq_extendedCode hcard hα hC hβ₁).trans
    (cyclicDerivativeDescendant_eq_extendedCode hcard hα hC hβ₂).symm

theorem extendedCodeExponentSet_cyclicDerivativeDescendant
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))} (hC : IsExtendedCyclicCode C)
    {β : K} (hβ : β ≠ 0) :
    extendedCodeExponentSet hα (isExtendedCyclicCode_cyclicDerivativeDescendant hcard hα C β) =
      cyclicDescendantExponentSet m (extendedCodeExponentSet hα hC) :=
  (existsUnique_exponentSet_of_isExtendedCyclicCode hα
    (isExtendedCyclicCode_cyclicDerivativeDescendant hcard hα C β)).unique
    ⟨extendedCodeExponentSet_closed hα _, (extendedCode_extendedCodeExponentSet hα _).symm⟩
    ⟨fun _ ↦ natCast_two_mul_mem_cyclicDescendantExponentSet,
      cyclicDerivativeDescendant_eq_extendedCode hcard hα hC hβ⟩

theorem cosetReps_extendedCodeExponentSet_cyclicDerivativeDescendant
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))} (hC : IsExtendedCyclicCode C)
    {β : K} (hβ : β ≠ 0) :
    cosetReps (2 ^ m - 1) 2 (extendedCodeExponentSet hα
          (isExtendedCyclicCode_cyclicDerivativeDescendant hcard hα C β)) =
      (cosetReps (2 ^ m - 1) 2 (extendedCodeExponentSet hα hC)).biUnion
        (fun s ↦ cosetReps (2 ^ m - 1) 2 (properCoveredSet m s.val)) :=
  (extendedCodeExponentSet_cyclicDerivativeDescendant hcard hα hC hβ).symm ▸
    cosetReps_cyclicDescendantExponentSet _

end

end TheoremOne

/-! ### 4. Dimension and distance bounds for cyclic derivative descendants -/

section PropOneAndTwo

/-- Combinatorial upper bound on residues modulo `2 ^ m - 1` of binary weight `≤ d`. -/
theorem card_filter_card_bitSupport_le {m : ℕ} [NeZero (2 ^ m - 1)] (d : ℕ) :
    #(Finset.univ.filter (fun s : ZMod (2 ^ m - 1) ↦ s.val.bitSupport.card ≤ d)) ≤
      ∑ i ∈ Finset.range (d + 1), Nat.choose m i := by
  classical
  refine (Finset.card_image_of_injOn (f := fun s : ZMod (2 ^ m - 1) ↦ s.val.bitSupport)
    fun _ _ _ _ h ↦ ZMod.val_injective _ (Nat.bitSupport_inj.mp h)).symm.trans_le
    ((Finset.card_le_card (t := (Finset.range (d + 1)).biUnion fun i ↦
      (Finset.range m).powersetCard i) fun _ hV ↦ by
      rcases Finset.mem_image.mp hV with ⟨s, hs, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.mem_filter.mp hs).2), Finset.mem_powersetCard.mpr
          ⟨Nat.lt_two_pow_iff_bitSupport_subset_range.mp
            (lt_of_lt_of_le s.val_lt (Nat.sub_le _ _)), rfl⟩⟩).trans
      (Finset.card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.card_powersetCard, Finset.card_range]))))

/-- Any nonempty exponent set `S ≠ {0}` has positive degree `exponentDeg m S ≥ 1`. -/
theorem one_le_exponentDeg {m : ℕ} [NeZero (2 ^ m - 1)] {S : Finset (ZMod (2 ^ m - 1))}
    (hS_ne : S.Nonempty) (hS_nontriv : S ≠ {0}) : 1 ≤ exponentDeg m S := by
  obtain ⟨s, hs, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
    by_contra h; push Not at h; rcases hS_ne with ⟨s₀, hs₀⟩
    exact hS_nontriv (Finset.eq_singleton_iff_unique_mem.mpr ⟨h s₀ hs₀ ▸ hs₀, h⟩)
  exact le_trans (Finset.card_pos.mpr (exists_mem_bitSupport_of_ne_zero hs0))
    (card_bitSupport_le_exponentDeg hs)

private lemma card_bitSupport_mul_natCast_two_pow {m : ℕ} (hm : 1 ≤ m)
    (p : ZMod (2 ^ m - 1)) (j : ℕ) :
    (p * ((2 : ℕ) : ZMod (2 ^ m - 1)) ^ j).val.bitSupport.card = p.val.bitSupport.card := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← mul_assoc, mul_comm p _, ih]
    simpa only [Nat.cast_ofNat] using card_bitSupport_two_mul_mod hm p

private lemma card_bitSupport_lt_of_mem_descendant {m : ℕ} [NeZero (2 ^ m - 1)]
    {S : Finset (ZMod (2 ^ m - 1))} {k : ZMod (2 ^ m - 1)}
    (hk : k ∈ cyclicDescendantExponentSet m S) : k.val.bitSupport.card < exponentDeg m S := by
  have hm := one_le_of_neZero_two_pow_sub_one m
  rcases mem_cyclicDescendantExponentSet_iff.mp hk with ⟨_, hs, hks⟩
  rcases mem_cosetClosure_iff.mp hks with ⟨p, hp, hkp⟩
  obtain ⟨j, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hkp
  obtain ⟨s₀, hs₀, rfl⟩ := mem_cosetReps_iff.mp hs
  obtain ⟨r, hr⟩ := ZMod.mem_cyclotomicCoset.mp (cosetRep_mem (2 ^ m - 1) 2 s₀)
  have h1 := card_bitSupport_lt_of_mem_properCoveredSet (cosetRep (2 ^ m - 1) 2 s₀).val_lt.le hp
  have h2 := card_bitSupport_le_exponentDeg hs₀
  rw [card_bitSupport_mul_natCast_two_pow hm]
  rw [hr, card_bitSupport_mul_natCast_two_pow hm] at h1; omega

theorem exponentDeg_cyclicDescendantExponentSet_le {m : ℕ} [NeZero (2 ^ m - 1)]
    (S : Finset (ZMod (2 ^ m - 1))) :
    exponentDeg m (cyclicDescendantExponentSet m S) ≤ exponentDeg m S - 1 := by
  rw [exponentDeg_def]
  exact Finset.sup_le fun k hk ↦ by have := card_bitSupport_lt_of_mem_descendant hk; omega

private lemma eq_const_one_of_hammingNorm_eq_card {ι : Type*} [Fintype ι] {v : ι → ZMod 2}
    (hv : hammingNorm v = Fintype.card ι) : v = Function.const ι (1 : ZMod 2) := by
  ext i; refine (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) (v i) fun hi0 ↦ ?_
  have hlt := Set.ncard_lt_ncard (s := Function.support v) (Set.ssubset_univ_iff.mpr fun hu ↦
    (Set.eq_univ_iff_forall.mp hu i) hi0) (Set.toFinite Set.univ)
  rw [← TauCeti.hammingNorm_eq_ncard_support v, Set.ncard_univ, Nat.card_eq_fintype_card]
    at hlt; omega

section
variable {m : ℕ} [NeZero (2 ^ m - 1)] {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1))

/-- Dimension upper bound `finrank (D(C, β)) ≤ ∑ i < deg(S_C), choose m i`. -/
theorem finrank_cyclicDerivativeDescendant_le
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))} (hC : IsExtendedCyclicCode C)
    {β : K} (hβ : β ≠ 0) :
    Module.finrank (ZMod 2) (cyclicDerivativeDescendant hcard hα C β) ≤
      ∑ i ∈ Finset.range (exponentDeg m (extendedCodeExponentSet hα hC)), Nat.choose m i := by
  set S := extendedCodeExponentSet hα hC
  rw [cyclicDerivativeDescendant_eq_extendedCode hcard hα hC hβ,
    finrank_extendedCode hα (fun _ ↦ natCast_two_mul_mem_cyclicDescendantExponentSet)]
  by_cases hdeg0 : exponentDeg m S = 0
  · have h_empty : cyclicDescendantExponentSet m S = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
        have := card_bitSupport_lt_of_mem_descendant hk; omega
    dsimp [S] at h_empty; rw [h_empty, Finset.card_empty]; exact Nat.zero_le _
  · have hbound := (Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
      (card_bitSupport_le_exponentDeg hk).trans (exponentDeg_cyclicDescendantExponentSet_le S)⟩)
    rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hdeg0)]
    exact hbound.trans (card_filter_card_bitSupport_le (m := m) (exponentDeg m S - 1))

/-- Distance bound `d(D(C, β)) ≤ 2 * d(C)` for cyclic derivative descendants. -/
theorem hammingMinDist_cyclicDerivativeDescendant_le
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))} (hC : IsExtendedCyclicCode C)
    {β : K} (hβ : β ≠ 0) :
    Set.hammingMinDist
        (cyclicDerivativeDescendant hcard hα C β : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) ≤
      2 * Set.hammingMinDist (C : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) := by
  by_cases hD : cyclicDerivativeDescendant hcard hα C β = ⊥
  · rw [hD, Submodule.bot_coe, Set.hammingMinDist_singleton]; exact Nat.zero_le _
  · have hC0 : C ≠ ⊥ := fun hbot ↦ hD (by rw [hbot, cyclicDerivativeDescendant_bot])
    obtain ⟨a, ha_mem, ha0, ha_norm⟩ := Set.exists_hammingNorm_eq_hammingMinDist
      (E := C.toAddSubgroup) fun hbot ↦ hC0 (Submodule.ext fun v ↦
        (Submodule.mem_toAddSubgroup C).symm.trans (hbot ▸ Iff.rfl))
    change a ∈ C at ha_mem; rw [Submodule.coe_toAddSubgroup] at ha_norm
    have hnonconst : ∃ x y : Option (Fin (2 ^ m - 1)), a x ≠ a y := by
      by_contra hconst; push Not at hconst
      have ha_const : a = Function.const _ (a none) := funext fun x ↦ hconst x none
      have hmin_eq : Set.hammingMinDist (C : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) =
          Fintype.card (Option (Fin (2 ^ m - 1))) := by
        rw [← ha_norm, ha_const, TauCeti.hammingNorm_const,
          ite_eq_right_iff.mpr fun h0 ↦ absurd (by rw [ha_const, h0]; rfl) ha0]
      refine hD (le_antisymm (cyclicDerivativeDescendant_le_of_isExtendedCyclicCode hcard hα
        (isExtendedCyclicCode_bot _) fun w hw ↦ ?_) bot_le)
      rcases (mem_minimalDerivativeDescendant_iff hcard hα).mp hw with ⟨v, hv, rfl⟩
      rw [Submodule.mem_bot]; by_cases hv0 : v = 0; · rw [hv0, map_zero]
      · rw [eq_const_one_of_hammingNorm_eq_card (v := v) (le_antisymm hammingNorm_le_card_fintype
          (hmin_eq ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hv hv0))]; ext x; simp
    rcases hnonconst with ⟨x, y, hxy⟩
    set β' : K := coordEquiv hcard hα y - coordEquiv hcard hα x
    have hβ' : β' ≠ 0 := sub_ne_zero.mpr
      fun h ↦ hxy (congrArg a ((coordEquiv hcard hα).injective h).symm)
    have hw_ne0 : directionalDeriv hcard hα β' a ≠ 0 := fun h0 ↦ by
      have hwx := congrFun h0 x
      rw [directionalDeriv_apply, show coordEquiv hcard hα x + β' = coordEquiv hcard hα y by
        dsimp [β']; ring, Equiv.symm_apply_apply] at hwx
      exact hxy (sub_eq_zero.mp hwx).symm
    have hw_mem : directionalDeriv hcard hα β' a ∈ cyclicDerivativeDescendant hcard hα C β := by
      rw [cyclicDerivativeDescendant_eq_of_ne_zero hcard hα hC hβ hβ']
      exact minimalDerivativeDescendant_le_cyclicDerivativeDescendant hcard hα C β'
        ((mem_minimalDerivativeDescendant_iff hcard hα).mpr ⟨a, ha_mem, rfl⟩)
    have hdist_le := Set.hammingMinDist_le_hammingNorm
      (cyclicDerivativeDescendant hcard hα C β).zero_mem hw_mem hw_ne0
    let e := (coordEquiv hcard hα).trans ((Equiv.addRight β').trans (coordEquiv hcard hα).symm)
    have hnorm_w : hammingNorm (directionalDeriv hcard hα β' a) ≤ 2 * hammingNorm a := by
      rw [show directionalDeriv hcard hα β' a = a ∘ e + (-a) by
        ext z; simp [e, directionalDeriv_apply, sub_eq_add_neg]]
      exact (TauCeti.hammingNorm_add_le _ _).trans_eq
        (by rw [Equiv.hammingNorm_comp e a, TauCeti.hammingNorm_neg a, two_mul])
    omega

end

end PropOneAndTwo

/-! ### 5. Cyclic derivative ascendants -/

section Ascendants

private lemma extendedMinimalCode_zero_eq_repetitionCode {K : Type*} [Field K] [Fintype K]
    [Algebra (ZMod 2) K] {n : ℕ} [NeZero n] (hcard : Fintype.card K = n + 1)
    {α : K} (hα : IsPrimitiveRoot α n) :
    extendedMinimalCode α (0 : ZMod n) = TauCeti.repetitionCode (ZMod 2) (Option (Fin n)) := by
  have hn1 : (n : ZMod 2) = 1 := natCast_eq_one_of_card_eq_succ hcard
  rw [extendedMinimalCode_def, minimalCyclicCode_zero hα]
  ext v; simp only [TauCeti.mem_parityExtension, TauCeti.mem_repetitionCode]
  constructor
  · rintro ⟨⟨c, hc⟩, hsum⟩; refine ⟨c, funext fun x ↦ ?_⟩
    rcases x with _ | i
    · have hs : ∑ i : Fin n, v (some i) = c :=
        (Finset.sum_congr (g := fun _ ↦ c) rfl fun i _ ↦ congrFun hc.symm i).trans
          (by simp [hn1])
      rw [Fintype.sum_option, hs] at hsum
      exact ((by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) (v none) c hsum).symm
    · exact congrFun hc i
  · rintro ⟨c, rfl⟩; refine ⟨⟨c, rfl⟩, ?_⟩
    rw [Fintype.sum_option]; change c + ∑ _ : Fin n, c = 0
    rw [show ∑ _ : Fin n, c = c by simp [hn1]]; exact (by decide : ∀ a : ZMod 2, a + a = 0) c

section
variable {m : ℕ} [NeZero (2 ^ m - 1)] {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 2) K]
variable (hcard : Fintype.card K = (2 ^ m - 1) + 1) {α : K} (hα : IsPrimitiveRoot α (2 ^ m - 1))

/-- Characterization of the exponent set of `A(C)`: `s ∈ S_A ↔ cc(P(s)) ⊆ S_C`. -/
theorem mem_extendedCodeExponentSet_cyclicDerivativeAscendant_iff
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))} (hC : IsExtendedCyclicCode C)
    (s : ZMod (2 ^ m - 1)) :
    s ∈ extendedCodeExponentSet hα (isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα C) ↔
      cosetClosure (2 ^ m - 1) 2 (properCoveredSet m s.val) ⊆ extendedCodeExponentSet hα hC := by
  have hA := isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα C
  rw [← extendedMinimalCode_le_extendedCode_iff hα (extendedCodeExponentSet_closed hα hA) s,
    extendedCode_extendedCodeExponentSet hα hA]
  refine ⟨fun hmin ↦ ?_, fun hsub ↦ le_cyclicDerivativeAscendant_of_isExtendedCyclicCode hcard hα
    (isExtendedCyclicCode_extendedMinimalCode hα s) fun β hβ ↦ ?_⟩
  · have hdesc := (cyclicDerivativeDescendant_mono hcard hα hmin 1).trans
      (cyclicDerivativeDescendant_cyclicDerivativeAscendant_le hcard hα C one_ne_zero)
    rwa [cyclicDerivativeDescendant_extendedMinimalCode hcard hα s one_ne_zero,
      ← extendedCode_extendedCodeExponentSet hα hC, extendedCode_le_iff hα
        (cosetClosure_properCovered_closed s) (extendedCodeExponentSet_closed hα hC)] at hdesc
  · rwa [cyclicDerivativeDescendant_extendedMinimalCode hcard hα s hβ,
      ← extendedCode_extendedCodeExponentSet hα hC, extendedCode_le_iff hα
        (cosetClosure_properCovered_closed s) (extendedCodeExponentSet_closed hα hC)]

/-- Dimension upper bound `finrank (A(C)) ≤ ∑ i ≤ deg(S_C) + 1, choose m i`. -/
theorem finrank_cyclicDerivativeAscendant_le
    {C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))} (hC : IsExtendedCyclicCode C) :
    Module.finrank (ZMod 2) (cyclicDerivativeAscendant hcard hα C) ≤
      ∑ i ∈ Finset.range (exponentDeg m (extendedCodeExponentSet hα hC) + 2), Nat.choose m i := by
  have hA := isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα C
  rw [← extendedCode_extendedCodeExponentSet hα hA,
    finrank_extendedCode hα (extendedCodeExponentSet_closed hα hA)]
  refine (Finset.card_le_card fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s, ?_⟩).trans
    (card_filter_card_bitSupport_le (exponentDeg m (extendedCodeExponentSet hα hC) + 1))
  by_cases hs0 : s = 0
  · simp [hs0]
  · obtain ⟨t, ht⟩ := exists_mem_bitSupport_of_ne_zero hs0
    have hle := card_bitSupport_le_exponentDeg
      (((mem_extendedCodeExponentSet_cyclicDerivativeAscendant_iff hcard hα hC s).mp hs)
        (subset_cosetClosure _ 2 _
          (mem_properCoveredSet_iff.mpr ⟨_, Finset.erase_ssubset ht, rfl⟩)))
    rw [ZMod.val_natCast_of_lt (lt_trans (sum_two_pow_lt_of_ssubset (Finset.erase_ssubset ht))
      s.val_lt), Nat.bitSupport_sum_two_pow, Finset.card_erase_of_mem ht] at hle; omega

/-- Distance bound `d(C) ≤ 2 * d(A(C))` for cyclic derivative ascendants. -/
theorem hammingMinDist_le_two_mul_cyclicDerivativeAscendant
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))) :
    Set.hammingMinDist (C : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) ≤
      2 * Set.hammingMinDist
        (cyclicDerivativeAscendant hcard hα C : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) := by
  have hA := isExtendedCyclicCode_cyclicDerivativeAscendant hcard hα C
  by_cases hDA : cyclicDerivativeDescendant hcard hα (cyclicDerivativeAscendant hcard hα C) 1 = ⊥
  · have hM0_le : extendedMinimalCode α (0 : ZMod (2 ^ m - 1)) ≤
        cyclicDerivativeAscendant hcard hα C :=
      le_cyclicDerivativeAscendant_of_isExtendedCyclicCode hcard hα
        (isExtendedCyclicCode_extendedMinimalCode hα 0) fun β _ ↦
          (cyclicDerivativeDescendant_le_of_isExtendedCyclicCode hcard hα
            (isExtendedCyclicCode_bot _) (le_trans
              (minimalDerivativeDescendant_extendedMinimalCode_le hcard hα 0 β) (by
                rw [ZMod.val_zero, properCoveredSet_zero, cosetClosure_def, Finset.biUnion_empty,
                  extendedCode_empty hα]))).trans bot_le
    have hS_A := extendedCodeExponentSet_closed hα hA
    have hA_le_M0 : cyclicDerivativeAscendant hcard hα C ≤ extendedMinimalCode α 0 := by
      rw [← extendedCode_extendedCodeExponentSet hα hA, show extendedMinimalCode α (0 :
          ZMod (2 ^ m - 1)) = extendedCode α {0} by rw [extendedMinimalCode_def,
          extendedCode_def, minimalCyclicCode_def, ZMod.card, ZMod.cyclotomicCoset_zero],
        extendedCode_le_iff hα hS_A (fun x hx ↦ by rw [Finset.mem_singleton] at hx; simp [hx])]
      intro s hs; rw [Finset.mem_singleton]; by_contra hs0
      obtain ⟨t, ht⟩ := exists_mem_bitSupport_of_ne_zero hs0
      have hmin_le : extendedMinimalCode α s ≤ cyclicDerivativeAscendant hcard hα C := by
        rwa [← extendedCode_extendedCodeExponentSet hα hA,
          extendedMinimalCode_le_extendedCode_iff hα hS_A s]
      have hdesc := hDA ▸ cyclicDerivativeDescendant_mono hcard hα hmin_le 1
      rw [cyclicDerivativeDescendant_extendedMinimalCode hcard hα s one_ne_zero,
        ← extendedCode_empty hα, extendedCode_le_iff hα
          (cosetClosure_properCovered_closed s) (by simp)] at hdesc
      exact Finset.notMem_empty _ (hdesc (subset_cosetClosure _ 2 _
        (mem_properCoveredSet_iff.mpr ⟨_, Finset.erase_ssubset ht, rfl⟩)))
    have hdist_A : Set.hammingMinDist (cyclicDerivativeAscendant hcard hα C :
        Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) = Fintype.card (Option (Fin (2 ^ m - 1))) := by
      rw [(le_antisymm hA_le_M0 hM0_le).trans
          (extendedMinimalCode_zero_eq_repetitionCode hcard hα),
        TauCeti.hammingMinDist_repetitionCode]
    exact (Set.hammingMinDist_le_card).trans (by omega)
  · obtain ⟨v, hv⟩ := (Submodule.ne_bot_iff _).mp hDA
    exact (Set.hammingMinDist_le_of_subset
        ⟨v, hv.1, 0, (cyclicDerivativeDescendant hcard hα _ 1).zero_mem, hv.2⟩
        (cyclicDerivativeDescendant_cyclicDerivativeAscendant_le hcard hα C one_ne_zero)).trans
      (hammingMinDist_cyclicDerivativeDescendant_le hcard hα hA one_ne_zero)

/-- Real-valued form of the ascendant distance bound: `d(C) / 2 ≤ d(A(C))`. -/
theorem div_two_le_hammingMinDist_cyclicDerivativeAscendant
    (C : TauCeti.LinearCode (ZMod 2) (Option (Fin (2 ^ m - 1)))) :
    (Set.hammingMinDist (C : Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) : ℝ) / 2 ≤
      (Set.hammingMinDist (cyclicDerivativeAscendant hcard hα C :
        Set (Option (Fin (2 ^ m - 1)) → ZMod 2)) : ℝ) :=
  (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
    rw [mul_comm]; exact_mod_cast hammingMinDist_le_two_mul_cyclicDerivativeAscendant hcard hα C)

end

end Ascendants

end Papers.arxiv_2209_09051
