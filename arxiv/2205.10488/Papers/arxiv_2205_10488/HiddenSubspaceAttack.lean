module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriyan Bilyk, Javad Doliskani, Zhiyong
   Gong, "Cryptanalysis of Three Quantum Money Schemes", arXiv:2205.10488,
   https://arxiv.org/abs/2205.10488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10488.HiddenSubspace

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 3 (Part 2): Lemma 3.1, Proposition 3.6, and Pointwise-Vanishing Counterexamples

This module completes the formalization of Section 3 (`main.tex:276-380`) of Bilyk, Doliskani,
and Gong (`arXiv:2205.10488`):

* **Lemma 3.1 (`\label{lem:poly-orac}`, `main.tex:277-280`)**: `lemma_poly_orac_general`,
  `lemma_poly_orac_ideal`, `lemma_poly_orac_pointwise`, and `lemma_poly_orac_multilinear`.
* **Proposition 3.6 (`\label{prp:tang-intrs}`, `main.tex:350-369`)**: `tangentLinearMap`,
  `tangentLinearMapSub_surjective`, `card_fiber_tangentLinearMapSub`, `claim_half_vanish_linear`,
  `subspace_le_ker_jacobianMatrix`, `prop_tang_intrs`, and `prop_tang_intrs_exp_bound` under the
  scheme-theoretic ideal `idealDegreeLe A d` matching `main.tex:338-369` and Section 3.4.
* **Pointwise/multilinear vanishing counterexamples**:
  `counterexample_pointwiseVanishing_not_subset_tangent`,
  `counterexample_multilinearVanishing_not_subset_tangent`, and
  `prob_pointwiseVanishing_ker_eq_bot`.
-/

public section

namespace Papers.arxiv_2205_10488

open Matrix Finset MvPolynomial
open scoped BigOperators

section Cryptanalysis

variable {n : ℕ}

/-- Any subspace of `𝔽₂[T₁, …, Tₙ]` of bounded total degree is finite. -/
theorem finite_of_totalDegree_le (S : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2)))
    (d : ℕ) (hdeg : ∀ f ∈ S, f.totalDegree ≤ d) : Finite S := by
  let B : Type := Fin n → Fin (d + 1)
  let toCoeff : S → (B → ZMod 2) := fun f b ↦
    f.1.coeff (Finsupp.equivFunOnFinite.symm fun j ↦ (b j : ℕ))
  have hinj : Function.Injective toCoeff := by
    intro f₁ f₂ h
    apply Subtype.ext
    ext m
    by_cases hm : ∀ j : Fin n, m j ≤ d
    · let b : B := fun j ↦ ⟨m j, Nat.lt_succ_of_le (hm j)⟩
      have hb : (Finsupp.equivFunOnFinite.symm fun j ↦ (b j : ℕ)) = m := by
        ext j; simp [b]
      have hval : toCoeff f₁ b = toCoeff f₂ b := congrFun h b
      simp only [toCoeff, hb] at hval
      exact hval
    · push Not at hm
      obtain ⟨j, hj⟩ := hm
      have hzero : ∀ f : S, f.1.coeff m = 0 := fun f ↦ by
        by_contra hne
        have hmem : m ∈ f.1.support := MvPolynomial.mem_support_iff.mpr hne
        have hle1 : m j ≤ m.sum fun _ e ↦ e := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)
        have hle2 : m.sum (fun _ e ↦ e) ≤ f.1.totalDegree :=
          MvPolynomial.le_totalDegree hmem
        have hle3 : f.1.totalDegree ≤ d := hdeg f.1 f.2
        omega
      rw [hzero f₁, hzero f₂]
  exact Finite.of_injective toCoeff hinj

instance finite_idealDegreeLe (A : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    Finite (idealDegreeLe A d) :=
  finite_of_totalDegree_le (idealDegreeLe A d) d fun _ hf ↦ (mem_idealDegreeLe.mp hf).2

instance finite_pointwiseVanishingDegreeLe (A : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    Finite (pointwiseVanishingDegreeLe A d) :=
  finite_of_totalDegree_le (pointwiseVanishingDegreeLe A d) d fun _ hf ↦
    (mem_pointwiseVanishingDegreeLe.mp hf).1

instance finite_multilinearVanishingDegreeLe (A : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    Finite (multilinearVanishingDegreeLe A d) :=
  finite_of_totalDegree_le (multilinearVanishingDegreeLe A d) d fun _ hf ↦
    (mem_multilinearVanishingDegreeLe.mp hf).1

/-- For `v ∉ A`, there exists `w ∈ A⊥` with `w · v = 1`. -/
theorem exists_orthComp_dot_eq_one {A : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {v : Fin n → ZMod 2} (hv : v ∉ A) : ∃ w ∈ orthComp A, f2Dot w v = 1 := by
  have hv' : v ∉ orthComp (orthComp A) := by rwa [orthComp_orthComp]
  rw [mem_orthComp] at hv'
  push Not at hv'
  obtain ⟨w, hw, hne⟩ := hv'
  rcases zmod2_eq_zero_or_one (f2Dot w v) with h0 | h1
  · exact absurd h0 hne
  · exact ⟨w, hw, h1⟩

/-- Any nonzero `𝔽₂`-linear functional on a finite `𝔽₂`-vector space vanishes on exactly half of
the space. -/
theorem card_ker_linearMap_half {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (φ : V →ₗ[ZMod 2] ZMod 2) (hφ : ∃ u : V, φ u = 1) :
    2 * (Finset.univ.filter fun s : V ↦ φ s = 0).card = Fintype.card V := by
  classical
  obtain ⟨u, hu⟩ := hφ
  have hu2 : ∀ s : V, s + u + u = s := fun s ↦ by
    have h2u : u + u = 0 := by
      calc u + u = (1 : ZMod 2) • u + (1 : ZMod 2) • u := by simp
        _ = ((1 : ZMod 2) + 1) • u := (add_smul _ _ _).symm
        _ = (0 : ZMod 2) • u := by congr 1
        _ = 0 := zero_smul _ _
    rw [add_assoc, h2u, add_zero]
  have hbij : (Finset.univ.filter fun s : V ↦ φ s = 0).card =
      (Finset.univ.filter fun s : V ↦ φ s ≠ 0).card := by
    refine Finset.card_bij (fun s _ ↦ s + u) ?_ ?_ ?_
    · intro s hs
      have h0 : φ s = 0 := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, h0, zero_add, hu]
      decide
    · intro s₁ _ s₂ _ h12
      exact add_right_cancel h12
    · intro t ht
      have hne : φ t ≠ 0 := (Finset.mem_filter.mp ht).2
      have ht1 : φ t = 1 := by
        rcases zmod2_eq_zero_or_one (φ t) with h0 | h1
        · exact absurd h0 hne
        · exact h1
      refine ⟨t + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu2 t⟩
      rw [map_add, ht1, hu]
      decide
  have hpart := card_filter_add_card_filter_not (Finset.univ : Finset V) (fun s : V ↦ φ s = 0)
  rw [Finset.card_univ] at hpart
  have hbij' : (Finset.univ.filter fun s : V ↦ φ s = 0).card =
      (Finset.univ.filter fun s : V ↦ ¬ φ s = 0).card := hbij
  omega

/-- Generic halving and union-bound theorem underlying both Lemma 3.1 and Proposition 3.6. -/
theorem card_filter_eq_subspace_ge {S : Type*} [Fintype S] [Nonempty S]
    (A : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ A)] [Fintype A]
    (pred : S → (Fin n → ZMod 2) → Prop) [∀ s v, Decidable (pred s v)]
    (hA : ∀ s : S, ∀ a ∈ A, pred s a)
    (hhalf : ∀ v : Fin n → ZMod 2, v ∉ A →
      2 * (Finset.univ.filter fun s : S ↦ pred s v).card = Fintype.card S)
    (m : ℕ) :
    ((Finset.univ.filter fun p : Fin m → S ↦
      ∀ v : Fin n → ZMod 2, (∀ i : Fin m, pred (p i) v) ↔ v ∈ A).card : ℝ) /
      (Fintype.card (Fin m → S) : ℝ) ≥
        1 - ((2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ)) := by
  classical
  let good : Finset (Fin m → S) :=
    Finset.univ.filter fun p ↦ ∀ v : Fin n → ZMod 2, (∀ i : Fin m, pred (p i) v) ↔ v ∈ A
  let bad : Finset (Fin m → S) :=
    Finset.univ.filter fun p ↦ ∃ v : Fin n → ZMod 2, v ∉ A ∧ ∀ i : Fin m, pred (p i) v
  have hcomp : good.card + bad.card = Fintype.card (Fin m → S) := by
    have hdisj : Disjoint good bad := by
      rw [Finset.disjoint_filter]
      intro p _ hgood ⟨v, hvA, hv⟩
      exact hvA ((hgood v).mp hv)
    have hunion : good ∪ bad = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, good, bad, Finset.mem_filter,
        true_and]
      by_cases h : ∃ v : Fin n → ZMod 2, v ∉ A ∧ ∀ i : Fin m, pred (p i) v
      · exact Or.inr h
      · left
        intro v
        constructor
        · intro hv
          by_contra hvA
          exact h ⟨v, hvA, hv⟩
        · intro hvA i
          exact hA (p i) v hvA
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  let badAt (v : Fin n → ZMod 2) : Finset (Fin m → S) :=
    Finset.univ.filter fun p ↦ ∀ i : Fin m, pred (p i) v
  have hbad_sub : bad ⊆ (Finset.univ.filter (· ∉ A)).biUnion badAt := by
    intro p hp
    obtain ⟨v, hvA, hv⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hbad_card : bad.card ≤ ∑ v ∈ Finset.univ.filter (· ∉ A), (badAt v).card :=
    (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
  have hbadAt_card : ∀ v : Fin n → ZMod 2,
      (badAt v).card = (Finset.univ.filter fun s : S ↦ pred s v).card ^ m := by
    intro v
    have hcard_eq : (badAt v).card =
        Fintype.card (Fin m → { s : S // pred s v }) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun p hp i ↦ ⟨p i, (Finset.mem_filter.mp hp).2 i⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ h
        ext i
        exact congrArg Subtype.val (congrFun h i)
      · intro q _
        exact ⟨fun i ↦ (q i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (q i).2⟩, rfl⟩
    rw [hcard_eq, Fintype.card_fun, Fintype.card_subtype, Fintype.card_fin]
  have hSpos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htot : (Fintype.card (Fin m → S) : ℝ) = (Fintype.card S : ℝ) ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin m → S) : ℝ) := by
    rw [htot]; positivity
  have hbadAt_real : ∀ v ∈ Finset.univ.filter (· ∉ A),
      ((badAt v).card : ℝ) = (Fintype.card S : ℝ) ^ m / (2 ^ m : ℝ) := by
    intro v hv
    have hvA : v ∉ A := (Finset.mem_filter.mp hv).2
    have hh : (2 : ℝ) * ((Finset.univ.filter fun s : S ↦ pred s v).card : ℝ) =
        (Fintype.card S : ℝ) := by
      exact_mod_cast hhalf v hvA
    rw [hbadAt_card v, Nat.cast_pow]
    have hdiv : ((Finset.univ.filter fun s : S ↦ pred s v).card : ℝ) =
        (Fintype.card S : ℝ) / 2 := by linarith
    rw [hdiv, div_pow]
  have hcompl_card : ((Finset.univ.filter (· ∉ A)).card : ℝ) = 2 ^ n - Fintype.card A := by
    have hpart := card_filter_add_card_filter_not
      (Finset.univ : Finset (Fin n → ZMod 2)) (· ∈ A)
    have huniv : (Finset.univ : Finset (Fin n → ZMod 2)).card = 2 ^ n := by
      simp [Fintype.card_pi, ZMod.card]
    have hAin : (Finset.univ.filter (· ∈ A)).card = Fintype.card A := by
      rw [Fintype.card_subtype]
    rw [huniv, hAin] at hpart
    have hpartR : (Fintype.card A : ℝ) + ((Finset.univ.filter (· ∉ A)).card : ℝ) = 2 ^ n := by
      exact_mod_cast hpart
    linarith
  have hbad_le : (bad.card : ℝ) ≤
      (2 ^ n - Fintype.card A : ℝ) * ((Fintype.card S : ℝ) ^ m / (2 ^ m : ℝ)) := by
    calc
      (bad.card : ℝ) ≤ ∑ v ∈ Finset.univ.filter (· ∉ A), ((badAt v).card : ℝ) := by
        exact_mod_cast hbad_card
      _ = ∑ _v ∈ Finset.univ.filter (· ∉ A), ((Fintype.card S : ℝ) ^ m / (2 ^ m : ℝ)) :=
        Finset.sum_congr rfl hbadAt_real
      _ = ((Finset.univ.filter (· ∉ A)).card : ℝ) * ((Fintype.card S : ℝ) ^ m / (2 ^ m : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 ^ n - Fintype.card A : ℝ) * ((Fintype.card S : ℝ) ^ m / (2 ^ m : ℝ)) := by
        rw [hcompl_card]
  have hcompR : (good.card : ℝ) + (bad.card : ℝ) = (Fintype.card (Fin m → S) : ℝ) := by
    exact_mod_cast hcomp
  have hgood_eq : (good.card : ℝ) / (Fintype.card (Fin m → S) : ℝ) =
      1 - (bad.card : ℝ) / (Fintype.card (Fin m → S) : ℝ) := by
    rw [show (good.card : ℝ) = (Fintype.card (Fin m → S) : ℝ) - (bad.card : ℝ) by linarith,
      sub_div, div_self htot_pos.ne']
  rw [ge_iff_le]
  have hgood_card :
      (Finset.univ.filter fun p : Fin m → S ↦
        ∀ v : Fin n → ZMod 2, (∀ i : Fin m, pred (p i) v) ↔ v ∈ A).card = good.card := by
    congr 1
  rw [hgood_card, hgood_eq]
  have hfrac : (bad.card : ℝ) / (Fintype.card (Fin m → S) : ℝ) ≤
      (2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ) := by
    rw [div_le_iff₀ htot_pos, htot]
    calc
      (bad.card : ℝ) ≤ (2 ^ n - Fintype.card A : ℝ) * ((Fintype.card S : ℝ) ^ m / (2 ^ m : ℝ)) :=
        hbad_le
      _ = (2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ) * (Fintype.card S : ℝ) ^ m := by ring
  linarith

/-- Helper exponential comparison: when `β > 1` and `m ≥ β * n`,
`1 - (2^n - |A|) / 2^m ≥ 1 - 2^{-((β - 1) * n)}`. -/
theorem one_sub_card_div_pow_ge_rpow (A : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype A]
    {m : ℕ} {β : ℝ} (hβm : β * (n : ℝ) ≤ (m : ℝ)) :
    1 - (2 : ℝ) ^ (-((β - 1) * (n : ℝ))) ≤
      1 - ((2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ)) := by
  have hA0 : (0 : ℝ) ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
  have h1 : (2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ) ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ m := by
    gcongr
    linarith
  have h2 : (2 : ℝ) ^ n / (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (-((β - 1) * (n : ℝ))) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 m, ← Real.rpow_sub zero_lt_two]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-- **Lemma 3.1 (`\label{lem:poly-orac}`, `main.tex:277-280`, Aaronson–Christiano Lemma 29)**
in its unified form: for any finite `𝔽₂`-subspace `S` of polynomials vanishing on `A` that
contains all linear forms `∑ wⱼ Tⱼ` with `w ∈ A⊥`, every tuple `p₁, …, pₘ ∈ S` has common zero
set `Z(p) ⊇ A`, and for uniformly random `p₁, …, pₘ ∈ S`,
`Pr[Z(p) = A] ≥ 1 - (2^n - |A|) / 2^m`. -/
theorem lemma_poly_orac_general (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] [Fintype A]
    (S : Submodule (ZMod 2) (MvPolynomial (Fin n) (ZMod 2))) [Fintype S]
    (hvan : ∀ f ∈ S, ∀ a ∈ A, eval a f = 0)
    (hlin : ∀ w ∈ orthComp A, linearForm w ∈ S) (m : ℕ) :
    (∀ p : Fin m → S, ∀ a ∈ A, ∀ i : Fin m, eval a (p i).1 = 0) ∧
    ((Finset.univ.filter fun p : Fin m → S ↦
      ∀ v : Fin n → ZMod 2, (∀ i : Fin m, eval v (p i).1 = 0) ↔ v ∈ A).card : ℝ) /
      (Fintype.card (Fin m → S) : ℝ) ≥
        1 - ((2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ)) := by
  refine ⟨fun p a ha i ↦ hvan (p i).1 (p i).2 a ha, ?_⟩
  have : Nonempty S := ⟨0⟩
  have hge := card_filter_eq_subspace_ge A (fun (s : S) v ↦ eval v s.1 = 0)
    (fun s a ha ↦ hvan s.1 s.2 a ha) (fun v hv ↦ by
      let φ : S →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun s ↦ eval v s.1
          map_add' := fun s₁ s₂ ↦ by simp
          map_smul' := fun c s ↦ by simp [MvPolynomial.smul_eq_C_mul] }
      obtain ⟨w, hw, hwv⟩ := exists_orthComp_dot_eq_one hv
      exact card_ker_linearMap_half φ ⟨⟨linearForm w, hlin w hw⟩, by simpa [φ] using hwv⟩) m
  have hcard_eq :
      (Finset.univ.filter fun p : Fin m → S ↦
        ∀ v : Fin n → ZMod 2, (∀ i : Fin m, eval v (p i).1 = 0) ↔ v ∈ A).card =
      (@Finset.filter (Fin m → S)
        (fun p ↦ ∀ v : Fin n → ZMod 2, (∀ i : Fin m, eval v (p i).1 = 0) ↔ v ∈ A) _
        Finset.univ).card := by
    congr 1
  exact hge.trans (le_of_eq (by rw [← hcard_eq]))

/-- **Lemma 3.1** for the scheme-theoretic ideal space `I_{d, Y}`
(`d ≥ 1`). -/
theorem lemma_poly_orac_ideal (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] [Fintype A]
    {d : ℕ} (hd : 1 ≤ d) [Fintype (idealDegreeLe A d)] (m : ℕ) :
    (∀ p : Fin m → idealDegreeLe A d, ∀ a ∈ A, ∀ i : Fin m, eval a (p i).1 = 0) ∧
    ((Finset.univ.filter fun p : Fin m → idealDegreeLe A d ↦
      ∀ v : Fin n → ZMod 2, (∀ i : Fin m, eval v (p i).1 = 0) ↔ v ∈ A).card : ℝ) /
      (Fintype.card (Fin m → idealDegreeLe A d) : ℝ) ≥
        1 - ((2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ)) :=
  lemma_poly_orac_general A (idealDegreeLe A d)
    (fun _ hf _ ha ↦ eval_eq_zero_of_mem_linearVarietyIdeal (mem_idealDegreeLe.mp hf).1 ha)
    (fun w hw ↦ mem_idealDegreeLe.mpr
      ⟨by rw [linearVarietyIdeal_eq_span]; exact Ideal.subset_span ⟨w, hw, rfl⟩,
        (totalDegree_linearForm_le w).trans hd⟩) m

/-- **Lemma 3.1** for the pointwise-vanishing space `I_{d, A}^{pt}`
(`d ≥ 1`). -/
theorem lemma_poly_orac_pointwise (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] [Fintype A]
    {d : ℕ} (hd : 1 ≤ d) [Fintype (pointwiseVanishingDegreeLe A d)] (m : ℕ) :
    (∀ p : Fin m → pointwiseVanishingDegreeLe A d, ∀ a ∈ A, ∀ i : Fin m, eval a (p i).1 = 0) ∧
    ((Finset.univ.filter fun p : Fin m → pointwiseVanishingDegreeLe A d ↦
      ∀ v : Fin n → ZMod 2, (∀ i : Fin m, eval v (p i).1 = 0) ↔ v ∈ A).card : ℝ) /
      (Fintype.card (Fin m → pointwiseVanishingDegreeLe A d) : ℝ) ≥
        1 - ((2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ)) :=
  lemma_poly_orac_general A (pointwiseVanishingDegreeLe A d)
    (fun _ hf ↦ (mem_pointwiseVanishingDegreeLe.mp hf).2)
    (fun w hw ↦ mem_pointwiseVanishingDegreeLe.mpr
      ⟨(totalDegree_linearForm_le w).trans hd, fun a ha ↦ by
        rw [eval_linearForm, f2Dot_comm]; exact mem_orthComp.mp hw a ha⟩) m

/-- **Lemma 3.1** for the multilinear vanishing space `I_{d, A}^{ml}`
(`d ≥ 1`). -/
theorem lemma_poly_orac_multilinear (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] [Fintype A]
    {d : ℕ} (hd : 1 ≤ d) [Fintype (multilinearVanishingDegreeLe A d)] (m : ℕ) :
    (∀ p : Fin m → multilinearVanishingDegreeLe A d, ∀ a ∈ A, ∀ i : Fin m, eval a (p i).1 = 0) ∧
    ((Finset.univ.filter fun p : Fin m → multilinearVanishingDegreeLe A d ↦
      ∀ v : Fin n → ZMod 2, (∀ i : Fin m, eval v (p i).1 = 0) ↔ v ∈ A).card : ℝ) /
      (Fintype.card (Fin m → multilinearVanishingDegreeLe A d) : ℝ) ≥
        1 - ((2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ)) :=
  lemma_poly_orac_general A (multilinearVanishingDegreeLe A d)
    (fun _ hf ↦ (mem_multilinearVanishingDegreeLe.mp hf).2.2)
    (fun w hw ↦ mem_multilinearVanishingDegreeLe.mpr
      ⟨(totalDegree_linearForm_le w).trans hd,
        fun mon hmon j ↦ by
          have hle1 : mon j ≤ mon.sum fun _ e ↦ e := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            exact Finset.single_le_sum (f := fun i ↦ mon i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ j)
          exact hle1.trans ((MvPolynomial.le_totalDegree hmon).trans (totalDegree_linearForm_le w)),
        fun a ha ↦ by rw [eval_linearForm, f2Dot_comm]; exact mem_orthComp.mp hw a ha⟩) m

/-! ### Tangent hyperplane map `D_x` and Proposition 3.6 (`main.tex:336-369`) -/

/-- The tangent hyperplane map `D_x(f) = ∑ⱼ (∂f/∂Tⱼ)(x) (Tⱼ - xⱼ)` (`main.tex:362-367`). -/
noncomputable def tangentLinearMap (x : Fin n → ZMod 2) :
    MvPolynomial (Fin n) (ZMod 2) →ₗ[ZMod 2] MvPolynomial (Fin n) (ZMod 2) where
  toFun f := ∑ j : Fin n, C (eval x (pderiv j f)) * (X j - C (x j))
  map_add' f g := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [MvPolynomial.smul_eq_C_mul, pderiv_C_mul, map_mul, eval_C, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- For `f ∈ I(Y)` and `x ∈ A`, the gradient `(∂f/∂Tⱼ)(x)` lies in `A⊥` (`equ:tang-intrs`,
`main.tex:342-348`). -/
theorem grad_mem_orthComp_of_mem_linearVarietyIdeal {A : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} (hx : x ∈ A) {f : MvPolynomial (Fin n) (ZMod 2)}
    (hf : f ∈ linearVarietyIdeal A) :
    (fun j : Fin n ↦ eval x (pderiv j f)) ∈ orthComp A := by
  rw [linearVarietyIdeal_eq_span] at hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨w, hw, rfl⟩
    have heq : (fun j : Fin n ↦ eval x (pderiv j (linearForm w))) = w := by
      ext j; simp [pderiv_linearForm]
    rwa [heq]
  · rw [mem_orthComp]
    intro y _
    simp only [map_zero]
    exact f2Dot_zero_right y
  · intro f₁ f₂ _ _ h₁ h₂
    have heq : (fun j : Fin n ↦ eval x (pderiv j (f₁ + f₂))) =
        (fun j ↦ eval x (pderiv j f₁)) + (fun j ↦ eval x (pderiv j f₂)) := by
      ext j; simp
    rw [heq]
    exact (orthComp A).add_mem h₁ h₂
  · intro r f₁ hf₁ hgrad
    have hf₁0 : eval x f₁ = 0 :=
      eval_eq_zero_of_mem_linearVarietyIdeal (by rwa [linearVarietyIdeal_eq_span]) hx
    have heq : (fun j : Fin n ↦ eval x (pderiv j (r • f₁))) =
        eval x r • (fun j ↦ eval x (pderiv j f₁)) := by
      ext j
      simp [smul_eq_mul, Derivation.leibniz, hf₁0]
    rw [heq]
    exact (orthComp A).smul_mem _ hgrad

/-- For `f ∈ I(Y)` and `x ∈ A`, `D_x(f)` is the homogeneous linear form `∑ⱼ (∂f/∂Tⱼ)(x) Tⱼ` and
lies in `I_{1, Y}` (`main.tex:355`, `362-367`). -/
theorem tangentLinearMap_eq_linearForm {A : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} (hx : x ∈ A) {f : MvPolynomial (Fin n) (ZMod 2)}
    (hf : f ∈ linearVarietyIdeal A) :
    tangentLinearMap x f = linearForm (fun j ↦ eval x (pderiv j f)) := by
  have hgrad : (fun j : Fin n ↦ eval x (pderiv j f)) ∈ orthComp A :=
    grad_mem_orthComp_of_mem_linearVarietyIdeal hx hf
  have hconst : ∑ j : Fin n, eval x (pderiv j f) * x j = 0 := by
    rw [← f2Dot_eq_sum, f2Dot_comm]
    exact mem_orthComp.mp hgrad x hx
  simp only [tangentLinearMap, LinearMap.coe_mk, AddHom.coe_mk, linearForm_eq_sum, mul_sub,
    Finset.sum_sub_distrib, ← map_mul, ← map_sum, hconst, map_zero, sub_zero]

theorem tangentLinearMap_mem_idealDegreeOne {A : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} (hx : x ∈ A) {f : MvPolynomial (Fin n) (ZMod 2)}
    (hf : f ∈ linearVarietyIdeal A) :
    tangentLinearMap x f ∈ idealDegreeLe A 1 := by
  rw [tangentLinearMap_eq_linearForm hx hf, mem_idealDegreeLe]
  exact ⟨by
      rw [linearVarietyIdeal_eq_span]
      exact Ideal.subset_span ⟨_, grad_mem_orthComp_of_mem_linearVarietyIdeal hx hf, rfl⟩,
    totalDegree_linearForm_le _⟩

/-- Every element of `I_{1, Y}` is a homogeneous linear form `∑ wⱼ Tⱼ` with `w ∈ A⊥`. -/
theorem eq_linearForm_of_mem_idealDegreeOne {A : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {h : MvPolynomial (Fin n) (ZMod 2)} (hh : h ∈ idealDegreeLe A 1) :
    h = linearForm (fun j ↦ eval 0 (pderiv j h)) := by
  have hh' := mem_idealDegreeLe.mp hh
  have h0 : eval 0 h = 0 := eval_eq_zero_of_mem_linearVarietyIdeal hh'.1 A.zero_mem
  ext mon
  by_cases hsum : mon.sum (fun _ e ↦ e) = 0
  · have hmon0 : mon = 0 := by
      ext j
      have hle : mon j ≤ mon.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact Finset.single_le_sum (f := fun i ↦ mon i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hmon0
    have hcoeff0 : h.coeff 0 = 0 := by
      simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using h0
    rw [hcoeff0, linearForm_eq_sum, MvPolynomial.coeff_sum]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  · by_cases hsum1 : mon.sum (fun _ e ↦ e) = 1
    · have hex : ∃ j : Fin n, mon = Finsupp.single j 1 := by
        have hne : ∃ j : Fin n, mon j ≠ 0 := by
          by_contra hall
          push Not at hall
          have hz : mon.sum (fun _ e ↦ e) = 0 := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            exact Finset.sum_eq_zero fun j _ ↦ hall j
          exact hsum hz
        obtain ⟨j, hj⟩ := hne
        refine ⟨j, ?_⟩
        ext i
        have hle_sum : mon.sum (fun _ e ↦ e) = ∑ l : Fin n, mon l :=
          Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
        rw [hle_sum] at hsum1
        by_cases hij : i = j
        · subst hij
          have hle : mon i ≤ 1 := by
            have := Finset.single_le_sum (f := fun l ↦ mon l) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)
            omega
          simp only [Finsupp.single_eq_same]
          omega
        · have hle2 : mon i + mon j ≤ 1 := by
            have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset (f := fun l ↦ mon l) hsub
            rw [Finset.sum_pair hij] at this
            omega
          rw [Finsupp.single_eq_of_ne hij]
          omega
      obtain ⟨j, rfl⟩ := hex
      have hlin_c : (linearForm fun i ↦ eval 0 (pderiv i h)).coeff (Finsupp.single j 1) =
          eval 0 (pderiv j h) := by
        simp only [linearForm_eq_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := by
            intro hc
            have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hc
            simp [hij] at this
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hlin_c, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
        MvPolynomial.coeff_pderiv]
      simp
    · have hgt : 1 < mon.sum (fun _ e ↦ e) := by omega
      have hleft : h.coeff mon = 0 := by
        by_contra hne
        have hmem : mon ∈ h.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : mon.sum (fun _ e ↦ e) ≤ h.totalDegree := MvPolynomial.le_totalDegree hmem
        have hdeg : h.totalDegree ≤ 1 := hh'.2
        omega
      have hright : (linearForm fun i ↦ eval 0 (pderiv i h)).coeff mon = 0 := by
        by_contra hne
        have hmem : mon ∈ (linearForm fun i ↦ eval 0 (pderiv i h)).support :=
          MvPolynomial.mem_support_iff.mpr hne
        have hle : mon.sum (fun _ e ↦ e) ≤ (linearForm fun i ↦ eval 0 (pderiv i h)).totalDegree :=
          MvPolynomial.le_totalDegree hmem
        have hdeg := totalDegree_linearForm_le (fun i ↦ eval 0 (pderiv i h))
        omega
      rw [hleft, hright]

/-- The restricted tangent map `D_x : I_{d, Y} → I_{1, Y}` (`main.tex:362-367`). -/
noncomputable def tangentLinearMapSub (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    {x : Fin n → ZMod 2} (hx : x ∈ A) (d : ℕ) :
    idealDegreeLe A d →ₗ[ZMod 2] idealDegreeLe A 1 where
  toFun f := ⟨tangentLinearMap x f.1,
    tangentLinearMap_mem_idealDegreeOne hx (mem_idealDegreeLe.mp f.2).1⟩
  map_add' f g := Subtype.ext (map_add (tangentLinearMap x) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (tangentLinearMap x) c f.1)

/-- `D_x : I_{d, Y} → I_{1, Y}` is surjective for every `d ≥ 1` and `x ∈ A` (`main.tex:368`). -/
theorem tangentLinearMapSub_surjective (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    {x : Fin n → ZMod 2} (hx : x ∈ A) {d : ℕ} (hd : 1 ≤ d) :
    Function.Surjective (tangentLinearMapSub A hx d) := by
  intro ⟨h, hh⟩
  have hh' := mem_idealDegreeLe.mp hh
  refine ⟨⟨h, mem_idealDegreeLe.mpr ⟨hh'.1, hh'.2.trans hd⟩⟩, ?_⟩
  apply Subtype.ext
  change tangentLinearMap x h = h
  have hlin := eq_linearForm_of_mem_idealDegreeOne hh
  have hw : (fun j ↦ eval 0 (pderiv j h)) ∈ orthComp A :=
    grad_mem_orthComp_of_mem_linearVarietyIdeal A.zero_mem hh'.1
  conv_lhs => rw [hlin]
  rw [tangentLinearMap_eq_linearForm hx (by
    rw [linearVarietyIdeal_eq_span]; exact Ideal.subset_span ⟨_, hw, rfl⟩)]
  conv_rhs => rw [hlin]
  congr 1
  ext j
  simp [pderiv_linearForm]

/-- Every fiber of `D_x : I_{d, Y} → I_{1, Y}` has the same size `|ker D_x|`, so pushing forward
the uniform distribution on `I_{d, Y}` yields the uniform distribution on `I_{1, Y}`
(`main.tex:361-368`). -/
theorem card_fiber_tangentLinearMapSub (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    {x : Fin n → ZMod 2} (hx : x ∈ A) {d : ℕ} (hd : 1 ≤ d)
    [Fintype (idealDegreeLe A d)] [Fintype (idealDegreeLe A 1)] (h : idealDegreeLe A 1) :
    (Finset.univ.filter fun f : idealDegreeLe A d ↦ tangentLinearMapSub A hx d f = h).card *
      Fintype.card (idealDegreeLe A 1) = Fintype.card (idealDegreeLe A d) := by
  classical
  have hfiber_eq : ∀ h₁ h₂ : idealDegreeLe A 1,
      (Finset.univ.filter fun f : idealDegreeLe A d ↦ tangentLinearMapSub A hx d f = h₁).card =
      (Finset.univ.filter fun f : idealDegreeLe A d ↦ tangentLinearMapSub A hx d f = h₂).card := by
    intro h₁ h₂
    obtain ⟨f₁, hf₁⟩ := tangentLinearMapSub_surjective A hx hd h₁
    obtain ⟨f₂, hf₂⟩ := tangentLinearMapSub_surjective A hx hd h₂
    refine Finset.card_bij (fun f _ ↦ f + (f₂ - f₁)) ?_ ?_ ?_
    · intro f hf
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_add, map_sub, (Finset.mem_filter.mp hf).2, hf₁, hf₂]
      abel
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro g hg
      refine ⟨g + (f₁ - f₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_add, map_sub, (Finset.mem_filter.mp hg).2, hf₁, hf₂]
        abel
      · abel
  have hsum :
      ∑ y : idealDegreeLe A 1,
        (Finset.univ.filter fun f : idealDegreeLe A d ↦ tangentLinearMapSub A hx d f = y).card =
      Fintype.card (idealDegreeLe A d) := by
    rw [← Finset.card_biUnion]
    · have hunion : (Finset.univ : Finset (idealDegreeLe A 1)).biUnion
          (fun y ↦ Finset.univ.filter fun f : idealDegreeLe A d ↦
            tangentLinearMapSub A hx d f = y) = Finset.univ := by
        ext f
        simp
      rw [hunion, Finset.card_univ]
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_filter]
      intro f _ h1 h2
      exact hne (h1.symm.trans h2)
  have hconst :
      ∑ y : idealDegreeLe A 1,
        (Finset.univ.filter fun f : idealDegreeLe A d ↦ tangentLinearMapSub A hx d f = y).card =
      (Finset.univ.filter fun f : idealDegreeLe A d ↦ tangentLinearMapSub A hx d f = h).card *
        Fintype.card (idealDegreeLe A 1) := by
    rw [Finset.sum_congr rfl fun y _ ↦ hfiber_eq y h, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_comm]
  rw [← hconst, hsum]

/-- **Claim inside proof of Proposition 3.6 (`main.tex:357`)**: for any `v ∉ A`, exactly half of
the elements of `I_{1, Y}` vanish at `v`. -/
theorem claim_half_vanish_linear (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype (idealDegreeLe A 1)] {v : Fin n → ZMod 2} (hv : v ∉ A) :
    2 * (Finset.univ.filter fun h : idealDegreeLe A 1 ↦ eval v h.1 = 0).card =
      Fintype.card (idealDegreeLe A 1) := by
  let φ : idealDegreeLe A 1 →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun h ↦ eval v h.1
      map_add' := fun h₁ h₂ ↦ by simp
      map_smul' := fun c h ↦ by simp [MvPolynomial.smul_eq_C_mul] }
  obtain ⟨w, hw, hwv⟩ := exists_orthComp_dot_eq_one hv
  exact card_ker_linearMap_half φ
    ⟨⟨linearForm w, mem_idealDegreeLe.mpr
        ⟨by rw [linearVarietyIdeal_eq_span]; exact Ideal.subset_span ⟨w, hw, rfl⟩,
          totalDegree_linearForm_le w⟩⟩,
      by simpa [φ] using hwv⟩

/-- Inclusion `A ≤ ker J_p(x)` (`equ:tang-intrs`, `main.tex:345-348`) for any tuple of polynomials
`p₁, …, pₘ ∈ I_{d, Y}` and `x ∈ A`. -/
theorem subspace_le_ker_jacobianMatrix {A : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} (hx : x ∈ A) {d m : ℕ} (p : Fin m → idealDegreeLe A d) :
    A ≤ LinearMap.ker (jacobianMatrix (fun i ↦ (p i).1) x).mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext i
  simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, Pi.zero_apply]
  have hgrad := grad_mem_orthComp_of_mem_linearVarietyIdeal hx (mem_idealDegreeLe.mp (p i).2).1
  rw [mem_orthComp] at hgrad
  have h := hgrad v hv
  rw [← f2Dot_eq_sum, f2Dot_comm]
  exact h

/-- **Proposition 3.6 (`\label{prp:tang-intrs}`, `main.tex:350-369`)**: for `x ∈ A`, `d ≥ 1`, and
`p₁, …, pₘ` drawn uniformly from the scheme-theoretic ideal space `I_{d, Y}`, the tangent space
`T_x X = ker J_p(x)` always contains `A`, and
`Pr[ker J_p(x) = A] ≥ 1 - (2^n - |A|) / 2^m`. -/
theorem prop_tang_intrs (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)] [Fintype A]
    {x : Fin n → ZMod 2} (hx : x ∈ A) {d : ℕ} (hd : 1 ≤ d) [Fintype (idealDegreeLe A d)] (m : ℕ) :
    (∀ p : Fin m → idealDegreeLe A d,
      A ≤ LinearMap.ker (jacobianMatrix (fun i ↦ (p i).1) x).mulVecLin) ∧
    ((Finset.univ.filter fun p : Fin m → idealDegreeLe A d ↦
      ∀ v : Fin n → ZMod 2,
        (jacobianMatrix (fun i ↦ (p i).1) x).mulVecLin v = 0 ↔ v ∈ A).card : ℝ) /
      (Fintype.card (Fin m → idealDegreeLe A d) : ℝ) ≥
        1 - ((2 ^ n - Fintype.card A : ℝ) / (2 ^ m : ℝ)) := by
  refine ⟨fun p ↦ subspace_le_ker_jacobianMatrix hx p, ?_⟩
  have : Nonempty (idealDegreeLe A d) := ⟨0⟩
  have hge := card_filter_eq_subspace_ge A
    (fun (s : idealDegreeLe A d) v ↦ f2Dot (fun j ↦ eval x (pderiv j s.1)) v = 0)
    (fun s a ha ↦ by
      have hgrad := grad_mem_orthComp_of_mem_linearVarietyIdeal hx (mem_idealDegreeLe.mp s.2).1
      rw [f2Dot_comm]
      exact mem_orthComp.mp hgrad a ha)
    (fun v hv ↦ by
      let φ : idealDegreeLe A d →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun s ↦ f2Dot (fun j ↦ eval x (pderiv j s.1)) v
          map_add' := fun s₁ s₂ ↦ by
            simp only [f2Dot_eq_sum, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c s ↦ by
            simp only [f2Dot_eq_sum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul, pderiv_C_mul,
              map_mul, eval_C, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring }
      obtain ⟨w, hw, hwv⟩ := exists_orthComp_dot_eq_one hv
      refine card_ker_linearMap_half φ
        ⟨⟨linearForm w, mem_idealDegreeLe.mpr
            ⟨by rw [linearVarietyIdeal_eq_span]; exact Ideal.subset_span ⟨w, hw, rfl⟩,
              (totalDegree_linearForm_le w).trans hd⟩⟩, ?_⟩
      change f2Dot (fun j ↦ eval x (pderiv j (linearForm w))) v = 1
      have hpd : (fun j ↦ eval x (pderiv j (linearForm w))) = w := by
        ext j; simp [pderiv_linearForm]
      rw [hpd, hwv]) m
  have hcard_eq :
      (Finset.univ.filter fun p : Fin m → idealDegreeLe A d ↦
        ∀ v : Fin n → ZMod 2,
          (jacobianMatrix (fun i ↦ (p i).1) x).mulVecLin v = 0 ↔ v ∈ A).card =
      (@Finset.filter (Fin m → idealDegreeLe A d)
        (fun p ↦ ∀ v : Fin n → ZMod 2,
          (∀ i : Fin m, f2Dot (fun j ↦ eval x (pderiv j (p i).1)) v = 0) ↔ v ∈ A) _
        Finset.univ).card := by
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.mulVecLin_apply, funext_iff,
      Matrix.mulVec, dotProduct, jacobianMatrix_apply, Pi.zero_apply, f2Dot_eq_sum]
  exact hge.trans (le_of_eq (by rw [hcard_eq]))

/-- Characterization connecting the decidable filter predicate in `prop_tang_intrs` to exact
submodule equality `ker J_p(x) = A`. -/
theorem ker_jacobianMatrix_eq_iff (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    {m : ℕ} (p : Fin m → MvPolynomial (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    LinearMap.ker (jacobianMatrix p x).mulVecLin = A ↔
      ∀ v : Fin n → ZMod 2, (jacobianMatrix p x).mulVecLin v = 0 ↔ v ∈ A := by
  simp only [Submodule.ext_iff, LinearMap.mem_ker]

/-- Exponential success bound `Pr[ker J_p(x) = A] ≥ 1 - 2^{-((β - 1) n)}` (`main.tex:352`)
for `m ≥ β n` with `β > 1`. -/
theorem prop_tang_intrs_exp_bound (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ A)]
    {x : Fin n → ZMod 2} (hx : x ∈ A) {d : ℕ} (hd : 1 ≤ d) [Fintype (idealDegreeLe A d)]
    {m : ℕ} {β : ℝ} (hβm : β * (n : ℝ) ≤ (m : ℝ)) :
    ((Finset.univ.filter fun p : Fin m → idealDegreeLe A d ↦
      ∀ v : Fin n → ZMod 2,
        (jacobianMatrix (fun i ↦ (p i).1) x).mulVecLin v = 0 ↔ v ∈ A).card : ℝ) /
      (Fintype.card (Fin m → idealDegreeLe A d) : ℝ) ≥
        1 - (2 : ℝ) ^ (-((β - 1) * (n : ℝ))) := by
  let _ : Fintype A := Fintype.ofFinite A
  exact (one_sub_card_div_pow_ge_rpow A hβm).trans (prop_tang_intrs A hx hd m).2

/-! ### Formalization-note counterexamples for pointwise/multilinear vanishing over `𝔽₂` -/

/-- **Counterexample (unreduced pointwise vanishing)**: in `𝔽₂[T₁, T₂]`, the polynomial
`f = T₁² + T₁` lies in `I_{2, A}^{pt}` for the 1-dimensional subspace `A = span{(1, 0)}`,
yet its Jacobian kernel at `x = 0 ∈ A` does not contain `A`. -/
theorem counterexample_pointwiseVanishing_not_subset_tangent :
    let A : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {![1, 0]}
    let f : MvPolynomial (Fin 2) (ZMod 2) := X 0 ^ 2 + X 0
    f ∈ pointwiseVanishingDegreeLe A 2 ∧
      ¬ (A ≤ LinearMap.ker (jacobianMatrix (fun _ : Fin 1 ↦ f) 0).mulVecLin) := by
  intro A f
  refine ⟨mem_pointwiseVanishingDegreeLe.mpr ⟨?_, ?_⟩, ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    calc
      ((X 0 : MvPolynomial (Fin 2) (ZMod 2)) ^ 2).totalDegree
        ≤ 2 * (X 0 : MvPolynomial (Fin 2) (ZMod 2)).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (by simp)
      _ = 2 := by omega
  · intro a _
    simp only [f, map_add, map_pow, eval_X]
    rcases zmod2_eq_zero_or_one (a 0) with hc | hc
    · simp [hc]
    · rw [hc]; decide
  · intro hle
    have hmem : (![1, 0] : Fin 2 → ZMod 2) ∈ A := Submodule.subset_span (Set.mem_singleton _)
    have hker := hle hmem
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hker
    have h0 := congrFun hker 0
    simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, Pi.zero_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero,
      add_zero, f, map_add, Derivation.leibniz_pow, pderiv_X] at h0
    simp at h0

/-- **Counterexample (multilinear vanishing, `n = 4, dim A = 2, d = 3`)**: over `𝔽₂`, the
multilinear degree-3 polynomial `f = (T₁ T₂ + T₁)(1 + T₃)` vanishes pointwise on the
2-dimensional subspace `A = span{(1, 1, 0, 0), (0, 0, 1, 1)} ⊂ 𝔽₂⁴`, yet its Jacobian kernel at
`x = 0 ∈ A` does not contain `A`. -/
theorem counterexample_multilinearVanishing_not_subset_tangent :
    let A : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]}
    let f : MvPolynomial (Fin 4) (ZMod 2) :=
      X 0 * X 1 * X 2 + X 0 * X 2 + X 0 * X 1 + X 0
    f ∈ multilinearVanishingDegreeLe A 3 ∧
      ¬ (A ≤ LinearMap.ker (jacobianMatrix (fun _ : Fin 1 ↦ f) 0).mulVecLin) := by
  intro A f
  have hfac : f = (X 0 * X 1 + X 0) * (X 2 + 1) := by ring
  let m₁ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  let m₂ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  let m₃ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  let m₄ : Fin 4 →₀ ℕ := Finsupp.single 0 1
  have hm_eq : f = monomial m₁ 1 + monomial m₂ 1 + monomial m₃ 1 + monomial m₄ 1 := by
    simp [f, m₁, m₂, m₃, m₄, MvPolynomial.X]
  have hmon_mem : ∀ mon ∈ f.support, mon = m₁ ∨ mon = m₂ ∨ mon = m₃ ∨ mon = m₄ := by
    intro mon hmon
    rw [hm_eq] at hmon
    rcases Finset.mem_union.mp (MvPolynomial.support_add hmon) with h123 | h4
    · rcases Finset.mem_union.mp (MvPolynomial.support_add h123) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h1 | h2
        · exact Or.inl (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1))
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h2)))
      · exact Or.inr (Or.inr (Or.inl
          (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h3))))
    · exact Or.inr (Or.inr (Or.inr
        (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h4))))
  refine ⟨mem_multilinearVanishingDegreeLe.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun mon hmon ↦ ?_
    rcases hmon_mem mon hmon with rfl | rfl | rfl | rfl <;>
      simp [m₁, m₂, m₃, m₄, Finsupp.sum_add_index', Finsupp.sum_single_index]
  · intro mon hmon j
    rcases hmon_mem mon hmon with rfl | rfl | rfl | rfl <;>
      fin_cases j <;> simp [m₁, m₂, m₃, m₄, Finsupp.add_apply]
  · intro a ha
    rw [hfac, map_mul, map_add, map_mul, eval_X, eval_X]
    have ha01 : a 0 = a 1 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
      · rintro v (rfl | rfl) <;> simp
      · rfl
      · intro u v _ _ hu hv; simp [hu, hv]
      · intro c u _ hu; simp [hu]
    rw [ha01]
    have hsq : a 1 * a 1 + a 1 = 0 := by
      rcases zmod2_eq_zero_or_one (a 1) with hc | hc
      · simp [hc]
      · rw [hc]; decide
    rw [hsq, zero_mul]
  · intro hle
    have hmem : (![1, 1, 0, 0] : Fin 4 → ZMod 2) ∈ A :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hker := hle hmem
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hker
    have h0 := congrFun hker 0
    simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, Pi.zero_apply, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      mul_one, mul_zero, add_zero, f, map_add, Derivation.leibniz, smul_eq_mul, pderiv_X,
      Pi.single_apply] at h0
    norm_num at h0

/-- Under unreduced pointwise vanishing `I_{d, A}^{pt}` (`d ≥ 2`), the gradient map at `x ∈ A`
surjects onto all of `𝔽₂ⁿ`, so `Pr[ker J_p(x) = {0}] ≥ 1 - (2^n - 1) / 2^m` regardless of `A`. -/
theorem prob_pointwiseVanishing_ker_eq_bot (A : Submodule (ZMod 2) (Fin n → ZMod 2))
    {x : Fin n → ZMod 2} {d : ℕ} (hd : 2 ≤ d)
    [Fintype (pointwiseVanishingDegreeLe A d)] (m : ℕ) :
    ((Finset.univ.filter fun p : Fin m → pointwiseVanishingDegreeLe A d ↦
      ∀ v : Fin n → ZMod 2,
        (jacobianMatrix (fun i ↦ (p i).1) x).mulVecLin v = 0 ↔ v = 0).card : ℝ) /
      (Fintype.card (Fin m → pointwiseVanishingDegreeLe A d) : ℝ) ≥
        1 - ((2 ^ n - 1 : ℝ) / (2 ^ m : ℝ)) := by
  have : Nonempty (pointwiseVanishingDegreeLe A d) := ⟨0⟩
  let _ : DecidablePred (· ∈ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2))) :=
    fun v ↦ decidable_of_iff (v = 0) (Submodule.mem_bot (R := ZMod 2)).symm
  have hbot_card : Fintype.card (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) = 1 := by
    simp
  have hge := card_filter_eq_subspace_ge (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2))
    (fun (s : pointwiseVanishingDegreeLe A d) v ↦ f2Dot (fun j ↦ eval x (pderiv j s.1)) v = 0)
    (fun s a ha ↦ by
      rw [(Submodule.mem_bot (R := ZMod 2)).mp ha, f2Dot_zero_right])
    (fun v hv ↦ by
      have hv_ne : v ≠ 0 := fun h0 ↦ hv ((Submodule.mem_bot (R := ZMod 2)).mpr h0)
      have hex : ∃ j : Fin n, v j = 1 := by
        by_contra hall
        push Not at hall
        apply hv_ne
        ext j
        rcases zmod2_eq_zero_or_one (v j) with h0 | h1
        · exact h0
        · exact absurd h1 (hall j)
      obtain ⟨j₀, hj₀⟩ := hex
      let g : MvPolynomial (Fin n) (ZMod 2) := X j₀ ^ 2 + X j₀
      have hg_mem : g ∈ pointwiseVanishingDegreeLe A d := by
        refine mem_pointwiseVanishingDegreeLe.mpr ⟨?_, fun a _ ↦ ?_⟩
        · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp; omega))
          calc
            ((X j₀ : MvPolynomial (Fin n) (ZMod 2)) ^ 2).totalDegree
              ≤ 2 * (X j₀ : MvPolynomial (Fin n) (ZMod 2)).totalDegree :=
                MvPolynomial.totalDegree_pow _ _
            _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (by simp)
            _ ≤ d := by omega
        · simp only [g, map_add, map_pow, eval_X]
          rcases zmod2_eq_zero_or_one (a j₀) with hc | hc
          · simp [hc]
          · rw [hc]; decide
      let φ : pointwiseVanishingDegreeLe A d →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun s ↦ f2Dot (fun j ↦ eval x (pderiv j s.1)) v
          map_add' := fun s₁ s₂ ↦ by
            simp only [f2Dot_eq_sum, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c s ↦ by
            simp only [f2Dot_eq_sum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul, pderiv_C_mul,
              map_mul, eval_C, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring }
      refine card_ker_linearMap_half φ ⟨⟨g, hg_mem⟩, ?_⟩
      have h2 : (2 : ZMod 2) = 0 := by decide
      have hpd : ∀ j : Fin n, eval x (pderiv j g) = if j = j₀ then 1 else 0 := fun j ↦ by
        simp only [g, map_add, Derivation.leibniz_pow, pderiv_X]
        by_cases hj : j = j₀
        · subst hj
          simp [h2]
        · simp [hj]
      change f2Dot (fun j ↦ eval x (pderiv j g)) v = 1
      rw [f2Dot_eq_sum]
      simp_rw [hpd]
      simp [hj₀]) m
  have hcard_eq :
      (Finset.univ.filter fun p : Fin m → pointwiseVanishingDegreeLe A d ↦
        ∀ v : Fin n → ZMod 2,
          (jacobianMatrix (fun i ↦ (p i).1) x).mulVecLin v = 0 ↔ v = 0).card =
      (@Finset.filter (Fin m → pointwiseVanishingDegreeLe A d)
        (fun p ↦ ∀ v : Fin n → ZMod 2,
          (∀ i : Fin m, f2Dot (fun j ↦ eval x (pderiv j (p i).1)) v = 0) ↔
            v ∈ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2))) _
        Finset.univ).card := by
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_bot,
      Matrix.mulVecLin_apply, funext_iff, Matrix.mulVec, dotProduct,
      jacobianMatrix_apply, Pi.zero_apply, f2Dot_eq_sum]
  rw [hbot_card, Nat.cast_one] at hge
  exact hge.trans (le_of_eq (by rw [← hcard_eq]))

end Cryptanalysis

end Papers.arxiv_2205_10488
