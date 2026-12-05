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

public import Papers.arxiv_2207_13497.Counting

/-!
# Joint Non-Vacuity Witness and Source-Discrepancy Counterexamples

Non-vacuity witness on $\mathbb{F}_{27}$ (`GaloisField 3 3`) and five compiling counterexamples
documenting minor statement discrepancies in Faruk Göloğlu and Lukas Kölsch, *Counting the number
of non-isotopic Taniguchi semifields* (`arXiv:2207.13497v1`):

1. `exists_taniguchi_witness_GF27`: unconditional joint non-vacuity witness showing that
   admissible Taniguchi parameters, pre-semifields, division rings, and isotopic unital Kaplansky
   semifields exist on `GaloisField 3 3`.
2. `counterexample_yoshiara_zero_off_diagonal`: Lemma 3 (`lem:yoshiara`) allows zero off-diagonal
   subfunctions (`c₂ = c₃ = 0`), e.g. for `g = 1`.
3. `counterexample_frobenius_orientation_GF27`: Frobenius orientation in Proposition 3 (`prop:2`)
   and Theorem 3 (`thm:tani_isotopy`) is $b^{p^t}/b'$ and $b' = b^{p^t}$ (not $b'^{p^t}/b$ and
   $b = b'^{p^t}$).
4. `counterexample_eq477_exponent_GF27`: Eqs. (7) and (9) (`eq:t_l2`, `eq:t_l4`;
   `taniguchi_sf_final_faruk.tex` source lines 477 and 479) raise $\alpha^{q^2}$ and $\alpha^q$ to
   $p^t$, giving multiplied exponents $q^2 p^t$ and $q p^t$.
5. `counterexample_thm_count_even_upper_limit`: Theorem 5 (`thm_count`) excludes $k = m / 2$ for
   even $m$ (`Finset.Icc 1 ((m - 1) / 2)`).
6. `counterexample_anti_diagonal_centralizer_GF81`: for $m = 4k$ and $a = 0$ on `GaloisField 3 4`,
   the swapped anti-diagonal branch doubles $|C_{q,\alpha,0,b}|$ to $1280 = 2 \cdot 640$.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

section WitnessAndCounterexamples

/-- Local `Fintype` instance on `GaloisField 3 3` derived from `Finite`. -/
noncomputable local instance instFintypeGaloisField33 : Fintype (GaloisField 3 3) :=
  Fintype.ofFinite (GaloisField 3 3)

/-- Local `Fintype` instance on `GaloisField 3 4` derived from `Finite`. -/
noncomputable local instance instFintypeGaloisField34 : Fintype (GaloisField 3 4) :=
  Fintype.ofFinite (GaloisField 3 4)

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma witness_projPoly_GF27 (x : GaloisField 3 3) :
    x ^ (3 ^ 1 + 1) + 1 * x + (-1) ≠ 0 := by
  intro hx
  have hcard : Fintype.card (GaloisField 3 3) = 3 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 3 (by decide)
  simp only [pow_one, one_mul] at hx
  have hx4 : x ^ 4 = 1 - x := by linear_combination hx
  have hx8 : x ^ 8 = 1 + x + x ^ 2 := by
    have hchar3 : (3 : GaloisField 3 3) = 0 := CharP.cast_eq_zero _ 3
    calc
      x ^ 8 = (x ^ 4) ^ 2 := by ring
      _ = (1 - x) ^ 2 := by rw [hx4]
      _ = 1 + x + x ^ 2 - 3 * x := by ring
      _ = 1 + x + x ^ 2 := by rw [hchar3]; ring
  have hx9 : x ^ 9 = x + x ^ 2 + x ^ 3 := by
    calc
      x ^ 9 = x ^ 8 * x := by ring
      _ = (1 + x + x ^ 2) * x := by rw [hx8]
      _ = x + x ^ 2 + x ^ 3 := by ring
  have hadd3 : ∀ u v : GaloisField 3 3, (u + v) ^ 3 = u ^ 3 + v ^ 3 := fun u v ↦ by
    simpa using add_pow_char_pow u v 3 1
  have hx27 : x ^ 27 = x ^ 3 + x ^ 6 + x ^ 9 := by
    have h1 : x ^ 27 = (x ^ 9) ^ 3 := by ring
    rw [h1, hx9, hadd3, hadd3]
    simp only [← pow_mul, show 2 * 3 = 6 by norm_num, show 3 * 3 = 9 by norm_num, hx9]
  have hx6 : x ^ 6 = x ^ 2 - x ^ 3 := by
    calc
      x ^ 6 = x ^ 2 * x ^ 4 := by ring
      _ = x ^ 2 * (1 - x) := by rw [hx4]
      _ = x ^ 2 - x ^ 3 := by ring
  have hxm : x ^ 27 = x := by
    have h1 := FiniteField.pow_card x
    rw [hcard] at h1
    simpa using h1
  have hchar3 : (3 : GaloisField 3 3) = 0 := CharP.cast_eq_zero _ 3
  have hfac : x ^ 2 * (x - 1) = 0 := by
    have hdiff : x ^ 27 - x = 0 := sub_eq_zero.mpr hxm
    rw [hx27, hx6, hx9] at hdiff
    calc
      x ^ 2 * (x - 1) = (x ^ 3 + (x ^ 2 - x ^ 3) + (x + x ^ 2 + x ^ 3) - x) -
          3 * x ^ 2 := by ring
      _ = 0 := by rw [hdiff, hchar3]; ring
  rcases mul_eq_zero.mp hfac with hx2 | hx1
  · have hx0 : x = 0 := by
      rw [sq] at hx2
      exact (mul_eq_zero.mp hx2).elim id id
    rw [hx0] at hx; norm_num at hx
  · have hx1' : x = 1 := sub_eq_zero.mp hx1
    rw [hx1'] at hx
    have h1 : (1 : GaloisField 3 3) ^ 4 + 1 + -1 = 1 := by ring
    rw [h1] at hx
    exact one_ne_zero hx

/-- Joint non-vacuity witness on `GaloisField 3 3` (`p = 3, m = 3, k = 1, a = 1, b = -1`):
there exists `α : GaloisField 3 3` satisfying `IsTaniguchiParam 3 3 1 (GaloisField 3 3) α 1 (-1)`,
so `TaniguchiMul (GaloisField 3 3) 3 1 α 1 (-1)` is a genuine finite Taniguchi pre-semifield and
non-associative division ring over `ZMod 3`, isotopic via Kaplansky's trick to a unital finite
semifield. -/
theorem exists_taniguchi_witness_GF27 :
    ∃ α : GaloisField 3 3,
      IsTaniguchiParam 3 3 1 (GaloisField 3 3) α 1 (-1) ∧
      IsPresemifield (TaniguchiMul (GaloisField 3 3) 3 1 α 1 (-1)) ∧
      ∃ (_ : NonAssocRing.IsDivisionRing (TaniguchiMul (GaloisField 3 3) 3 1 α 1 (-1)))
        (e : TaniguchiMul (GaloisField 3 3) 3 1 α 1 (-1)) (_ : Fact (e ≠ 0)),
        IsSemifield (KaplanskySemifield (TaniguchiMul (GaloisField 3 3) 3 1 α 1 (-1)) e) ∧
        NonAssocRing.AreIsotopic (ZMod 3) (TaniguchiMul (GaloisField 3 3) 3 1 α 1 (-1))
          (KaplanskySemifield (TaniguchiMul (GaloisField 3 3) 3 1 α 1 (-1)) e) := by
  classical
  have hcard : Fintype.card (GaloisField 3 3) = 3 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 3 (by decide)
  have hval_card : (validAlpha 3 1 (GaloisField 3 3)).card = 13 := by
    rw [card_validAlpha (GaloisField 3 3) hcard (by decide) 1 (by decide)]
    decide
  obtain ⟨α, hα_mem⟩ := Finset.card_pos.mp (by omega : 0 < (validAlpha 3 1 (GaloisField 3 3)).card)
  obtain ⟨_, hα_not_sq⟩ := (Finset.mem_filter.mp hα_mem).2
  have hp : IsTaniguchiParam 3 3 1 (GaloisField 3 3) α 1 (-1) :=
    ⟨Fact.out, by decide, hcard, by decide, by decide, by decide, hα_not_sq, witness_projPoly_GF27⟩
  have hpre := TaniguchiMul.isPresemifield hp
  have hdiv : NonAssocRing.IsDivisionRing (TaniguchiMul (GaloisField 3 3) 3 1 α 1 (-1)) :=
    hpre.isDivisionRing (p := 3)
  obtain ⟨e, _, _, he_fact, hsem, hiso⟩ := exists_isotopic_kaplanskySemifield (p := 3) hpre
  exact ⟨α, hp, hpre, hdiv, e, he_fact, hsem, hiso⟩

/-- Compiling counterexample to the literal $c_1, c_2, c_3, c_4 \in \mathbb{F}_{p^m}^*$
restriction in Lemma 3 (`lem:yoshiara`, `taniguchi_sf_final_faruk.tex`, lines 267–274):
the identity map `1 : (F × F) ≃ₗ[ZMod p] (F × F)` lies in both the centralizer and normalizer
of `SRSubgroup p F p'`, while its off-diagonal subfunctions `subfn12` and `subfn21` vanish. -/
theorem counterexample_yoshiara_zero_off_diagonal {p p' : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Algebra (ZMod p) F] :
    (1 : (F × F) ≃ₗ[ZMod p] (F × F)) ∈
      Subgroup.centralizer (SRSubgroup p F p' : Set ((F × F) ≃ₗ[ZMod p] (F × F))) ∧
    (1 : (F × F) ≃ₗ[ZMod p] (F × F)) ∈
      Subgroup.normalizer (SRSubgroup p F p' : Set ((F × F) ≃ₗ[ZMod p] (F × F))) ∧
    subfn12 ((1 : (F × F) ≃ₗ[ZMod p] (F × F)) : (F × F) →ₗ[ZMod p] (F × F)) = 0 ∧
    subfn21 ((1 : (F × F) ≃ₗ[ZMod p] (F × F)) : (F × F) →ₗ[ZMod p] (F × F)) = 0 := by
  refine ⟨Subgroup.one_mem _, Subgroup.one_mem _, ?_, ?_⟩
  · ext y; simp
  · ext x; simp

/-- Compiling counterexample on `GaloisField 3 3` (`p = 3, m = 3, k = 1, a = a' = 1`) for the
Frobenius orientation in Proposition 3 (`prop:2`, `taniguchi_sf_final_faruk.tex`, lines 437–438,
512, 527) and Theorem 3 (`thm:tani_isotopy`, lines 550–551): applying the `t = 1` componentwise
Frobenius map `(x, y) ↦ (x ^ 3, y ^ 3)` yields an Albert isotopy between `T(3, α, 1, b)` and
`T(3, α ^ 3, 1, b ^ 3)` with `b' = b ^ (3 ^ 1)`, whereas `b = b' ^ (3 ^ 1)` fails whenever
`b ∉ 𝔽_3`. -/
theorem counterexample_frobenius_orientation_GF27 :
    ∃ α b : GaloisField 3 3,
      IsTaniguchiParam 3 3 1 (GaloisField 3 3) α 1 b ∧
      IsTaniguchiParam 3 3 1 (GaloisField 3 3) (α ^ 3) 1 (b ^ 3) ∧
      NonAssocRing.AreIsotopic (ZMod 3)
        (TaniguchiMul (GaloisField 3 3) 3 1 α 1 b)
        (TaniguchiMul (GaloisField 3 3) 3 1 (α ^ 3) 1 (b ^ 3)) ∧
      b ^ 3 = b ^ (3 ^ 1) ∧
      b ≠ (b ^ 3) ^ (3 ^ 1) := by
  classical
  let F := GaloisField 3 3
  have hcard : Fintype.card F = 3 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 3 (by decide)
  have hvalα : (validAlpha 3 1 F).card = 13 := by
    rw [card_validAlpha F hcard (by decide) 1 (by decide)]
    decide
  obtain ⟨α, hα_mem⟩ := Finset.card_pos.mp (by omega : 0 < (validAlpha 3 1 F).card)
  obtain ⟨hα0, hα_not_sq⟩ := (Finset.mem_filter.mp hα_mem).2
  have hvalb : (validBOne 3 1 F).card = 10 := by
    have hc := card_validBOne F hcard (by decide) 1 (by decide)
    simp only [Nat.gcd_one_left, Nat.div_one] at hc
    have hnot_even : ¬ Even 3 := by decide
    have h3_ne2 : (3 : ℕ) ≠ 2 := by decide
    simp only [hnot_even, h3_ne2, ↓reduceIte] at hc
    norm_num at hc
    exact hc
  let poly : Polynomial F := Polynomial.X ^ 3 - Polynomial.X
  have hpoly_ne : poly ≠ 0 := by
    intro h0
    have h2 := congrArg (fun P : Polynomial F ↦ P.coeff 3) h0
    simp only [poly, Polynomial.coeff_sub, Polynomial.coeff_X_pow, reduceIte] at h2
    rw [Polynomial.coeff_X_of_ne_one (by decide), sub_zero] at h2
    exact one_ne_zero h2
  have hroots_le : poly.roots.toFinset.card ≤ 3 := by
    calc
      poly.roots.toFinset.card ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := Polynomial.card_roots' poly
      _ ≤ 3 := Polynomial.natDegree_sub_le _ _ |>.trans (by simp)
  have hdiff_pos : 0 < (validBOne 3 1 F \ poly.roots.toFinset).card := by
    have hle := Finset.le_card_sdiff poly.roots.toFinset (validBOne 3 1 F)
    omega
  obtain ⟨b, hb_diff⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne] at hb_diff
  obtain ⟨hb_mem, hb_not_root⟩ := hb_diff
  obtain ⟨hb0, hb_proj⟩ := (Finset.mem_filter.mp hb_mem).2
  have hb3_ne_b : b ^ 3 ≠ b := by
    intro h3
    apply hb_not_root
    simp [poly, h3]
  have hα3_not_sq : ∀ c : F, c ^ (3 ^ 1 - 1) ≠ -(α ^ 3) := by
    intro c hc
    simp only [pow_one] at hc
    have h9 : (c ^ 9) ^ (3 ^ 1 - 1) = -α := by
      simp only [pow_one]
      have hpow9 : (c ^ 2) ^ 9 = (-(α ^ 3)) ^ 9 := congrArg (fun z : F ↦ z ^ 9) hc
      have hneg9 : (-(α ^ 3)) ^ 9 = -(α ^ 27) := by
        rw [Odd.neg_pow (by decide : Odd 9), ← pow_mul]
      have h27 : α ^ 27 = α := by
        have h1 := FiniteField.pow_card α
        rw [hcard] at h1
        simpa using h1
      rw [← pow_mul, show 9 * 2 = 2 * 9 by ring, pow_mul, hpow9, hneg9, h27]
    exact hα_not_sq (c ^ 9) h9
  have hb3_proj : ∀ x : F, x ^ (3 ^ 1 + 1) + 1 * x + b ^ 3 ≠ 0 := by
    intro x hx
    simp only [pow_one, one_mul] at hx
    have hpow9 := congrArg (fun z : F ↦ z ^ 9) hx
    rw [zero_pow (by decide : 9 ≠ 0)] at hpow9
    have hadd9 : ∀ u v : F, (u + v) ^ 9 = u ^ 9 + v ^ 9 := fun u v ↦ by
      simpa using add_pow_char_pow u v 3 2
    have hsum9 : (x ^ 4 + x + b ^ 3) ^ 9 = (x ^ 4) ^ 9 + x ^ 9 + (b ^ 3) ^ 9 := by
      rw [hadd9, hadd9]
    have h27 : b ^ 27 = b := by
      have h1 := FiniteField.pow_card b
      rw [hcard] at h1
      simpa using h1
    rw [hsum9, ← pow_mul x 4 9, show 4 * 9 = 9 * 4 by ring, pow_mul x 9 4,
      ← pow_mul b 3 9, show 3 * 9 = 27 by ring, h27] at hpow9
    exact hb_proj (x ^ 9) (by simpa [pow_one, one_mul] using hpow9)
  have hp₁ : IsTaniguchiParam 3 3 1 F α 1 b :=
    ⟨Fact.out, by decide, hcard, by decide, by decide, by decide, hα_not_sq,
      fun x ↦ by simpa only [one_mul] using hb_proj x⟩
  have hp₂ : IsTaniguchiParam 3 3 1 F (α ^ 3) 1 (b ^ 3) :=
    ⟨Fact.out, by decide, hcard, by decide, by decide, by decide, hα3_not_sq, hb3_proj⟩
  obtain ⟨γ, _⟩ := taniguchi_diagonal_isotopy_of_params hp₁ hp₂ ⟨1, by decide⟩
    (Or.inr ⟨rfl, rfl, ⟨1, by simp [div_self (pow_ne_zero 3 hα0)]⟩, by simp⟩)
  refine ⟨α, b, hp₁, hp₂, ⟨γ⟩, by simp, ?_⟩
  intro hb_rev
  simp only [pow_one] at hb_rev
  have hb27 : b ^ 27 = b := by
    have h1 := FiniteField.pow_card b
    rw [hcard] at h1
    simpa using h1
  have h3 : b ^ 3 = b := by
    calc
      b ^ 3 = ((b ^ 3) ^ 3) ^ 3 := by rw [← hb_rev]
      _ = b ^ 27 := by ring
      _ = b := hb27
  exact hb3_ne_b h3

/-- Compiling counterexample on `GaloisField 3 3` (`p = 3, m = 3, k = 1, q = 3, t = 1`) for the
exponent typos in Eqs. (7) and (9) (`eq:t_l2`, `eq:t_l4`, at `taniguchi_sf_final_faruk.tex`
source lines 477 and 479; the declaration name `eq477` refers to `.tex` source line 477): for
any `α ∈ 𝔽_{27} \ 𝔽_3`, `α ^ (q ^ 2 * p ^ t) ≠ α ^ (q ^ 2 + p ^ t)` and
`α ^ (q * p ^ t) ≠ α ^ (q + p ^ t)`. -/
theorem counterexample_eq477_exponent_GF27 :
    ∃ α : GaloisField 3 3,
      IsTaniguchiParam 3 3 1 (GaloisField 3 3) α 1 (-1) ∧
      α ^ ((3 ^ 1) ^ 2 * 3 ^ 1) ≠ α ^ ((3 ^ 1) ^ 2 + 3 ^ 1) ∧
      α ^ ((3 ^ 1) * 3 ^ 1) ≠ α ^ ((3 ^ 1) + 3 ^ 1) := by
  classical
  have hcard : Fintype.card (GaloisField 3 3) = 3 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 3 (by decide)
  have hval_card : (validAlpha 3 1 (GaloisField 3 3)).card = 13 := by
    rw [card_validAlpha (GaloisField 3 3) hcard (by decide) 1 (by decide)]
    decide
  have h_pos : 0 < ((validAlpha 3 1 (GaloisField 3 3)).erase 1).card := by
    have hpred := Finset.pred_card_le_card_erase (s := validAlpha 3 1 (GaloisField 3 3))
      (a := (1 : GaloisField 3 3))
    omega
  obtain ⟨α, hα_er⟩ := Finset.card_pos.mp h_pos
  obtain ⟨hα_ne1, hα_mem⟩ := Finset.mem_erase.mp hα_er
  obtain ⟨hα0, hα_not_sq⟩ := (Finset.mem_filter.mp hα_mem).2
  have hp : IsTaniguchiParam 3 3 1 (GaloisField 3 3) α 1 (-1) :=
    ⟨Fact.out, by decide, hcard, by decide, by decide, by decide, hα_not_sq, witness_projPoly_GF27⟩
  have hα27 : α ^ 27 = α := by
    have h1 := FiniteField.pow_card α
    rw [hcard] at h1
    simpa using h1
  have hα3_ne : α ^ 3 ≠ α := by
    intro h3
    have h1 : α * ((α - 1) * (α + 1)) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hα0) with hsub | hadd
    · exact hα_ne1 (sub_eq_zero.mp hsub)
    · have hneg : -α = 1 := by linear_combination -hadd
      exact hα_not_sq 1 (by simp [hneg])
  refine ⟨α, hp, ?_, ?_⟩
  · intro heq
    have h12 : α = α ^ 12 := by
      calc
        α = α ^ 27 := hα27.symm
        _ = α ^ ((3 ^ 1) ^ 2 * 3 ^ 1) := by norm_num
        _ = α ^ ((3 ^ 1) ^ 2 + 3 ^ 1) := heq
        _ = α ^ 12 := by norm_num
    have h1 : α * (α ^ 11 - 1) = 0 := by linear_combination h12.symm
    have h11 : α ^ 11 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hp.alpha_ne_zero)
    have h27' : α ^ 27 = α ^ 5 := by
      calc
        α ^ 27 = (α ^ 11) ^ 2 * α ^ 5 := by ring
        _ = α ^ 5 := by rw [h11]; ring
    have h5 : α ^ 5 = α := h27'.symm.trans hα27
    have h10 : α ^ 10 = α ^ 2 := by
      calc
        α ^ 10 = (α ^ 5) ^ 2 := by ring
        _ = α ^ 2 := by rw [h5]
    have h11' : α ^ 11 = α ^ 3 := by
      calc
        α ^ 11 = α ^ 10 * α := by ring
        _ = α ^ 2 * α := by rw [h10]
        _ = α ^ 3 := by ring
    have h3 : α ^ 3 = 1 := h11'.symm.trans h11
    have h5' : α ^ 5 = α ^ 2 := by
      calc
        α ^ 5 = α ^ 3 * α ^ 2 := by ring
        _ = 1 * α ^ 2 := by rw [h3]
        _ = α ^ 2 := one_mul _
    have hα2 : α ^ 2 = α := h5'.symm.trans h5
    have h3' : α ^ 3 = α := by
      calc
        α ^ 3 = α ^ 2 * α := by ring
        _ = α * α := by rw [hα2]
        _ = α ^ 2 := by ring
        _ = α := hα2
    exact hα3_ne h3'
  · intro heq
    have h9 : α ^ 9 = α ^ 6 := by
      calc
        α ^ 9 = α ^ ((3 ^ 1) * 3 ^ 1) := by norm_num
        _ = α ^ ((3 ^ 1) + 3 ^ 1) := heq
        _ = α ^ 6 := by norm_num
    have h1 : α ^ 6 * (α ^ 3 - 1) = 0 := by linear_combination h9
    have h3 : α ^ 3 = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 6 hp.alpha_ne_zero))
    have h27' : α ^ 27 = 1 := by
      calc
        α ^ 27 = (α ^ 3) ^ 9 := by ring
        _ = 1 := by rw [h3]; ring
    have hα1 : α = 1 := hα27.symm.trans h27'
    exact hα3_ne (by rw [hα1]; ring)

/-- Compiling counterexample for the upper summation limit `⌊m / 2⌋` vs `⌊(m - 1) / 2⌋` in
Theorem 5 (`thm_count`, `taniguchi_sf_final_faruk.tex`, line 596): when `m = 4`, `k = 2 = m / 2`
lies in `Finset.Icc 1 (4 / 2)` but violates `2 * k < 4` (`k ∈ Finset.Icc 1 ((4 - 1) / 2)`). -/
theorem counterexample_thm_count_even_upper_limit :
    2 ∈ Finset.Icc 1 (4 / 2) ∧ 2 ∉ Finset.Icc 1 ((4 - 1) / 2) := by
  decide

/-- Compiling counterexample on `GaloisField 3 4` (`p = 3, m = 4, k = 1, a = 0`, where `m = 4 * k`)
for the boundary congruence `2 * (k₁ + k₂) ≡ 0 (mod m)` in Proposition 2 (`prop:firststep`) and
centralizer order in Proposition 3 (`prop:2`, `taniguchi_sf_final_faruk.tex`, lines 406, 443):
when `b^2` is a `4`-th power in `𝔽_{81}^*`, the anti-diagonal branch doubles the centralizer order
to `1280 = 2 * (3^1 - 1) * (3^4 - 1) * gcd(80, 4)`. -/
theorem counterexample_anti_diagonal_centralizer_GF81 :
    ∃ α b : GaloisField 3 4,
      IsTaniguchiParam 3 4 1 (GaloisField 3 4) α 0 b ∧
      Nat.card ↥(centralizerZR (p := 3) (k := 1) α 0 b 5) = 1280 := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 3 4
  have hcard : Fintype.card F = 3 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 3 4 (by decide)
  have hzsig : Nat.IsZsigmondyPrime 3 4 5 := by
    refine ⟨by decide, by decide, by decide, by decide, fun {k} hk1 hk4 hdvd ↦ ?_⟩
    interval_cases k <;> norm_num at hdvd
  have hvalα : (validAlpha 3 1 F).card = 40 := by
    rw [card_validAlpha F hcard (by decide) 1 (by decide)]
    decide
  obtain ⟨α, hα_mem⟩ := Finset.card_pos.mp (by omega : 0 < (validAlpha 3 1 F).card)
  obtain ⟨_, hα_not_sq⟩ := (Finset.mem_filter.mp hα_mem).2
  let sqImg : Finset Fˣ := Finset.univ.image (fun u : Fˣ ↦ u ^ 2)
  let fourthImg : Finset Fˣ := Finset.univ.image (fun u : Fˣ ↦ u ^ 4)
  have powRangeCard : ∀ n : ℕ, 0 < n →
      Nat.card ↥((powMonoidHom n : Fˣ →* Fˣ).range) = (3 ^ 4 - 1) / Nat.gcd (3 ^ 4 - 1) n := by
    intro n hn
    have hker := card_powMonoidHom_units_ker F n
    rw [hcard] at hker
    have hlag := Subgroup.card_mul_index (powMonoidHom n : Fˣ →* Fˣ).ker
    have hrng : (powMonoidHom n : Fˣ →* Fˣ).ker.index =
        Nat.card ↥(powMonoidHom n : Fˣ →* Fˣ).range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
    rw [hker, hrng, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, hcard] at hlag
    exact Nat.eq_div_of_mul_eq_right (Nat.gcd_pos_of_pos_right _ hn).ne' hlag
  have hsq_card : sqImg.card = 40 := by
    have h1 := powRangeCard 2 (by decide)
    have himg : ∀ u, u ∈ sqImg ↔ u ∈ (powMonoidHom 2 : Fˣ →* Fˣ).range := fun u ↦ by
      simp [sqImg, powMonoidHom]
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype sqImg himg] at h1
    omega
  have hfourth_card : fourthImg.card = 20 := by
    have h1 := powRangeCard 4 (by decide)
    have himg : ∀ u, u ∈ fourthImg ↔ u ∈ (powMonoidHom 4 : Fˣ →* Fˣ).range := fun u ↦ by
      simp [fourthImg, powMonoidHom]
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype fourthImg himg] at h1
    omega
  have hdiff_pos : 0 < (sqImg \ fourthImg).card := by
    have hle := Finset.le_card_sdiff fourthImg sqImg
    omega
  obtain ⟨bu, hbu⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_image] at hbu
  obtain ⟨⟨y, _, hy_eq⟩, hnot4⟩ := hbu
  have hneg1_fourth : (-1 : Fˣ) ∈ fourthImg := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = 80 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        Fintype.card_units, hcard]
      decide
    refine Finset.mem_image.mpr ⟨g ^ 10, Finset.mem_univ _, ?_⟩
    have h40_sq : (g ^ 40) ^ 2 = 1 := by
      rw [← pow_mul, show 40 * 2 = 80 by ring, ← hord, pow_orderOf_eq_one]
    have h40_ne1 : g ^ 40 ≠ 1 := by
      intro h1
      have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
      rw [hord] at hdvd
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
    have hfac : ((g ^ 40 : Fˣ) : F) ^ 2 - 1 = 0 := by
      have h1 : (((g ^ 40 : Fˣ) ^ 2 : Fˣ) : F) = 1 := by rw [h40_sq, Units.val_one]
      rw [Units.val_pow_eq_pow_val] at h1
      linear_combination h1
    have hfac' : (((g ^ 40 : Fˣ) : F) - 1) * (((g ^ 40 : Fˣ) : F) + 1) = 0 := by
      linear_combination hfac
    rcases mul_eq_zero.mp hfac' with hs | ha
    · exact absurd (Units.ext (sub_eq_zero.mp hs)) h40_ne1
    · rw [← pow_mul, show 10 * 4 = 40 by ring]
      exact Units.ext (eq_neg_of_add_eq_zero_left ha)
  have hproj : ∀ x : F, x ^ (3 ^ 1 + 1) + 0 * x + (bu : F) ≠ 0 := by
    intro x hx
    simp only [pow_one, zero_mul, add_zero] at hx
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by decide), zero_add] at hx
      exact bu.ne_zero hx
    rcases Finset.mem_image.mp hneg1_fourth with ⟨w, _, hw⟩
    apply hnot4
    refine ⟨Units.mk0 x hx0 * w⁻¹, Finset.mem_univ _, ?_⟩
    rw [mul_pow, inv_pow, hw]
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, inv_neg, inv_one, mul_neg,
      mul_one]
    linear_combination -hx
  have hp : IsTaniguchiParam 3 4 1 F α 0 (bu : F) :=
    ⟨Fact.out, by decide, hcard, by decide, by decide, by decide, hα_not_sq, hproj⟩
  obtain ⟨hC0, _⟩ := card_centralizerZR (p := 3) (m := 4) (k := 1) (p' := 5) hp (by decide) hzsig
  rcases hC0 rfl with h640 | ⟨_, h1280⟩
  · exfalso
    have hα80 : α ^ 80 = 1 := by
      have h1 := FiniteField.pow_card α
      rw [hcard] at h1
      have h2 : α * (α ^ 80 - 1) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hp.alpha_ne_zero)
    let αu : Fˣ := Units.mk0 α hp.alpha_ne_zero
    let b₂ : F := (y : F) * (αu⁻¹ : Fˣ).val ^ 8
    let b₃ : F := (y : F) * α ^ 28
    let c₂ : F := 1
    let c₃ : F := α ^ 4
    let a₁ : F := -(bu : F) * α ^ 4
    let d₁ : F := (y : F) * α ^ 28
    have hb₂_ne : b₂ ≠ 0 := mul_ne_zero y.ne_zero (pow_ne_zero 8 (Units.ne_zero _))
    have hb₃_ne : b₃ ≠ 0 := mul_ne_zero y.ne_zero (pow_ne_zero 28 hp.alpha_ne_zero)
    have hc₂_ne : c₂ ≠ 0 := one_ne_zero
    have hc₃_ne : c₃ ≠ 0 := pow_ne_zero 4 hp.alpha_ne_zero
    have ha₁_ne : a₁ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr bu.ne_zero) (pow_ne_zero 4 hp.alpha_ne_zero)
    have hd₁_ne : d₁ ≠ 0 := hb₃_ne
    have hy4 : (y : F) ^ 4 = (bu : F) ^ 2 := by
      have h1 := congrArg Units.val hy_eq
      rw [Units.val_pow_eq_pow_val] at h1
      calc
        (y : F) ^ 4 = ((y : F) ^ 2) ^ 2 := by ring
        _ = (bu : F) ^ 2 := by rw [h1]
    have hα_inv_mul : α * (αu⁻¹ : Fˣ).val = 1 := Units.mul_inv αu
    have h81 : ∀ z : F, z ^ 81 = z := fun z ↦ by
      have h1 := FiniteField.pow_card z; rw [hcard] at h1; simpa using h1
    let antiProdEquiv : ∀ (p₁ p₂ : F), p₁ ≠ 0 → p₂ ≠ 0 → (F × F) ≃ₗ[ZMod 3] (F × F) :=
      fun p₁ p₂ hp₁ hp₂ ↦
        { toFun := fun z ↦ (p₁ * z.2, p₂ * z.1)
          invFun := fun z ↦ (p₂⁻¹ * z.2, p₁⁻¹ * z.1)
          map_add' := fun z w ↦ by ext <;> simp [mul_add]
          map_smul' := fun r z ↦ by ext <;> simp [Algebra.smul_def] <;> ring
          left_inv := fun z ↦ by
            ext <;> dsimp <;> rw [← mul_assoc]
            · rw [inv_mul_cancel₀ hp₂, one_mul]
            · rw [inv_mul_cancel₀ hp₁, one_mul]
          right_inv := fun z ↦ by
            ext <;> dsimp <;> rw [← mul_assoc]
            · rw [mul_inv_cancel₀ hp₁, one_mul]
            · rw [mul_inv_cancel₀ hp₂, one_mul] }
    let toP := (TaniguchiMul.toProdLinearEquiv (ZMod 3) :
      TaniguchiMul F 3 1 α 0 (bu : F) ≃ₗ[ZMod 3] (F × F))
    let L_eq : TaniguchiMul F 3 1 α 0 (bu : F) ≃ₗ[ZMod 3] TaniguchiMul F 3 1 α 0 (bu : F) :=
      toP.trans ((antiProdEquiv b₂ c₂ hb₂_ne hc₂_ne).trans toP.symm)
    let M_eq : TaniguchiMul F 3 1 α 0 (bu : F) ≃ₗ[ZMod 3] TaniguchiMul F 3 1 α 0 (bu : F) :=
      toP.trans ((antiProdEquiv b₃ c₃ hb₃_ne hc₃_ne).trans toP.symm)
    let nDiagEquiv : (F × F) ≃ₗ[ZMod 3] (F × F) :=
      { toFun := fun z ↦ (a₁ * z.1, d₁ * z.2 ^ 9)
        invFun := fun z ↦ (a₁⁻¹ * z.1, (d₁⁻¹ * z.2) ^ 9)
        map_add' := fun z w ↦ by
          have hadd9 : ∀ u v : F, (u + v) ^ 9 = u ^ 9 + v ^ 9 := fun u v ↦ by
            simpa using add_pow_char_pow u v 3 2
          ext <;> dsimp <;> simp only [hadd9, mul_add]
        map_smul' := fun r z ↦ by
          have hz3 : r ^ 9 = r := by
            rw [show (9 : ℕ) = 3 * 3 by rfl, pow_mul, ZMod.pow_card, ZMod.pow_card]
          ext <;> dsimp
          · simp only [Algebra.smul_def]; ring
          · simp only [Algebra.smul_def, mul_pow, ← map_pow, hz3]; ring
        left_inv := fun z ↦ by
          ext <;> dsimp
          · rw [← mul_assoc, inv_mul_cancel₀ ha₁_ne, one_mul]
          · rw [← mul_assoc, inv_mul_cancel₀ hd₁_ne, one_mul, ← pow_mul,
              show 9 * 9 = 81 by ring, h81]
        right_inv := fun z ↦ by
          ext <;> dsimp
          · rw [← mul_assoc, mul_inv_cancel₀ ha₁_ne, one_mul]
          · rw [← pow_mul, show 9 * 9 = 81 by ring, mul_pow, h81, h81, ← mul_assoc,
              mul_inv_cancel₀ hd₁_ne, one_mul] }
    let N_eq : TaniguchiMul F 3 1 α 0 (bu : F) ≃ₗ[ZMod 3] TaniguchiMul F 3 1 α 0 (bu : F) :=
      toP.trans (nDiagEquiv.trans toP.symm)
    have hL_apply : ∀ x y₀ : F, (L_eq ⟨(x, y₀)⟩).toProd = (b₂ * y₀, c₂ * x) := fun _ _ ↦ rfl
    have hM_apply : ∀ u v : F, (M_eq ⟨(u, v)⟩).toProd = (b₃ * v, c₃ * u) := fun _ _ ↦ rfl
    have hN_apply : ∀ w₁ w₂ : F, (N_eq ⟨(w₁, w₂)⟩).toProd = (a₁ * w₁, d₁ * w₂ ^ 9) :=
      fun _ _ ↦ rfl
    let γ : Autotopism (ZMod 3) (TaniguchiMul F 3 1 α 0 (bu : F)) :=
      { out := N_eq
        left := L_eq
        right := M_eq
        map_mul' := by
          intro z w
          rcases z with ⟨⟨x₀, y₀⟩⟩
          rcases w with ⟨⟨u₀, v₀⟩⟩
          apply TaniguchiMul.ext_iff.mpr
          have hL1 : L_eq ⟨(x₀, y₀)⟩ = ⟨(b₂ * y₀, c₂ * x₀)⟩ :=
            TaniguchiMul.ext_iff.mpr (hL_apply x₀ y₀)
          have hM1 : M_eq ⟨(u₀, v₀)⟩ = ⟨(b₃ * v₀, c₃ * u₀)⟩ :=
            TaniguchiMul.ext_iff.mpr (hM_apply u₀ v₀)
          rw [hL1, hM1, hN_apply]
          simp only [TaniguchiMul.toProd_mul_fst, TaniguchiMul.toProd_mul_snd,
            pow_one, zero_mul, sub_zero]
          refine Prod.ext ?_ ?_
          · dsimp only
            have h1 : -(bu : F) * ((c₂ ^ 3 * c₃) * (x₀ ^ 3 * u₀)) = a₁ * (x₀ ^ 3 * u₀) := by
              dsimp [a₁, c₂, c₃]; ring
            have h2 : -(bu : F) * (α * (c₂ * c₃ ^ 3)) * (x₀ * u₀ ^ 3) =
                a₁ * (α ^ (3 ^ 2) * (x₀ * u₀ ^ 3)) := by
              dsimp [a₁, c₂, c₃]; ring
            have h3 : (b₂ ^ 3 * b₃) * (y₀ ^ 3 * v₀) = a₁ * (-(bu : F) * (y₀ ^ 3 * v₀)) := by
              dsimp [a₁, b₂, b₃]
              calc
                ((y : F) * (αu⁻¹ : Fˣ).val ^ 8) ^ 3 * ((y : F) * α ^ 28) * (y₀ ^ 3 * v₀)
                    = (y : F) ^ 4 * (α ^ 4 * (α * (αu⁻¹ : Fˣ).val) ^ 24) * (y₀ ^ 3 * v₀) := by ring
                _ = (bu : F) ^ 2 * α ^ 4 * (y₀ ^ 3 * v₀) := by rw [hy4, hα_inv_mul]; ring
                _ = -(bu : F) * α ^ 4 * (-(bu : F) * (y₀ ^ 3 * v₀)) := by ring
            have h4 : α ^ (3 ^ 2) * (b₂ * b₃ ^ 3) * (y₀ * v₀ ^ 3) =
                a₁ * (-(bu : F) * (α * (y₀ * v₀ ^ 3))) := by
              dsimp [a₁, b₂, b₃]
              calc
                α ^ 9 * (((y : F) * (αu⁻¹ : Fˣ).val ^ 8) * ((y : F) * α ^ 28) ^ 3) *
                    (y₀ * v₀ ^ 3)
                    = (y : F) ^ 4 * α ^ 80 * α ^ 5 * (α * (αu⁻¹ : Fˣ).val) ^ 8 *
                        (y₀ * v₀ ^ 3) := by ring
                _ = (bu : F) ^ 2 * 1 * α ^ 5 * (y₀ * v₀ ^ 3) := by
                    rw [hy4, hα80, hα_inv_mul]; ring
                _ = -(bu : F) * α ^ 4 * (-(bu : F) * (α * (y₀ * v₀ ^ 3))) := by ring
            calc
              a₁ * (x₀ ^ 3 * u₀ + α ^ (3 ^ (2 * 1)) * x₀ * u₀ ^ 3 -
                    (bu : F) * (y₀ ^ 3 * v₀ + α * y₀ * v₀ ^ 3))
                  = a₁ * (-(bu : F) * (y₀ ^ 3 * v₀)) + a₁ * (-(bu : F) * (α * (y₀ * v₀ ^ 3))) +
                      a₁ * (x₀ ^ 3 * u₀) + a₁ * (α ^ (3 ^ 2) * (x₀ * u₀ ^ 3)) := by
                    rw [show (3 ^ (2 * 1) : ℕ) = 3 ^ 2 by decide]; ring
              _ = (b₂ ^ 3 * b₃) * (y₀ ^ 3 * v₀) + α ^ (3 ^ 2) * (b₂ * b₃ ^ 3) * (y₀ * v₀ ^ 3) +
                    -(bu : F) * ((c₂ ^ 3 * c₃) * (x₀ ^ 3 * u₀)) +
                    -(bu : F) * (α * (c₂ * c₃ ^ 3)) * (x₀ * u₀ ^ 3) := by
                    rw [← h1, ← h2, ← h3, ← h4]
              _ = ({ toProd := (b₂ * y₀, c₂ * x₀) } *
                    ({ toProd := (b₃ * v₀, c₃ * u₀) } :
                      TaniguchiMul F 3 1 α 0 (bu : F))).toProd.1 := by
                    rw [TaniguchiMul.toProd_mul_fst, show (3 ^ (2 * 1) : ℕ) = 3 ^ 2 by decide]
                    dsimp only
                    ring
          · dsimp only
            have h1 : (b₂ * c₃ ^ 9) * (y₀ * u₀ ^ 9) = d₁ * ((y₀ ^ 9) ^ 9 * u₀ ^ 9) := by
              have hbc : b₂ * c₃ ^ 9 = d₁ := by
                dsimp [b₂, c₃, d₁]
                calc
                  (y : F) * (αu⁻¹ : Fˣ).val ^ 8 * (α ^ 4) ^ 9
                      = (y : F) * α ^ 28 * (α * (αu⁻¹ : Fˣ).val) ^ 8 := by ring
                  _ = (y : F) * α ^ 28 := by rw [hα_inv_mul]; ring
              rw [hbc, ← pow_mul, show 9 * 9 = 81 by ring, h81]
            have h2 : (c₂ ^ 9 * b₃) * (x₀ ^ 9 * v₀) = d₁ * (x₀ ^ 9 * (v₀ ^ 9) ^ 9) := by
              have hcb : c₂ ^ 9 * b₃ = d₁ := by dsimp [c₂, b₃, d₁]; ring
              rw [hcb, ← pow_mul, show 9 * 9 = 81 by ring, h81]
            have hrhs : (x₀ * v₀ ^ (3 ^ 2) + y₀ ^ (3 ^ 2) * u₀) ^ (3 ^ 2) =
                (y₀ ^ 9) ^ 9 * u₀ ^ 9 + x₀ ^ 9 * (v₀ ^ 9) ^ 9 := by
              rw [add_pow_char_pow _ _ 3 2, mul_pow, mul_pow]
              have h32 : (3 : ℕ) ^ 2 = 9 := by decide
              rw [h32]
              ring
            have hlhs : ({ toProd := (b₂ * y₀, c₂ * x₀) } *
                { toProd := (b₃ * v₀, c₃ * u₀) } : TaniguchiMul F 3 1 α 0 (bu : F)).toProd.2 =
                (b₂ * c₃ ^ 9) * (y₀ * u₀ ^ 9) + (c₂ ^ 9 * b₃) * (x₀ ^ 9 * v₀) := by
              rw [TaniguchiMul.toProd_mul_snd]
              dsimp only
              have h32 : 3 ^ (2 * 1) = 9 := by decide
              rw [h32]
              ring
            calc
              d₁ * (x₀ * v₀ ^ (3 ^ (2 * 1)) + y₀ ^ (3 ^ (2 * 1)) * u₀) ^ 9
                = d₁ * (x₀ * v₀ ^ (3 ^ 2) + y₀ ^ (3 ^ 2) * u₀) ^ (3 ^ 2) := by
                    rw [show (3 ^ (2 * 1) : ℕ) = 3 ^ 2 by decide, show (9 : ℕ) = 3 ^ 2 by decide]
              _ = d₁ * ((y₀ ^ 9) ^ 9 * u₀ ^ 9) + d₁ * (x₀ ^ 9 * (v₀ ^ 9) ^ 9) := by
                    rw [hrhs]; ring
              _ = (b₂ * c₃ ^ 9) * (y₀ * u₀ ^ 9) + (c₂ ^ 9 * b₃) * (x₀ ^ 9 * v₀) := by
                    rw [h1, h2]
              _ = ({ toProd := (b₂ * y₀, c₂ * x₀) } *
                    { toProd := (b₃ * v₀, c₃ * u₀) } : TaniguchiMul F 3 1 α 0 (bu : F)).toProd.2 :=
                    hlhs.symm }
    have hγ_mem : γ ∈ centralizerZR (p := 3) (k := 1) α 0 (bu : F) 5 := by
      rw [centralizerZR_def, Subgroup.mem_centralizer_iff]
      intro g hg
      rw [ZRSubgroup_def] at hg
      rcases hg with ⟨r, hr, rfl⟩
      have hr5 : (r : F) ^ 5 = 1 := by
        have hpgrp : IsPGroup 5 (sylowUnits F 5) := by
          obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 5 Fˣ))
          rw [← sylowUnits_eq_of_isSylow F 5 Q]
          exact Q.isPGroup
        obtain ⟨n, hn⟩ := hpgrp ⟨r, hr⟩
        have hdvd : orderOf r ∣ Fintype.card Fˣ := orderOf_dvd_card
        have hord_dvd : orderOf (⟨r, hr⟩ : sylowUnits F 5) ∣ 5 ^ n :=
          orderOf_dvd_iff_pow_eq_one.mpr hn
        have hord_eq : orderOf (⟨r, hr⟩ : sylowUnits F 5) = orderOf r :=
          (Subgroup.orderOf_coe (⟨r, hr⟩ : sylowUnits F 5)).symm
        rw [hord_eq] at hord_dvd
        rcases (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hord_dvd with ⟨t, _, ht⟩
        have ht_le : t ≤ 1 := by
          by_contra hgt
          have h25_ord : 25 ∣ orderOf r := by
            rw [ht, show (25 : ℕ) = 5 ^ 2 by decide]
            exact pow_dvd_pow 5 (by omega)
          rw [Fintype.card_units, hcard] at hdvd
          have h25_80 : 25 ∣ 80 := dvd_trans h25_ord hdvd
          norm_num at h25_80
        have ht_dvd5 : 5 ^ t ∣ 5 := by interval_cases t <;> decide
        have hord_dvd5 : orderOf r ∣ 5 := ht.symm ▸ ht_dvd5
        exact congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hord_dvd5)
      apply NonAssocRing.Isotopy.ext
      · refine LinearEquiv.ext fun z ↦ ?_; rcases z with ⟨⟨x, y'⟩⟩
        apply TaniguchiMul.ext_iff.mpr
        simp only [autotopism_mul_left, LinearEquiv.trans_apply, gammaHom_apply,
          gammaAutotopism_apply_left, γ, hL_apply]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
      · refine LinearEquiv.ext fun z ↦ ?_; rcases z with ⟨⟨x, y'⟩⟩
        apply TaniguchiMul.ext_iff.mpr
        simp only [autotopism_mul_right, LinearEquiv.trans_apply, gammaHom_apply,
          gammaAutotopism_apply_right, γ, hM_apply]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
      · refine LinearEquiv.ext fun z ↦ ?_; rcases z with ⟨⟨x, y'⟩⟩
        apply TaniguchiMul.ext_iff.mpr
        simp only [autotopism_mul_out, LinearEquiv.trans_apply, gammaHom_apply,
          gammaAutotopism_apply_out, γ, hN_apply]
        refine Prod.ext ?_ ?_ <;> dsimp only
        · ring
        · have hlhs_exp : (r : F) ^ (3 ^ (2 * 1) + 1) = 1 := by
            rw [show 3 ^ (2 * 1) + 1 = 5 * 2 by norm_num, pow_mul, hr5, one_pow]
          have hrhs_exp : (r : F) ^ ((3 ^ (2 * 1) + 1) * 9) = 1 := by
            rw [show (3 ^ (2 * 1) + 1) * 9 = 5 * 18 by norm_num, pow_mul, hr5, one_pow]
          rw [mul_pow, ← pow_mul, hlhs_exp, hrhs_exp, one_mul, one_mul]
    let C := ↥(centralizerZR (p := 3) (k := 1) α 0 (bu : F) 5)
    let K₁ := (powMonoidHom (3 ^ 1 - 1) : Fˣ →* Fˣ).ker
    let K₂ := (powMonoidHom (3 ^ 1 + 1) : Fˣ →* Fˣ).ker
    have hK₁_card : Nat.card ↥K₁ = 2 := by
      rw [card_powMonoidHom_units_ker, hcard]; decide
    have hK₂_card : Nat.card ↥K₂ = 4 := by
      rw [card_powMonoidHom_units_ker, hcard]; decide
    have hU_card : Nat.card Fˣ = 80 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, hcard]; decide
    let mkDiag : Fˣ × K₁ × K₂ → Autotopism (ZMod 3) (TaniguchiMul F 3 1 α 0 (bu : F)) :=
      fun x ↦
        let u₂ := x.1
        let γ₀ := x.2.1
        let δ₀ := x.2.2
        let d₂u : Fˣ := u₂ * δ₀.1
        let a₃u : Fˣ := u₂ * γ₀.1
        let d₃u : Fˣ := d₂u * γ₀.1
        let a₁u : Fˣ := u₂ ^ 4 * γ₀.1
        let d₁u : Fˣ := u₂ * d₃u ^ 9
        have hγ_pow : (γ₀.1 : F) ^ 2 = 1 := by simpa using congrArg Units.val γ₀.2
        have hγ3 : (γ₀.1 : F) ^ 3 = (γ₀.1 : F) := by
          calc
            (γ₀.1 : F) ^ 3 = (γ₀.1 : F) ^ 2 * (γ₀.1 : F) := by ring
            _ = (γ₀.1 : F) := by rw [hγ_pow, one_mul]
        have hγ9 : (γ₀.1 : F) ^ 9 = (γ₀.1 : F) := by
          calc
            (γ₀.1 : F) ^ 9 = ((γ₀.1 : F) ^ 3) ^ 3 := by ring
            _ = (γ₀.1 : F) := by rw [hγ3, hγ3]
        have hδ : (δ₀.1 : F) ^ 4 = 1 := by simpa using congrArg Units.val δ₀.2
        have hd₂_pow : (d₂u : F) ^ 4 = (u₂ : F) ^ 4 := by
          simp only [d₂u, Units.val_mul, mul_pow, hδ, mul_one]
        taniguchi_isotopy_of_eight_eqs hp (a₁u : F) (d₁u : F) (u₂ : F) (d₂u : F) (a₃u : F) (d₃u : F)
          a₁u.ne_zero d₁u.ne_zero u₂.ne_zero d₂u.ne_zero a₃u.ne_zero d₃u.ne_zero ⟨0, by decide⟩
          (by simp [a₁u, a₃u]; ring)
          (by simp [a₁u, a₃u, mul_pow, hγ3]; ring)
          (by simp)
          (by simp)
          (by
            simp only [pow_zero, pow_one, a₁u, d₃u, Units.val_mul, Units.val_pow_eq_pow_val]
            calc
              (u₂ : F) ^ 4 * (γ₀.1 : F) * (bu : F) = (bu : F) * (d₂u : F) ^ 4 * (γ₀.1 : F) := by
                rw [hd₂_pow]; ring
              _ = (bu : F) * (d₂u : F) ^ 3 * ((d₂u : F) * (γ₀.1 : F)) := by ring)
          (by
            simp only [pow_zero, pow_one, a₁u, d₃u, Units.val_mul, Units.val_pow_eq_pow_val]
            calc
              (u₂ : F) ^ 4 * (γ₀.1 : F) * (bu : F) * α =
                  (bu : F) * α * ((d₂u : F) ^ 4 * (γ₀.1 : F)) := by rw [hd₂_pow]; ring
              _ = (bu : F) * α * (d₂u : F) * ((d₂u : F) * (γ₀.1 : F)) ^ 3 := by
                rw [mul_pow, hγ3]; ring)
          (by simp [d₁u])
          (by simp [d₁u, a₃u, d₃u, mul_pow, hγ9]; ring)
    have hmkDiag_mem : ∀ x, mkDiag x ∈ centralizerZR (p := 3) (k := 1) α 0 (bu : F) 5 := by
      intro x
      rw [centralizerZR_def, Subgroup.mem_centralizer_iff]
      rintro _ ⟨s, _, rfl⟩
      refine NonAssocRing.Isotopy.ext ?_ ?_ ?_
      · refine LinearEquiv.ext fun z ↦ ?_; rcases z with ⟨⟨x₀, y₀⟩⟩
        apply TaniguchiMul.ext_iff.mpr
        simp only [LinearEquiv.trans_apply, autotopism_mul_left, gammaHom_apply,
          gammaAutotopism_apply_left, mkDiag, taniguchi_isotopy_of_eight_eqs_left,
          diagMonomialTaniguchiEquiv_apply_toProd, pow_zero, pow_one]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
      · refine LinearEquiv.ext fun z ↦ ?_; rcases z with ⟨⟨x₀, y₀⟩⟩
        apply TaniguchiMul.ext_iff.mpr
        simp only [LinearEquiv.trans_apply, autotopism_mul_right, gammaHom_apply,
          gammaAutotopism_apply_right, mkDiag, taniguchi_isotopy_of_eight_eqs_right,
          diagMonomialTaniguchiEquiv_apply_toProd, pow_zero, pow_one]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
      · refine LinearEquiv.ext fun z ↦ ?_; rcases z with ⟨⟨x₀, y₀⟩⟩
        apply TaniguchiMul.ext_iff.mpr
        simp only [LinearEquiv.trans_apply, autotopism_mul_out, gammaHom_apply,
          gammaAutotopism_apply_out, mkDiag, taniguchi_isotopy_of_eight_eqs_out,
          diagMonomialTaniguchiEquiv_apply_toProd, pow_zero, pow_one]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
    let injDiag : Fˣ × K₁ × K₂ → C := fun x ↦ ⟨mkDiag x, hmkDiag_mem x⟩
    have hinjDiag : Function.Injective injDiag := by
      intro x₁ x₂ h
      have hm := congrArg Subtype.val h
      have hL1 := congrArg (fun g : Autotopism (ZMod 3) (TaniguchiMul F 3 1 α 0 (bu : F)) ↦
        (g.left ⟨(1, 0)⟩).toProd.1) hm
      have hL2 := congrArg (fun g : Autotopism (ZMod 3) (TaniguchiMul F 3 1 α 0 (bu : F)) ↦
        (g.left ⟨(0, 1)⟩).toProd.2) hm
      have hM1 := congrArg (fun g : Autotopism (ZMod 3) (TaniguchiMul F 3 1 α 0 (bu : F)) ↦
        (g.right ⟨(1, 0)⟩).toProd.1) hm
      simp only [injDiag, mkDiag, taniguchi_isotopy_of_eight_eqs_left,
        diagMonomialTaniguchiEquiv_apply_toProd, taniguchi_isotopy_of_eight_eqs_right,
        pow_zero, pow_one, mul_one] at hL1 hL2 hM1
      have hu : x₁.1 = x₂.1 := Units.ext hL1
      have hγ : x₁.2.1 = x₂.2.1 := by
        apply Subtype.ext; apply Units.ext
        have : (x₁.1 : F) * (x₁.2.1.1 : F) = (x₂.1 : F) * (x₂.2.1.1 : F) := hM1
        rw [hu] at this
        exact mul_left_cancel₀ x₂.1.ne_zero this
      have hδ : x₁.2.2 = x₂.2.2 := by
        apply Subtype.ext; apply Units.ext
        have : (x₁.1 : F) * (x₁.2.2.1 : F) = (x₂.1 : F) * (x₂.2.2.1 : F) := hL2
        rw [hu] at this
        exact mul_left_cancel₀ x₂.1.ne_zero this
      exact Prod.ext hu (Prod.ext hγ hδ)
    have hnot_in_range : (⟨γ, hγ_mem⟩ : C) ∉ Set.range injDiag := by
      rintro ⟨x, hx⟩
      have hsub := congrArg (fun g : C ↦ (g.1.left ⟨(0, 1)⟩).toProd.1) hx
      simp only [injDiag, mkDiag, taniguchi_isotopy_of_eight_eqs_left,
        diagMonomialTaniguchiEquiv_apply_toProd, pow_zero, pow_one, mul_zero,
        γ, hL_apply, mul_one] at hsub
      exact hb₂_ne hsub.symm
    let embOpt : Option (Fˣ × K₁ × K₂) ↪ C :=
      ⟨Option.elim' ⟨γ, hγ_mem⟩ injDiag, fun a b h ↦ by
        rcases a with _ | a <;> rcases b with _ | b
        · rfl
        · exact absurd h.symm (fun h' ↦ hnot_in_range ⟨b, h'⟩)
        · exact absurd h (fun h' ↦ hnot_in_range ⟨a, h'⟩)
        · exact congrArg some (hinjDiag h)⟩
    have : Finite C := by
      have : Finite (TaniguchiMul F 3 1 α 0 (bu : F) ≃ₗ[ZMod 3]
          TaniguchiMul F 3 1 α 0 (bu : F)) :=
        Finite.of_injective
          (fun g : TaniguchiMul F 3 1 α 0 (bu : F) ≃ₗ[ZMod 3]
              TaniguchiMul F 3 1 α 0 (bu : F) ↦
            (g : TaniguchiMul F 3 1 α 0 (bu : F) → TaniguchiMul F 3 1 α 0 (bu : F)))
          DFunLike.coe_injective
      have : Finite (Autotopism (ZMod 3) (TaniguchiMul F 3 1 α 0 (bu : F))) :=
        Finite.of_injective Autotopism.toGLProd Autotopism.toGLProd_injective
      exact Subtype.finite
    let : Fintype C := Fintype.ofFinite C
    have hle_card : Fintype.card (Option (Fˣ × K₁ × K₂)) ≤ Nat.card C := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective embOpt embOpt.injective
    have hopt_card : Fintype.card (Option (Fˣ × K₁ × K₂)) = 641 := by
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_prod,
        ← Nat.card_eq_fintype_card (α := Fˣ), ← Nat.card_eq_fintype_card (α := ↥K₁),
        ← Nat.card_eq_fintype_card (α := ↥K₂), hU_card, hK₁_card, hK₂_card]
    have h640' : Nat.card C = 640 := by
      have hval : (3 ^ Nat.gcd 1 4 - 1) * (3 ^ 4 - 1) * Nat.gcd (3 ^ 4 - 1) (3 ^ 1 + 1) = 640 := by
        decide
      exact h640.trans hval
    omega
  · exact ⟨α, (bu : F), hp, h1280⟩

end WitnessAndCounterexamples

end Papers.arxiv_2207_13497
