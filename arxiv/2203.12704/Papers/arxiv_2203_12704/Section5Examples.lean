module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramadan Elsharif, Mark L. Lewis, "The
   Average of Some Irreducible Character Degrees", arXiv:2203.12704 (v1),
   https://arxiv.org/abs/2203.12704. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12704.SemidirectOrbits
public import Papers.arxiv_2203_12704.QuotientReductionHelpers

/-!
# Extremal Frobenius Examples (Section 5 Examples 1–3)

This module formalizes the three extremal families of Frobenius groups in Section 5 of Elsharif and
Lewis (`arXiv:2203.12704` v1), proving that the numerical thresholds in Theorem 1.1 are sharp:

* **Example 1** (`example1_frobenius_3p_bounds`): $G = V \rtimes H$ of order $3p$ with
  $p \equiv 1 \pmod 3$, $|V| = p$, and $|H| = 3$, giving
  $\mathrm{acd}(G) = 3(p+2)/(p+8)$ and $\mathrm{acd}_{\mathbb{Q}_p}(G) = 3p/(p+2)$
  (sharpness of Theorem 1.1(1) and (5)).
* **Example 2** (`example2_frobenius_3p2_bounds`): $G = V \rtimes H$ of order $3p^2$ with
  $p \equiv 2 \pmod 3$, $|V| = p^2$, and $|H| = 3$, giving
  $\mathrm{acd}(G) = 3(p^2+2)/(p^2+8)$ and $\mathrm{acd}_{\mathbb{Q}_p}(G) = 3p^2/(p^2+2)$
  (sharpness of Theorem 1.1(2), (4), and (6)).
* **Example 3** (`example3_frobenius_half_p_sub_one_bounds`): $G = V \rtimes H$ of order
  $\frac{1}{2}p(p-1)$ with $p \equiv 2 \pmod 3$, $(p-1)/2$ odd, $|V| = p$, and $|H| = (p-1)/2$,
  giving $\mathrm{acd}(G) = 3(p-1)/(p+3)$ (sharpness of Theorem 1.1(3)).
-/

public section

namespace Papers.arxiv_2203_12704

section Section5Examples

/-- **Section 5, Example 1** of Elsharif and Lewis (`arXiv:2203.12704` v1):
For a Frobenius group $G = V \rtimes H$ of order $3p$ where $p \equiv 1 \pmod 3$, $|V| = p$, and
$|H| = 3$, we have $\mathrm{acd}(G) = 3(p+2)/(p+8)$ and $\mathrm{acd}_{\mathbb{Q}_p}(G) = 3p/(p+2)$,
demonstrating sharpness of Theorem 1.1(1) and Theorem 1.1(5). -/
theorem example1_frobenius_3p_bounds {G : Type*} [Group G] [Finite G]
    (V H : Subgroup G) [V.Normal] (hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (_hp3_1 : p % 3 = 1)
    (hV_card : Nat.card V = p) (hH_card : Nat.card H = 3)
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H) :
    acdSubfield (⊤ : Subfield ℂ) G = 3 * ((p : ℝ) + 2) / ((p : ℝ) + 8) ∧
      acdSubfield (cyclotomicSubfield p) G = 3 * (p : ℝ) / ((p : ℝ) + 2) := by
  have hp_gt3 : 3 < p := by
    have := hp.two_le
    omega
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype V := Fintype.ofFinite V
  have hV_elem : IsElemAbelianPGroup p V := by
    have hV_cyc : IsCyclic V := isCyclic_of_prime_card hV_card
    have hV_nt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    refine ⟨hV_nt, @IsCyclic.isMulCommutative _ _ hV_cyc, fun x ↦ ?_⟩
    have hpow : x ^ Fintype.card V = 1 := pow_card_eq_one
    rwa [← Nat.card_eq_fintype_card, hV_card] at hpow
  have _ : Nontrivial V := hV_elem.1
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : IsCyclic H := isCyclic_of_prime_card hH_card
  have _ : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hk_top_p : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ (⊤ : Subfield ℂ) :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / p),
      Complex.isPrimitiveRoot_exp p (by omega), Subfield.mem_top _⟩
  have hk_top_3 : ∃ ζ : (⊤ : Subfield ℂ), IsPrimitiveRoot (ζ : ℂ) 3 :=
    ⟨⟨Complex.exp (2 * Real.pi * Complex.I / 3), Subfield.mem_top _⟩,
      Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have hl_top : (charKernelSubfield (⊤ : Subfield ℂ) H).index = 3 := by
    rw [index_charKernelSubfield_eq_gcd_of_isCyclic (⊤ : Subfield ℂ), hH_card]
    exact Nat.gcd_eq_right
      (dvd_rootOrderLcm_of_exists_isPrimitiveRoot (by norm_num) (by norm_num) (dvd_refl 3) hk_top_3)
  obtain ⟨_, _, _, _, hacd_top⟩ :=
    frobenius_acdSubfield_eq V H hVH hp hV_elem hfaith hirr (⊤ : Subfield ℂ) hk_top_p
  rw [hH_card, hl_top, hV_card, frobeniusSubfieldAvg_def] at hacd_top
  obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_cyclotomicSubfield (by omega : 1 ≤ p)
  have hcop : Nat.Coprime p 3 :=
    (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega))
  have hn3_lcm : ¬ 3 ∣ rootOrderLcm (cyclotomicSubfield p) 3 := by
    refine not_dvd_rootOrderLcm_of_not_exists_isPrimitiveRoot Nat.prime_three ?_
    rintro ⟨ζ, hζ, hζk⟩
    exact not_exists_isPrimitiveRoot_cyclotomicSubfield_of_coprime (by omega : 1 ≤ p)
      (by norm_num : 2 < 3) hcop ⟨⟨ζ, hζk⟩, hζ⟩
  have hl_qp : (charKernelSubfield (cyclotomicSubfield p) H).index = 1 := by
    rw [index_charKernelSubfield_eq_gcd_of_isCyclic (cyclotomicSubfield p), hH_card]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr hn3_lcm).symm
  obtain ⟨_, _, _, _, hacd_qp⟩ :=
    frobenius_acdSubfield_eq V H hVH hp hV_elem hfaith hirr (cyclotomicSubfield p) ⟨ζp, hζp, ζp.2⟩
  rw [hH_card, hl_qp, hV_card, frobeniusSubfieldAvg_def] at hacd_qp
  refine ⟨?_, ?_⟩
  · rw [hacd_top]
    push_cast
    norm_num
    ring
  · rw [hacd_qp]
    push_cast
    norm_num
    ring

/-- **Section 5, Example 2** of Elsharif and Lewis (`arXiv:2203.12704` v1):
For a Frobenius group $G = V \rtimes H$ of order $3p^2$ where $p \equiv 2 \pmod 3$, $|V| = p^2$, and
$|H| = 3$, we have $\mathrm{acd}(G) = 3(p^2+2)/(p^2+8)$ and
$\mathrm{acd}_{\mathbb{Q}_p}(G) = 3p^2/(p^2+2)$, demonstrating sharpness of Theorem 1.1(2), (4),
and (6). -/
theorem example2_frobenius_3p2_bounds {G : Type*} [Group G] [Finite G]
    (V H : Subgroup G) [V.Normal] (hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (hp3_2 : p % 3 = 2)
    (hV : IsElemAbelianPGroup p V) (hV_card : Nat.card V = p ^ 2) (hH_card : Nat.card H = 3)
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H) :
    acdSubfield (⊤ : Subfield ℂ) G = 3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8) ∧
      acdSubfield (cyclotomicSubfield p) G = 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2) := by
  have hp_ge2 : 2 ≤ p := hp.two_le
  have _ : Nontrivial V := hV.1
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : IsCyclic H := isCyclic_of_prime_card hH_card
  have _ : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hk_top_p : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ (⊤ : Subfield ℂ) :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / p),
      Complex.isPrimitiveRoot_exp p (by omega), Subfield.mem_top _⟩
  have hk_top_3 : ∃ ζ : (⊤ : Subfield ℂ), IsPrimitiveRoot (ζ : ℂ) 3 :=
    ⟨⟨Complex.exp (2 * Real.pi * Complex.I / 3), Subfield.mem_top _⟩,
      Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have hl_top : (charKernelSubfield (⊤ : Subfield ℂ) H).index = 3 := by
    rw [index_charKernelSubfield_eq_gcd_of_isCyclic (⊤ : Subfield ℂ), hH_card]
    exact Nat.gcd_eq_right
      (dvd_rootOrderLcm_of_exists_isPrimitiveRoot (by norm_num) (by norm_num) (dvd_refl 3) hk_top_3)
  obtain ⟨_, _, _, _, hacd_top⟩ :=
    frobenius_acdSubfield_eq V H hVH hp hV hfaith hirr (⊤ : Subfield ℂ) hk_top_p
  rw [hH_card, hl_top, hV_card, frobeniusSubfieldAvg_def] at hacd_top
  obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_cyclotomicSubfield (by omega : 1 ≤ p)
  have hcop : Nat.Coprime p 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      obtain ⟨r, rfl⟩ := hdvd
      omega).symm
  have hn3_lcm : ¬ 3 ∣ rootOrderLcm (cyclotomicSubfield p) 3 := by
    refine not_dvd_rootOrderLcm_of_not_exists_isPrimitiveRoot Nat.prime_three ?_
    rintro ⟨ζ, hζ, hζk⟩
    exact not_exists_isPrimitiveRoot_cyclotomicSubfield_of_coprime (by omega : 1 ≤ p)
      (by norm_num : 2 < 3) hcop ⟨⟨ζ, hζk⟩, hζ⟩
  have hl_qp : (charKernelSubfield (cyclotomicSubfield p) H).index = 1 := by
    rw [index_charKernelSubfield_eq_gcd_of_isCyclic (cyclotomicSubfield p), hH_card]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr hn3_lcm).symm
  obtain ⟨_, _, _, _, hacd_qp⟩ :=
    frobenius_acdSubfield_eq V H hVH hp hV hfaith hirr (cyclotomicSubfield p) ⟨ζp, hζp, ζp.2⟩
  rw [hH_card, hl_qp, hV_card, frobeniusSubfieldAvg_def] at hacd_qp
  refine ⟨?_, ?_⟩
  · rw [hacd_top]
    push_cast
    norm_num
    ring
  · rw [hacd_qp]
    push_cast
    norm_num
    ring

/-- **Section 5, Example 3** of Elsharif and Lewis (`arXiv:2203.12704` v1):
For a Frobenius group $G = V \rtimes H$ of order $\frac{1}{2}p(p-1)$ where $p \equiv 2 \pmod 3$
and $(p-1)/2$ is odd, $|V| = p$, and $|H| = (p-1)/2$, we have
$\mathrm{acd}(G) = 3(p-1)/(p+3)$, demonstrating sharpness of Theorem 1.1(3). -/
theorem example3_frobenius_half_p_sub_one_bounds {G : Type*} [Group G] [Finite G]
    (V H : Subgroup G) [V.Normal] (hVH : V.IsComplement' H)
    {p : ℕ} (hp : p.Prime) (_hp3_2 : p % 3 = 2) (hodd_half : Odd ((p - 1) / 2))
    (hV_card : Nat.card V = p) (hH_card : Nat.card H = (p - 1) / 2)
    (hfaith : IsFaithfulConjAction V H) (hirr : IsIrredConjModule V H) :
    acdSubfield (⊤ : Subfield ℂ) G = 3 * ((p : ℝ) - 1) / ((p : ℝ) + 3) := by
  obtain ⟨m, hm⟩ := hodd_half
  have hp_ge11 : 11 ≤ p := by
    have := hp.two_le
    have hne2 : p ≠ 2 := fun h2 ↦ by omega
    have hne8 : p ≠ 8 := fun h8 ↦ by
      rw [h8] at hp
      exact absurd hp (by decide)
    omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k₀, hk₀⟩ := hp_odd
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fintype V := Fintype.ofFinite V
  have hV_elem : IsElemAbelianPGroup p V := by
    have hV_cyc : IsCyclic V := isCyclic_of_prime_card hV_card
    have hV_nt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    refine ⟨hV_nt, @IsCyclic.isMulCommutative _ _ hV_cyc, fun x ↦ ?_⟩
    have hpow : x ^ Fintype.card V = 1 := pow_card_eq_one
    rwa [← Nat.card_eq_fintype_card, hV_card] at hpow
  have _ : Nontrivial V := hV_elem.1
  have _ : IsMulCommutative V := hV_elem.2.1
  have hV_cyc : IsCyclic V := isCyclic_of_prime_card hV_card
  have _ : IsCyclic H := by
    obtain ⟨v₀, hv₀⟩ := @IsCyclic.exists_generator V _ hV_cyc
    have hord_v₀ : orderOf v₀ = p := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hv₀, hV_card]
    have hpow_zpow : ∀ z : ℤ, v₀ ^ (z : ZMod p).val = v₀ ^ z := by
      intro z
      have hval : ((z : ZMod p).val : ℤ) = z % (p : ℤ) := by
        rw [ZMod.val_intCast]
      rw [← zpow_natCast, hval]
      have hz_eq : v₀ ^ z = v₀ ^ (z % (p : ℤ) + (p : ℤ) * (z / (p : ℤ))) := by
        rw [Int.emod_add_mul_ediv]
      rw [hz_eq, zpow_add, zpow_mul, zpow_natCast, ← hord_v₀, pow_orderOf_eq_one,
        one_zpow, mul_one]
    have hpow_inj : ∀ a b : ZMod p, v₀ ^ a.val = v₀ ^ b.val → a = b := by
      intro a b hab
      rw [pow_eq_pow_iff_modEq, hord_v₀] at hab
      apply ZMod.val_injective p
      rw [← Nat.mod_eq_of_lt (ZMod.val_lt a), ← Nat.mod_eq_of_lt (ZMod.val_lt b)]
      exact hab
    have hex : ∀ h : H, ∃ k : ℤ, v₀ ^ k = conjSubgroupAct V H h v₀ := fun h ↦ hv₀ _
    let c : H → ZMod p := fun h ↦
      ((@Classical.choose ℤ (fun k ↦ v₀ ^ k = conjSubgroupAct V H h v₀) (hex h)) : ZMod p)
    have hc_spec : ∀ h : H, v₀ ^ (c h).val = conjSubgroupAct V H h v₀ := fun h ↦ by
      dsimp [c]
      rw [hpow_zpow]
      exact Classical.choose_spec (hex h)
    have hc_one : c 1 = 1 := by
      apply hpow_inj
      rw [hc_spec 1, ZMod.val_one, pow_one]
      apply Subtype.ext
      simp
    have hc_mul : ∀ h₁ h₂ : H, c (h₁ * h₂) = c h₁ * c h₂ := by
      intro h₁ h₂
      apply hpow_inj
      have hrhs : v₀ ^ (c h₁ * c h₂).val = (v₀ ^ (c h₁).val) ^ (c h₂).val := by
        have hv₀_p : v₀ ^ p = 1 := by rw [← hord_v₀, pow_orderOf_eq_one]
        have hmod : v₀ ^ ((c h₁).val * (c h₂).val) = v₀ ^ (((c h₁).val * (c h₂).val) % p) := by
          conv_lhs => rw [← Nat.mod_add_div ((c h₁).val * (c h₂).val) p]
          rw [pow_add, pow_mul, hv₀_p, one_pow, mul_one]
        rw [ZMod.val_mul, ← hmod, pow_mul]
      rw [hc_spec (h₁ * h₂), hrhs]
      apply Subtype.ext
      have h1 : ((conjSubgroupAct V H h₁ v₀ : V) : G) = ((v₀ ^ (c h₁).val : V) : G) :=
        congrArg Subtype.val (hc_spec h₁).symm
      have h2 : ((conjSubgroupAct V H h₂ v₀ : V) : G) = ((v₀ ^ (c h₂).val : V) : G) :=
        congrArg Subtype.val (hc_spec h₂).symm
      simp only [conjSubgroupAct_apply, Subgroup.coe_mul, Subgroup.coe_pow] at h1 h2 ⊢
      have hconj_pow :
          (h₁ : G) * (v₀ : G) ^ (c h₂).val * (h₁ : G)⁻¹ =
            ((h₁ : G) * (v₀ : G) * (h₁ : G)⁻¹) ^ (c h₂).val := by
        simp
      calc
        (h₁ : G) * (h₂ : G) * (v₀ : G) * ((h₁ : G) * (h₂ : G))⁻¹ =
            (h₁ : G) * ((h₂ : G) * (v₀ : G) * (h₂ : G)⁻¹) * (h₁ : G)⁻¹ := by group
        _ = (h₁ : G) * (v₀ : G) ^ (c h₂).val * (h₁ : G)⁻¹ := by rw [h2]
        _ = ((h₁ : G) * (v₀ : G) * (h₁ : G)⁻¹) ^ (c h₂).val := hconj_pow
        _ = ((v₀ : G) ^ (c h₁).val) ^ (c h₂).val := by rw [h1]
    have hc_ne0 : ∀ h : H, c h ≠ 0 := by
      intro h h0
      have h1 : c (h * h⁻¹) = 0 := by rw [hc_mul, h0, zero_mul]
      rw [mul_inv_cancel, hc_one] at h1
      exact one_ne_zero h1
    let φH : H →* (ZMod p)ˣ :=
      { toFun := fun h ↦ Units.mk0 (c h) (hc_ne0 h)
        map_one' := Units.ext hc_one
        map_mul' := fun h₁ h₂ ↦ Units.ext (hc_mul h₁ h₂) }
    have hφH_inj : Function.Injective φH := by
      intro h₁ h₂ heq
      have hc_eq : c h₁ = c h₂ := congrArg Units.val heq
      have hv₀_eq : conjSubgroupAct V H h₁ v₀ = conjSubgroupAct V H h₂ v₀ := by
        rw [← hc_spec h₁, ← hc_spec h₂, hc_eq]
      have hinv_eq : h₁⁻¹ * h₂ = 1 := by
        refine hfaith (h₁⁻¹ * h₂) fun v ↦ ?_
        obtain ⟨z, rfl⟩ := hv₀ v
        have hact : ((conjSubgroupAct V H (h₁⁻¹ * h₂) v₀ : V) : G) = (v₀ : G) := by
          have hv₀_val : ((conjSubgroupAct V H h₁ v₀ : V) : G) =
              ((conjSubgroupAct V H h₂ v₀ : V) : G) := congrArg Subtype.val hv₀_eq
          simp only [conjSubgroupAct_apply, Subgroup.coe_mul, Subgroup.coe_inv] at hv₀_val ⊢
          calc
            (h₁ : G)⁻¹ * (h₂ : G) * (v₀ : G) * ((h₁ : G)⁻¹ * (h₂ : G))⁻¹ =
                (h₁ : G)⁻¹ * ((h₂ : G) * (v₀ : G) * (h₂ : G)⁻¹) * (h₁ : G) := by group
            _ = (h₁ : G)⁻¹ * ((h₁ : G) * (v₀ : G) * (h₁ : G)⁻¹) * (h₁ : G) := by rw [hv₀_val]
            _ = (v₀ : G) := by group
        have hconj_zpow :
            ((h₁⁻¹ * h₂ : H) : G) * (v₀ : G) ^ z * ((h₁⁻¹ * h₂ : H) : G)⁻¹ =
              ((conjSubgroupAct V H (h₁⁻¹ * h₂) v₀ : V) : G) ^ z := by
          simp only [conjSubgroupAct_apply]
          rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply]
        simp only [Subgroup.coe_zpow]
        rw [hconj_zpow, hact]
      calc
        h₁ = h₁ * (h₁⁻¹ * h₂) := by rw [hinv_eq, mul_one]
        _ = h₂ := by group
    exact isCyclic_of_injective φH hφH_inj
  have _ : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have hk_top_p : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ (⊤ : Subfield ℂ) :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / p),
      Complex.isPrimitiveRoot_exp p (by omega), Subfield.mem_top _⟩
  have hk_top_half : ∃ ζ : (⊤ : Subfield ℂ), IsPrimitiveRoot (ζ : ℂ) ((p - 1) / 2) :=
    ⟨⟨Complex.exp (2 * Real.pi * Complex.I / (((p - 1) / 2 : ℕ) : ℝ)), Subfield.mem_top _⟩,
      Complex.isPrimitiveRoot_exp ((p - 1) / 2) (by omega)⟩
  have hl_top : (charKernelSubfield (⊤ : Subfield ℂ) H).index = (p - 1) / 2 := by
    rw [index_charKernelSubfield_eq_gcd_of_isCyclic (⊤ : Subfield ℂ), hH_card]
    exact Nat.gcd_eq_right
      (dvd_rootOrderLcm_of_exists_isPrimitiveRoot (by omega) (by omega) (dvd_refl _) hk_top_half)
  obtain ⟨_, _, _, _, hacd_top⟩ :=
    frobenius_acdSubfield_eq V H hVH hp hV_elem hfaith hirr (⊤ : Subfield ℂ) hk_top_p
  rw [hH_card, hl_top, hV_card, frobeniusSubfieldAvg_def] at hacd_top
  have hp_sub_even : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hp_ge1 : 1 ≤ p := by omega
  have hhalf_real : (((p - 1) / 2 : ℕ) : ℝ) = ((p : ℝ) - 1) / 2 := by
    have h2 : (2 : ℝ) * (((p - 1) / 2 : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by
      exact_mod_cast hp_sub_even
    rw [Nat.cast_sub hp_ge1, Nat.cast_one] at h2
    linarith
  rw [hacd_top, hhalf_real]
  have hp_real_ge11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge11
  have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  calc
    ((p : ℝ) - 1) / 2 * (((p : ℝ) - 1) / 2 + (p : ℝ) - 1) /
        (((p : ℝ) - 1) / 2 * (((p : ℝ) - 1) / 2) + (p : ℝ) - 1) =
      (3 * ((p : ℝ) - 1) ^ 2 / 4) / (((p : ℝ) - 1) * ((p : ℝ) + 3) / 4) := by
        congr 1 <;> ring
    _ = 3 * ((p : ℝ) - 1) / ((p : ℝ) + 3) := by
        rw [div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0), sq,
          ← mul_assoc (3 : ℝ), mul_comm ((p : ℝ) - 1) ((p : ℝ) + 3),
          mul_div_mul_right _ _ hp_sub_ne]

end Section5Examples

end Papers.arxiv_2203_12704

end
