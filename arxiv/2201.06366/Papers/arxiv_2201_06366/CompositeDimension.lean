module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Altunbulak Aksu, İpek Tuvay, "A
   characterization of abelian group codes in terms of their parameters", arXiv:2201.06366,
   https://arxiv.org/abs/2201.06366, DOI: https://doi.org/10.55730/1300-0098.3296. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2201_06366.Defs
public import Papers.arxiv_2201_06366.PrimaryCocyclic

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.QuotientGroup
import Papers.arxiv_2201_06366.CharacterIdempotents
import Papers.arxiv_2201_06366.CocyclicCover
import Papers.arxiv_2201_06366.HomocyclicClassification
import Papers.arxiv_2201_06366.MinimalIdeals


/-!
# Dimension Formulas and Condition C for Composite Abelian Group Codes

Dimension formula for cocyclic ideals in semisimple finite abelian group algebras, counterexample
showing equal dimension does not in general imply equal subgroup order (with both erratum disproof
of $\langle c^2 \rangle$ and repaired $\langle c^7 \rangle$ construction), the two-odd-prime
sufficient condition for equal-dimension subgroups to have equal order and for Condition C on
$\mathcal{I}_{\mathbb{F}_q G}$, and the necessity of homocyclic Sylow subgroups for Condition C.

## Main declarations

- `idealDim_cocyclicIdeal_eq_rat_prod`, `idealDim_cocyclicIdeal_eq_rat_cover`,
  `idealDim_cocyclicIdeal_eq_of_card_eq`: Lemma `dimeH` giving the rational product dimension
  formulas $\dim(I_H) = \frac{|G|}{|H|}\prod_{p}(1 - |H_p|/|H_p^*|) =
  \frac{|G|}{|H|}\prod_{p}(1 - 1/p)$ and the equal-order dimension corollary.
- `counterex_erratum_disproof_of_ne_zero`, `counterex_erratum_disproof`,
  `counterex_repaired_of_ne_zero`, `counterex_repaired`: Example `counterex` in
  $C_9 \times C_9 \times C_{49}$, disproving the literal $\langle c^2 \rangle$ subgroup and
  verifying the repaired $\langle c^7 \rangle$ example.
- `natCard_eq_of_idealDim_cocyclicIdeal_eq`: Proposition `equaldim` for two odd primes $p_1 < p_2$
  with $p_2 \not\equiv 1 \pmod{p_1}$.
- `conditionC_cocyclicIdealSet_of_two_odd_primes`: sufficiency of homocyclic Sylow subgroups for
  Condition C on $\mathcal{I}_{\mathbb{F}_q G}$ under the two-odd-prime hypothesis.
- `isHomocyclic_sylow_of_conditionC_cocyclicIdealSet`: Theorem `dimC`, proving that Condition C on
  $\mathcal{I}_{\mathbb{F}_q G}$ implies every Sylow $p$-subgroup of $G$ is homocyclic.

## Source correspondence

- Formalizes Section 4 (`main.tex`, lines 537–622) of `main.tex`
  under standard Lean axioms (see `README.md#formalization-notes` for `counterex`).
-/

public section

namespace Papers.arxiv_2201_06366

/-! ### 1. Lemma `dimeH`: Composite Dimension Formula -/

section CompositeDimensionFormula

private lemma primeFactors_index_eq_filter_primaryPart {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) [DecidablePred (fun p ↦ primaryPart H p ≠ ⊤)] :
    H.index.primeFactors =
      (Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p ≠ ⊤) := by
  have hcardG_ne : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hcardH_ne : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hidx_ne : H.index ≠ 0 := Subgroup.index_ne_zero
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hidx_ne, not_false_eq_true,
    and_true, hcardG_ne]
  constructor
  · rintro ⟨hp, hdvd⟩
    refine ⟨⟨hp, hdvd.trans (Subgroup.index_dvd_card H)⟩, fun htop ↦ ?_⟩
    have hcard_eq : Nat.card (primaryPart H p) = Nat.card (primarySubgroup G p) := by
      rw [htop, Subgroup.card_top]
    rw [natCard_primaryPart_eq H hp, natCard_primarySubgroup G hp] at hcard_eq
    have hfac_eq := Nat.pow_right_injective hp.two_le hcard_eq
    have hmul := congrArg (fun n : ℕ ↦ n.factorization p) (Subgroup.card_mul_index H)
    rw [Nat.factorization_mul hcardH_ne hidx_ne, Finsupp.coe_add, Pi.add_apply, hfac_eq] at hmul
    have h0 : H.index.factorization p = 0 := by omega
    exact (hp.dvd_iff_one_le_factorization hidx_ne).not.mpr (by omega) hdvd
  · rintro ⟨⟨hp, _⟩, hne⟩
    refine ⟨hp, ?_⟩
    have hlt : Nat.card (primaryPart H p) < Nat.card (primarySubgroup G p) := by
      refine Nat.lt_of_le_of_ne (Subgroup.card_le_card_group (primaryPart H p)) fun heq ↦ ?_
      exact hne (Subgroup.eq_top_of_card_eq (primaryPart H p) heq)
    rw [natCard_primaryPart_eq H hp, natCard_primarySubgroup G hp] at hlt
    have hfac_lt := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    have hmul := congrArg (fun n : ℕ ↦ n.factorization p) (Subgroup.card_mul_index H)
    rw [Nat.factorization_mul hcardH_ne hidx_ne, Finsupp.coe_add, Pi.add_apply] at hmul
    exact (hp.dvd_iff_one_le_factorization hidx_ne).mpr (by omega)

/-- **Lemma `dimeH` (simplified form)**: for any cocyclic subgroup $H \le G$ of a finite abelian
group $G$ with $|G| \ne 0$ in $\mathbb{F}$,
$\dim_{\mathbb{F}}(I_H) = \frac{|G|}{|H|} \prod_{p \mid |G|,\, H_p \ne G_p} (1 - p^{-1})$. -/
theorem idealDim_cocyclicIdeal_eq_rat_prod (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) (hH : IsCocyclic H) (hG : (Nat.card G : F) ≠ 0)
    [DecidablePred (fun p ↦ primaryPart H p ≠ ⊤)] :
    (idealDim F (cocyclicIdeal F G H) : ℚ) =
      ((Nat.card G : ℚ) / (Nat.card H : ℚ)) *
        ∏ p ∈ (Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p ≠ ⊤),
          (1 - (p : ℚ)⁻¹) := by
  have hidx_rat : (H.index : ℚ) = (Nat.card G : ℚ) / (Nat.card H : ℚ) := by
    refine (eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')).mpr ?_
    rw [mul_comm, ← Nat.cast_mul, Subgroup.card_mul_index H]
  rw [idealDim_cocyclicIdeal F G H (Or.inl hH) hG, Nat.totient_eq_mul_prod_factors,
    primeFactors_index_eq_filter_primaryPart H, hidx_rat]

/-- **Lemma `dimeH` (cover-ratio form)**: for any cocyclic subgroup $H \le G$ of a finite abelian
group $G$ with $|G| \ne 0$ in $\mathbb{F}$,
$\dim_{\mathbb{F}}(I_H) = \frac{|G|}{|H|} \prod_{p \mid |G|,\, H_p \ne G_p}
(1 - |H_p| / |H_p^*|)$. -/
theorem idealDim_cocyclicIdeal_eq_rat_cover (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    (H : Subgroup G) (hH : IsCocyclic H) (hG : (Nat.card G : F) ≠ 0)
    [DecidablePred (fun p ↦ primaryPart H p ≠ ⊤)] :
    (idealDim F (cocyclicIdeal F G H) : ℚ) =
      ((Nat.card G : ℚ) / (Nat.card H : ℚ)) *
        ∏ p ∈ (Nat.card G).primeFactors.filter (fun p ↦ primaryPart H p ≠ ⊤),
          (1 - (Nat.card (primaryPart H p) : ℚ) /
            (Nat.card (cocyclicCover (primarySubgroup G p) p (primaryPart H p)) : ℚ)) := by
  rw [idealDim_cocyclicIdeal_eq_rat_prod F G H hH hG]
  congr 1
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  obtain ⟨hp_pf, hne_top⟩ := Finset.mem_filter.mp hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hHp : IsCocyclic (primaryPart H p) :=
    (((isCocyclic_iff_forall_primaryPart H).mp hH).1 p hp_prime).resolve_right hne_top
  rw [card_cocyclicCover_of_isCocyclic hp_prime (primarySubgroup_isPGroup G p) hHp, Nat.cast_mul]
  have h1 : (Nat.card (primaryPart H p) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h2 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  field_simp

/-- **Lemma `dimeH` (equal-order corollary)**: if $H, K \le G$ are cocyclic subgroups of a finite
abelian group $G$ with $|G| \ne 0$ in $\mathbb{F}$ and $|H| = |K|$, then
$\dim_{\mathbb{F}}(I_H) = \dim_{\mathbb{F}}(I_K)$. -/
theorem idealDim_cocyclicIdeal_eq_of_card_eq (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    {H K : Subgroup G} (hH : IsCocyclic H) (hK : IsCocyclic K)
    (hG : (Nat.card G : F) ≠ 0) (hcard : Nat.card H = Nat.card K) :
    idealDim F (cocyclicIdeal F G H) = idealDim F (cocyclicIdeal F G K) := by
  classical
  refine Nat.cast_injective (R := ℚ) ?_
  rw [idealDim_cocyclicIdeal_eq_rat_prod F G H hH hG,
    idealDim_cocyclicIdeal_eq_rat_prod F G K hK hG, hcard]
  congr 2
  refine Finset.filter_congr fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have htop_iff (L : Subgroup G) :
      primaryPart L p = ⊤ ↔ (Nat.card L).factorization p = (Nat.card G).factorization p := by
    refine ⟨fun htop ↦ ?_, fun hfac ↦ ?_⟩
    · have h1 : Nat.card (primaryPart L p) = Nat.card (primarySubgroup G p) := by
        rw [htop, Subgroup.card_top]
      rw [natCard_primaryPart_eq L hp_prime, natCard_primarySubgroup G hp_prime] at h1
      exact Nat.pow_right_injective hp_prime.two_le h1
    · refine Subgroup.eq_top_of_card_eq (primaryPart L p) ?_
      rw [natCard_primaryPart_eq L hp_prime, natCard_primarySubgroup G hp_prime, hfac]
  rw [not_iff_not, htop_iff H, htop_iff K, hcard]

end CompositeDimensionFormula

/-! ### 2. Example `counterex`: Erratum Disproof and Repaired Construction -/

section Counterexample

/-- **Erratum disproof for Example `counterex`**: in
$G = C_9 \times C_9 \times C_{49}$, the literal subgroup
$K_{\mathrm{err}} = \langle a \rangle \times \langle b \rangle \times \langle c^2 \rangle$ equals
$G$, is not cocyclic, and generates the $1$-dimensional ideal $I_G$ ($\dim = 1 \ne 6$). -/
theorem counterex_erratum_disproof_of_ne_zero (F : Type*) [Field F]
    (hF : (Nat.card (Multiplicative (ZMod 9) × Multiplicative (ZMod 9) ×
      Multiplicative (ZMod 49)) : F) ≠ 0) :
    let G := Multiplicative (ZMod 9) × Multiplicative (ZMod 9) × Multiplicative (ZMod 49)
    let K_err : Subgroup G :=
      Subgroup.prod ⊤ (Subgroup.prod ⊤ (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 49))))
    K_err = ⊤ ∧ ¬ IsCocyclic K_err ∧
      idealDim F (cocyclicIdeal F G K_err) = 1 ∧
      idealDim F (cocyclicIdeal F G K_err) ≠ 6 := by
  intro G K_err
  have hzpow_top : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 49)) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have h1 : Multiplicative.ofAdd (1 : ZMod 49) ∈
        Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 49)) := ⟨(25 : ℤ), by decide⟩
    have hz_mem : z ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 49)) := by
      refine ⟨(z.toAdd.val : ℤ), Multiplicative.toAdd.injective ?_⟩
      change Multiplicative.toAdd
        (Multiplicative.ofAdd (1 : ZMod 49) ^ (z.toAdd.val : ℤ)) = z.toAdd
      rw [zpow_natCast, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    exact Subgroup.zpowers_le.mpr h1 hz_mem
  have hK_top : K_err = ⊤ := by
    dsimp only [K_err]
    rw [hzpow_top]
    ext ⟨x, y, z⟩
    simp
  have hnot_cc : ¬ IsCocyclic K_err := fun hcc ↦ hcc.ne_top hK_top
  have hdim1 : idealDim F (cocyclicIdeal F G K_err) = 1 := by
    rw [hK_top, idealDim_cocyclicIdeal F G ⊤ (Or.inr rfl) hF, Subgroup.index_top, Nat.totient_one]
  exact ⟨hK_top, hnot_cc, hdim1, by omega⟩

/-- Specialization of `counterex_erratum_disproof_of_ne_zero` to $\mathbb{F}_2$. -/
theorem counterex_erratum_disproof :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let G := Multiplicative (ZMod 9) × Multiplicative (ZMod 9) × Multiplicative (ZMod 49)
    let K_err : Subgroup G :=
      Subgroup.prod ⊤ (Subgroup.prod ⊤ (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 49))))
    K_err = ⊤ ∧ ¬ IsCocyclic K_err ∧
      idealDim (ZMod 2) (cocyclicIdeal (ZMod 2) G K_err) = 1 ∧
      idealDim (ZMod 2) (cocyclicIdeal (ZMod 2) G K_err) ≠ 6 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact counterex_erratum_disproof_of_ne_zero (ZMod 2) (by
    simp only [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide)

/-- **Repaired Example `counterex`**: in $G = C_9 \times C_9 \times C_{49}$, the cocyclic subgroups
$H = \langle a \rangle \times \langle c \rangle \cong C_9 \times C_{49}$ and
$K = \langle a \rangle \times \langle b \rangle \times \langle c^7 \rangle \cong
C_9 \times C_9 \times C_7$ satisfy $|H| = 441 \ne 567 = |K|$ while
$\dim_{\mathbb{F}}(I_H) = \dim_{\mathbb{F}}(I_K) = 6$. -/
theorem counterex_repaired_of_ne_zero (F : Type*) [Field F]
    (hF : (Nat.card (Multiplicative (ZMod 9) × Multiplicative (ZMod 9) ×
      Multiplicative (ZMod 49)) : F) ≠ 0) :
    let G := Multiplicative (ZMod 9) × Multiplicative (ZMod 9) × Multiplicative (ZMod 49)
    let H : Subgroup G := Subgroup.prod ⊤ (Subgroup.prod ⊥ ⊤)
    let K : Subgroup G :=
      Subgroup.prod ⊤ (Subgroup.prod ⊤ (Subgroup.zpowers (Multiplicative.ofAdd (7 : ZMod 49))))
    IsCocyclic H ∧ IsCocyclic K ∧ Nat.card H = 441 ∧ Nat.card K = 567 ∧
      Nat.card H ≠ Nat.card K ∧
      idealDim F (cocyclicIdeal F G H) = 6 ∧
      idealDim F (cocyclicIdeal F G K) = 6 := by
  classical
  intro G H K
  have hcardG : Nat.card G = 3969 := by
    simp only [G, Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let πH : G →* Multiplicative (ZMod 9) :=
    { toFun := fun x ↦ x.2.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hπH_surj : Function.Surjective πH := fun y ↦ ⟨(1, y, 1), rfl⟩
  have hπH_ker : πH.ker = H := by
    ext ⟨a, b, c⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_prod, Subgroup.mem_prod]
    simp [πH]
  let eH : (G ⧸ H) ≃* Multiplicative (ZMod 9) :=
    (QuotientGroup.quotientMulEquivOfEq hπH_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πH hπH_surj)
  have hH_idx : H.index = 9 := by
    rw [Subgroup.index_eq_card, Nat.card_congr (eH.toEquiv.trans Multiplicative.toAdd),
      Nat.card_zmod]
  have hH_cc : IsCocyclic H := by
    refine isCocyclic_iff_of_comm.mpr ⟨fun htop ↦ ?_,
      isCyclic_of_surjective eH.symm eH.symm.surjective⟩
    rw [htop, Subgroup.index_top] at hH_idx
    omega
  have hH_card : Nat.card H = 441 := by
    have hmul := Subgroup.card_mul_index H
    rw [hcardG, hH_idx] at hmul
    omega
  let πK : G →* Multiplicative (ZMod 7) :=
    { toFun := fun x ↦
        Multiplicative.ofAdd (ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7) x.2.2.toAdd)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [Prod.snd_mul, Prod.snd_mul, toAdd_mul, map_add, ofAdd_add] }
  have hπK_surj : Function.Surjective πK := fun y ↦ by
    refine ⟨(1, 1, Multiplicative.ofAdd (y.toAdd.val : ZMod 49)), ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [πK, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hπK_ker : πK.ker = K := by
    ext ⟨a, b, c⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_prod, Subgroup.mem_prod]
    simp only [πK, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.mem_top, true_and]
    rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_ofAdd, toAdd_one]
    constructor
    · intro h0
      have hdvd : 7 ∣ c.toAdd.val := by
        rw [← ZMod.natCast_zmod_val c.toAdd, map_natCast, ZMod.natCast_eq_zero_iff] at h0
        exact h0
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨(q : ℤ), Multiplicative.toAdd.injective ?_⟩
      change Multiplicative.toAdd (Multiplicative.ofAdd (7 : ZMod 49) ^ (q : ℤ)) = c.toAdd
      rw [zpow_natCast, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      calc (q : ZMod 49) * 7 = ((7 * q : ℕ) : ZMod 49) := by rw [Nat.cast_mul, mul_comm]; rfl
        _ = c.toAdd := by rw [← hq, ZMod.natCast_zmod_val]
    · rintro ⟨k, hk⟩
      have hct : c.toAdd = (k : ZMod 49) * 7 := by
        simpa [zsmul_eq_mul] using congrArg Multiplicative.toAdd hk.symm
      rw [hct, map_mul, show (ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7)) (7 : ZMod 49) = 0 from
        by decide, mul_zero]
  let eK : (G ⧸ K) ≃* Multiplicative (ZMod 7) :=
    (QuotientGroup.quotientMulEquivOfEq hπK_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πK hπK_surj)
  have hK_idx : K.index = 7 := by
    rw [Subgroup.index_eq_card, Nat.card_congr (eK.toEquiv.trans Multiplicative.toAdd),
      Nat.card_zmod]
  have hK_cc : IsCocyclic K := by
    refine isCocyclic_iff_of_comm.mpr ⟨fun htop ↦ ?_,
      isCyclic_of_surjective eK.symm eK.symm.surjective⟩
    rw [htop, Subgroup.index_top] at hK_idx
    omega
  have hK_card : Nat.card K = 567 := by
    have hmul := Subgroup.card_mul_index K
    rw [hcardG, hK_idx] at hmul
    omega
  have hdimH : idealDim F (cocyclicIdeal F G H) = 6 := by
    refine Nat.cast_injective (R := ℚ) ?_
    rw [idealDim_cocyclicIdeal_eq_rat_prod F G H hH_cc hF,
      ← primeFactors_index_eq_filter_primaryPart H, hH_idx, hcardG, hH_card,
      show (9 : ℕ).primeFactors = {3} from by
        rw [show (9 : ℕ) = 3 ^ 2 by norm_num,
          Nat.primeFactors_prime_pow (by decide) (by decide)],
      Finset.prod_singleton]
    norm_num
  have hdimK : idealDim F (cocyclicIdeal F G K) = 6 := by
    refine Nat.cast_injective (R := ℚ) ?_
    rw [idealDim_cocyclicIdeal_eq_rat_prod F G K hK_cc hF,
      ← primeFactors_index_eq_filter_primaryPart K, hK_idx, hcardG, hK_card,
      Nat.Prime.primeFactors (by decide), Finset.prod_singleton]
    norm_num
  exact ⟨hH_cc, hK_cc, hH_card, hK_card, by omega, hdimH, hdimK⟩

/-- Specialization of `counterex_repaired_of_ne_zero` to $\mathbb{F}_2$. -/
theorem counterex_repaired :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let G := Multiplicative (ZMod 9) × Multiplicative (ZMod 9) × Multiplicative (ZMod 49)
    let H : Subgroup G := Subgroup.prod ⊤ (Subgroup.prod ⊥ ⊤)
    let K : Subgroup G :=
      Subgroup.prod ⊤ (Subgroup.prod ⊤ (Subgroup.zpowers (Multiplicative.ofAdd (7 : ZMod 49))))
    IsCocyclic H ∧ IsCocyclic K ∧ Nat.card H = 441 ∧ Nat.card K = 567 ∧
      Nat.card H ≠ Nat.card K ∧
      idealDim (ZMod 2) (cocyclicIdeal (ZMod 2) G H) = 6 ∧
      idealDim (ZMod 2) (cocyclicIdeal (ZMod 2) G K) = 6 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact counterex_repaired_of_ne_zero (ZMod 2) (by
    simp only [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide)

end Counterexample

/-! ### 3. Proposition `equaldim`, Condition C Sufficiency, and Theorem `dimC` -/

section EqualDimAndConditionC

private lemma filter_primaryPart_of_two_primes {G : Type*} [CommGroup G] [Finite G]
    {p₁ p₂ : ℕ} (hprimes : ∀ p ∈ (Nat.card G).primeFactors, p = p₁ ∨ p = p₂)
    {L : Subgroup G} (hL : IsCocyclic L) [DecidablePred (fun p ↦ primaryPart L p ≠ ⊤)] :
    ((Nat.card G).primeFactors.filter (fun p ↦ primaryPart L p ≠ ⊤) = {p₁, p₂}) ∨
    ((Nat.card G).primeFactors.filter (fun p ↦ primaryPart L p ≠ ⊤) = {p₁}) ∨
    ((Nat.card G).primeFactors.filter (fun p ↦ primaryPart L p ≠ ⊤) = {p₂}) := by
  let S : Finset ℕ := (Nat.card G).primeFactors.filter (fun p ↦ primaryPart L p ≠ ⊤)
  change S = {p₁, p₂} ∨ S = {p₁} ∨ S = {p₂}
  have hsub : S ⊆ ({p₁, p₂} : Finset ℕ) := fun p hp ↦ by
    rcases hprimes p (Finset.mem_filter.mp hp).1 with rfl | rfl <;> simp
  have hne : S.Nonempty := by
    obtain ⟨p₀, hp₀_prime, hcc₀⟩ := ((isCocyclic_iff_forall_primaryPart L).mp hL).2
    refine ⟨p₀, Finset.mem_filter.mpr ⟨?_, hcc₀.ne_top⟩⟩
    by_contra hnot
    exact hcc₀.ne_top (primaryPart_eq_top_of_notMem L hp₀_prime hnot)
  have hmem_or : ∀ {x : ℕ}, x ∈ S → x = p₁ ∨ x = p₂ := fun hx ↦
    Finset.mem_insert.mp (hsub hx) |> Or.imp id Finset.mem_singleton.mp
  by_cases h1 : p₁ ∈ S <;> by_cases h2 : p₂ ∈ S
  · left
    exact Finset.Subset.antisymm hsub fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp2
      · exact h1
      · rw [Finset.mem_singleton.mp hp2]; exact h2
  · right; left
    exact Finset.Subset.antisymm
      (fun p hp ↦ Finset.mem_singleton.mpr <| (hmem_or hp).resolve_right fun h ↦ h2 (h ▸ hp))
      (Finset.singleton_subset_iff.mpr h1)
  · right; right
    exact Finset.Subset.antisymm
      (fun p hp ↦ Finset.mem_singleton.mpr <| (hmem_or hp).resolve_left fun h ↦ h1 (h ▸ hp))
      (Finset.singleton_subset_iff.mpr h2)
  · exfalso
    obtain ⟨p, hp⟩ := hne
    rcases hmem_or hp with rfl | rfl
    · exact h1 hp
    · exact h2 hp

private lemma idealDim_of_filter_singleton {F G : Type*} [Field F] [CommGroup G] [Fintype G]
    {L : Subgroup G} (hL : IsCocyclic L) (hG : (Nat.card G : F) ≠ 0)
    {p : ℕ} (hp : p.Prime) [DecidablePred (fun q ↦ primaryPart L q ≠ ⊤)]
    (hS : (Nat.card G).primeFactors.filter (fun q ↦ primaryPart L q ≠ ⊤) = {p}) :
    ∃ e : ℕ, 1 ≤ e ∧ L.index = p ^ e ∧
      idealDim F (cocyclicIdeal F G L) = p ^ (e - 1) * (p - 1) := by
  have hpf : L.index.primeFactors = {p} :=
    (primeFactors_index_eq_filter_primaryPart L).trans hS
  have hp_mem : p ∈ L.index.primeFactors := hpf ▸ Finset.mem_singleton_self p
  set e : ℕ := L.index.factorization p
  have he : 1 ≤ e :=
    hp.factorization_pos_of_dvd L.index_pos.ne' (Nat.dvd_of_mem_primeFactors hp_mem)
  have hidx : L.index = p ^ e := by
    have hprod := Nat.prod_factorization_pow_eq_self L.index_pos.ne'
    rw [← Nat.support_factorization] at hpf
    rw [Finsupp.prod, hpf, Finset.prod_singleton] at hprod
    exact hprod.symm
  refine ⟨e, he, hidx, ?_⟩
  rw [idealDim_cocyclicIdeal F G L (Or.inl hL) hG, hidx, Nat.totient_prime_pow hp he]

private lemma idealDim_of_filter_pair {F G : Type*} [Field F] [CommGroup G] [Fintype G]
    {L : Subgroup G} (hL : IsCocyclic L) (hG : (Nat.card G : F) ≠ 0)
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hlt : p₁ < p₂)
    [DecidablePred (fun q ↦ primaryPart L q ≠ ⊤)]
    (hS : (Nat.card G).primeFactors.filter (fun q ↦ primaryPart L q ≠ ⊤) = {p₁, p₂}) :
    ∃ e₁ e₂ : ℕ, 1 ≤ e₁ ∧ 1 ≤ e₂ ∧ L.index = p₁ ^ e₁ * p₂ ^ e₂ ∧
      idealDim F (cocyclicIdeal F G L) =
        p₁ ^ (e₁ - 1) * (p₁ - 1) * (p₂ ^ (e₂ - 1) * (p₂ - 1)) := by
  have hpf : L.index.primeFactors = {p₁, p₂} :=
    (primeFactors_index_eq_filter_primaryPart L).trans hS
  have hp₁_mem : p₁ ∈ L.index.primeFactors := hpf ▸ Finset.mem_insert_self p₁ {p₂}
  have hp₂_mem : p₂ ∈ L.index.primeFactors :=
    hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
  set e₁ : ℕ := L.index.factorization p₁
  set e₂ : ℕ := L.index.factorization p₂
  have he₁ : 1 ≤ e₁ :=
    hp₁.factorization_pos_of_dvd L.index_pos.ne' (Nat.dvd_of_mem_primeFactors hp₁_mem)
  have he₂ : 1 ≤ e₂ :=
    hp₂.factorization_pos_of_dvd L.index_pos.ne' (Nat.dvd_of_mem_primeFactors hp₂_mem)
  have hidx : L.index = p₁ ^ e₁ * p₂ ^ e₂ := by
    have hprod := Nat.prod_factorization_pow_eq_self L.index_pos.ne'
    rw [← Nat.support_factorization] at hpf
    rw [Finsupp.prod, hpf, Finset.prod_pair hlt.ne] at hprod
    exact hprod.symm
  refine ⟨e₁, e₂, he₁, he₂, hidx, ?_⟩
  have hcop : Nat.Coprime (p₁ ^ e₁) (p₂ ^ e₂) :=
    ((Nat.coprime_primes hp₁ hp₂).mpr hlt.ne).pow _ _
  rw [idealDim_cocyclicIdeal F G L (Or.inl hL) hG, hidx, Nat.totient_mul hcop,
    Nat.totient_prime_pow hp₁ he₁, Nat.totient_prime_pow hp₂ he₂]

private lemma false_of_case3 {pa pb e₁ e₂ ke : ℕ} (hpb : pb.Prime)
    (hodda : Odd pa) (hoddb : Odd pb)
    (heq : pa ^ (e₁ - 1) * (pa - 1) * (pb ^ (e₂ - 1) * (pb - 1)) = pb ^ (ke - 1) * (pb - 1)) :
    False := by
  have hpb1_pos : 0 < pb - 1 := Nat.sub_pos_of_lt hpb.one_lt
  have hcancel : pa ^ (e₁ - 1) * (pa - 1) * pb ^ (e₂ - 1) = pb ^ (ke - 1) := by
    refine Nat.mul_right_cancel hpb1_pos ?_
    calc pa ^ (e₁ - 1) * (pa - 1) * pb ^ (e₂ - 1) * (pb - 1)
        = pa ^ (e₁ - 1) * (pa - 1) * (pb ^ (e₂ - 1) * (pb - 1)) := by ring
      _ = pb ^ (ke - 1) * (pb - 1) := heq
  have heven_pa1 : Even (pa - 1) := by
    obtain ⟨m, rfl⟩ := hodda
    exact ⟨m, by omega⟩
  have heven_lhs : Even (pa ^ (e₁ - 1) * (pa - 1) * pb ^ (e₂ - 1)) :=
    (heven_pa1.mul_left _).mul_right _
  have hodd_rhs : Odd (pb ^ (ke - 1)) := hoddb.pow
  rw [hcancel] at heven_lhs
  exact (Nat.not_even_iff_odd.mpr hodd_rhs) heven_lhs

private lemma false_of_case4 {p₁ p₂ h₁ k₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hlt : p₁ < p₂) (hnot_mod : ¬ (p₂ ≡ 1 [MOD p₁])) (hh₁ : 1 ≤ h₁)
    (heq : p₁ ^ (h₁ - 1) * (p₁ - 1) = p₂ ^ (k₂ - 1) * (p₂ - 1)) : False := by
  by_cases hh1_gt : 1 < h₁
  · have hp₁_dvd_lhs : p₁ ∣ p₁ ^ (h₁ - 1) * (p₁ - 1) :=
      dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _
    rw [heq] at hp₁_dvd_lhs
    rcases hp₁.dvd_mul.mp hp₁_dvd_lhs with hpow | hsub
    · have hp₁_dvd_p₂ : p₁ ∣ p₂ := hp₁.dvd_of_dvd_pow hpow
      rcases (Nat.dvd_prime hp₂).mp hp₁_dvd_p₂ with h1 | h12
      · exact hp₁.ne_one h1
      · exact hlt.ne h12
    · exact hnot_mod ((Nat.modEq_iff_dvd' hp₂.one_lt.le).mpr hsub).symm
  · have hh1_eq : h₁ = 1 := by omega
    rw [hh1_eq, Nat.sub_self, pow_zero, one_mul] at heq
    have hpow_ge : 1 ≤ p₂ ^ (k₂ - 1) := pow_pos hp₂.pos _
    have hle : p₂ - 1 ≤ p₂ ^ (k₂ - 1) * (p₂ - 1) := Nat.le_mul_of_pos_left _ hpow_ge
    have hle2 : p₂ - 1 ≤ p₁ - 1 := heq ▸ hle
    have := hp₁.one_lt
    have := hp₂.one_lt
    omega

/-- **Proposition `equaldim`**: let $p_1 < p_2$ be odd primes with $p_2 \not\equiv 1 \pmod{p_1}$,
and let $G$ be a finite abelian group whose prime divisors lie in $\{p_1, p_2\}$ with $|G| \ne 0$
in $\mathbb{F}$. If $H, K \le G$ are cocyclic subgroups with
$\dim_{\mathbb{F}}(I_H) = \dim_{\mathbb{F}}(I_K)$, then $|H| = |K|$. -/
theorem natCard_eq_of_idealDim_cocyclicIdeal_eq (F G : Type*) [Field F] [CommGroup G] [Fintype G]
    {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hodd₁ : Odd p₁) (hodd₂ : Odd p₂)
    (hlt : p₁ < p₂) (hnot_mod : ¬ (p₂ ≡ 1 [MOD p₁]))
    (hprimes : ∀ p ∈ (Nat.card G).primeFactors, p = p₁ ∨ p = p₂)
    (hG : (Nat.card G : F) ≠ 0) {H K : Subgroup G} (hH : IsCocyclic H) (hK : IsCocyclic K)
    (hdim : idealDim F (cocyclicIdeal F G H) = idealDim F (cocyclicIdeal F G K)) :
    Nat.card H = Nat.card K := by
  classical
  have hG_ne : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hfac_ne₁ : (1 - (p₁ : ℚ)⁻¹) ≠ 0 :=
    sub_ne_zero.mpr (inv_ne_one.mpr (Nat.cast_ne_one.mpr hp₁.ne_one)).symm
  have hfac_ne₂ : (1 - (p₂ : ℚ)⁻¹) ≠ 0 :=
    sub_ne_zero.mpr (inv_ne_one.mpr (Nat.cast_ne_one.mpr hp₂.ne_one)).symm
  rcases filter_primaryPart_of_two_primes hprimes hH with hHS | hHS | hHS <;>
    rcases filter_primaryPart_of_two_primes hprimes hK with hKS | hKS | hKS
  · -- Case 1: H = H_p₁ × H_p₂ and K = K_p₁ × K_p₂
    have hrat := congrArg (Nat.cast : ℕ → ℚ) hdim
    rw [idealDim_cocyclicIdeal_eq_rat_prod F G H hH hG,
      idealDim_cocyclicIdeal_eq_rat_prod F G K hK hG, hHS, hKS] at hrat
    have hprod_ne : (∏ p ∈ ({p₁, p₂} : Finset ℕ), (1 - (p : ℚ)⁻¹)) ≠ 0 := by
      rw [Finset.prod_pair hlt.ne]
      exact mul_ne_zero hfac_ne₁ hfac_ne₂
    have hidx_rat := mul_right_cancel₀ hprod_ne hrat
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hG_ne, inv_inj] at hidx_rat
    exact Nat.cast_injective hidx_rat
  · -- Case 3 (H has {p₁, p₂}, K has {p₁})
    obtain ⟨h₁, _, _, _, _, hdimH⟩ := idealDim_of_filter_pair hH hG hp₁ hp₂ hlt hHS
    obtain ⟨_, _, _, hdimK⟩ := idealDim_of_filter_singleton hK hG hp₁ hKS
    rw [hdimH, hdimK, mul_comm (p₁ ^ (h₁ - 1) * (p₁ - 1))] at hdim
    exact False.elim (false_of_case3 hp₁ hodd₂ hodd₁ hdim)
  · -- Case 3 (H has {p₁, p₂}, K has {p₂})
    obtain ⟨_, _, _, _, _, hdimH⟩ := idealDim_of_filter_pair hH hG hp₁ hp₂ hlt hHS
    obtain ⟨_, _, _, hdimK⟩ := idealDim_of_filter_singleton hK hG hp₂ hKS
    rw [hdimH, hdimK] at hdim
    exact False.elim (false_of_case3 hp₂ hodd₁ hodd₂ hdim)
  · -- Case 3 (H has {p₁}, K has {p₁, p₂})
    obtain ⟨_, _, _, hdimH⟩ := idealDim_of_filter_singleton hH hG hp₁ hHS
    obtain ⟨k₁, _, _, _, _, hdimK⟩ := idealDim_of_filter_pair hK hG hp₁ hp₂ hlt hKS
    rw [hdimH, hdimK, mul_comm (p₁ ^ (k₁ - 1) * (p₁ - 1))] at hdim
    exact False.elim (false_of_case3 hp₁ hodd₂ hodd₁ hdim.symm)
  · -- Case 2a (H has {p₁}, K has {p₁})
    have hrat := congrArg (Nat.cast : ℕ → ℚ) hdim
    rw [idealDim_cocyclicIdeal_eq_rat_prod F G H hH hG,
      idealDim_cocyclicIdeal_eq_rat_prod F G K hK hG, hHS, hKS,
      Finset.prod_singleton] at hrat
    have hidx_rat := mul_right_cancel₀ hfac_ne₁ hrat
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hG_ne, inv_inj] at hidx_rat
    exact Nat.cast_injective hidx_rat
  · -- Case 4a (H has {p₁}, K has {p₂})
    obtain ⟨_, hh₁, _, hdimH⟩ := idealDim_of_filter_singleton hH hG hp₁ hHS
    obtain ⟨_, _, _, hdimK⟩ := idealDim_of_filter_singleton hK hG hp₂ hKS
    rw [hdimH, hdimK] at hdim
    exact False.elim (false_of_case4 hp₁ hp₂ hlt hnot_mod hh₁ hdim)
  · -- Case 3 (H has {p₂}, K has {p₁, p₂})
    obtain ⟨_, _, _, hdimH⟩ := idealDim_of_filter_singleton hH hG hp₂ hHS
    obtain ⟨_, _, _, _, _, hdimK⟩ := idealDim_of_filter_pair hK hG hp₁ hp₂ hlt hKS
    rw [hdimH, hdimK] at hdim
    exact False.elim (false_of_case3 hp₂ hodd₁ hodd₂ hdim.symm)
  · -- Case 4b (symmetric: H has {p₂}, K has {p₁})
    obtain ⟨_, _, _, hdimH⟩ := idealDim_of_filter_singleton hH hG hp₂ hHS
    obtain ⟨_, hk₁, _, hdimK⟩ := idealDim_of_filter_singleton hK hG hp₁ hKS
    rw [hdimH, hdimK] at hdim
    exact False.elim (false_of_case4 hp₁ hp₂ hlt hnot_mod hk₁ hdim.symm)
  · -- Case 2b (H has {p₂}, K has {p₂})
    have hrat := congrArg (Nat.cast : ℕ → ℚ) hdim
    rw [idealDim_cocyclicIdeal_eq_rat_prod F G H hH hG,
      idealDim_cocyclicIdeal_eq_rat_prod F G K hK hG, hHS, hKS,
      Finset.prod_singleton] at hrat
    have hidx_rat := mul_right_cancel₀ hfac_ne₂ hrat
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hG_ne, inv_inj] at hidx_rat
    exact Nat.cast_injective hidx_rat

/-- **Proposition (Section 4, lines 598–604)**: if $p_1 < p_2$ are odd primes with
$p_2 \not\equiv 1 \pmod{p_1}$, $G$ is a finite abelian group whose prime divisors lie in
$\{p_1, p_2\}$ with $|G| \ne 0$ in $\mathbb{F}$, and every Sylow subgroup of $G$ is homocyclic,
then Condition C holds for $\mathcal{I}_{\mathbb{F}G}$. -/
theorem conditionC_cocyclicIdealSet_of_two_odd_primes (F G : Type*) [Field F] [CommGroup G]
    [Fintype G] {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hodd₁ : Odd p₁) (hodd₂ : Odd p₂)
    (hlt : p₁ < p₂) (hnot_mod : ¬ (p₂ ≡ 1 [MOD p₁]))
    (hprimes : ∀ p ∈ (Nat.card G).primeFactors, p = p₁ ∨ p = p₂)
    (hG : (Nat.card G : F) ≠ 0)
    (hhom : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → IsHomocyclic (default : Sylow p G)) :
    ConditionC (cocyclicIdealSet F G) := by
  rw [conditionC_iff]
  rintro I₁ hI₁ I₂ hI₂
  rw [mem_cocyclicIdealSet_iff] at hI₁ hI₂
  rcases hI₁ with ⟨H, hH, rfl⟩
  rcases hI₂ with ⟨K, hK, rfl⟩
  refine ⟨fun h ↦ h.idealDim_eq, fun hdim ↦ ?_⟩
  have hoddG : Odd (Nat.card G) := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro h2
    have h2_mem : 2 ∈ (Nat.card G).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, Nat.card_pos.ne'⟩
    rcases hprimes 2 h2_mem with h21 | h22
    · exact (Nat.not_even_iff_odd.mpr hodd₁) (h21 ▸ even_two)
    · exact (Nat.not_even_iff_odd.mpr hodd₂) (h22 ▸ even_two)
  have heven_dim : ∀ {L : Subgroup G}, IsCocyclic L →
      Even (idealDim F (cocyclicIdeal F G L)) := fun {L} hL ↦ by
    rw [idealDim_cocyclicIdeal F G L (Or.inl hL) hG]
    have hne1 : L.index ≠ 1 := fun h1 ↦ hL.ne_top (Subgroup.index_eq_one.mp h1)
    have hodd_idx : Odd L.index := hoddG.of_dvd_nat (Subgroup.index_dvd_card L)
    have hne2 : L.index ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd_idx) (h2 ▸ even_two)
    have hpos : 0 < L.index := L.index_pos
    exact Nat.totient_even (by omega)
  have hdim_top : idealDim F (cocyclicIdeal F G ⊤) = 1 := by
    rw [idealDim_cocyclicIdeal F G ⊤ (Or.inr rfl) hG, Subgroup.index_top, Nat.totient_one]
  rcases hH with hHc | rfl <;> rcases hK with hKc | rfl
  · have hcard : Nat.card H = Nat.card K :=
      natCard_eq_of_idealDim_cocyclicIdeal_eq F G hp₁ hp₂ hodd₁ hodd₂ hlt hnot_mod hprimes hG
        hHc hKc hdim
    have hiso : Nonempty (H ≃* K) :=
      (nonempty_mulEquiv_iff_card_eq_of_isHomocyclic hhom hHc hKc).mpr hcard
    have hGiso : IsGIsomorphic H K := (isGIsomorphic_iff_nonempty_mulEquiv hHc hKc).mpr hiso
    exact (isGEquivalent_cocyclicIdeal_iff F G (Or.inl hHc) (Or.inl hKc) hG).mpr hGiso
  · exfalso
    rw [hdim_top] at hdim
    have h1 := hdim ▸ heven_dim hHc
    exact (Nat.not_even_iff_odd.mpr odd_one) h1
  · exfalso
    rw [hdim_top] at hdim
    have h1 := hdim.symm ▸ heven_dim hKc
    exact (Nat.not_even_iff_odd.mpr odd_one) h1
  · exact IsGEquivalent.refl _

/-- **Theorem `dimC`** (generalized beyond odd $|G|$): for any finite abelian group $G$ and finite
field $\mathbb{F}_q$ with $(q, |G|) = 1$, if Condition C holds for $\mathcal{I}_{\mathbb{F}_q G}$,
then every Sylow $p$-subgroup of $G$ is homocyclic (`main.tex`, lines 608–622 states $|G|$ odd,
though the proof does not use oddness). -/
theorem isHomocyclic_sylow_of_conditionC_cocyclicIdealSet (F G : Type*) [Field F] [Fintype F]
    [CommGroup G] [Fintype G] (hcop : (Fintype.card F).Coprime (Nat.card G))
    (hC : ConditionC (cocyclicIdealSet F G)) :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card G → IsHomocyclic (default : Sylow p G) := by
  have hG : (Nat.card G : F) ≠ 0 := by
    set pF : ℕ := ringChar F
    have _ : CharP F pF := ringChar.charP F
    obtain ⟨d, hpF, hd⟩ := FiniteField.card F pF
    intro h0
    have hdvdG : pF ∣ Nat.card G := (ringChar.spec F (Nat.card G)).mp h0
    have hdvdF : pF ∣ Fintype.card F := hd ▸ dvd_pow_self pF d.pos.ne'
    exact hpF.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdF hdvdG))
  by_contra hnot
  push Not at hnot
  obtain ⟨H, K, hH, hK, hnot_iso, hcard⟩ :=
    exists_not_mulEquiv_cocyclic_of_not_isHomocyclic hnot
  have hnot_Giso : ¬ IsGIsomorphic H K := fun h ↦
    hnot_iso ((isGIsomorphic_iff_nonempty_mulEquiv hH hK).mp h)
  have hnot_eqv : ¬ IsGEquivalent (cocyclicIdeal F G H) (cocyclicIdeal F G K) := fun h ↦
    hnot_Giso ((isGEquivalent_cocyclicIdeal_iff F G (Or.inl hH) (Or.inl hK) hG).mp h)
  have hH_mem : cocyclicIdeal F G H ∈ cocyclicIdealSet F G :=
    (mem_cocyclicIdealSet_iff F G _).mpr ⟨H, Or.inl hH, rfl⟩
  have hK_mem : cocyclicIdeal F G K ∈ cocyclicIdealSet F G :=
    (mem_cocyclicIdealSet_iff F G _).mpr ⟨K, Or.inl hK, rfl⟩
  have hne_dim : idealDim F (cocyclicIdeal F G H) ≠ idealDim F (cocyclicIdeal F G K) := fun h ↦
    hnot_eqv ((conditionC_iff.mp hC _ hH_mem _ hK_mem).mpr h)
  exact hne_dim (idealDim_cocyclicIdeal_eq_of_card_eq F G hH hK hG hcard)

end EqualDimAndConditionC

end Papers.arxiv_2201_06366
