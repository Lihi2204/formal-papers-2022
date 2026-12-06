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

public import Papers.arxiv_2203_12704.AbelianComplements
public import Papers.arxiv_2203_12704.NonabelianComplements
public import Papers.arxiv_2203_12704.QuotientReductionHelpers

import PaperLib.GroupTheory.Finite.Hall.PiGroup
import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder

/-!
# Main Theorems (Sections 1 and 5)

This module formalizes the main theorems of Elsharif and Lewis (`arXiv:2203.12704` v1):

* **Theorem 5.1** (`\label{thm5.1}`): `hasNormalPComplement_of_acdSubfieldPPrime_lt` — if $G$ is a
  finite group of odd order, $p$ is an odd prime, $k \le \mathbb{C}$ contains a primitive $p$-th
  root of unity, and one of the seven subfield-average character degree bounds holds (with clause
  (7) repaired to also exclude $121$st roots of unity in $k$), then $G$ has a normal $p$-complement.
* **Erratum witness for un-repaired Theorem 5.1(7)**: `erratum_thm5_1_7_counterexample_Q363` —
  with $k = \mathbb{Q}(\zeta_{363})$ and $G = \mathbb{F}_{3^5} \rtimes C_{121}$, $k$ contains a
  primitive cube root of unity and no primitive $13$th root of unity,
  $\mathrm{acd}_{k,3'}(G) = 121 / 41 < 182 / 61$, yet $G$ has no normal $3$-complement.
* **Theorem 1.1** (`\label{thm1.1}`): `hasNormalPComplement_of_acd_lt` — specialization to
  $k = \mathbb{C}$ and $k = \mathbb{Q}_p$.

See `Papers/arxiv_2203_12704/Section5Examples.lean` for Section 5 Examples 1–3.
-/

public section

namespace Papers.arxiv_2203_12704

open scoped commutatorElement Pointwise IsMulCommutative

/-! ### Main Theorem (Theorem 5.1) -/

section Theorem51

/-- **Theorem 5.1** of Elsharif and Lewis (`arXiv:2203.12704` v1, with clause (7) repaired to
also exclude $121$st roots of unity in $k$):
Let $G$ be a finite group of odd order, $p$ an odd prime, and $k \le \mathbb{C}$ a subfield
containing a primitive $p$-th root of unity. Assume one of the following holds:
1. $k$ contains a primitive $3$rd root of unity, $p \equiv 1 \pmod{3}$, and
   $\mathrm{acd}_k(G) < 3(p+2)/(p+8)$;
2. $k$ contains a primitive $3$rd root of unity, $k$ does not contain a primitive $((p-1)/2)$th
   root of unity or $(p-1)/2$ is even, $p \equiv 2 \pmod{3}$, and
   $\mathrm{acd}_k(G) < 3(p^2+2)/(p^2+8)$;
3. $k$ contains a primitive $((p-1)/2)$th root of unity, $(p-1)/2$ is odd, $p \equiv 2 \pmod{3}$,
   and $\mathrm{acd}_k(G) < 3(p-1)/(p+3)$;
4. $k$ does not contain a primitive $3$rd root of unity, $p \equiv 1 \pmod{3}$, and
   $\mathrm{acd}_k(G) < 3p/(p+2)$;
5. $k$ does not contain a primitive $3$rd root of unity, $k$ does not contain a primitive
   $((p-1)/2)$th root of unity or $(p-1)/2$ is even, $p \equiv 2 \pmod{3}$, and
   $\mathrm{acd}_k(G) < 3p^2/(p^2+2)$;
6. $p = 3$, $k$ contains a primitive $13$th root of unity, and $\mathrm{acd}_{k,3'}(G) < 13 / 5$;
7. $p = 3$, $k$ contains neither a primitive $13$th root of unity nor a primitive $121$st root of
   unity, and $\mathrm{acd}_{k,3'}(G) < 182 / 61$.

Then $G$ has a normal $p$-complement. -/
theorem hasNormalPComplement_of_acdSubfieldPPrime_lt {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {p : ℕ} (hp : p.Prime)
    (k : Subfield ℂ) (hk : ∃ ζ : ℂ, IsPrimitiveRoot ζ p ∧ ζ ∈ k)
    (hbound :
      ((∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧ p % 3 = 1 ∧
        acdSubfield k G < 3 * ((p : ℝ) + 2) / ((p : ℝ) + 8)) ∨
      ((∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧
        ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ ((p - 1) / 2) ∧ ζ ∈ k) ∨ Even ((p - 1) / 2)) ∧
        p % 3 = 2 ∧ acdSubfield k G < 3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8)) ∨
      ((∃ ζ : ℂ, IsPrimitiveRoot ζ ((p - 1) / 2) ∧ ζ ∈ k) ∧ Odd ((p - 1) / 2) ∧
        p % 3 = 2 ∧ acdSubfield k G < 3 * ((p : ℝ) - 1) / ((p : ℝ) + 3)) ∨
      ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧ p % 3 = 1 ∧
        acdSubfield k G < 3 * (p : ℝ) / ((p : ℝ) + 2)) ∨
      ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧
        ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ ((p - 1) / 2) ∧ ζ ∈ k) ∨ Even ((p - 1) / 2)) ∧
        p % 3 = 2 ∧ acdSubfield k G < 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2)) ∨
      (p = 3 ∧ (∃ ζ : ℂ, IsPrimitiveRoot ζ 13 ∧ ζ ∈ k) ∧
        acdSubfieldPPrime k 3 G < (13 : ℝ) / 5) ∨
      (p = 3 ∧ (¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 13 ∧ ζ ∈ k) ∧
        (¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 121 ∧ ζ ∈ k) ∧
        acdSubfieldPPrime k 3 G < (182 : ℝ) / 61)) :
    HasNormalPComplement p G := by
  have hk' := hk
  suffices hInd : ∀ (n : ℕ) (G : Type _) [Group G] [Finite G], Nat.card G = n →
      Odd (Nat.card G) →
      (((∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧ p % 3 = 1 ∧
          acdSubfield k G < 3 * ((p : ℝ) + 2) / ((p : ℝ) + 8)) ∨
        ((∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧
          ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ ((p - 1) / 2) ∧ ζ ∈ k) ∨ Even ((p - 1) / 2)) ∧
          p % 3 = 2 ∧ acdSubfield k G < 3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8)) ∨
        ((∃ ζ : ℂ, IsPrimitiveRoot ζ ((p - 1) / 2) ∧ ζ ∈ k) ∧ Odd ((p - 1) / 2) ∧
          p % 3 = 2 ∧ acdSubfield k G < 3 * ((p : ℝ) - 1) / ((p : ℝ) + 3)) ∨
        ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧ p % 3 = 1 ∧
          acdSubfield k G < 3 * (p : ℝ) / ((p : ℝ) + 2)) ∨
        ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧
          ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ ((p - 1) / 2) ∧ ζ ∈ k) ∨ Even ((p - 1) / 2)) ∧
          p % 3 = 2 ∧ acdSubfield k G < 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2)) ∨
        (p = 3 ∧ (∃ ζ : ℂ, IsPrimitiveRoot ζ 13 ∧ ζ ∈ k) ∧
          acdSubfieldPPrime k 3 G < (13 : ℝ) / 5) ∨
        (p = 3 ∧ (¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 13 ∧ ζ ∈ k) ∧
          (¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 121 ∧ ζ ∈ k) ∧
          acdSubfieldPPrime k 3 G < (182 : ℝ) / 61)) →
      HasNormalPComplement p G from hInd (Nat.card G) G rfl hodd hbound
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hn hodd hbound
    by_cases hp_dvd : p ∣ Nat.card G
    · have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        obtain ⟨m, hm⟩ := hp_odd
        omega
      have hacd_lt3 : acdSubfieldPPrime k p G < 3 := by
        rcases hbound with ⟨_, _, h1⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h3⟩ | ⟨_, _, h4⟩ |
            ⟨_, _, _, h5⟩ | ⟨rfl, _, h6⟩ | ⟨rfl, _, _, h7⟩
        · have hlt : acdSubfield k G < 3 := by
            have : 3 * ((p : ℝ) + 2) / ((p : ℝ) + 8) < 3 := by
              rw [div_lt_iff₀ (by linarith)]
              linarith
            linarith
          exact lt_of_le_of_lt (acdSubfieldPPrime_le_acdSubfield_of_le_three k hp hp3
            (le_of_lt hlt)) hlt
        · have hlt : acdSubfield k G < 3 := by
            have : 3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8) < 3 := by
              rw [div_lt_iff₀ (by positivity)]
              linarith
            linarith
          exact lt_of_le_of_lt (acdSubfieldPPrime_le_acdSubfield_of_le_three k hp hp3
            (le_of_lt hlt)) hlt
        · have hlt : acdSubfield k G < 3 := by
            have : 3 * ((p : ℝ) - 1) / ((p : ℝ) + 3) < 3 := by
              rw [div_lt_iff₀ (by linarith)]
              linarith
            linarith
          exact lt_of_le_of_lt (acdSubfieldPPrime_le_acdSubfield_of_le_three k hp hp3
            (le_of_lt hlt)) hlt
        · have hlt : acdSubfield k G < 3 := by
            have : 3 * (p : ℝ) / ((p : ℝ) + 2) < 3 := by
              rw [div_lt_iff₀ (by linarith)]
              linarith
            linarith
          exact lt_of_le_of_lt (acdSubfieldPPrime_le_acdSubfield_of_le_three k hp hp3
            (le_of_lt hlt)) hlt
        · have hlt : acdSubfield k G < 3 := by
            have : 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2) < 3 := by
              rw [div_lt_iff₀ (by positivity)]
              linarith
            linarith
          exact lt_of_le_of_lt (acdSubfieldPPrime_le_acdSubfield_of_le_three k hp hp3
            (le_of_lt hlt)) hlt
        · linarith
        · linarith
      have hquot_bound : ∀ (M : Subgroup G) [M.Normal], M ≠ ⊥ →
          (∀ L : Subgroup G, L.Normal → L ≤ M → L = ⊥ ∨ L = M) →
          (M ≤ commutator G ∨ Disjoint M (commutator G)) →
          (((∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧ p % 3 = 1 ∧
              acdSubfield k (G ⧸ M) < 3 * ((p : ℝ) + 2) / ((p : ℝ) + 8)) ∨
            ((∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧
              ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ ((p - 1) / 2) ∧ ζ ∈ k) ∨ Even ((p - 1) / 2)) ∧
              p % 3 = 2 ∧ acdSubfield k (G ⧸ M) < 3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8)) ∨
            ((∃ ζ : ℂ, IsPrimitiveRoot ζ ((p - 1) / 2) ∧ ζ ∈ k) ∧ Odd ((p - 1) / 2) ∧
              p % 3 = 2 ∧ acdSubfield k (G ⧸ M) < 3 * ((p : ℝ) - 1) / ((p : ℝ) + 3)) ∨
            ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧ p % 3 = 1 ∧
              acdSubfield k (G ⧸ M) < 3 * (p : ℝ) / ((p : ℝ) + 2)) ∨
            ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧
              ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ ((p - 1) / 2) ∧ ζ ∈ k) ∨ Even ((p - 1) / 2)) ∧
              p % 3 = 2 ∧ acdSubfield k (G ⧸ M) < 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2)) ∨
            (p = 3 ∧ (∃ ζ : ℂ, IsPrimitiveRoot ζ 13 ∧ ζ ∈ k) ∧
              acdSubfieldPPrime k 3 (G ⧸ M) < (13 : ℝ) / 5) ∨
            (p = 3 ∧ (¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 13 ∧ ζ ∈ k) ∧
              (¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 121 ∧ ζ ∈ k) ∧
              acdSubfieldPPrime k 3 (G ⧸ M) < (182 : ℝ) / 61)) := by
        intro M _ hM_ne hM_min hM_pos
        have hacd_sub_le : acdSubfield k G ≤ 3 → acdSubfield k (G ⧸ M) ≤ acdSubfield k G := by
          intro havg
          rcases hM_pos with hle | hdisj
          · exact acdSubfield_quotient_le_of_le_commutator hodd k M hle havg
          · exact acdSubfield_quotient_le_of_isAtom_disjoint_commutator hodd k M
              hM_ne hM_min hdisj havg
        have hacd_pp_le : acdSubfieldPPrime k p (G ⧸ M) ≤ acdSubfieldPPrime k p G := by
          rcases hM_pos with hle | hdisj
          · exact acdSubfieldPPrime_quotient_le_of_le_commutator hodd k hp M hle
              (le_of_lt hacd_lt3)
          · exact acdSubfieldPPrime_quotient_le_of_isAtom_disjoint_commutator hodd k hp M
              hM_ne hM_min (disjoint_iff.mp hdisj.symm) (le_of_lt hacd_lt3)
        rcases hbound with ⟨a, b, h1⟩ | ⟨a, b, c, h2⟩ | ⟨a, b, c, h3⟩ | ⟨a, b, h4⟩ |
            ⟨a, b, c, h5⟩ | ⟨rfl, b, h6⟩ | ⟨rfl, b, c, h7⟩
        · exact Or.inl ⟨a, b, lt_of_le_of_lt (hacd_sub_le (by
            have : 3 * ((p : ℝ) + 2) / ((p : ℝ) + 8) < 3 := by
              rw [div_lt_iff₀ (by linarith)]
              linarith
            linarith)) h1⟩
        · exact Or.inr (Or.inl ⟨a, b, c, lt_of_le_of_lt (hacd_sub_le (by
            have : 3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8) < 3 := by
              rw [div_lt_iff₀ (by positivity)]
              linarith
            linarith)) h2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, lt_of_le_of_lt (hacd_sub_le (by
            have : 3 * ((p : ℝ) - 1) / ((p : ℝ) + 3) < 3 := by
              rw [div_lt_iff₀ (by linarith)]
              linarith
            linarith)) h3⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, lt_of_le_of_lt (hacd_sub_le (by
            have : 3 * (p : ℝ) / ((p : ℝ) + 2) < 3 := by
              rw [div_lt_iff₀ (by linarith)]
              linarith
            linarith)) h4⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, lt_of_le_of_lt (hacd_sub_le (by
            have : 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2) < 3 := by
              rw [div_lt_iff₀ (by positivity)]
              linarith
            linarith)) h5⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, b, lt_of_le_of_lt hacd_pp_le h6⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨rfl, b, c, lt_of_le_of_lt hacd_pp_le h7⟩)))))
      by_cases hG_comm : IsMulCommutative G
      · exact hasNormalPComplement_of_isMulCommutative
      · have hG_solv : Group.IsSolvable G := Group.isSolvable_of_odd_natCard hodd
        have hcomm_ne : commutator G ≠ ⊥ := by
          intro hbot
          refine hG_comm ⟨⟨fun a b ↦ ?_⟩⟩
          have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator G :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
          rw [hbot, Subgroup.mem_bot] at hmem
          calc
            a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
            _ = 1 * (b * a) := by rw [hmem]
            _ = b * a := one_mul _
        obtain ⟨N, hN_norm, hN_ne, hN_le_comm, hN_min⟩ :=
          exists_minimal_normal_le (commutator G) hcomm_ne
        have hquot_lt : Nat.card (G ⧸ N) < n := by
          rw [← hn]
          have hmul := Subgroup.card_mul_index N
          rw [N.index_eq_card] at hmul
          have hN_gt1 : 1 < Nat.card N := by
            obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN_ne
            have : Nontrivial N := ⟨⟨x, 1, hx1⟩⟩
            exact Finite.one_lt_card
          nlinarith [Nat.card_pos (α := G ⧸ N)]
        have hodd_quot : Odd (Nat.card (G ⧸ N)) :=
          hodd.of_dvd_nat (N.index_eq_card ▸ Subgroup.index_dvd_card N)
        have hquot_npc : HasNormalPComplement p (G ⧸ N) :=
          ih (Nat.card (G ⧸ N)) hquot_lt (G ⧸ N) rfl hodd_quot
            (hquot_bound N hN_ne
              (fun L hL hle ↦ by
                rcases lt_or_eq_of_le hle with hlt | heq
                · exact Or.inl (hN_min L hL hlt)
                · exact Or.inr heq)
              (Or.inl hN_le_comm))
        obtain ⟨q, hq_prime, hN_elem⟩ :=
          isElemAbelianPGroup_of_minimal_normal_of_solvable N hN_ne hN_min
        obtain ⟨a, ha_pos, hN_card⟩ := card_eq_prime_pow_of_isElemAbelianPGroup hq_prime N hN_elem
        by_cases hqp : q = p
        · subst hqp
          have hN_elem_p : IsElemAbelianPGroup q N := hN_elem
          obtain ⟨Kbar, hKbar_norm, hKbar_hall⟩ := hquot_npc
          let K : Subgroup G := Kbar.comap (QuotientGroup.mk' N)
          have hN_le_K : N ≤ K := by
            intro x hx
            change QuotientGroup.mk x ∈ Kbar
            rw [(QuotientGroup.eq_one_iff x).mpr hx]
            exact Kbar.one_mem
          have _ : Group.IsSolvable K := inferInstance
          obtain ⟨K₁', hK₁'_hall⟩ :=
            Group.IsSolvable.exists_isHallPiSubgroup (G := K) {r : ℕ | r ≠ q}
          let K₁ : Subgroup G := K₁'.map K.subtype
          have hK₁_le_K : K₁ ≤ K := by
            rintro _ ⟨x, -, rfl⟩
            exact x.2
          have hK₁_card : Nat.card K₁ = Nat.card K₁' :=
            (Nat.card_congr (Equiv.ofBijective
              (fun x : K₁' ↦ (⟨(x.1 : G), Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ : K₁))
              ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun y : K₁ ↦ (y.1 : G)) hab)),
               by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩)).symm
          have hK_card : Nat.card K = Nat.card N * Nat.card Kbar := by
            have hmul := Subgroup.card_mul_index (N.subgroupOf K)
            have hsub_card : Nat.card (N.subgroupOf K) = Nat.card N := by
              refine Nat.card_congr
                { toFun := fun x ↦ ⟨x.1.1, x.2⟩
                  invFun := fun x ↦ ⟨⟨x.1, hN_le_K x.2⟩, x.2⟩
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
            have hquot_equiv : K ⧸ N.subgroupOf K ≃* Kbar := by
              let φ : K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
              have hker : MonoidHom.ker φ = N.subgroupOf K := by
                ext x
                simp [φ, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff]
              have hrange : φ.range = Kbar := by
                ext y
                simp only [MonoidHom.mem_range, φ, MonoidHom.comp_apply, Subgroup.coe_subtype,
                  QuotientGroup.mk'_apply]
                refine ⟨?_, fun hy ↦ ?_⟩
                · rintro ⟨x, rfl⟩
                  exact x.2
                · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
                  exact ⟨⟨g, hy⟩, rfl⟩
              exact (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
                ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))
            rw [Subgroup.index_eq_card, hsub_card, Nat.card_congr hquot_equiv.toEquiv] at hmul
            exact hmul.symm
          have hK_index : K.index = Kbar.index :=
            Subgroup.index_comap_of_surjective Kbar (QuotientGroup.mk'_surjective N)
          have hKbar_hall' := (Subgroup.isHallPiSubgroup_iff_of_finite).mp hKbar_hall
          have hK₁'_hall' := (Subgroup.isHallPiSubgroup_iff_of_finite).mp hK₁'_hall
          have hK₁_card_eq_Kbar : Nat.card K₁ = Nat.card Kbar := by
            have hmul := Subgroup.card_mul_index K₁'
            rw [hK_card, hN_card] at hmul
            have hcop_idx_Kbar : Nat.Coprime K₁'.index (Nat.card Kbar) := by
              rw [Nat.coprime_iff_gcd_eq_one]
              by_contra hne1
              let r := (Nat.gcd K₁'.index (Nat.card Kbar)).minFac
              have hr : r.Prime := Nat.minFac_prime hne1
              have hr_dvd := Nat.minFac_dvd (Nat.gcd K₁'.index (Nat.card Kbar))
              have hr_idx : r ∣ K₁'.index := hr_dvd.trans (Nat.gcd_dvd_left _ _)
              have hr_Kbar : r ∣ Nat.card Kbar := hr_dvd.trans (Nat.gcd_dvd_right _ _)
              have hr_ne_q : r ≠ q :=
                (isPiGroup_iff_prime_dvd_card.mp hKbar_hall'.1) r hr hr_Kbar
              exact hK₁'_hall'.2 r hr hr_ne_q hr_idx
            have hcop_q_K₁' : Nat.Coprime (q ^ a) (Nat.card K₁') := by
              refine Nat.Coprime.pow_left a ?_
              rw [hq_prime.coprime_iff_not_dvd]
              intro hdvd
              exact (isPiGroup_iff_prime_dvd_card.mp hK₁'_hall'.1) q hq_prime hdvd rfl
            rw [hK₁_card]
            exact Nat.dvd_antisymm
              (hcop_q_K₁'.symm.dvd_of_dvd_mul_left ⟨K₁'.index, hmul.symm⟩)
              (hcop_idx_Kbar.symm.dvd_of_dvd_mul_right ⟨q ^ a, by rw [hmul, mul_comm]⟩)
          have hK₁_hall_G : K₁.IsHallPiSubgroup {r : ℕ | r ≠ q} := by
            rw [Subgroup.isHallPiSubgroup_iff_of_finite]
            refine ⟨?_, fun r hr hrπ hr_idx ↦ ?_⟩
            · rw [isPiGroup_iff_prime_dvd_card] at hKbar_hall' ⊢
              intro r hr hr_dvd
              rw [hK₁_card_eq_Kbar] at hr_dvd
              exact hKbar_hall'.1 r hr hr_dvd
            · have hmul_idx : K₁.index = K₁.relIndex K * K.index :=
                (Subgroup.relIndex_mul_index hK₁_le_K).symm
              rw [hmul_idx, hr.prime.dvd_mul] at hr_idx
              rcases hr_idx with hr_rel | hr_K
              · have hrel_eq : K₁.relIndex K = K₁'.index := by
                  have hmap := Subgroup.relIndex_map_map_of_injective K₁' (⊤ : Subgroup K)
                    K.subtype_injective
                  rw [Subgroup.map_top, Subgroup.range_subtype, Subgroup.relIndex_top_right]
                    at hmap
                  exact hmap
                rw [hrel_eq] at hr_rel
                exact hK₁'_hall'.2 r hr hrπ hr_rel
              · rw [hK_index] at hr_K
                exact hKbar_hall'.2 r hr hrπ hr_K
          have hdisj_NK₁ : Disjoint N K₁ := by
            rw [disjoint_iff, Subgroup.eq_bot_iff_forall]
            intro x hx
            obtain ⟨hxN, hxK₁⟩ := hx
            have hord_dvd1 : orderOf x ∣ Nat.card N := by
              rw [Subgroup.orderOf_coe ⟨x, hxN⟩]
              exact orderOf_dvd_natCard _
            have hord_dvd2 : orderOf x ∣ Nat.card K₁ := by
              rw [Subgroup.orderOf_coe ⟨x, hxK₁⟩]
              exact orderOf_dvd_natCard _
            have hcop : Nat.Coprime (Nat.card N) (Nat.card K₁) := by
              rw [hN_card, hK₁_card_eq_Kbar]
              refine Nat.Coprime.pow_left a ?_
              rw [hq_prime.coprime_iff_not_dvd]
              intro hdvd
              exact (isPiGroup_iff_prime_dvd_card.mp hKbar_hall'.1) q hq_prime hdvd rfl
            exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hord_dvd1 hord_dvd2)
          have hsup_NK₁ : N ⊔ K₁ = K := by
            refine Subgroup.eq_of_le_of_card_ge (sup_le hN_le_K hK₁_le_K) ?_
            have hinj : Function.Injective
                (fun x : N × K₁ ↦ (⟨(x.1 : G) * (x.2 : G),
                  Subgroup.mul_mem_sup x.1.2 x.2.2⟩ : ↥(N ⊔ K₁))) := by
              rintro ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ heq
              have hval : (n₁ : G) * (k₁ : G) = (n₂ : G) * (k₂ : G) := congrArg Subtype.val heq
              have hdiff : (n₂ : G)⁻¹ * (n₁ : G) = (k₂ : G) * (k₁ : G)⁻¹ := by
                calc
                  (n₂ : G)⁻¹ * (n₁ : G) =
                      (n₂ : G)⁻¹ * ((n₁ : G) * (k₁ : G)) * (k₁ : G)⁻¹ := by group
                  _ = (n₂ : G)⁻¹ * ((n₂ : G) * (k₂ : G)) * (k₁ : G)⁻¹ := by rw [hval]
                  _ = (k₂ : G) * (k₁ : G)⁻¹ := by group
              have hmem_inf : (n₂ : G)⁻¹ * (n₁ : G) ∈ N ⊓ K₁ :=
                ⟨N.mul_mem (N.inv_mem n₂.2) n₁.2,
                  hdiff ▸ K₁.mul_mem k₂.2 (K₁.inv_mem k₁.2)⟩
              rw [disjoint_iff.mp hdisj_NK₁, Subgroup.mem_bot] at hmem_inf
              have hn_eq : n₁ = n₂ := Subtype.ext (inv_mul_eq_one.mp hmem_inf).symm
              have hk_eq : k₁ = k₂ := by
                rw [hmem_inf] at hdiff
                exact Subtype.ext (mul_inv_eq_one.mp hdiff.symm).symm
              exact Prod.ext hn_eq hk_eq
            have hsurj : Function.Surjective
                (fun x : N × K₁ ↦ (⟨(x.1 : G) * (x.2 : G),
                  Subgroup.mul_mem_sup x.1.2 x.2.2⟩ : ↥(N ⊔ K₁))) := by
              rintro ⟨g, hg⟩
              rw [Subgroup.sup_eq_closure] at hg
              suffices h : ∃ p : N × K₁, (p.1 : G) * (p.2 : G) = g by
                rcases h with ⟨p, hp_eq⟩
                exact ⟨p, Subtype.ext hp_eq⟩
              refine Subgroup.closure_induction
                (fun z hz ↦ by
                  rcases hz with hzN | hzK₁
                  · exact ⟨(⟨z, hzN⟩, 1), by simp⟩
                  · exact ⟨(1, ⟨z, hzK₁⟩), by simp⟩)
                ⟨(1, 1), by simp⟩
                (fun u v _ _ ⟨⟨n₁, k₁⟩, hu⟩ ⟨⟨n₂, k₂⟩, hv⟩ ↦ by
                  refine ⟨(⟨(n₁ : G) * ((k₁ : G) * (n₂ : G) * (k₁ : G)⁻¹),
                    N.mul_mem n₁.2 (‹N.Normal›.conj_mem _ n₂.2 _)⟩, k₁ * k₂), ?_⟩
                  dsimp only
                  rw [← hu, ← hv, Subgroup.coe_mul]
                  group)
                (fun u _ ⟨⟨n₁, k₁⟩, hu⟩ ↦ by
                  refine ⟨(⟨(k₁ : G)⁻¹ * (n₁ : G)⁻¹ * ((k₁ : G)⁻¹)⁻¹,
                    ‹N.Normal›.conj_mem _ (N.inv_mem n₁.2) _⟩, k₁⁻¹), ?_⟩
                  dsimp only
                  rw [← hu, Subgroup.coe_inv]
                  group)
                hg
            have hle : Nat.card (N × K₁) = Nat.card ↥(N ⊔ K₁) :=
              Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩)
            rw [Nat.card_prod, hK₁_card_eq_Kbar, ← hK_card] at hle
            exact hle.le
          have _ : K.Normal := Subgroup.normal_comap (QuotientGroup.mk' N)
          let H : Subgroup G := Subgroup.normalizer K₁
          have hsup_NH : N ⊔ H = ⊤ := by
            rw [eq_top_iff]
            intro g _
            let K₁_g : Subgroup G := K₁.map (MulAut.conj g).toMonoidHom
            have hK₁_g_le : K₁_g ≤ K := by
              rintro _ ⟨y, hy, rfl⟩
              exact ‹K.Normal›.conj_mem y (hK₁_le_K hy) g
            let Q₁ : Subgroup K := K₁.subgroupOf K
            let Q₂ : Subgroup K := K₁_g.subgroupOf K
            have hQ₁_hall : Q₁.IsHallPiSubgroup {r : ℕ | r ≠ q} := by
              rw [Subgroup.isHallPiSubgroup_iff_of_finite]
              have hQ₁_card : Nat.card Q₁ = Nat.card K₁ :=
                Nat.card_congr
                  { toFun := fun x ↦ ⟨x.1.1, x.2⟩
                    invFun := fun x ↦ ⟨⟨x.1, hK₁_le_K x.2⟩, x.2⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
              refine ⟨?_, fun r hr hrπ hr_idx ↦ ?_⟩
              · rw [isPiGroup_iff_prime_dvd_card]
                intro r hr hr_dvd
                rw [hQ₁_card] at hr_dvd
                exact (isPiGroup_iff_prime_dvd_card.mp
                  (Subgroup.isHallPiSubgroup_iff_of_finite.mp hK₁_hall_G).1) r hr hr_dvd
              · have hmul := Subgroup.card_mul_index Q₁
                rw [hQ₁_card, hK_card, hN_card, hK₁_card_eq_Kbar] at hmul
                have hQ₁_idx : Q₁.index = q ^ a :=
                  Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (mul_comm _ _))
                rw [hQ₁_idx] at hr_idx
                exact hrπ ((Nat.prime_dvd_prime_iff_eq hr hq_prime).mp (hr.dvd_of_dvd_pow hr_idx))
            have hQ₂_hall : Q₂.IsHallPiSubgroup {r : ℕ | r ≠ q} := by
              rw [Subgroup.isHallPiSubgroup_iff_of_finite]
              have hQ₂_card : Nat.card Q₂ = Nat.card K₁ := by
                have h1 : Nat.card Q₂ = Nat.card K₁_g :=
                  Nat.card_congr
                    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
                      invFun := fun x ↦ ⟨⟨x.1, hK₁_g_le x.2⟩, x.2⟩
                      left_inv := fun _ ↦ rfl
                      right_inv := fun _ ↦ rfl }
                have h2 : Nat.card K₁_g = Nat.card K₁ :=
                  (Nat.card_congr (Equiv.ofBijective
                    (fun x : K₁ ↦ (⟨(MulAut.conj g) (x.1 : G),
                      Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩ : K₁_g))
                    ⟨fun a b hab ↦
                      Subtype.ext ((MulAut.conj g).injective (congrArg Subtype.val hab)),
                     by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩)).symm
                exact h1.trans h2
              refine ⟨?_, fun r hr hrπ hr_idx ↦ ?_⟩
              · rw [isPiGroup_iff_prime_dvd_card]
                intro r hr hr_dvd
                rw [hQ₂_card] at hr_dvd
                exact (isPiGroup_iff_prime_dvd_card.mp
                  (Subgroup.isHallPiSubgroup_iff_of_finite.mp hK₁_hall_G).1) r hr hr_dvd
              · have hmul := Subgroup.card_mul_index Q₂
                rw [hQ₂_card, hK_card, hN_card, hK₁_card_eq_Kbar] at hmul
                have hQ₂_idx : Q₂.index = q ^ a :=
                  Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (mul_comm _ _))
                rw [hQ₂_idx] at hr_idx
                exact hrπ ((Nat.prime_dvd_prime_iff_eq hr hq_prime).mp (hr.dvd_of_dvd_pow hr_idx))
            obtain ⟨x, hx⟩ := hQ₁_hall.exists_conj_eq hQ₂_hall
            have hconj_eq : K₁_g = K₁.map (MulAut.conj (x : G)).toMonoidHom := by
              ext y
              refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
              · have hyK : y ∈ K := hK₁_g_le hy
                have hyQ₂ : (⟨y, hyK⟩ : K) ∈ MulAut.conj x • Q₁ := by
                  rw [hx]
                  exact hy
                rcases hyQ₂ with ⟨z, hz, hz_eq⟩
                exact Subgroup.mem_map.mpr ⟨z, hz, congrArg Subtype.val hz_eq⟩
              · rcases Subgroup.mem_map.mp hy with ⟨z, hz, rfl⟩
                have hzQ₂ : (⟨(x : G) * (z : G) * (x : G)⁻¹,
                    ‹K.Normal›.conj_mem z (hK₁_le_K hz) (x : G)⟩ : K) ∈ MulAut.conj x • Q₁ :=
                  ⟨⟨z, hK₁_le_K hz⟩, hz, rfl⟩
                rw [hx] at hzQ₂
                exact hzQ₂
            have hnorm_mem : (x : G)⁻¹ * g ∈ H := by
              rw [Subgroup.mem_normalizer_iff]
              intro y
              have h1 : g * y * g⁻¹ ∈ K₁_g ↔ y ∈ K₁ :=
                ⟨fun hy ↦ by
                  rcases Subgroup.mem_map.mp hy with ⟨z, hz, hz_eq⟩
                  exact (MulAut.conj g).injective hz_eq ▸ hz,
                fun hy ↦ Subgroup.mem_map.mpr ⟨y, hy, rfl⟩⟩
              rw [hconj_eq] at h1
              have h2 : (x : G) * ((x : G)⁻¹ * g * y * ((x : G)⁻¹ * g)⁻¹) * (x : G)⁻¹ =
                  g * y * g⁻¹ := by group
              refine ⟨fun hy ↦ ?_, fun hy ↦ h1.mp (Subgroup.mem_map.mpr ⟨_, hy, by
                simpa [MulAut.conj_apply] using h2⟩)⟩
              obtain ⟨z, hz, hz_eq⟩ := Subgroup.mem_map.mp (h1.mpr hy)
              simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hz_eq
              have hzy : z = (x : G)⁻¹ * g * y * ((x : G)⁻¹ * g)⁻¹ := by
                apply (MulAut.conj (x : G)).injective
                simp only [MulAut.conj_apply]
                rw [hz_eq, h2]
              rw [← hzy]
              exact hz
            have hx_mem_sup : (x : G) ∈ N ⊔ H :=
              sup_le_sup_left Subgroup.le_normalizer N (hsup_NK₁.symm ▸ x.2)
            have hg_eq : g = (x : G) * ((x : G)⁻¹ * g) := by group
            rw [hg_eq]
            exact (N ⊔ H).mul_mem hx_mem_sup (Subgroup.mem_sup_right hnorm_mem)
          by_cases hH_top : H = ⊤
          · exact ⟨K₁, Subgroup.normalizer_eq_top_iff.mp hH_top, hK₁_hall_G⟩
          · have hNH_norm : (N ⊓ H).Normal :=
              { conj_mem := fun y hy g ↦ by
                  have hg_mem : g ∈ N ⊔ H := hsup_NH ▸ Subgroup.mem_top g
                  rw [Subgroup.sup_eq_closure] at hg_mem
                  have hgen : ∀ z ∈ (N : Set G) ∪ (H : Set G),
                      (∀ w ∈ N ⊓ H, z * w * z⁻¹ ∈ N ⊓ H) ∧
                        (∀ w ∈ N ⊓ H, z⁻¹ * w * z ∈ N ⊓ H) := by
                    rintro z (hzN | hzH)
                    · refine ⟨fun w hw ↦ ⟨‹N.Normal›.conj_mem w hw.1 z, ?_⟩,
                        fun w hw ↦ ⟨by
                          have hrw : z⁻¹ * w * z = z⁻¹ * w * (z⁻¹)⁻¹ := by group
                          rw [hrw]
                          exact ‹N.Normal›.conj_mem w hw.1 z⁻¹, ?_⟩⟩
                      · have hcomm : z * w = w * z :=
                          congrArg Subtype.val
                            (hN_elem.2.1.is_comm.comm ⟨z, hzN⟩ ⟨w, hw.1⟩)
                        have heq : z * w * z⁻¹ = w := by
                          rw [hcomm]
                          group
                        rw [heq]
                        exact hw.2
                      · have hcomm : z⁻¹ * w = w * z⁻¹ :=
                          congrArg Subtype.val
                            (hN_elem.2.1.is_comm.comm ⟨z⁻¹, N.inv_mem hzN⟩ ⟨w, hw.1⟩)
                        have heq : z⁻¹ * w * z = w := by
                          rw [hcomm]
                          group
                        rw [heq]
                        exact hw.2
                    · refine ⟨fun w hw ↦ ⟨‹N.Normal›.conj_mem w hw.1 z,
                        H.mul_mem (H.mul_mem hzH hw.2) (H.inv_mem hzH)⟩,
                        fun w hw ↦ ⟨by
                          have hrw : z⁻¹ * w * z = z⁻¹ * w * (z⁻¹)⁻¹ := by group
                          rw [hrw]
                          exact ‹N.Normal›.conj_mem w hw.1 z⁻¹,
                        H.mul_mem (H.mul_mem (H.inv_mem hzH) hw.2) hzH⟩⟩
                  have hconj_all : (∀ w ∈ N ⊓ H, g * w * g⁻¹ ∈ N ⊓ H) ∧
                      (∀ w ∈ N ⊓ H, g⁻¹ * w * g ∈ N ⊓ H) :=
                    Subgroup.closure_induction
                      (fun z hz ↦ hgen z hz)
                      ⟨fun w hw ↦ by simpa using hw, fun w hw ↦ by simpa using hw⟩
                      (fun u v _ _ hu hv ↦
                        ⟨fun w hw ↦ by
                          have hrw : (u * v) * w * (u * v)⁻¹ = u * (v * w * v⁻¹) * u⁻¹ := by group
                          rw [hrw]
                          exact hu.1 _ (hv.1 w hw),
                        fun w hw ↦ by
                          have hrw : (u * v)⁻¹ * w * (u * v) = v⁻¹ * (u⁻¹ * w * u) * v := by group
                          rw [hrw]
                          exact hv.2 _ (hu.2 w hw)⟩)
                      (fun u _ hu ↦
                        ⟨fun w hw ↦ by simpa using hu.2 w hw, fun w hw ↦ by simpa using hu.1 w hw⟩)
                      hg_mem
                  exact hconj_all.1 y hy }
            have hNH_disj : Disjoint N H := by
              rw [disjoint_iff]
              by_contra hne_bot
              have hNH_lt : N ⊓ H < N := by
                refine lt_of_le_of_ne inf_le_left fun heq ↦ hH_top ?_
                have hN_le_H : N ≤ H := inf_eq_left.mp heq
                rw [← hsup_NH, sup_eq_right.mpr hN_le_H]
              exact hne_bot (hN_min (N ⊓ H) hNH_norm hNH_lt)
            have hVH : N.IsComplement' H := by
              rw [Subgroup.isComplement'_def]
              refine ⟨?_, ?_⟩
              · rintro ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ heq
                have hval : (n₁ : G) * (h₁ : G) = (n₂ : G) * (h₂ : G) := heq
                have hdiff : (n₂ : G)⁻¹ * (n₁ : G) = (h₂ : G) * (h₁ : G)⁻¹ := by
                  calc
                    (n₂ : G)⁻¹ * (n₁ : G) =
                        (n₂ : G)⁻¹ * ((n₁ : G) * (h₁ : G)) * (h₁ : G)⁻¹ := by group
                    _ = (n₂ : G)⁻¹ * ((n₂ : G) * (h₂ : G)) * (h₁ : G)⁻¹ := by rw [hval]
                    _ = (h₂ : G) * (h₁ : G)⁻¹ := by group
                have hmem_inf : (n₂ : G)⁻¹ * (n₁ : G) ∈ N ⊓ H :=
                  ⟨N.mul_mem (N.inv_mem n₂.2) n₁.2,
                    hdiff ▸ H.mul_mem h₂.2 (H.inv_mem h₁.2)⟩
                rw [disjoint_iff.mp hNH_disj, Subgroup.mem_bot] at hmem_inf
                have hn_eq : n₁ = n₂ := Subtype.ext (inv_mul_eq_one.mp hmem_inf).symm
                have hh_eq : h₁ = h₂ := by
                  rw [hmem_inf] at hdiff
                  exact Subtype.ext (mul_inv_eq_one.mp hdiff.symm).symm
                exact Prod.ext hn_eq hh_eq
              · intro g
                have hg_mem : g ∈ N ⊔ H := hsup_NH ▸ Subgroup.mem_top g
                rw [Subgroup.sup_eq_closure] at hg_mem
                refine Subgroup.closure_induction
                  (fun z hz ↦ by
                    rcases hz with hzN | hzH
                    · exact ⟨(⟨z, hzN⟩, 1), by simp⟩
                    · exact ⟨(1, ⟨z, hzH⟩), by simp⟩)
                  ⟨(1, 1), by simp⟩
                  (fun u v _ _ ⟨⟨n₁, h₁⟩, hu⟩ ⟨⟨n₂, h₂⟩, hv⟩ ↦ by
                    refine ⟨(⟨(n₁ : G) * ((h₁ : G) * (n₂ : G) * (h₁ : G)⁻¹),
                      N.mul_mem n₁.2 (‹N.Normal›.conj_mem _ n₂.2 _)⟩, h₁ * h₂), ?_⟩
                    dsimp only
                    rw [← hu, ← hv, Subgroup.coe_mul]
                    group)
                  (fun u _ ⟨⟨n₁, h₁⟩, hu⟩ ↦ by
                    refine ⟨(⟨(h₁ : G)⁻¹ * (n₁ : G)⁻¹ * ((h₁ : G)⁻¹)⁻¹,
                      ‹N.Normal›.conj_mem _ (N.inv_mem n₁.2) _⟩, h₁⁻¹), ?_⟩
                    dsimp only
                    rw [← hu, Subgroup.coe_inv]
                    group)
                  hg_mem
            -- `H` is core-free in `G`: if `M ≤ H` is minimal normal in `G`, then `K₁ ⊔ M` is
            -- normal in `G` by induction on `G ⧸ M`, forcing `N` to normalize `K₁`.
            have hH_core_free : ∀ M : Subgroup G, M.Normal → M ≤ H → M = ⊥ := by
              intro M hM_norm hM_le_H
              by_contra hM_ne
              obtain ⟨M₀, hM₀_norm, hM₀_ne, hM₀_le_M, hM₀_min⟩ :=
                exists_minimal_normal_le M hM_ne
              have hM₀_le_H : M₀ ≤ H := le_trans hM₀_le_M hM_le_H
              have hM₀_pos : M₀ ≤ commutator G ∨ Disjoint M₀ (commutator G) := by
                have hinf_norm : (M₀ ⊓ commutator G).Normal := inferInstance
                by_cases hinf_bot : M₀ ⊓ commutator G = ⊥
                · exact Or.inr (disjoint_iff.mpr hinf_bot)
                · left
                  by_contra hnot_le
                  have hlt : M₀ ⊓ commutator G < M₀ :=
                    lt_of_le_of_ne inf_le_left fun heq ↦ hnot_le (inf_eq_left.mp heq)
                  exact hinf_bot (hM₀_min (M₀ ⊓ commutator G) hinf_norm hlt)
              have hquotM_lt : Nat.card (G ⧸ M₀) < n := by
                rw [← hn]
                have hmul := Subgroup.card_mul_index M₀
                rw [M₀.index_eq_card] at hmul
                have hM₀_gt1 : 1 < Nat.card M₀ := by
                  obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hM₀_ne
                  have : Nontrivial M₀ := ⟨⟨x, 1, hx1⟩⟩
                  exact Finite.one_lt_card
                nlinarith [Nat.card_pos (α := G ⧸ M₀)]
              have hodd_quotM : Odd (Nat.card (G ⧸ M₀)) :=
                hodd.of_dvd_nat (M₀.index_eq_card ▸ Subgroup.index_dvd_card M₀)
              obtain ⟨Lbar, hLbar_norm, hLbar_hall⟩ :=
                ih (Nat.card (G ⧸ M₀)) hquotM_lt (G ⧸ M₀) rfl hodd_quotM
                  (hquot_bound M₀ hM₀_ne
                    (fun L hL hle ↦ by
                      rcases lt_or_eq_of_le hle with hlt | heq
                      · exact Or.inl (hM₀_min L hL hlt)
                      · exact Or.inr heq)
                    hM₀_pos)
              let Q_K₁ : Subgroup (G ⧸ M₀) := K₁.map (QuotientGroup.mk' M₀)
              have hQ_K₁_hall : Q_K₁.IsHallPiSubgroup {r : ℕ | r ≠ q} := by
                rw [Subgroup.isHallPiSubgroup_iff_of_finite] at hK₁_hall_G ⊢
                refine ⟨?_, fun r hr hrπ hr_idx ↦ ?_⟩
                · rw [isPiGroup_iff_prime_dvd_card] at hK₁_hall_G ⊢
                  intro r hr hr_dvd
                  have hdvd_K₁ : Nat.card Q_K₁ ∣ Nat.card K₁ := by
                    let φ : K₁ →* Q_K₁ :=
                      ((QuotientGroup.mk' M₀).comp K₁.subtype).codRestrict Q_K₁
                        (fun x ↦ Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩)
                    have hsurj : Function.Surjective φ := by
                      rintro ⟨_, y, hy, rfl⟩
                      exact ⟨⟨y, hy⟩, rfl⟩
                    exact Subgroup.card_dvd_of_surjective hsurj
                  exact hK₁_hall_G.1 r hr (hr_dvd.trans hdvd_K₁)
                · have hcomap_le : K₁ ≤ Q_K₁.comap (QuotientGroup.mk' M₀) := by
                    intro x hx
                    exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
                  have hdvd_idx : Q_K₁.index ∣ K₁.index := by
                    rw [← Subgroup.index_comap_of_surjective Q_K₁ (QuotientGroup.mk'_surjective M₀)]
                    exact Subgroup.index_dvd_of_le hcomap_le
                  exact hK₁_hall_G.2 r hr hrπ (hr_idx.trans hdvd_idx)
              have hLbar_eq : Q_K₁ = Lbar :=
                eq_of_normal_isHallPiSubgroup hLbar_hall hQ_K₁_hall
              have hK₁M₀_norm : (K₁ ⊔ M₀).Normal := by
                have hcomap_eq : Lbar.comap (QuotientGroup.mk' M₀) = K₁ ⊔ M₀ := by
                  rw [← hLbar_eq]
                  ext g
                  simp only [Subgroup.mem_comap, QuotientGroup.mk'_apply, Subgroup.mem_map, Q_K₁]
                  refine ⟨?_, ?_⟩
                  · rintro ⟨x, hx, hxq⟩
                    have hdiff : x⁻¹ * g ∈ M₀ := QuotientGroup.eq.mp hxq
                    have hg_eq : g = x * (x⁻¹ * g) := by group
                    rw [hg_eq]
                    exact (K₁ ⊔ M₀).mul_mem (Subgroup.mem_sup_left hx)
                      (Subgroup.mem_sup_right hdiff)
                  · intro hg
                    have hcl : g ∈ Subgroup.closure ((K₁ : Set G) ∪ (M₀ : Set G)) := by
                      rwa [Subgroup.sup_eq_closure] at hg
                    refine Subgroup.closure_induction
                      (fun z hz ↦ by
                        rcases hz with hzK₁ | hzM₀
                        · exact ⟨z, hzK₁, rfl⟩
                        · exact ⟨1, K₁.one_mem, by
                            simp [(QuotientGroup.eq_one_iff z).mpr hzM₀]⟩)
                      ⟨1, K₁.one_mem, rfl⟩
                      (fun u v _ _ ⟨x₁, hx₁, hq₁⟩ ⟨x₂, hx₂, hq₂⟩ ↦
                        ⟨x₁ * x₂, K₁.mul_mem hx₁ hx₂, by simp [hq₁, hq₂]⟩)
                      (fun u _ ⟨x₁, hx₁, hq₁⟩ ↦
                        ⟨x₁⁻¹, K₁.inv_mem hx₁, by simp [hq₁]⟩)
                      hcl
                rw [← hcomap_eq]
                infer_instance
              have hcomm_NK₁ : ∀ (x : G) (_ : x ∈ N) (y : G) (_ : y ∈ K₁), x * y = y * x := by
                intro x hxN y hyK₁
                have hmem1 : x * y * x⁻¹ * y⁻¹ ∈ N := by
                  have hconj := ‹N.Normal›.conj_mem x⁻¹ (N.inv_mem hxN) y
                  have hmul := N.mul_mem hxN hconj
                  convert hmul using 1
                  group
                have hmem2 : x * y * x⁻¹ * y⁻¹ ∈ K₁ ⊔ M₀ := by
                  have hconj := hK₁M₀_norm.conj_mem y (Subgroup.mem_sup_left hyK₁) x
                  exact (K₁ ⊔ M₀).mul_mem hconj
                    ((K₁ ⊔ M₀).inv_mem (Subgroup.mem_sup_left hyK₁))
                have hdisj_NM₀ : Disjoint N (K₁ ⊔ M₀) :=
                  Disjoint.mono_right (sup_le Subgroup.le_normalizer hM₀_le_H) hNH_disj
                have hbot : x * y * x⁻¹ * y⁻¹ = 1 :=
                  Subgroup.mem_bot.mp (disjoint_iff.mp hdisj_NM₀ ▸ ⟨hmem1, hmem2⟩)
                calc
                  x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
                  _ = 1 * (y * x) := by rw [hbot]
                  _ = y * x := one_mul _
              have hN_le_H : N ≤ H := by
                intro x hxN
                rw [Subgroup.mem_normalizer_iff]
                intro y
                refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
                · have heq : x * y * x⁻¹ = y := by
                    rw [hcomm_NK₁ x hxN y hy]
                    group
                  rwa [heq]
                · have heq : x * y * x⁻¹ = y := by
                    have hc := hcomm_NK₁ x hxN (x * y * x⁻¹) hy
                    calc
                      x * y * x⁻¹ = x⁻¹ * (x * (x * y * x⁻¹)) := by group
                      _ = x⁻¹ * ((x * y * x⁻¹) * x) := by rw [hc]
                      _ = y := by group
                  rwa [← heq]
              have hN_bot : N = ⊥ := by
                rw [← inf_of_le_left hN_le_H]
                exact disjoint_iff.mp hNH_disj
              exact hN_ne hN_bot
            have hfaith : IsFaithfulConjAction N H := by
              let kerAct : Subgroup H :=
                { carrier := {h : H | ∀ v : N, (h : G) * (v : G) * (h : G)⁻¹ = (v : G)}
                  mul_mem' := fun {a b} ha hb v ↦ by
                    have h1 := hb v
                    have h2 := ha v
                    calc
                      ((a * b : H) : G) * (v : G) * ((a * b : H) : G)⁻¹ =
                          (a : G) * ((b : G) * (v : G) * (b : G)⁻¹) * (a : G)⁻¹ := by
                        simp [Subgroup.coe_mul, mul_assoc]
                      _ = (a : G) * (v : G) * (a : G)⁻¹ := by rw [h1]
                      _ = (v : G) := h2
                  one_mem' := fun v ↦ by simp
                  inv_mem' := fun {a} ha v ↦ by
                    have h1 := ha v
                    calc
                      ((a⁻¹ : H) : G) * (v : G) * ((a⁻¹ : H) : G)⁻¹ =
                          (a : G)⁻¹ * ((a : G) * (v : G) * (a : G)⁻¹) * ((a : G)⁻¹)⁻¹ := by
                        rw [h1]
                        simp
                      _ = (v : G) := by group }
              let kerG : Subgroup G := kerAct.map H.subtype
              have hkerG_norm : kerG.Normal :=
                { conj_mem := fun c hc g ↦ by
                    rcases Subgroup.mem_map.mp hc with ⟨h, hh, rfl⟩
                    have hg_mem : g ∈ N ⊔ H := hsup_NH ▸ Subgroup.mem_top g
                    rw [Subgroup.sup_eq_closure] at hg_mem
                    have hgen : ∀ z ∈ (N : Set G) ∪ (H : Set G),
                        (∀ x ∈ kerG, z * x * z⁻¹ ∈ kerG) ∧
                          (∀ x ∈ kerG, z⁻¹ * x * z ∈ kerG) := by
                      rintro z (hzN | hzH)
                      · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
                        · rcases Subgroup.mem_map.mp hx with ⟨h₀, hh₀, rfl⟩
                          have hcomm : z * (h₀ : G) = (h₀ : G) * z := by
                            have hc := hh₀ ⟨z, hzN⟩
                            calc
                              z * (h₀ : G) = (h₀ : G) * ((h₀ : G)⁻¹ * z * (h₀ : G)) := by group
                              _ = (h₀ : G) * z := by
                                have hc' : (h₀ : G)⁻¹ * z * (h₀ : G) = z := by
                                  calc
                                    (h₀ : G)⁻¹ * z * (h₀ : G) =
                                        (h₀ : G)⁻¹ * ((h₀ : G) * z * (h₀ : G)⁻¹) * (h₀ : G) := by
                                      rw [hc]
                                    _ = z := by group
                                rw [hc']
                          have heq : z * (h₀ : G) * z⁻¹ = (h₀ : G) := by
                            rw [hcomm]
                            group
                          simp only [Subgroup.coe_subtype]
                          rw [heq]
                          exact Subgroup.mem_map.mpr ⟨h₀, hh₀, rfl⟩
                        · rcases Subgroup.mem_map.mp hx with ⟨h₀, hh₀, rfl⟩
                          have hcomm : z⁻¹ * (h₀ : G) = (h₀ : G) * z⁻¹ := by
                            have hc := hh₀ ⟨z⁻¹, N.inv_mem hzN⟩
                            have hc' : (h₀ : G)⁻¹ * z⁻¹ * (h₀ : G) = z⁻¹ := by
                              calc
                                (h₀ : G)⁻¹ * z⁻¹ * (h₀ : G) =
                                    (h₀ : G)⁻¹ * ((h₀ : G) * z⁻¹ * (h₀ : G)⁻¹) * (h₀ : G) := by
                                  rw [hc]
                                _ = z⁻¹ := by group
                            calc
                              z⁻¹ * (h₀ : G) =
                                  (h₀ : G) * ((h₀ : G)⁻¹ * z⁻¹ * (h₀ : G)) := by group
                              _ = (h₀ : G) * z⁻¹ := by rw [hc']
                          have heq : z⁻¹ * (h₀ : G) * z = (h₀ : G) := by
                            rw [hcomm]
                            group
                          simp only [Subgroup.coe_subtype]
                          rw [heq]
                          exact Subgroup.mem_map.mpr ⟨h₀, hh₀, rfl⟩
                      · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
                        · rcases Subgroup.mem_map.mp hx with ⟨h₀, hh₀, rfl⟩
                          let zH : H := ⟨z, hzH⟩
                          have hmem' : zH * h₀ * zH⁻¹ ∈ kerAct := fun v ↦ by
                            let v' : N := ⟨(zH⁻¹ : G) * (v : G) * (zH : G), by
                              have hrw : (zH⁻¹ : G) * (v : G) * (zH : G) =
                                  (zH⁻¹ : G) * (v : G) * (zH⁻¹ : G)⁻¹ := by group
                              rw [hrw]
                              exact ‹N.Normal›.conj_mem _ v.2 _⟩
                            have hc := hh₀ v'
                            dsimp [v'] at hc
                            calc
                              ((zH * h₀ * zH⁻¹ : H) : G) * (v : G) *
                                  ((zH * h₀ * zH⁻¹ : H) : G)⁻¹ =
                                  (zH : G) * ((h₀ : G) * ((zH⁻¹ : G) * (v : G) * (zH : G)) *
                                    (h₀ : G)⁻¹) * (zH⁻¹ : G) := by
                                simp [Subgroup.coe_mul, mul_assoc]
                              _ = (zH : G) * ((zH⁻¹ : G) * (v : G) * (zH : G)) * (zH⁻¹ : G) := by
                                rw [hc]
                              _ = (v : G) := by
                                simp [zH]
                                group
                          exact Subgroup.mem_map.mpr ⟨zH * h₀ * zH⁻¹, hmem', by
                            simp [zH, Subgroup.coe_mul, mul_assoc]⟩
                        · rcases Subgroup.mem_map.mp hx with ⟨h₀, hh₀, rfl⟩
                          let zH : H := ⟨z, hzH⟩
                          have hmem' : zH⁻¹ * h₀ * zH ∈ kerAct := fun v ↦ by
                            let v' : N := ⟨(zH : G) * (v : G) * (zH⁻¹ : G),
                              ‹N.Normal›.conj_mem _ v.2 _⟩
                            have hc := hh₀ v'
                            dsimp [v'] at hc
                            calc
                              ((zH⁻¹ * h₀ * zH : H) : G) * (v : G) *
                                  ((zH⁻¹ * h₀ * zH : H) : G)⁻¹ =
                                  (zH⁻¹ : G) * ((h₀ : G) * ((zH : G) * (v : G) * (zH⁻¹ : G)) *
                                    (h₀ : G)⁻¹) * (zH : G) := by
                                simp [Subgroup.coe_mul, mul_assoc]
                              _ = (zH⁻¹ : G) * ((zH : G) * (v : G) * (zH⁻¹ : G)) * (zH : G) := by
                                rw [hc]
                              _ = (v : G) := by
                                simp [zH]
                                group
                          exact Subgroup.mem_map.mpr ⟨zH⁻¹ * h₀ * zH, hmem', by
                            simp [zH, Subgroup.coe_mul, mul_assoc]⟩
                    have hconj_all : (∀ x ∈ kerG, g * x * g⁻¹ ∈ kerG) ∧
                        (∀ x ∈ kerG, g⁻¹ * x * g ∈ kerG) :=
                      Subgroup.closure_induction
                        (fun z hz ↦ hgen z hz)
                        ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
                        (fun u v _ _ hu hv ↦
                          ⟨fun x hx ↦ by
                            have hrw : (u * v) * x * (u * v)⁻¹ = u * (v * x * v⁻¹) * u⁻¹ := by group
                            rw [hrw]
                            exact hu.1 _ (hv.1 x hx),
                          fun x hx ↦ by
                            have hrw : (u * v)⁻¹ * x * (u * v) = v⁻¹ * (u⁻¹ * x * u) * v := by group
                            rw [hrw]
                            exact hv.2 _ (hu.2 x hx)⟩)
                        (fun u _ hu ↦ ⟨fun x hx ↦ by simpa using hu.2 x hx,
                          fun x hx ↦ by simpa using hu.1 x hx⟩)
                        hg_mem
                    exact hconj_all.1 (h : G) (Subgroup.mem_map.mpr ⟨h, hh, rfl⟩) }
              have hkerG_le_H : kerG ≤ H := by
                rintro _ ⟨h, -, rfl⟩
                exact h.2
              have hkerG_bot : kerG = ⊥ := hH_core_free kerG hkerG_norm hkerG_le_H
              intro h hh
              apply Subtype.ext
              have hm : (h : G) ∈ kerG := Subgroup.mem_map.mpr ⟨h, hh, rfl⟩
              rw [hkerG_bot, Subgroup.mem_bot] at hm
              exact hm
            have hirr : IsIrredConjModule N H := by
              intro W hW
              by_cases hW_bot : W = ⊥
              · exact Or.inl hW_bot
              · right
                let WG : Subgroup G := W.map N.subtype
                have hWG_norm : WG.Normal :=
                  { conj_mem := fun c hc g ↦ by
                      rcases Subgroup.mem_map.mp hc with ⟨w, hw, rfl⟩
                      have hg_mem : g ∈ N ⊔ H := hsup_NH ▸ Subgroup.mem_top g
                      rw [Subgroup.sup_eq_closure] at hg_mem
                      have hgen : ∀ z ∈ (N : Set G) ∪ (H : Set G),
                          (∀ x ∈ WG, z * x * z⁻¹ ∈ WG) ∧
                            (∀ x ∈ WG, z⁻¹ * x * z ∈ WG) := by
                        rintro z (hzN | hzH)
                        · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
                          · rcases Subgroup.mem_map.mp hx with ⟨w₀, hw₀, rfl⟩
                            have hcomm : z * (w₀ : G) = (w₀ : G) * z :=
                              congrArg Subtype.val
                                (hN_elem.2.1.is_comm.comm ⟨z, hzN⟩ ⟨(w₀ : G), w₀.2⟩)
                            have heq : z * (w₀ : G) * z⁻¹ = (w₀ : G) := by
                              rw [hcomm]
                              group
                            simp only [Subgroup.coe_subtype]
                            rw [heq]
                            exact Subgroup.mem_map.mpr ⟨w₀, hw₀, rfl⟩
                          · rcases Subgroup.mem_map.mp hx with ⟨w₀, hw₀, rfl⟩
                            have hcomm : z⁻¹ * (w₀ : G) = (w₀ : G) * z⁻¹ :=
                              congrArg Subtype.val
                                (hN_elem.2.1.is_comm.comm ⟨z⁻¹, N.inv_mem hzN⟩ ⟨(w₀ : G), w₀.2⟩)
                            have heq : z⁻¹ * (w₀ : G) * z = (w₀ : G) := by
                              rw [hcomm]
                              group
                            simp only [Subgroup.coe_subtype]
                            rw [heq]
                            exact Subgroup.mem_map.mpr ⟨w₀, hw₀, rfl⟩
                        · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
                          · rcases Subgroup.mem_map.mp hx with ⟨w₀, hw₀, rfl⟩
                            exact Subgroup.mem_map.mpr ⟨conjSubgroupAct N H ⟨z, hzH⟩ w₀,
                              hW ⟨z, hzH⟩ w₀ hw₀, rfl⟩
                          · rcases Subgroup.mem_map.mp hx with ⟨w₀, hw₀, rfl⟩
                            have hmem' := hW (⟨z, hzH⟩⁻¹) w₀ hw₀
                            refine Subgroup.mem_map.mpr ⟨conjSubgroupAct N H (⟨z, hzH⟩⁻¹) w₀,
                              hmem', ?_⟩
                            change ((⟨z, hzH⟩⁻¹ : H) : G) * (w₀ : G) *
                              ((⟨z, hzH⟩⁻¹ : H) : G)⁻¹ = z⁻¹ * (w₀ : G) * z
                            simp
                      have hconj_all : (∀ x ∈ WG, g * x * g⁻¹ ∈ WG) ∧
                          (∀ x ∈ WG, g⁻¹ * x * g ∈ WG) :=
                        Subgroup.closure_induction
                          (fun z hz ↦ hgen z hz)
                          ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
                          (fun u v _ _ hu hv ↦
                            ⟨fun x hx ↦ by
                              have hrw :
                                  (u * v) * x * (u * v)⁻¹ = u * (v * x * v⁻¹) * u⁻¹ := by group
                              rw [hrw]
                              exact hu.1 _ (hv.1 x hx),
                            fun x hx ↦ by
                              have hrw :
                                  (u * v)⁻¹ * x * (u * v) = v⁻¹ * (u⁻¹ * x * u) * v := by group
                              rw [hrw]
                              exact hv.2 _ (hu.2 x hx)⟩)
                          (fun u _ hu ↦ ⟨fun x hx ↦ by simpa using hu.2 x hx,
                            fun x hx ↦ by simpa using hu.1 x hx⟩)
                          hg_mem
                      exact hconj_all.1 (w : G) (Subgroup.mem_map.mpr ⟨w, hw, rfl⟩) }
                have hWG_le_N : WG ≤ N := by
                  rintro _ ⟨w, -, rfl⟩
                  exact w.2
                have hWG_eq_N : WG = N := by
                  by_contra hne
                  have hWG_bot : WG = ⊥ := hN_min WG hWG_norm (lt_of_le_of_ne hWG_le_N hne)
                  apply hW_bot
                  rw [Subgroup.eq_bot_iff_forall]
                  intro w hw
                  have hm : (w : G) ∈ WG := Subgroup.mem_map.mpr ⟨w, hw, rfl⟩
                  rw [hWG_bot, Subgroup.mem_bot] at hm
                  exact Subtype.ext hm
                rw [eq_top_iff]
                intro y _
                have hyWG : (y : G) ∈ WG := hWG_eq_N.symm ▸ y.2
                rcases Subgroup.mem_map.mp hyWG with ⟨w, hw, hw_eq⟩
                exact Subtype.ext hw_eq.symm ▸ hw
            have hH_nt : Nontrivial H := by
              rw [← Finite.one_lt_card_iff_nontrivial]
              by_contra hle1
              have hH_card1 : Nat.card H = 1 := le_antisymm (not_lt.mp hle1) Nat.card_pos
              have hH_bot : H = ⊥ :=
                Subgroup.eq_bot_of_card_le H (le_of_eq hH_card1)
              have hN_top : N = ⊤ := by
                rw [← hsup_NH, hH_bot, sup_bot_eq]
              apply hG_comm
              refine ⟨⟨fun a b ↦ ?_⟩⟩
              have haN : a ∈ N := hN_top ▸ Subgroup.mem_top a
              have hbN : b ∈ N := hN_top ▸ Subgroup.mem_top b
              exact congrArg Subtype.val
                (hN_elem.2.1.is_comm.comm ⟨a, haN⟩ ⟨b, hbN⟩)
            by_cases hH_comm : IsMulCommutative H
            · -- `H` is nontrivial abelian: contradict Lemma 3.1 or repaired Lemma 3.2.
              have hoddH : Odd (Nat.card H) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
              have _ : Nontrivial N := hN_elem.1
              have _ : IsMulCommutative N := hN_elem.2.1
              have _ : IsCyclic H :=
                isCyclic_of_isMulCommutative_faithful_irred N H hfaith hirr
              have hnot_half_dvd_t :
                  ((¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ ((q - 1) / 2) ∧ ζ ∈ k) ∨ Even ((q - 1) / 2)) →
                  ¬ ((q - 1) / 2 ∣ rootOrderLcm k (Nat.card H)) := by
                intro hno_half hdvd_t
                have hdvd_H : (q - 1) / 2 ∣ Nat.card H :=
                  hdvd_t.trans (rootOrderLcm_dvd_right k Nat.card_pos)
                rcases hno_half with hno_k | hev_half
                · have hdvd_idx : (q - 1) / 2 ∣ (charKernelSubfield k H).index := by
                    rw [index_charKernelSubfield_eq_gcd_of_isCyclic]
                    exact Nat.dvd_gcd hdvd_t hdvd_H
                  exact hno_k (exists_isPrimitiveRoot_of_dvd_index_charKernelSubfield k
                    (by omega) hdvd_idx)
                · exact absurd (hoddH.of_dvd_nat hdvd_H) (Nat.not_odd_iff_even.mpr hev_half)
              rcases hbound with ⟨_, hp3_1, h1⟩ | ⟨_, hno_half, hp3_2, h2⟩ |
                  ⟨_, _, hp3_2, h3⟩ | ⟨hnk3, hp3_1, h4⟩ |
                  ⟨hnk3, hno_half, hp3_2, h5⟩ | ⟨rfl, _, h6⟩ | ⟨rfl, hnk13, hnk121, h7⟩
              · have hab :=
                  abelian_complement_acdSubfield_ge hodd N H hVH hp hN_elem_p hfaith hirr k hk'
                by_cases h3t : 3 ∣ rootOrderLcm k (Nat.card H)
                · linarith [hab.1 hp3_1 h3t]
                · have hge4 := hab.2.2.2.1 hp3_1 h3t
                  have hp_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp3
                  have hcmp : 3 * ((q : ℝ) + 2) / ((q : ℝ) + 8) ≤
                      3 * (q : ℝ) / ((q : ℝ) + 2) := by
                    rw [div_le_div_iff₀ (by linarith) (by linarith)]
                    nlinarith
                  linarith
              · have hab :=
                  abelian_complement_acdSubfield_ge hodd N H hVH hp hN_elem_p hfaith hirr k hk'
                have hnhalf_t := hnot_half_dvd_t hno_half
                by_cases h3t : 3 ∣ rootOrderLcm k (Nat.card H)
                · linarith [hab.2.1 hp3_2 hnhalf_t h3t]
                · have hge5 := hab.2.2.2.2 hp3_2 hnhalf_t h3t
                  have hp_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp3
                  have hcmp : 3 * ((q : ℝ) ^ 2 + 2) / ((q : ℝ) ^ 2 + 8) ≤
                      3 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 2) := by
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]
                    nlinarith [sq_nonneg ((q : ℝ) ^ 2)]
                  linarith
              · have hab :=
                  abelian_complement_acdSubfield_ge hodd N H hVH hp hN_elem_p hfaith hirr k hk'
                have hp_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hp3
                have hcmp1 : 3 * ((q : ℝ) - 1) / ((q : ℝ) + 3) ≤
                    3 * ((q : ℝ) ^ 2 + 2) / ((q : ℝ) ^ 2 + 8) := by
                  rw [div_le_div_iff₀ (by linarith) (by positivity)]
                  nlinarith [sq_nonneg ((q : ℝ) - 3)]
                have hcmp2 : 3 * ((q : ℝ) ^ 2 + 2) / ((q : ℝ) ^ 2 + 8) ≤
                    3 * (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 + 2) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith [sq_nonneg ((q : ℝ) ^ 2)]
                by_cases hhalf_t : (q - 1) / 2 ∣ rootOrderLcm k (Nat.card H)
                · linarith [hab.2.2.1 hp3_2 hhalf_t]
                · by_cases h3t : 3 ∣ rootOrderLcm k (Nat.card H)
                  · linarith [hab.2.1 hp3_2 hhalf_t h3t]
                  · linarith [hab.2.2.2.2 hp3_2 hhalf_t h3t]
              · have hab :=
                  abelian_complement_acdSubfield_ge hodd N H hVH hp hN_elem_p hfaith hirr k hk'
                have hn3t : ¬ 3 ∣ rootOrderLcm k (Nat.card H) :=
                  not_dvd_rootOrderLcm_of_not_exists_isPrimitiveRoot Nat.prime_three hnk3
                linarith [hab.2.2.2.1 hp3_1 hn3t]
              · have hab :=
                  abelian_complement_acdSubfield_ge hodd N H hVH hp hN_elem_p hfaith hirr k hk'
                have hn3t : ¬ 3 ∣ rootOrderLcm k (Nat.card H) :=
                  not_dvd_rootOrderLcm_of_not_exists_isPrimitiveRoot Nat.prime_three hnk3
                have hnhalf_t := hnot_half_dvd_t hno_half
                linarith [hab.2.2.2.2 hp3_2 hnhalf_t hn3t]
              · obtain ⟨_, _, _, hacd_eq, _⟩ :=
                  frobenius_acdSubfield_eq N H hVH Nat.prime_three hN_elem_p hfaith hirr k hk'
                have hab3 :=
                  abelian_complement_p3_acdSubfield_ge hodd N H hVH hN_elem_p hfaith hirr k hk'
                rw [hacd_eq] at h6
                linarith [hab3.2]
              · obtain ⟨_, _, _, hacd_eq, _⟩ :=
                  frobenius_acdSubfield_eq N H hVH Nat.prime_three hN_elem_p hfaith hirr k hk'
                have hab3 :=
                  abelian_complement_p3_acdSubfield_ge hodd N H hVH hN_elem_p hfaith hirr k hk'
                have hnot_exc :
                    ¬ (charKernelSubfield k H = ⊥ ∧ (Nat.card H = 13 ∨ Nat.card H = 121)) := by
                  rintro ⟨hbot, h13 | h121⟩
                  · have hidx13 : (charKernelSubfield k H).index = 13 := by
                      rw [hbot, Subgroup.index_bot, h13]
                    exact hnk13 (exists_isPrimitiveRoot_of_dvd_index_charKernelSubfield (H := H) k
                      (by norm_num) (by rw [hidx13]))
                  · have hidx121 : (charKernelSubfield k H).index = 121 := by
                      rw [hbot, Subgroup.index_bot, h121]
                    exact hnk121 (exists_isPrimitiveRoot_of_dvd_index_charKernelSubfield (H := H) k
                      (by norm_num) (by rw [hidx121]))
                rw [hacd_eq] at h7
                linarith [hab3.1 hnot_exc]
            · have hnonab := nonabelian_complement_acdSubfieldPPrime_ge
                hodd N H hVH hp hN_elem_p hH_comm hfaith hirr k hk'
              by_cases hp3_eq : q = 3
              · subst hp3_eq
                have hge := hnonab.2 rfl
                linarith
              · have hge := hnonab.1 hp3_eq
                linarith
        · refine hasNormalPComplement_of_quotient_of_isPiGroup ?_ hquot_npc
          rw [isPiGroup_iff_prime_dvd_card]
          intro r hr hr_dvd
          rw [hN_card] at hr_dvd
          have hr_eq : r = q := by
            rcases hq_prime.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr_dvd) with rfl | rfl
            · exact absurd hr Nat.not_prime_one
            · rfl
          exact hr_eq ▸ hqp
    · exact hasNormalPComplement_of_not_dvd_card hp_dvd

/-- **Counterexample for un-repaired Theorem 5.1(7) of `arXiv:2203.12704` v1**:
Let $G = \mathbb{F}_{3^5} \rtimes C_{121}$ of odd order $29403$ and
$k = \mathbb{Q}(\zeta_{363})$ ($363 = 3 \cdot 121$). Then $k$ contains a primitive $3$rd root of
unity and no primitive $13$th root of unity, $\mathrm{acd}_{k,3'}(G) = 121 / 41 < 182 / 61$, yet
$G$ has no normal $3$-complement. -/
theorem erratum_thm5_1_7_counterexample_Q363 :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      let k := cyclotomicSubfield 363
      Odd (Nat.card G) ∧
      (∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k) ∧
      (¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 13 ∧ ζ ∈ k) ∧
      acdSubfieldPPrime k 3 G = (121 : ℝ) / 41 ∧
      acdSubfieldPPrime k 3 G < (182 : ℝ) / 61 ∧
      ¬ HasNormalPComplement 3 G := by
  obtain ⟨G, hG, hFin, V, H, hV_norm, hodd, hVH, hV_elem, _hH_nt, _hH_comm, hfaith, hirr,
    hk3_top, _, hH_card, hacd_top, _⟩ := erratum_lem3_2_counterexample_C121
  let _ : Group G := hG
  let _ : Finite G := hFin
  let k := cyclotomicSubfield 363
  have hk3 : ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ k := by
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicSubfield (by norm_num : 1 ≤ 3)
    exact ⟨ζ, hζ, cyclotomicSubfield_le_of_dvd (by decide : 3 ∣ 363) ζ.2⟩
  have hnk13 : ¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 13 ∧ ζ ∈ k := by
    rintro ⟨ζ, hζ, hζk⟩
    exact not_exists_isPrimitiveRoot_cyclotomicSubfield_of_coprime
      (by norm_num : 1 ≤ 363) (by norm_num : 2 < 13) (by decide : Nat.Coprime 363 13)
      ⟨⟨ζ, hζk⟩, hζ⟩
  have _ : Nontrivial V := hV_elem.1
  have _ : IsMulCommutative V := hV_elem.2.1
  have _ : IsCyclic H := isCyclic_of_isMulCommutative_faithful_irred V H hfaith hirr
  have hk121_top : ∃ ζ : (⊤ : Subfield ℂ), IsPrimitiveRoot (ζ : ℂ) 121 :=
    ⟨⟨Complex.exp (2 * Real.pi * Complex.I / 121), Subfield.mem_top _⟩,
      Complex.isPrimitiveRoot_exp 121 (by norm_num)⟩
  have hl_top : (charKernelSubfield (⊤ : Subfield ℂ) H).index = 121 := by
    rw [index_charKernelSubfield_eq_gcd_of_isCyclic (⊤ : Subfield ℂ), hH_card]
    exact Nat.gcd_eq_right
      (dvd_rootOrderLcm_of_exists_isPrimitiveRoot (by norm_num) (by norm_num) (dvd_refl 121)
        hk121_top)
  obtain ⟨_, _, _, _, hacd_top_eq⟩ :=
    frobenius_acdSubfield_eq V H hVH Nat.prime_three hV_elem hfaith hirr (⊤ : Subfield ℂ) hk3_top
  rw [hH_card, hl_top, frobeniusSubfieldAvg_def] at hacd_top_eq
  have hV_pos : 1 ≤ Nat.card V := Nat.succ_le_of_lt Nat.card_pos
  have hV_card : Nat.card V = 243 := by
    have heq : (121 : ℝ) / 41 =
        (121 : ℝ) * ((121 : ℝ) + (Nat.card V : ℝ) - 1) /
          ((121 : ℝ) * (121 : ℝ) + (Nat.card V : ℝ) - 1) :=
      hacd_top.symm.trans hacd_top_eq
    have hden_pos : (0 : ℝ) < (121 : ℝ) * (121 : ℝ) + (Nat.card V : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hV_pos
      linarith
    rw [div_eq_div_iff (by norm_num) hden_pos.ne'] at heq
    have hV_real : (Nat.card V : ℝ) = 243 := by linarith
    exact_mod_cast hV_real
  have hk121 : ∃ ζ : k, IsPrimitiveRoot (ζ : ℂ) 121 := by
    obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_cyclotomicSubfield (by norm_num : 1 ≤ 121)
    exact ⟨⟨ζ, cyclotomicSubfield_le_of_dvd (by decide : 121 ∣ 363) ζ.2⟩, hζ⟩
  have hl_eq121 : (charKernelSubfield k H).index = 121 := by
    rw [index_charKernelSubfield_eq_gcd_of_isCyclic k, hH_card]
    exact Nat.gcd_eq_right
      (dvd_rootOrderLcm_of_exists_isPrimitiveRoot (by norm_num) (by norm_num) (dvd_refl 121) hk121)
  obtain ⟨_, _, _, hacd_pp_eq, hacd_eq⟩ :=
    frobenius_acdSubfield_eq V H hVH Nat.prime_three hV_elem hfaith hirr k hk3
  rw [hH_card, hl_eq121, hV_card, frobeniusSubfieldAvg_def] at hacd_eq
  have hacd_pp_val : acdSubfieldPPrime k 3 G = (121 : ℝ) / 41 := by
    rw [hacd_pp_eq, hacd_eq]
    norm_num
  have hno_npc : ¬ HasNormalPComplement 3 G := by
    rintro ⟨N, hN_norm, hN_hall⟩
    have hG_card : Nat.card G = 29403 := by
      have hmul := hVH.card_mul_card
      rw [hV_card, hH_card] at hmul
      exact hmul.symm
    have hH_hall : H.IsHallPiSubgroup {q : ℕ | q ≠ 3} := by
      rw [Subgroup.isHallPiSubgroup_iff_of_finite]
      refine ⟨?_, fun r hr hrπ hr_idx ↦ ?_⟩
      · rw [isPiGroup_iff_prime_dvd_card]
        intro r hr hr_dvd
        rw [hH_card] at hr_dvd
        have h121 : 121 = 11 ^ 2 := by norm_num
        have hr11 : r = 11 := by
          rcases (by decide : Nat.Prime 11).eq_one_or_self_of_dvd r
              (hr.dvd_of_dvd_pow (h121 ▸ hr_dvd)) with
            rfl | rfl
          · exact absurd hr Nat.not_prime_one
          · rfl
        intro hr3
        omega
      · have hmul := Subgroup.card_mul_index H
        rw [hH_card, hG_card] at hmul
        have hidx243 : H.index = 243 := by omega
        rw [hidx243] at hr_idx
        have h243 : 243 = 3 ^ 5 := by norm_num
        have hr3 : r = 3 := by
          rcases Nat.prime_three.eq_one_or_self_of_dvd r
              (hr.dvd_of_dvd_pow (h243 ▸ hr_idx)) with
            rfl | rfl
          · exact absurd hr Nat.not_prime_one
          · rfl
        exact hrπ hr3
    have hH_eq_N : H = N := eq_of_normal_isHallPiSubgroup hN_hall hH_hall
    have hH_norm : H.Normal := hH_eq_N ▸ hN_norm
    obtain ⟨h₀, hh₀_ne1⟩ := exists_ne (1 : H)
    apply hh₀_ne1
    refine hfaith h₀ fun v ↦ ?_
    have hmem : (h₀ : G) * (v : G) * (h₀ : G)⁻¹ * (v : G)⁻¹ ∈ V ⊓ H :=
      ⟨V.mul_mem (hV_norm.conj_mem (v : G) v.2 (h₀ : G)) (V.inv_mem v.2), by
        simpa [mul_assoc] using
          H.mul_mem h₀.2 (hH_norm.conj_mem (h₀ : G)⁻¹ (H.inv_mem h₀.2) (v : G))⟩
    rw [disjoint_iff.mp hVH.disjoint, Subgroup.mem_bot] at hmem
    calc
      (h₀ : G) * (v : G) * (h₀ : G)⁻¹ =
          ((h₀ : G) * (v : G) * (h₀ : G)⁻¹ * (v : G)⁻¹) * (v : G) := by group
      _ = 1 * (v : G) := by rw [hmem]
      _ = (v : G) := one_mul _
  exact ⟨G, hG, hFin, hodd, hk3, hnk13, hacd_pp_val, by linarith, hno_npc⟩

end Theorem51

/-! ### Specialization to $\mathbb{C}$ and $\mathbb{Q}_p$ (Theorem 1.1) -/

section Theorem11

/-- **Theorem 1.1** of Elsharif and Lewis (`arXiv:2203.12704` v1):
Let $G$ be a finite group of odd order and $p$ an odd prime. Assume one of the following holds:
1. $\mathrm{acd}(G) < 3(p+2)/(p+8)$ if $p \equiv 1 \pmod 3$;
2. $\mathrm{acd}(G) < 3(p^2+2)/(p^2+8)$ if $p \equiv 2 \pmod 3$ and $(p-1)/2$ is even;
3. $\mathrm{acd}(G) < 3(p-1)/(p+3)$ if $p \equiv 2 \pmod 3$ and $(p-1)/2$ is odd;
4. $\mathrm{acd}_{\mathbb{Q}_p}(G) < 3p^2/(p^2+2)$ if $p \equiv 2 \pmod 3$ and $(p-1)/2$ is odd;
5. $\mathrm{acd}_{\mathbb{Q}_p}(G) < 3p/(p+2)$ if $p \equiv 1 \pmod 3$;
6. $\mathrm{acd}_{\mathbb{Q}_p}(G) < 3p^2/(p^2+2)$ if $p \equiv 2 \pmod 3$ and $(p-1)/2$ is even.

Then $G$ has a normal $p$-complement ($G$ is $p$-nilpotent). -/
theorem hasNormalPComplement_of_acd_lt {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {p : ℕ} (hp : p.Prime)
    (hbound :
      (p % 3 = 1 ∧ acdSubfield (⊤ : Subfield ℂ) G < 3 * ((p : ℝ) + 2) / ((p : ℝ) + 8)) ∨
      (p % 3 = 2 ∧ Even ((p - 1) / 2) ∧
        acdSubfield (⊤ : Subfield ℂ) G < 3 * ((p : ℝ) ^ 2 + 2) / ((p : ℝ) ^ 2 + 8)) ∨
      (p % 3 = 2 ∧ Odd ((p - 1) / 2) ∧
        acdSubfield (⊤ : Subfield ℂ) G < 3 * ((p : ℝ) - 1) / ((p : ℝ) + 3)) ∨
      (p % 3 = 2 ∧ Odd ((p - 1) / 2) ∧
        acdSubfield (cyclotomicSubfield p) G < 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2)) ∨
      (p % 3 = 1 ∧ acdSubfield (cyclotomicSubfield p) G < 3 * (p : ℝ) / ((p : ℝ) + 2)) ∨
      (p % 3 = 2 ∧ Even ((p - 1) / 2) ∧
        acdSubfield (cyclotomicSubfield p) G < 3 * (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 + 2))) :
    HasNormalPComplement p G := by
  by_cases hp_dvd : p ∣ Nat.card G
  · have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      obtain ⟨m, hm⟩ := hp_odd
      omega
    have hp_ne3 : p ≠ 3 := by
      intro h3
      rcases hbound with ⟨hp3_1, _⟩ | ⟨hp3_2, _, _⟩ | ⟨hp3_2, _, _⟩ |
          ⟨hp3_2, _, _⟩ | ⟨hp3_1, _⟩ | ⟨hp3_2, _, _⟩ <;> omega
    rcases hbound with ⟨hp3_1, h1⟩ | ⟨hp3_2, hev, h2⟩ | ⟨hp3_2, hodd_half, h3⟩ |
        ⟨hp3_2, hodd_half, h4⟩ | ⟨hp3_1, h5⟩ | ⟨hp3_2, hev, h6⟩
    · refine hasNormalPComplement_of_acdSubfieldPPrime_lt hodd hp (⊤ : Subfield ℂ)
        ⟨Complex.exp (2 * Real.pi * Complex.I / p),
          Complex.isPrimitiveRoot_exp p (by omega), Subfield.mem_top _⟩ ?_
      exact Or.inl ⟨⟨Complex.exp (2 * Real.pi * Complex.I / 3),
        Complex.isPrimitiveRoot_exp 3 (by norm_num), Subfield.mem_top _⟩, hp3_1, h1⟩
    · refine hasNormalPComplement_of_acdSubfieldPPrime_lt hodd hp (⊤ : Subfield ℂ)
        ⟨Complex.exp (2 * Real.pi * Complex.I / p),
          Complex.isPrimitiveRoot_exp p (by omega), Subfield.mem_top _⟩ ?_
      exact Or.inr (Or.inl ⟨⟨Complex.exp (2 * Real.pi * Complex.I / 3),
        Complex.isPrimitiveRoot_exp 3 (by norm_num), Subfield.mem_top _⟩,
        Or.inr hev, hp3_2, h2⟩)
    · refine hasNormalPComplement_of_acdSubfieldPPrime_lt hodd hp (⊤ : Subfield ℂ)
        ⟨Complex.exp (2 * Real.pi * Complex.I / p),
          Complex.isPrimitiveRoot_exp p (by omega), Subfield.mem_top _⟩ ?_
      exact Or.inr (Or.inr (Or.inl
        ⟨⟨Complex.exp (2 * Real.pi * Complex.I / (((p - 1) / 2 : ℕ) : ℝ)),
          Complex.isPrimitiveRoot_exp ((p - 1) / 2) (by omega), Subfield.mem_top _⟩,
          hodd_half, hp3_2, h3⟩))
    · obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_cyclotomicSubfield (by omega : 1 ≤ p)
      have hnk3 : ¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ cyclotomicSubfield p := by
        rintro ⟨ζ, hζ, hζk⟩
        exact not_exists_isPrimitiveRoot_cyclotomicSubfield_of_coprime (by omega : 1 ≤ p)
          (by norm_num : 2 < 3)
          ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)))
          ⟨⟨ζ, hζk⟩, hζ⟩
      refine hasNormalPComplement_of_acdSubfieldPPrime_lt hodd hp (cyclotomicSubfield p)
        ⟨ζp, hζp, ζp.2⟩ ?_
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnk3, Or.inl ?_, hp3_2, h4⟩))))
      rintro ⟨ζ, hζ, hζk⟩
      have hhalf_lt : (p - 1) / 2 < p := by omega
      have hhalf_gt2 : 2 < (p - 1) / 2 := by
        obtain ⟨m, hm⟩ := hodd_half
        omega
      exact not_exists_isPrimitiveRoot_cyclotomicSubfield_of_coprime (by omega : 1 ≤ p)
        hhalf_gt2 ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) hhalf_lt))
        ⟨⟨ζ, hζk⟩, hζ⟩
    · obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_cyclotomicSubfield (by omega : 1 ≤ p)
      have hnk3 : ¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ cyclotomicSubfield p := by
        rintro ⟨ζ, hζ, hζk⟩
        exact not_exists_isPrimitiveRoot_cyclotomicSubfield_of_coprime (by omega : 1 ≤ p)
          (by norm_num : 2 < 3)
          ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)))
          ⟨⟨ζ, hζk⟩, hζ⟩
      refine hasNormalPComplement_of_acdSubfieldPPrime_lt hodd hp (cyclotomicSubfield p)
        ⟨ζp, hζp, ζp.2⟩ ?_
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hnk3, hp3_1, h5⟩)))
    · obtain ⟨ζp, hζp⟩ := exists_isPrimitiveRoot_cyclotomicSubfield (by omega : 1 ≤ p)
      have hnk3 : ¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ 3 ∧ ζ ∈ cyclotomicSubfield p := by
        rintro ⟨ζ, hζ, hζk⟩
        exact not_exists_isPrimitiveRoot_cyclotomicSubfield_of_coprime (by omega : 1 ≤ p)
          (by norm_num : 2 < 3)
          ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)))
          ⟨⟨ζ, hζk⟩, hζ⟩
      refine hasNormalPComplement_of_acdSubfieldPPrime_lt hodd hp (cyclotomicSubfield p)
        ⟨ζp, hζp, ζp.2⟩ ?_
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnk3, Or.inr hev, hp3_2, h6⟩))))
  · exact hasNormalPComplement_of_not_dvd_card hp_dvd

end Theorem11

end Papers.arxiv_2203_12704

end
