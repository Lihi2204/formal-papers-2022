module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rauch, Markus Holzer, "On the
   Accepting State Complexity of Operations on Permutation Automata", arXiv:2208.14731,
   https://arxiv.org/abs/2208.14731, DOI: https://doi.org/10.4204/EPTCS.367.12. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14731.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_14731.Foundations
import Papers.arxiv_2208_14731.UnionRange

/-!
# Accepting State Complexity of Quotient on Unary Permutation Automata

Formalization of Section 3.7 (`main.tex:883-1028`) of Christian Rauch and Markus Holzer,
"On the Accepting State Complexity of Operations on Permutation Automata" (`arXiv:2208.14731`,
DOI: `10.4204/EPTCS.367.12`).

## Main results

* `lem_quotient_n_equal_one_construct`: **Lemma 28** (`lem:quotient-n-equal-one-construct`,
  `main.tex:912-914`) — `[1, m] ⊆ gQuotPFAUnary m 1`.
* `lem_quotient_n_equal_one_magic`: **Lemma 29** (`lem:quotient-n-equal-one-magic`,
  `main.tex:955-957`) — `[1, m] = gQuotPFAUnary m 1` for `m ≥ 1`.
* `lem_quotient_n_equal_one_construct_geq2`: **Lemma 30**
  (`lem:quotient-n-equal-one-construct-geq2`, `main.tex:985-988`) —
  `[1, m * n] ⊆ gQuotPFAUnary m n` for `n ≥ 2`.
* `lem_quotient_n_equal_one_magic_geq2`: **Lemma 31**
  (`lem:quotient-n-equal-one-magic-geq2`, `main.tex:1002-1004`) —
  `[1, m * n] = gQuotPFAUnary m n` for `m ≥ 1` and `n ≥ 1`.
* `cor_quotient`: **Corollary 32** (`cor:quotient`, `main.tex:1013-1024`) — complete
  characterization of `gQuotPFAUnary m n` for all `m, n : ℕ`, together with the separation
  `gQuotPFAUnary m n ≠ gQuotUnary m n` for all `m ≥ 1, n ≥ 1`.
-/

public section

namespace Papers.arxiv_2208_14731

open scoped Computability

/-! ### Modular characterization of the right quotient of two cyclic unary PFAs -/

private theorem exists_mul_add_mod_eq {k₁ k₂ L x y : ℕ} (hk₁ : 0 < k₁)
    (hx : x < k₁) (hmod : (L + y) % Nat.gcd k₁ k₂ = x % Nat.gcd k₁ k₂) :
    ∃ j : ℕ, (L + y + j * k₂) % k₁ = x := by
  let d := Nat.gcd k₁ k₂
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k₂ hk₁
  have hdk₁ : d ∣ k₁ := Nat.gcd_dvd_left k₁ k₂
  have hdk₂ : d ∣ k₂ := Nat.gcd_dvd_right k₁ k₂
  let a := k₁ / d
  let b := k₂ / d
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hk₁ hdk₁) hd
  have ha_mul : a * d = k₁ := Nat.div_mul_cancel hdk₁
  have hb_mul : b * d = k₂ := Nat.div_mul_cancel hdk₂
  have hcop : Nat.Coprime b a := (Nat.coprime_div_gcd_div_gcd hd).symm
  let r₀ := (L + y) % k₁
  have hr₀_lt : r₀ < k₁ := Nat.mod_lt _ hk₁
  have hr₀_mod : r₀ % d = x % d := by
    dsimp [r₀]
    rw [Nat.mod_mod_of_dvd _ hdk₁]
    exact hmod
  let c := (x + k₁ - r₀) % k₁
  have hc_dvd : d ∣ c := by
    have hdiff_dvd : d ∣ (x + k₁ - r₀) := by
      have hx_eq : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
      have hr_eq : r₀ = d * (r₀ / d) + r₀ % d := (Nat.div_add_mod r₀ d).symm
      have hsub : x + k₁ - r₀ = (x / d + a - r₀ / d) * d := by
        have hle : r₀ / d ≤ x / d + a := by
          have : r₀ / d * d ≤ (x / d + a) * d := by
            have : r₀ < k₁ := hr₀_lt
            nlinarith [Nat.div_add_mod x d, Nat.div_add_mod r₀ d, ha_mul]
          exact Nat.le_of_mul_le_mul_right this hd
        rw [Nat.sub_mul, Nat.add_mul, ha_mul]
        have h1 : x / d * d = d * (x / d) := Nat.mul_comm _ _
        have h2 : r₀ / d * d = d * (r₀ / d) := Nat.mul_comm _ _
        omega
      rw [hsub]
      exact dvd_mul_left d _
    exact (Nat.dvd_mod_iff hdk₁).mpr hdiff_dvd
  let t := c / d
  have ht_mul : t * d = c := Nat.div_mul_cancel hc_dvd
  have hbez : (1 : ℤ) = (b : ℤ) * Nat.gcdA b a + (a : ℤ) * Nat.gcdB b a := by
    have h1 := Nat.gcd_eq_gcd_ab b a
    rw [hcop.gcd_eq_one] at h1
    simpa using h1
  let u : ℕ := (Nat.gcdA b a % (a : ℤ)).toNat
  have hu_cast : (u : ℤ) = Nat.gcdA b a % (a : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  let j := t * u
  refine ⟨j, ?_⟩
  have hcong_int : (((L + y + j * k₂ : ℕ) : ℤ) - (x : ℤ)) % (k₁ : ℤ) = 0 := by
    have h1 : (((r₀ + c : ℕ) : ℤ) - (x : ℤ)) % (k₁ : ℤ) = 0 := by
      have hrc : (r₀ + c) % k₁ = x := by
        dsimp [c]
        rw [Nat.add_mod_mod]
        have : r₀ + (x + k₁ - r₀) = x + 1 * k₁ := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      have hcast : ((r₀ + c : ℕ) : ℤ) % (k₁ : ℤ) = (x : ℤ) % (k₁ : ℤ) := by
        rw [← Int.natCast_emod, hrc, ← Int.natCast_emod, Nat.mod_eq_of_lt hx]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hcast
    have h2 : (((L + y : ℕ) : ℤ) - (r₀ : ℤ)) % (k₁ : ℤ) = 0 := by
      have hcast : ((L + y : ℕ) : ℤ) % (k₁ : ℤ) = (r₀ : ℤ) % (k₁ : ℤ) := by
        rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt hr₀_lt]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hcast
    have h3 : (((j * k₂ : ℕ) : ℤ) - (c : ℤ)) % (k₁ : ℤ) = 0 := by
      have hdvd : (k₁ : ℤ) ∣ (((j * k₂ : ℕ) : ℤ) - (c : ℤ)) := by
        have hdiff : ((j * k₂ : ℕ) : ℤ) - (c : ℤ) =
            (k₁ : ℤ) * (-(t : ℤ) * ((b : ℤ) * (Nat.gcdA b a / (a : ℤ)) + Nat.gcdB b a)) := by
          have hk1 : (k₁ : ℤ) = (a : ℤ) * (d : ℤ) := by exact_mod_cast ha_mul.symm
          have hk2 : (k₂ : ℤ) = (b : ℤ) * (d : ℤ) := by exact_mod_cast hb_mul.symm
          have hc' : (c : ℤ) = (t : ℤ) * (d : ℤ) := by exact_mod_cast ht_mul.symm
          have hj' : (j : ℤ) = (t : ℤ) * (u : ℤ) := by push_cast [j]; rfl
          have hmod_eq : Nat.gcdA b a % (a : ℤ) =
              Nat.gcdA b a - (a : ℤ) * (Nat.gcdA b a / (a : ℤ)) := Int.emod_def _ _
          have h1td : (t : ℤ) * (d : ℤ) =
              ((b : ℤ) * Nat.gcdA b a + (a : ℤ) * Nat.gcdB b a) * ((t : ℤ) * (d : ℤ)) := by
            rw [← hbez, one_mul]
          rw [Nat.cast_mul, hj', hk2, hc', hk1, hu_cast, hmod_eq]
          conv_lhs => rw [h1td]
          ring
        exact ⟨-(t : ℤ) * ((b : ℤ) * (Nat.gcdA b a / (a : ℤ)) + Nat.gcdB b a), hdiff⟩
      exact Int.emod_eq_zero_of_dvd hdvd
    have hsum : (((L + y + j * k₂ : ℕ) : ℤ) - (x : ℤ)) =
        (((L + y : ℕ) : ℤ) - (r₀ : ℤ)) + (((j * k₂ : ℕ) : ℤ) - (c : ℤ)) +
          (((r₀ + c : ℕ) : ℤ) - (x : ℤ)) := by
      push_cast
      ring
    rw [hsum, Int.add_emod, h1, add_zero, Int.emod_emod, Int.add_emod, h2, h3]
    simp
  have hmod_z : ((L + y + j * k₂ : ℕ) : ℤ) % (k₁ : ℤ) = (x : ℤ) % (k₁ : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hcong_int
  have hmod_n : (L + y + j * k₂) % k₁ = x % k₁ := by
    exact_mod_cast hmod_z
  rwa [Nat.mod_eq_of_lt hx] at hmod_n

private theorem rightQuotient_cyclicPFA_eq {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (I₁ : Finset (Fin k₁)) (I₂ : Finset (Fin k₂)) :
    let d := Nat.gcd k₁ k₂
    let hd : 0 < d := Nat.gcd_pos_of_pos_left k₂ hk₁
    let Q : Finset (Fin d) := Finset.univ.filter fun r : Fin d ↦
      ∃ x ∈ I₁, ∃ y ∈ I₂, (r.val + y.val) % d = x.val % d
    rightQuotient (cyclicPFA k₁ hk₁ I₁).accepts (cyclicPFA k₂ hk₂ I₂).accepts =
      (cyclicPFA d hd Q).accepts := by
  dsimp only
  set d := Nat.gcd k₁ k₂
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k₂ hk₁
  have hdk₁ : d ∣ k₁ := Nat.gcd_dvd_left k₁ k₂
  have hdk₂ : d ∣ k₂ := Nat.gcd_dvd_right k₁ k₂
  let Q : Finset (Fin d) := Finset.univ.filter fun r : Fin d ↦
    ∃ x ∈ I₁, ∃ y ∈ I₂, (r.val + y.val) % d = x.val % d
  ext w
  rw [mem_rightQuotient, mem_cyclicPFA_accepts]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, hwv⟩
    rw [mem_cyclicPFA_accepts] at hv hwv
    refine ⟨⟨(w ++ v).length % k₁, Nat.mod_lt _ hk₁⟩, hwv,
      ⟨v.length % k₂, Nat.mod_lt _ hk₂⟩, hv, ?_⟩
    dsimp only
    rw [List.length_append, Nat.mod_mod_of_dvd _ hdk₁, Nat.add_mod, Nat.mod_mod_of_dvd _ hdk₂,
      Nat.mod_mod, ← Nat.add_mod]
  · rintro ⟨x, hx, y, hy, hmod⟩
    have hmod' : (w.length + y.val) % d = x.val % d := by
      rw [Nat.add_mod, ← Nat.mod_add_mod] at hmod
      simpa [Nat.add_mod] using hmod
    obtain ⟨j, hj⟩ := exists_mul_add_mod_eq hk₁ x.isLt hmod'
    refine ⟨List.replicate (y.val + j * k₂) (), ?_, ?_⟩
    · rw [mem_cyclicPFA_accepts, List.length_replicate]
      have hlen : (y.val + j * k₂) % k₂ = y.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]
      have hfin : (⟨(y.val + j * k₂) % k₂, Nat.mod_lt _ hk₂⟩ : Fin k₂) = y := Fin.ext hlen
      rwa [hfin]
    · rw [mem_cyclicPFA_accepts, List.length_append, List.length_replicate, ← Nat.add_assoc]
      have hfin : (⟨(w.length + y.val + j * k₂) % k₁, Nat.mod_lt _ hk₁⟩ : Fin k₁) = x :=
        Fin.ext hj
      rwa [hfin]

/-! ### Upper bound: `gQuotPFAUnary m n ⊆ [1, m * n]` for `m, n ≥ 1` -/

private theorem gQuotPFAUnary_subset_Icc {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    gQuotPFAUnary m n ⊆ Set.Icc 1 (m * n) := by
  classical
  intro r hr
  obtain ⟨L₁, L₂, h₁, h₂, hm₁, hn₂, rfl⟩ := mem_binaryOpRangePFAUnary.mp hr
  obtain ⟨k₁, hk₁, I₁, hmin₁, hacc₁⟩ := (isPRegular_unary_iff_exists_minimal_cyclicPFA L₁).mp h₁
  obtain ⟨k₂, hk₂, I₂, hmin₂, hacc₂⟩ := (isPRegular_unary_iff_exists_minimal_cyclicPFA L₂).mp h₂
  have hcard₁ : I₁.card = m := by
    rw [← cyclicPFA_acceptCount k₁ hk₁ I₁, ← asc_eq_acceptCount_of_isMinimal hmin₁ hacc₁, hm₁]
  have hcard₂ : I₂.card = n := by
    rw [← cyclicPFA_acceptCount k₂ hk₂ I₂, ← asc_eq_acceptCount_of_isMinimal hmin₂ hacc₂, hn₂]
  have hI₁ne : I₁.Nonempty := Finset.card_pos.mp (by omega)
  have hI₂ne : I₂.Nonempty := Finset.card_pos.mp (by omega)
  let d := Nat.gcd k₁ k₂
  have hd : 0 < d := Nat.gcd_pos_of_pos_left k₂ hk₁
  let Q : Finset (Fin d) := Finset.univ.filter fun q : Fin d ↦
    ∃ x ∈ I₁, ∃ y ∈ I₂, (q.val + y.val) % d = x.val % d
  have hquot : rightQuotient L₁ L₂ = (cyclicPFA d hd Q).accepts := by
    rw [← hacc₁, ← hacc₂]
    exact rightQuotient_cyclicPFA_eq hk₁ hk₂ I₁ I₂
  rw [hquot]
  refine ⟨?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hI₁ne
    obtain ⟨y₀, hy₀⟩ := hI₂ne
    let q₀ : Fin d := ⟨(x₀.val % d + d - y₀.val % d) % d, Nat.mod_lt _ hd⟩
    have hq₀ : q₀ ∈ Q := by
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨x₀, hx₀, y₀, hy₀, ?_⟩
      dsimp only [q₀]
      rw [Nat.mod_add_mod]
      have hy_lt : y₀.val % d < d := Nat.mod_lt _ hd
      have h1 : x₀.val % d + d - y₀.val % d + y₀.val =
          (x₀.val % d + y₀.val / d * d) + 1 * d := by
        have hdm := Nat.div_add_mod y₀.val d
        rw [Nat.mul_comm] at hdm
        omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hreg : (cyclicPFA d hd Q).accepts.IsRegular :=
      (cyclicPFA_accepts_isPRegular d hd Q).isRegular
    refine one_le_acceptingStateComplexity hreg ⟨List.replicate q₀.val (), ?_⟩
    rw [mem_cyclicPFA_accepts, List.length_replicate]
    have hfin : (⟨q₀.val % d, Nat.mod_lt _ hd⟩ : Fin d) = q₀ :=
      Fin.ext (Nat.mod_eq_of_lt q₀.isLt)
    rwa [hfin]
  · let φ : Fin k₁ × Fin k₂ → Fin d := fun p ↦
      ⟨(p.1.val % d + d - p.2.val % d) % d, Nat.mod_lt _ hd⟩
    have hQsub : Q ⊆ (I₁ ×ˢ I₂).image φ := by
      intro q hq
      obtain ⟨x, hx, y, hy, hmod⟩ := (Finset.mem_filter.mp hq).2
      refine Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
      ext
      dsimp only [φ]
      have hx_lt : x.val % d < d := Nat.mod_lt _ hd
      have hy_lt : y.val % d < d := Nat.mod_lt _ hd
      have hq_lt : q.val < d := q.isLt
      have hmod' : (q.val + y.val % d) % d = x.val % d := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        exact hmod
      by_cases hsum : q.val + y.val % d < d
      · rw [Nat.mod_eq_of_lt hsum] at hmod'
        have : x.val % d + d - y.val % d = q.val + 1 * d := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq_lt]
      · have hsub : q.val + y.val % d = (q.val + y.val % d - d) + 1 * d := by omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod'
        have : x.val % d + d - y.val % d = q.val := by omega
        rw [this, Nat.mod_eq_of_lt hq_lt]
    calc
      acceptingStateComplexity (cyclicPFA d hd Q).accepts
          ≤ acceptCount (cyclicPFA d hd Q) := acceptingStateComplexity_le (cyclicPFA d hd Q)
      _ = Q.card := cyclicPFA_acceptCount d hd Q
      _ ≤ ((I₁ ×ˢ I₂).image φ).card := Finset.card_le_card hQsub
      _ ≤ (I₁ ×ˢ I₂).card := Finset.card_image_le
      _ = m * n := by rw [Finset.card_product, hcard₁, hcard₂]

/-! ### Lower bound: lifting modulo `d` to minimal cyclic PFAs -/

private theorem lift_finset_to_minimal_cyclicPFA {d m u : ℕ} (hd : 0 < d) (S : Finset (Fin d))
    (h0S : ⟨0, hd⟩ ∈ S) (hSm : S.card ≤ m) (hu : m - S.card + 3 ≤ u) :
    ∃ I : Finset (Fin (u * d)),
      IsMinimalDFA (cyclicPFA (u * d) (Nat.mul_pos (by omega) hd) I) ∧
      I.card = m ∧
      ∀ r : Fin d, (∃ x ∈ I, x.val % d = r.val) ↔ r ∈ S := by
  classical
  have hu_pos : 0 < u := by omega
  let k := u * d
  have hk : 0 < k := Nat.mul_pos hu_pos hd
  let p := m - S.card
  let I₀ : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦
    ∃ h : x.val < d, (⟨x.val, h⟩ : Fin d) ∈ S
  let I₁ : Finset (Fin k) := Finset.univ.filter fun x : Fin k ↦
    1 ≤ x.val / d ∧ x.val / d ≤ p ∧ x.val % d = 0
  let I : Finset (Fin k) := I₀ ∪ I₁
  have hdisj : Disjoint I₀ I₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    obtain ⟨hlt, _⟩ := (Finset.mem_filter.mp hx₀).2
    have hge1 := (Finset.mem_filter.mp hx₁).2.1
    have : x.val / d = 0 := Nat.div_eq_of_lt hlt
    omega
  have hcard₀ : I₀.card = S.card := by
    let f : Fin d → Fin k := fun r ↦
      ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_mul_of_pos_left d hu_pos)⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Fin.ext (by simpa [f] using congrArg Fin.val hab)
    have hI₀_eq : I₀ = S.image f := by
      ext x
      simp only [I₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hlt, hmem⟩
        exact ⟨⟨x.val, hlt⟩, hmem, Fin.ext rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact ⟨r.isLt, hr⟩
    rw [hI₀_eq, Finset.card_image_of_injective _ hf_inj]
  have hcard₁ : I₁.card = p := by
    let g : Fin p → Fin k := fun t ↦
      ⟨(t.val + 1) * d, Nat.mul_lt_mul_of_pos_right (by omega) hd⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hval : (a.val + 1) * d = (b.val + 1) * d := congrArg Fin.val hab
      have h1 : a.val + 1 = b.val + 1 := Nat.eq_of_mul_eq_mul_right hd hval
      exact Fin.ext (by omega)
    have hI₁_eq : I₁ = Finset.univ.image g := by
      ext x
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2, hmod⟩
        refine ⟨⟨x.val / d - 1, by omega⟩, ?_⟩
        ext
        dsimp only [g]
        have hdiv := Nat.div_add_mod x.val d
        have hsub : x.val / d - 1 + 1 = x.val / d := by omega
        rw [hsub, Nat.mul_comm]
        omega
      · rintro ⟨t, rfl⟩
        dsimp only [g]
        rw [Nat.mul_div_cancel _ hd, Nat.mul_mod_left]
        exact ⟨by omega, by omega, rfl⟩
    rw [hI₁_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hcardI : I.card = m := by
    rw [Finset.card_union_of_disjoint hdisj, hcard₀, hcard₁]
    omega
  have hproj : ∀ r : Fin d, (∃ x ∈ I, x.val % d = r.val) ↔ r ∈ S := by
    intro r
    constructor
    · rintro ⟨x, hx, hmod⟩
      rcases Finset.mem_union.mp hx with hx₀ | hx₁
      · obtain ⟨hlt, hmem⟩ := (Finset.mem_filter.mp hx₀).2
        rw [Nat.mod_eq_of_lt hlt] at hmod
        have : r = ⟨x.val, hlt⟩ := Fin.ext hmod.symm
        rwa [this]
      · have h0 := (Finset.mem_filter.mp hx₁).2.2.2
        have : r = ⟨0, hd⟩ := Fin.ext (hmod.symm.trans h0)
        rwa [this]
    · intro hr
      refine ⟨⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_mul_of_pos_left d hu_pos)⟩, ?_,
        Nat.mod_eq_of_lt r.isLt⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt, hr⟩)
  have hpu : p + 3 ≤ u := hu
  have hmult_in : ∀ b : ℕ, (hb : b ≤ p) →
      (⟨b * d, Nat.mul_lt_mul_of_pos_right (by omega : b < u) hd⟩ : Fin k) ∈ I := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hd], ?_⟩)
      simpa using h0S
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rw [Nat.mul_div_cancel _ hd, Nat.mul_mod_left]
      exact ⟨by omega, hb, rfl⟩
  let maxS : Fin d := S.max' ⟨⟨0, hd⟩, h0S⟩
  let M : ℕ := if p = 0 then maxS.val else p * d
  have hM_lt : M + 1 < k := by
    by_cases hp0 : p = 0
    · simp only [M, hp0, ite_true]
      have h1 : maxS.val + 1 ≤ d := maxS.isLt
      have h2 : d < u * d := by
        calc
          d = 1 * d := (Nat.one_mul d).symm
          _ < u * d := Nat.mul_lt_mul_of_pos_right (by omega) hd
      dsimp only [k]
      omega
    · simp only [M, hp0, ite_false]
      have h3 : (p + 2) * d ≤ u * d := Nat.mul_le_mul_right d (by omega)
      dsimp only [k]
      nlinarith
  have hM_in : (⟨M, by omega⟩ : Fin k) ∈ I := by
    by_cases hp0 : p = 0
    · simp only [M, hp0, ite_true]
      exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, maxS.isLt, Finset.max'_mem S ⟨⟨0, hd⟩, h0S⟩⟩)
    · simp only [M, hp0, ite_false]
      exact hmult_in p le_rfl
  have hI_le_M : ∀ x : Fin k, x ∈ I → x.val ≤ M := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx₀ | hx₁
    · obtain ⟨hlt, hmem⟩ := (Finset.mem_filter.mp hx₀).2
      have hle_max : x.val ≤ maxS.val := Finset.le_max' S ⟨x.val, hlt⟩ hmem
      by_cases hp0 : p = 0
      · simp only [M, hp0, ite_true]; exact hle_max
      · simp only [M, hp0, ite_false]
        have : d ≤ p * d := Nat.le_mul_of_pos_left d (by omega)
        omega
    · obtain ⟨h1, h2, hmod⟩ := (Finset.mem_filter.mp hx₁).2
      have hp0 : p ≠ 0 := by omega
      simp only [M, hp0, ite_false]
      have hdiv := Nat.div_add_mod x.val d
      have hle : x.val / d * d ≤ p * d := Nat.mul_le_mul_right d h2
      nlinarith
  let q₀ : Fin k := ⟨M + 1, hM_lt⟩
  let Z : ℕ := k - (M + 1)
  have hZ_ge : 2 * d ≤ Z := by
    have hM_le : M + 1 ≤ (p + 1) * d := by
      by_cases hp0 : p = 0
      · simp only [M, hp0, ite_true]
        have := maxS.isLt
        nlinarith
      · simp only [M, hp0, ite_false]
        nlinarith
    have hu_le : (p + 3) * d ≤ u * d := Nat.mul_le_mul_right d hu
    have hadd : 2 * d + (M + 1) ≤ u * d := by nlinarith
    dsimp only [Z, k]
    omega
  have hshift0 : ∀ x : Fin k, cyclicShift hk 0 x = x := fun x ↦
    Fin.ext (by rw [cyclicShift_val, Nat.add_zero, Nat.mod_eq_of_lt x.isLt])
  have hmin : IsMinimalDFA (cyclicPFA k hk I) := by
    refine cyclicPFA_isMinimal_of_unique_bounded_zero_run hk I Z q₀ ⟨?_, ?_, ?_⟩ ?_
    · have hpred : cyclicShift hk (k - 1) q₀ = ⟨M, by omega⟩ := by
        ext
        rw [cyclicShift_val]
        have : M + 1 + (k - 1) = M + 1 * k := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hpred]
      exact hM_in
    · intro r hr hmem
      have hlt : M + 1 + r < k := by omega
      have hval : (cyclicShift hk r q₀).val = M + 1 + r := by
        rw [cyclicShift_val]
        exact Nat.mod_eq_of_lt hlt
      have hle := hI_le_M _ hmem
      omega
    · have hend : cyclicShift hk Z q₀ = ⟨0, hk⟩ := by
        ext
        rw [cyclicShift_val]
        have : M + 1 + Z = k := by omega
        rw [this, Nat.mod_self]
      rw [hend]
      simpa using hmult_in 0 (Nat.zero_le p)
    · intro q ⟨hpred, hzero, _⟩
      have hq_ne0 : q.val ≠ 0 := by
        intro hq0
        have h0_in : q ∈ I := by
          have : q = ⟨0, hk⟩ := Fin.ext hq0
          rw [this]
          simpa using hmult_in 0 (Nat.zero_le p)
        exact hzero 0 (by omega) (by rw [hshift0]; exact h0_in)
      have hpred_val : (cyclicShift hk (k - 1) q).val = q.val - 1 := by
        rw [cyclicShift_val]
        have : q.val + (k - 1) = (q.val - 1) + 1 * k := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hq_le : q.val ≤ M + 1 := by
        have := hI_le_M _ hpred
        omega
      by_contra hne
      have hq_le_M : q.val ≤ M := by
        have : q.val ≠ M + 1 := fun h ↦ hne (Fin.ext h)
        omega
      by_cases hlt_pd : q.val < p * d
      · let b := q.val / d + 1
        have hb_le : b ≤ p := by
          have : q.val / d < p := (Nat.div_lt_iff_lt_mul hd).mpr hlt_pd
          omega
        let r := b * d - q.val
        have hbd_gt : q.val < b * d := by
          have := Nat.div_add_mod q.val d
          have := Nat.mod_lt q.val hd
          dsimp [b]
          nlinarith
        have hr_le : r ≤ d := by
          have hdiv := Nat.div_add_mod q.val d
          have hmul : b * d = d * (q.val / d) + d := by dsimp [b]; ring
          dsimp [r]
          omega
        have hr_lt : r < Z := by omega
        have hshift : cyclicShift hk r q =
            ⟨b * d, Nat.mul_lt_mul_of_pos_right (by omega : b < u) hd⟩ := by
          ext
          rw [cyclicShift_val]
          have : q.val + r = b * d := by omega
          rw [this, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right (by omega : b < u) hd)]
        exact hzero r hr_lt (by rw [hshift]; exact hmult_in b hb_le)
      · by_cases hp0 : p = 0
        · simp only [M, hp0, ite_true] at hq_le_M
          let r := maxS.val - q.val
          have hr_lt : r < Z := by
            have := maxS.isLt
            omega
          have hshift : cyclicShift hk r q = ⟨M, by omega⟩ := by
            ext
            rw [cyclicShift_val]
            simp only [M, hp0, ite_true]
            have : q.val + r = maxS.val := by omega
            rw [this, Nat.mod_eq_of_lt (lt_of_lt_of_le maxS.isLt (Nat.le_mul_of_pos_left d hu_pos))]
          exact hzero r hr_lt (by rw [hshift]; exact hM_in)
        · simp only [M, hp0, ite_false] at hq_le_M
          have hq_eq : q = ⟨p * d, Nat.mul_lt_mul_of_pos_right (by omega : p < u) hd⟩ :=
            Fin.ext (by dsimp only; omega)
          exact hzero 0 (by omega) (by rw [hshift0, hq_eq]; exact hmult_in p le_rfl)
  exact ⟨I, hmin, hcardI, hproj⟩

private theorem Icc_subset_gQuotPFAUnary (m n : ℕ) :
    Set.Icc 1 (m * n) ⊆ gQuotPFAUnary m n := by
  classical
  intro α hα
  have hα1 : 1 ≤ α := hα.1
  have hαmn : α ≤ m * n := hα.2
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    rw [this, Nat.zero_mul] at hαmn
    omega
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    rw [this, Nat.mul_zero] at hαmn
    omega
  let d := m * n + 1
  have hd : 0 < d := by omega
  have hα_lt_d : α < d := by omega
  have hsumset : ∃ X Y : Finset (Fin d),
      ⟨0, hd⟩ ∈ X ∧ ⟨0, hd⟩ ∈ Y ∧ X.card ≤ m ∧ Y.card ≤ n ∧
      ∀ z : Fin d, (∃ x ∈ X, ∃ y ∈ Y, (x.val + y.val) % d = z.val) ↔ z.val < α := by
    by_cases hle : α ≤ n
    · refine ⟨{⟨0, hd⟩}, Finset.univ.filter (fun y : Fin d ↦ y.val < α),
        by simp, by simp; omega, by simp [hm], ?_, ?_⟩
      · have hcard : (Finset.univ.filter fun y : Fin d ↦ y.val < α).card = α := by
          let f : Fin α → Fin d := fun i ↦ ⟨i.val, by omega⟩
          have hfinj : Function.Injective f := fun a b h ↦
            Fin.ext (by simpa [f] using congrArg Fin.val h)
          have heq : Finset.univ.filter (fun y : Fin d ↦ y.val < α) = Finset.univ.image f := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hy; exact ⟨⟨y.val, hy⟩, Fin.ext rfl⟩
            · rintro ⟨i, rfl⟩; exact i.isLt
          rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
        omega
      · intro z
        simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, rfl, y, hy, hmod⟩
          dsimp only at hmod
          rw [Nat.zero_add, Nat.mod_eq_of_lt y.isLt] at hmod
          omega
        · intro hz
          refine ⟨⟨0, hd⟩, rfl, z, hz, ?_⟩
          simp [Nat.mod_eq_of_lt z.isLt]
    · have hn_lt : n < α := by omega
      let q := (α - 1) / n
      have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hqm : q < m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hqn_lt : q * n < α := by
        have hmul : (α - 1) / n * n ≤ α - 1 := Nat.div_mul_le_self (α - 1) n
        dsimp only [q]
        omega
      have hα_le_qn : α ≤ (q + 1) * n := by
        have hlt := Nat.lt_mul_div_succ (α - 1) (by omega : 0 < n)
        rw [Nat.mul_comm] at hlt
        dsimp only [q]
        omega
      let fX : Fin q → Fin d := fun i ↦ ⟨i.val * n, by nlinarith [i.isLt]⟩
      let X : Finset (Fin d) := Finset.univ.image fX ∪ {⟨α - n, by omega⟩}
      let Y : Finset (Fin d) := Finset.univ.filter (fun y : Fin d ↦ y.val < n)
      refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _,
          Fin.ext (by simp [fX])⟩)
      · simp [Y]; omega
      · calc
          X.card ≤ (Finset.univ.image fX).card + ({⟨α - n, by omega⟩} : Finset (Fin d)).card :=
            Finset.card_union_le _ _
          _ ≤ (Finset.univ : Finset (Fin q)).card + 1 := by
            rw [Finset.card_singleton]
            exact Nat.add_le_add_right Finset.card_image_le 1
          _ = q + 1 := by simp
          _ ≤ m := by omega
      · have hcardY : Y.card = n := by
          let f : Fin n → Fin d := fun i ↦ ⟨i.val, by nlinarith [i.isLt]⟩
          have hfinj : Function.Injective f := fun a b h ↦
            Fin.ext (by simpa [f] using congrArg Fin.val h)
          have heq : Y = Finset.univ.image f := by
            ext y
            simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hy; exact ⟨⟨y.val, hy⟩, Fin.ext rfl⟩
            · rintro ⟨i, rfl⟩; exact i.isLt
          rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
        omega
      · intro z
        constructor
        · rintro ⟨x, hx, y, hy, hmod⟩
          have hy_lt : y.val < n := (Finset.mem_filter.mp hy).2
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
            have hsum_lt : i.val * n + y.val < α := by
              have : (i.val + 1) * n ≤ q * n := Nat.mul_le_mul_right n (by omega)
              nlinarith
            dsimp only [fX] at hmod
            rw [Nat.mod_eq_of_lt (by omega)] at hmod
            omega
          · have hx_eq := Finset.mem_singleton.mp hx2
            subst hx_eq
            dsimp only at hmod
            rw [Nat.mod_eq_of_lt (by omega)] at hmod
            omega
        · intro hz
          by_cases hz_lt : z.val < q * n
          · have hdiv_lt : z.val / n < q := (Nat.div_lt_iff_lt_mul (by omega)).mpr hz_lt
            refine ⟨fX ⟨z.val / n, hdiv_lt⟩,
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨z.val / n, hdiv_lt⟩,
                Finset.mem_univ _, rfl⟩),
              ⟨z.val % n, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by nlinarith)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ (by omega)⟩, ?_⟩
            dsimp only [fX]
            have heq : z.val / n * n + z.val % n = z.val := by
              rw [Nat.mul_comm]
              exact Nat.div_add_mod z.val n
            rw [heq, Nat.mod_eq_of_lt z.isLt]
          · have hqadd : (q + 1) * n = q * n + n := by ring
            have hge : α - n ≤ z.val := by omega
            have hsub_lt : z.val - (α - n) < n := by omega
            refine ⟨⟨α - n, by omega⟩, Finset.mem_union_right _ (Finset.mem_singleton_self _),
              ⟨z.val - (α - n), by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub_lt⟩, ?_⟩
            dsimp only
            have heq : α - n + (z.val - (α - n)) = z.val := by omega
            rw [heq, Nat.mod_eq_of_lt z.isLt]
  obtain ⟨X, Y, h0X, h0Y, hXm, hYn, hXY⟩ := hsumset
  let negFin : Fin d → Fin d := fun y ↦ ⟨(d - y.val) % d, Nat.mod_lt _ hd⟩
  have hneg_inj : Function.Injective negFin := by
    intro a b hab
    have hval : (d - a.val) % d = (d - b.val) % d := congrArg Fin.val hab
    ext
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · omega
    · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  let Y_neg : Finset (Fin d) := Y.image negFin
  have h0Yneg : ⟨0, hd⟩ ∈ Y_neg := by
    refine Finset.mem_image.mpr ⟨⟨0, hd⟩, h0Y, Fin.ext ?_⟩
    simp [negFin]
  have hYneg_card : Y_neg.card ≤ n := by
    rw [Finset.card_image_of_injective _ hneg_inj]
    exact hYn
  let u := m + 3
  let v := (n + 3) * u + 1
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by dsimp [v]; omega
  have hcop_uv : Nat.Coprime u v := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : Nat.gcd u v ∣ u := Nat.gcd_dvd_left u v
    have h2 : Nat.gcd u v ∣ v := Nat.gcd_dvd_right u v
    have h3 : Nat.gcd u v ∣ (n + 3) * u := dvd_mul_of_dvd_right h1 (n + 3)
    have h4 : Nat.gcd u v ∣ 1 := (Nat.dvd_add_right h3).mp h2
    exact Nat.eq_one_of_dvd_one h4
  have hgcd_eq : Nat.gcd (u * d) (v * d) = d := by
    rw [Nat.gcd_mul_right, hcop_uv.gcd_eq_one, Nat.one_mul]
  have hv_ge : n - Y_neg.card + 3 ≤ v := by
    have : n + 3 ≤ (n + 3) * u := Nat.le_mul_of_pos_right (n + 3) hu_pos
    dsimp [v]
    omega
  obtain ⟨I₁, hmin₁, hcard₁, hproj₁⟩ :=
    lift_finset_to_minimal_cyclicPFA hd X h0X hXm (by omega : m - X.card + 3 ≤ u)
  obtain ⟨I₂, hmin₂, hcard₂, hproj₂⟩ :=
    lift_finset_to_minimal_cyclicPFA hd Y_neg h0Yneg hYneg_card hv_ge
  have hk₁ : 0 < u * d := Nat.mul_pos hu_pos hd
  have hk₂ : 0 < v * d := Nat.mul_pos hv_pos hd
  refine mem_binaryOpRangePFAUnary.mpr
    ⟨(cyclicPFA (u * d) hk₁ I₁).accepts, (cyclicPFA (v * d) hk₂ I₂).accepts,
      cyclicPFA_accepts_isPRegular _ _ _, cyclicPFA_accepts_isPRegular _ _ _,
      by rw [asc_eq_acceptCount_of_isMinimal hmin₁ rfl, cyclicPFA_acceptCount, hcard₁],
      by rw [asc_eq_acceptCount_of_isMinimal hmin₂ rfl, cyclicPFA_acceptCount, hcard₂], ?_⟩
  let Q_α : Finset (Fin d) := Finset.univ.filter (fun z : Fin d ↦ z.val < α)
  have hquot_eq : rightQuotient (cyclicPFA (u * d) hk₁ I₁).accepts
      (cyclicPFA (v * d) hk₂ I₂).accepts = (cyclicPFA d hd Q_α).accepts := by
    rw [rightQuotient_cyclicPFA_eq hk₁ hk₂ I₁ I₂]
    ext w
    rw [mem_cyclicPFA_accepts, mem_cyclicPFA_accepts]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q_α]
    rw [← hXY ⟨w.length % d, Nat.mod_lt _ hd⟩]
    constructor
    · rintro ⟨x, hx, y, hy, hmod⟩
      have hx' : (⟨x.val % d, Nat.mod_lt _ hd⟩ : Fin d) ∈ X :=
        (hproj₁ _).mp ⟨x, hx, rfl⟩
      have hy' : (⟨y.val % d, Nat.mod_lt _ hd⟩ : Fin d) ∈ Y_neg :=
        (hproj₂ _).mp ⟨y, hy, rfl⟩
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := Finset.mem_image.mp hy'
      refine ⟨⟨x.val % d, Nat.mod_lt _ hd⟩, hx', y₀, hy₀, ?_⟩
      dsimp only
      have hy_val : y.val % d = (d - y₀.val) % d := congrArg Fin.val hy₀_eq.symm
      rw [hgcd_eq] at hmod
      have h1 : (w.length % d + (d - y₀.val) % d) % d = x.val % d := by
        rw [Nat.add_mod, ← hy_val, Nat.mod_mod]
        simpa [Nat.add_mod] using hmod
      have h2 : (x.val % d + y₀.val) % d = w.length % d := by
        rw [← h1, Nat.mod_add_mod, Nat.add_assoc]
        by_cases hy0 : y₀.val = 0
        · simp [hy0]
        · rw [Nat.mod_eq_of_lt (by omega : d - y₀.val < d)]
          have : d - y₀.val + y₀.val = 1 * d := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_mod]
      exact h2
    · rintro ⟨x₀, hx₀, y₀, hy₀, hmod⟩
      obtain ⟨x, hx, hx_mod⟩ := (hproj₁ x₀).mpr hx₀
      obtain ⟨y, hy, hy_mod⟩ := (hproj₂ (negFin y₀)).mpr (Finset.mem_image.mpr ⟨y₀, hy₀, rfl⟩)
      refine ⟨x, hx, y, hy, ?_⟩
      rw [hgcd_eq, hx_mod]
      have hy_val : y.val % d = (d - y₀.val) % d := hy_mod
      rw [Nat.add_mod, hy_val, Nat.mod_mod, ← Nat.add_mod]
      dsimp only at hmod
      rw [Nat.add_mod, ← hmod, Nat.mod_add_mod, Nat.add_assoc]
      by_cases hy0 : y₀.val = 0
      · simp [hy0, Nat.mod_eq_of_lt x₀.isLt]
      · rw [Nat.mod_eq_of_lt (by omega : d - y₀.val < d)]
        have : y₀.val + (d - y₀.val) = 1 * d := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x₀.isLt]
  rw [hquot_eq]
  have hminQ : IsMinimalDFA (cyclicPFA d hd Q_α) :=
    cyclicPFA_isMinimal_of_block hd Q_α α (by omega) hα_lt_d (fun q ↦ by simp [Q_α])
  rw [asc_eq_acceptCount_of_isMinimal hminQ rfl, cyclicPFA_acceptCount]
  let f : Fin α → Fin d := fun i ↦ ⟨i.val, by omega⟩
  have hfinj : Function.Injective f := fun a b h ↦
    Fin.ext (by simpa [f] using congrArg Fin.val h)
  have hQ_eq : Q_α = Finset.univ.image f := by
    ext z
    simp only [Q_α, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz; exact ⟨⟨z.val, hz⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.isLt
  rw [hQ_eq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

/-! ### Finite unary interval witness for `0 ∈ gQuotUnary m n` -/

private def unaryIntervalLang (a len : ℕ) : Language Unit :=
  { w : List Unit | a ≤ w.length ∧ w.length < a + len }

private def unaryIntervalDFA (a len : ℕ) : DFA Unit (Fin (a + len + 1)) where
  step q _ := if h : q.val < a + len then ⟨q.val + 1, by omega⟩ else ⟨a + len, by omega⟩
  start := ⟨0, by omega⟩
  accept := { q : Fin (a + len + 1) | a ≤ q.val ∧ q.val < a + len }

private theorem unaryIntervalDFA_eval (a len : ℕ) (w : List Unit) :
    (unaryIntervalDFA a len).eval w = ⟨min w.length (a + len), by omega⟩ := by
  have hev : ∀ (q : Fin (a + len + 1)) (u : List Unit),
      (unaryIntervalDFA a len).evalFrom q u = ⟨min (q.val + u.length) (a + len), by omega⟩ := by
    intro q u
    induction u generalizing q with
    | nil =>
      ext
      simp only [DFA.evalFrom_nil, List.length_nil, Nat.add_zero]
      omega
    | cons _ t ih =>
      rw [DFA.evalFrom_cons, ih]
      ext
      dsimp only [unaryIntervalDFA]
      split_ifs <;> simp only [List.length_cons] <;> omega
  simpa [DFA.eval, unaryIntervalDFA] using hev ⟨0, by omega⟩ w

private theorem unaryIntervalLang_asc (a len : ℕ) :
    (unaryIntervalLang a len).IsRegular ∧
      acceptingStateComplexity (unaryIntervalLang a len) = len := by
  have hacc : (unaryIntervalDFA a len).accepts = unaryIntervalLang a len := by
    ext w
    rw [DFA.mem_accepts, unaryIntervalDFA_eval]
    change (a ≤ min w.length (a + len) ∧ min w.length (a + len) < a + len) ↔
      (a ≤ w.length ∧ w.length < a + len)
    omega
  have hreg : (unaryIntervalLang a len).IsRegular :=
    Language.isRegular_iff.mpr ⟨Fin (a + len + 1), inferInstance, unaryIntervalDFA a len, hacc⟩
  refine ⟨hreg, le_antisymm ?_ ?_⟩
  · calc
      acceptingStateComplexity (unaryIntervalLang a len)
          ≤ acceptCount (unaryIntervalDFA a len) := by
            rw [← hacc]
            exact acceptingStateComplexity_le (unaryIntervalDFA a len)
      _ = len := by
        rw [acceptCount_eq]
        let f : Fin len → (unaryIntervalDFA a len).accept := fun i ↦
          ⟨⟨a + i.val, by omega⟩, by change a ≤ a + i.val ∧ a + i.val < a + len; omega⟩
        have hbij : Function.Bijective f := by
          constructor
          · intro i j hij
            have hval : a + i.val = a + j.val := congrArg (fun x ↦ x.1.val) hij
            exact Fin.ext (by omega)
          · rintro ⟨q, hq1, hq2⟩
            exact ⟨⟨q.val - a, by omega⟩, Subtype.ext (Fin.ext (by dsimp [f]; omega))⟩
        rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card,
          Fintype.card_fin]
  · let wOf : Fin len → List Unit := fun i ↦ List.replicate (a + i.val) ()
    have hwOf_inj : Function.Injective wOf := by
      intro i j hij
      have hlen := congrArg List.length hij
      simp only [wOf, List.length_replicate] at hlen
      exact Fin.ext (by omega)
    let S : Finset (List Unit) := Finset.univ.image wOf
    have hcardS : S.card = len := by
      rw [Finset.card_image_of_injective _ hwOf_inj, Finset.card_univ, Fintype.card_fin]
    calc
      len = S.card := hcardS.symm
      _ ≤ acceptingStateComplexity (unaryIntervalLang a len) := ?_
    refine card_le_acceptingStateComplexity_of_distinguishable hreg S ?_ ?_
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      change a ≤ (wOf i).length ∧ (wOf i).length < a + len
      simp only [wOf, List.length_replicate]
      omega
    · intro w₁ hw₁ w₂ hw₂ hne hEq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw₂
      have hij : i.val ≠ j.val := fun h ↦ hne (by rw [Fin.ext h])
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · let v := List.replicate (len - 1 - i.val) ()
        have hiff : v ∈ (unaryIntervalLang a len).leftQuotient (wOf i) ↔
            v ∈ (unaryIntervalLang a len).leftQuotient (wOf j) := by rw [hEq]
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient] at hiff
        have hL : wOf i ++ v ∈ unaryIntervalLang a len := by
          change a ≤ (wOf i ++ v).length ∧ (wOf i ++ v).length < a + len
          simp only [wOf, v, List.length_append, List.length_replicate]
          omega
        have hR := hiff.mp hL
        change a ≤ (wOf j ++ v).length ∧ (wOf j ++ v).length < a + len at hR
        simp only [wOf, v, List.length_append, List.length_replicate] at hR
        omega
      · let v := List.replicate (len - 1 - j.val) ()
        have hiff : v ∈ (unaryIntervalLang a len).leftQuotient (wOf i) ↔
            v ∈ (unaryIntervalLang a len).leftQuotient (wOf j) := by rw [hEq]
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient] at hiff
        have hR : wOf j ++ v ∈ unaryIntervalLang a len := by
          change a ≤ (wOf j ++ v).length ∧ (wOf j ++ v).length < a + len
          simp only [wOf, v, List.length_append, List.length_replicate]
          omega
        have hL := hiff.mpr hR
        change a ≤ (wOf i ++ v).length ∧ (wOf i ++ v).length < a + len at hL
        simp only [wOf, v, List.length_append, List.length_replicate] at hL
        omega

/-! ### Lemmas 28–31 and Corollary 32 (`main.tex:912-1024`) -/

/-- **Lemma 28** (`lem:quotient-n-equal-one-construct`, `main.tex:912-914`):
`[1, m] ⊆ gQuotPFAUnary m 1`. -/
theorem lem_quotient_n_equal_one_construct (m : ℕ) :
    Set.Icc 1 m ⊆ gQuotPFAUnary m 1 := by
  simpa using Icc_subset_gQuotPFAUnary m 1

/-- **Lemma 29** (`lem:quotient-n-equal-one-magic`, `main.tex:955-957`):
For every `m ≥ 1`, `[1, m] = gQuotPFAUnary m 1`. -/
theorem lem_quotient_n_equal_one_magic {m : ℕ} (hm : 1 ≤ m) :
    Set.Icc 1 m = gQuotPFAUnary m 1 :=
  Set.Subset.antisymm (lem_quotient_n_equal_one_construct m)
    (by simpa using gQuotPFAUnary_subset_Icc hm le_rfl)

/-- **Lemma 30** (`lem:quotient-n-equal-one-construct-geq2`, `main.tex:985-988`):
For all `m, n : ℕ` (in particular `n ≥ 2`), `[1, m * n] ⊆ gQuotPFAUnary m n`. -/
theorem lem_quotient_n_equal_one_construct_geq2 (m n : ℕ) :
    Set.Icc 1 (m * n) ⊆ gQuotPFAUnary m n :=
  Icc_subset_gQuotPFAUnary m n

/-- **Lemma 31** (`lem:quotient-n-equal-one-magic-geq2`, `main.tex:1002-1004`):
For every `m ≥ 1` and `n ≥ 1`, `[1, m * n] = gQuotPFAUnary m n`. -/
theorem lem_quotient_n_equal_one_magic_geq2 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Set.Icc 1 (m * n) = gQuotPFAUnary m n :=
  Set.Subset.antisymm (Icc_subset_gQuotPFAUnary m n) (gQuotPFAUnary_subset_Icc hm hn)

/-- **Corollary 32** (`cor:quotient`, `main.tex:1013-1024`):
Complete characterization of `gQuotPFAUnary m n` for all `m, n : ℕ`, together with the separation
`gQuotPFAUnary m n ≠ gQuotUnary m n` for all `m ≥ 1` and `n ≥ 1`. -/
theorem cor_quotient :
    (∀ m n : ℕ, gQuotPFAUnary m n = if m = 0 ∨ n = 0 then {0} else Set.Icc 1 (m * n)) ∧
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → gQuotPFAUnary m n ≠ gQuotUnary m n) := by
  have hchar : ∀ m n : ℕ,
      gQuotPFAUnary m n = if m = 0 ∨ n = 0 then {0} else Set.Icc 1 (m * n) := by
    intro m n
    split_ifs with h0
    · ext r
      simp only [mem_binaryOpRangePFAUnary, Set.mem_singleton_iff]
      constructor
      · rintro ⟨L₁, L₂, h₁, h₂, hm₁, hn₂, rfl⟩
        rcases h0 with rfl | rfl
        · have hL₁ : L₁ = 0 := (acceptingStateComplexity_eq_zero_iff h₁.isRegular).mp hm₁
          rw [hL₁, rightQuotient_zero_left, acceptingStateComplexity_zero]
        · have hL₂ : L₂ = 0 := (acceptingStateComplexity_eq_zero_iff h₂.isRegular).mp hn₂
          rw [hL₂, rightQuotient_zero_right, acceptingStateComplexity_zero]
      · rintro rfl
        rcases h0 with rfl | rfl
        · by_cases hn0 : n = 0
          · subst hn0
            exact ⟨0, 0, isPRegular_zero, isPRegular_zero, acceptingStateComplexity_zero,
              acceptingStateComplexity_zero, by
                rw [rightQuotient_zero_left, acceptingStateComplexity_zero]⟩
          · obtain ⟨L₂, h₂, hn₂⟩ := exists_minimal_unary_pfa_with_asc (m := n) (by omega)
            exact ⟨0, L₂, isPRegular_zero, h₂, acceptingStateComplexity_zero, hn₂, by
              rw [rightQuotient_zero_left, acceptingStateComplexity_zero]⟩
        · by_cases hm0 : m = 0
          · subst hm0
            exact ⟨0, 0, isPRegular_zero, isPRegular_zero, acceptingStateComplexity_zero,
              acceptingStateComplexity_zero, by
                rw [rightQuotient_zero_right, acceptingStateComplexity_zero]⟩
          · obtain ⟨L₁, h₁, hm₁⟩ := exists_minimal_unary_pfa_with_asc (m := m) (by omega)
            exact ⟨L₁, 0, h₁, isPRegular_zero, hm₁, acceptingStateComplexity_zero, by
              rw [rightQuotient_zero_right, acceptingStateComplexity_zero]⟩
    · have hm : 1 ≤ m := by omega
      have hn : 1 ≤ n := by omega
      exact (lem_quotient_n_equal_one_magic_geq2 hm hn).symm
  refine ⟨hchar, ?_⟩
  intro m n hm hn heq
  have h0_in : 0 ∈ gQuotUnary m n := by
    have h₁ := unaryIntervalLang_asc 1 m
    have h₂ := unaryIntervalLang_asc (m + 1) n
    refine mem_binaryOpRangeUnary.mpr
      ⟨unaryIntervalLang 1 m, unaryIntervalLang (m + 1) n, h₁.1, h₂.1, h₁.2, h₂.2, ?_⟩
    have hq0 : rightQuotient (unaryIntervalLang 1 m) (unaryIntervalLang (m + 1) n) = 0 := by
      ext u
      simp only [mem_rightQuotient, Language.notMem_zero, iff_false, not_exists, not_and]
      intro v hv huv
      change m + 1 ≤ v.length ∧ v.length < m + 1 + n at hv
      change 1 ≤ (u ++ v).length ∧ (u ++ v).length < 1 + m at huv
      rw [List.length_append] at huv
      omega
    rw [hq0, acceptingStateComplexity_zero]
  rw [← heq, hchar] at h0_in
  have hne : ¬ (m = 0 ∨ n = 0) := by omega
  simp only [hne, ite_false, Set.mem_Icc] at h0_in
  omega

end Papers.arxiv_2208_14731
