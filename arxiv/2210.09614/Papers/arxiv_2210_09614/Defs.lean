module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Ilya D. Shkredov, "The
   popularity gap", arXiv:2210.09614, https://arxiv.org/abs/2210.09614. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Definitions and Energy Preliminaries (`arXiv:2210.09614v1`, Sections 1–2)

Core definitions and elementary counting identities from Sections 1 and 2 of Vsevolod F. Lev and
Ilya D. Shkredov, *"The popularity gap"* (`arXiv:2210.09614v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.09614».repCountAB`: representation count $r_{A,B}(g) = |A \cap (g - B)|$.
* `Papers.«arxiv-2210.09614».repCount`: difference representation count $r_A(g) = |A \cap (A + g)|$.
* `Papers.«arxiv-2210.09614».higherRepCount`: higher-order difference representation count
  $R^{(k)}_A(x_1, \dots, x_{k-1}) = |A \cap (A + x_1) \cap \dots \cap (A + x_{k-1})|$.
* `Papers.«arxiv-2210.09614».higherEnergy` and `Papers.«arxiv-2210.09614».energyK`: higher energies
  $\mathsf{E}_{k,l}(A)$ and $\mathsf{E}_k(A)$.
* `Papers.«arxiv-2210.09614».secondMaxRep`: second largest representation count $\mu(A)$.
* `Papers.«arxiv-2210.09614».restrictedTupleCount`: restricted tuple count $T^{(k)}_D(A)$.
* `Papers.«arxiv-2210.09614».centeredIntervalZ`, `Papers.«arxiv-2210.09614».centeredIntervalZMod`,
  and `Papers.«arxiv-2210.09614».initIntervalZMod`: centered intervals $\overline{S}$ and initial
  intervals $J_n$.
* `Papers.«arxiv-2210.09614».sum_higherRepCount`, `Papers.«arxiv-2210.09614».higherEnergy_symm`,
  `Papers.«arxiv-2210.09614».energyK_le`,
  `Papers.«arxiv-2210.09614».card_support_higherRepCount_le`, and
  `Papers.«arxiv-2210.09614».card_pow_le_restrictedTupleCount_mul_energyK`: Section 2 identities
  and Cauchy–Schwarz energy bound.

## Source correspondence

* Section 1 (`\label{s:intro}`): `repCountAB`, `repCount`, `restrictedTupleCount`.
* Section 2 (`\label{s:prelim}`): `higherRepCount` (`\label{e:Rdef}`), `sum_higherRepCount`
  (`\label{e:sumC}`), `higherEnergy_symm` (`\label{e:Ckl}`), `higherEnergy`, `energyK`,
  `secondMaxRep`, `energyK_le` (`\label{e:Emu}`), `card_support_higherRepCount_le`
  (`\label{e:nfc}`), `card_pow_le_restrictedTupleCount_mul_energyK` (`\label{e:basic}`).
* Section 3 (`\label{s:intopt}`): `initIntervalZMod`, `centeredIntervalZ`, `centeredIntervalZMod`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2210_09614

section GroupDefinitions

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Number of representations $r_{A,B}(g) = |A \cap (g - B)|$ of a group element $g$ as $a + b$
with $a \in A$ and $b \in B$. -/
def repCountAB (A B : Finset G) (g : G) : ℕ :=
  (A.filter fun a ↦ g - a ∈ B).card

/-- Unfolding lemma for `repCountAB`. -/
theorem repCountAB_def (A B : Finset G) (g : G) :
    repCountAB A B g = (A.filter fun a ↦ g - a ∈ B).card :=
  rfl

/-- `repCountAB A B g` equals the cardinality of $A \cap (g + (-B))$. -/
theorem repCountAB_eq_card_inter_sub (A B : Finset G) (g : G) :
    repCountAB A B g = (A ∩ (g +ᵥ (-B))).card := by
  rw [repCountAB_def]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_vadd_finset, Finset.mem_neg,
    vadd_eq_add, and_congr_right_iff]
  intro _
  constructor
  · intro h
    refine ⟨-(g - a), ⟨g - a, h, rfl⟩, ?_⟩
    abel
  · rintro ⟨_, ⟨b, hb, rfl⟩, hga⟩
    have hgb : g - a = b := by
      calc g - a = (g + -b) + b - a := by abel
        _ = a + b - a := by rw [hga]
        _ = b := by abel
    rwa [hgb]

/-- `repCountAB A B g` agrees with `Finset.addConvolution A B g`. -/
theorem repCountAB_eq_addConvolution (A B : Finset G) (g : G) :
    repCountAB A B g = A.addConvolution B g := by
  rw [repCountAB_eq_card_inter_sub, ← Finset.card_inter_vadd_neg]

/-- `0 < repCountAB A B g` if and only if `g ∈ A + B`. -/
@[simp]
theorem repCountAB_pos_iff (A B : Finset G) (g : G) :
    0 < repCountAB A B g ↔ g ∈ A + B := by
  rw [repCountAB_eq_addConvolution, Finset.addConvolution_pos]

/-- `repCountAB A B g = 0` whenever `g ∉ A + B`. -/
theorem repCountAB_eq_zero_of_not_mem {A B : Finset G} {g : G} (hg : g ∉ A + B) :
    repCountAB A B g = 0 := by
  rw [repCountAB_eq_addConvolution]
  exact Finset.addConvolution_eq_zero.mpr hg

/-- `repCountAB A B g` is at most `A.card`. -/
theorem repCountAB_le_card_left (A B : Finset G) (g : G) :
    repCountAB A B g ≤ A.card := by
  rw [repCountAB_eq_addConvolution]
  exact Finset.addConvolution_le_card_left

/-- `repCountAB A B g` is at most `B.card`. -/
theorem repCountAB_le_card_right (A B : Finset G) (g : G) :
    repCountAB A B g ≤ B.card := by
  rw [repCountAB_eq_addConvolution]
  exact Finset.addConvolution_le_card_right

/-- Sum of `repCountAB A B g` over `g ∈ A + B` equals `A.card * B.card`. -/
theorem sum_repCountAB_eq_mul (A B : Finset G) :
    ∑ g ∈ A + B, repCountAB A B g = A.card * B.card := by
  have h1 : ∀ g ∈ A + B, repCountAB A B g = ((A ×ˢ B).filter fun ab ↦ ab.1 + ab.2 = g).card := by
    intro g _
    rw [repCountAB_eq_addConvolution, Finset.card_add_eq]
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_card_fiberwise_eq_card_filter (g := fun ab : G × G ↦ ab.1 + ab.2),
    Finset.filter_eq_self.mpr]
  · exact Finset.card_product A B
  · intro ab hab
    exact Finset.add_mem_add (Finset.mem_product.mp hab).1 (Finset.mem_product.mp hab).2

/-- Number of representations $r_A(g) = r_{A,-A}(g) = |A \cap (A + g)|$ of $g$ as a difference of
two elements of $A$. -/
def repCount (A : Finset G) (g : G) : ℕ :=
  repCountAB A (-A) g

/-- Unfolding lemma for `repCount`. -/
theorem repCount_def (A : Finset G) (g : G) :
    repCount A g = repCountAB A (-A) g :=
  rfl

/-- `repCount A g` equals $|A \cap (A + g)|$. -/
theorem repCount_eq_card_inter_add (A : Finset G) (g : G) :
    repCount A g = (A ∩ (g +ᵥ A)).card := by
  rw [repCount_def, repCountAB_eq_card_inter_sub, neg_neg]

/-- `repCount A g` equals the number of `a ∈ A` such that `a - g ∈ A`. -/
theorem repCount_eq_card_filter (A : Finset G) (g : G) :
    repCount A g = (A.filter fun a ↦ a - g ∈ A).card := by
  rw [repCount_def, repCountAB_def]
  congr 1
  ext a
  simp [sub_eq_add_neg]

/-- `repCount A 0 = A.card`. -/
@[simp]
theorem repCount_zero (A : Finset G) :
    repCount A 0 = A.card := by
  simp [repCount_eq_card_filter]

/-- Symmetry $r_A(-g) = r_A(g)$. -/
@[simp]
theorem repCount_neg (A : Finset G) (g : G) :
    repCount A (-g) = repCount A g := by
  rw [repCount_def, repCountAB_eq_addConvolution, repCount_def, repCountAB_eq_addConvolution,
    Finset.addConvolution_neg, neg_neg]

/-- `0 < repCount A g` if and only if `g ∈ A - A`. -/
@[simp]
theorem repCount_pos_iff (A : Finset G) (g : G) :
    0 < repCount A g ↔ g ∈ A - A := by
  rw [repCount_def, repCountAB_pos_iff, sub_eq_add_neg]

/-- `repCount A g = 0` whenever `g ∉ A - A`. -/
theorem repCount_eq_zero_of_not_mem {A : Finset G} {g : G} (hg : g ∉ A - A) :
    repCount A g = 0 := by
  rw [repCount_def]
  exact repCountAB_eq_zero_of_not_mem (by simpa [sub_eq_add_neg] using hg)

/-- `repCount A g ≤ A.card`. -/
theorem repCount_le_card (A : Finset G) (g : G) :
    repCount A g ≤ A.card :=
  repCountAB_le_card_left A (-A) g

/-- Sum of `repCount A g` over `g ∈ A - A` equals `A.card ^ 2`. -/
theorem sum_repCount_sub_eq_sq (A : Finset G) :
    ∑ g ∈ A - A, repCount A g = A.card ^ 2 := by
  have h1 : ∀ g ∈ A - A, repCount A g = repCountAB A (-A) g := fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl h1, sub_eq_add_neg, sum_repCountAB_eq_mul, Finset.card_neg, sq]

/-- Sum of `repCount A g` over all `g : G` equals `A.card ^ 2` when `G` is finite. -/
theorem sum_repCount_univ_eq_sq [Fintype G] (A : Finset G) :
    ∑ g : G, repCount A g = A.card ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ (A - A)), sum_repCount_sub_eq_sq]
  intro g _ hg
  exact repCount_eq_zero_of_not_mem hg

/-- Higher-order representation count
$R^{(k)}_A(x_1, \dots, x_{k-1}) = |A \cap (A + x_1) \cap \dots \cap (A + x_{k-1})|$. -/
def higherRepCount (k : ℕ) (A : Finset G) (x : Fin (k - 1) → G) : ℕ :=
  (A.filter fun a ↦ ∀ i : Fin (k - 1), a - x i ∈ A).card

/-- Unfolding lemma for `higherRepCount`. -/
theorem higherRepCount_def (k : ℕ) (A : Finset G) (x : Fin (k - 1) → G) :
    higherRepCount k A x = (A.filter fun a ↦ ∀ i : Fin (k - 1), a - x i ∈ A).card :=
  rfl

/-- For `k = 2`, `higherRepCount 2 A x` coincides with `repCount A (x 0)`. -/
@[simp]
theorem higherRepCount_two (A : Finset G) (x : Fin 1 → G) :
    higherRepCount 2 A x = repCount A (x 0) := by
  rw [higherRepCount_def, repCount_eq_card_filter]
  congr 1
  ext a
  simp [Fin.forall_fin_one]

/-- `higherRepCount k A x ≤ A.card`. -/
theorem higherRepCount_le_card (k : ℕ) (A : Finset G) (x : Fin (k - 1) → G) :
    higherRepCount k A x ≤ A.card :=
  Finset.card_filter_le _ _

/-- Positivity of `higherRepCount k A x` implies all coordinates and their differences lie in
`A - A`. -/
theorem higherRepCount_pos_imp_mem_sub {k : ℕ} {A : Finset G} {x : Fin (k - 1) → G}
    (hx : 0 < higherRepCount k A x) :
    (∀ i : Fin (k - 1), x i ∈ A - A) ∧ (∀ i j : Fin (k - 1), x i - x j ∈ A - A) := by
  rw [higherRepCount_def, Finset.card_pos] at hx
  obtain ⟨a, ha⟩ := hx
  rw [Finset.mem_filter] at ha
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · have h1 : a - (a - x i) = x i := sub_sub_cancel a (x i)
    rw [← h1]
    exact Finset.sub_mem_sub ha.1 (ha.2 i)
  · have h2 : (a - x j) - (a - x i) = x i - x j := by abel
    rw [← h2]
    exact Finset.sub_mem_sub (ha.2 j) (ha.2 i)

/-- Identity `\label{e:sumC}`: for `2 ≤ k`, the sum of `higherRepCount k A x` over `(A - A)^{k-1}`
equals `A.card ^ k`. -/
theorem sum_higherRepCount {k : ℕ} (hk : 2 ≤ k) (A : Finset G) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A), higherRepCount k A x = A.card ^ k := by
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  let D := A - A
  let piD := Fintype.piFinset (fun _ : Fin (k - 1) ↦ D)
  let piA := Fintype.piFinset (fun _ : Fin (k - 1) ↦ A)
  have hsum :
      ∑ x ∈ piD, higherRepCount k A x =
        ∑ a ∈ A, (piD.filter fun x ↦ ∀ i : Fin (k - 1), a - x i ∈ A).card := by
    simp_rw [higherRepCount_def, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hsum]
  have hfib : ∀ a ∈ A,
      (piD.filter fun x ↦ ∀ i : Fin (k - 1), a - x i ∈ A).card = A.card ^ (k - 1) := by
    intro a ha
    have hbij : (piD.filter fun x ↦ ∀ i : Fin (k - 1), a - x i ∈ A).card = piA.card := by
      refine Finset.card_bij (fun x _ i ↦ a - x i) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Fintype.mem_piFinset.mpr fun i ↦ hx.2 i
      · intro x₁ _ x₂ _ h
        ext i
        exact sub_right_inj.mp (congr_fun h i)
      · intro y hy
        have hyA : ∀ i, y i ∈ A := Fintype.mem_piFinset.mp hy
        refine ⟨fun i ↦ a - y i, Finset.mem_filter.mpr ⟨?_, fun i ↦ ?_⟩, ?_⟩
        · exact Fintype.mem_piFinset.mpr fun i ↦ Finset.sub_mem_sub ha (hyA i)
        · rw [sub_sub_cancel]
          exact hyA i
        · ext i
          exact sub_sub_cancel a (y i)
    rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ← pow_succ', hk1]

/-- Finite-group version of `\label{e:sumC}`: sum over all `x : Fin (k - 1) → G` equals
`A.card ^ k`. -/
theorem sum_higherRepCount_univ [Fintype G] {k : ℕ} (hk : 2 ≤ k) (A : Finset G) :
    ∑ x : Fin (k - 1) → G, higherRepCount k A x = A.card ^ k := by
  let piD := Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A)
  rw [← Finset.sum_subset (Finset.subset_univ piD), sum_higherRepCount hk A]
  intro x _ hx
  by_contra hne
  have hpos : 0 < higherRepCount k A x := Nat.pos_of_ne_zero hne
  exact hx (Fintype.mem_piFinset.mpr (higherRepCount_pos_imp_mem_sub hpos).1)

/-- Higher additive energy $\mathsf{E}_{k,l}(A) = \sum_{x \in (A-A)^{k-1}} (R^{(k)}_A(x))^l$. -/
def higherEnergy (k l : ℕ) (A : Finset G) : ℕ :=
  ∑ x ∈ Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A), higherRepCount k A x ^ l

/-- Unfolding lemma for `higherEnergy`. -/
theorem higherEnergy_def (k l : ℕ) (A : Finset G) :
    higherEnergy k l A =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A), higherRepCount k A x ^ l :=
  rfl

/-- Finite-group unfolding for `higherEnergy` when `1 ≤ l`. -/
theorem higherEnergy_eq_sum_univ [Fintype G] {k l : ℕ} (hl : 1 ≤ l) (A : Finset G) :
    higherEnergy k l A = ∑ x : Fin (k - 1) → G, higherRepCount k A x ^ l := by
  rw [higherEnergy_def]
  let piD := Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A)
  rw [← Finset.sum_subset (Finset.subset_univ piD)]
  intro x _ hx
  have hzero : higherRepCount k A x = 0 := by
    by_contra hne
    exact hx (Fintype.mem_piFinset.mpr (higherRepCount_pos_imp_mem_sub (Nat.pos_of_ne_zero hne)).1)
  rw [hzero, zero_pow (by omega)]

/-- Symmetry identity `\label{e:Ckl}`: $\mathsf{E}_{k,l}(A) = \mathsf{E}_{l,k}(A)$ for all
`2 ≤ k` and `2 ≤ l`. -/
theorem higherEnergy_symm {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (A : Finset G) :
    higherEnergy k l A = higherEnergy l k A := by
  have hcount : ∀ {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n),
      higherEnergy m n A =
        ((Fintype.piFinset (fun _ : Fin m ↦ A) ×ˢ Fintype.piFinset (fun _ : Fin n ↦ A)).filter
          fun ab ↦ ab.1 ⟨0, by omega⟩ = ab.2 ⟨0, by omega⟩ ∧
            ∀ (i : Fin m) (j : Fin n), ab.1 i + ab.2 j - ab.1 ⟨0, by omega⟩ ∈ A).card := by
    intro m n hm hn
    rw [higherEnergy_def]
    let piD := Fintype.piFinset (fun _ : Fin (m - 1) ↦ A - A)
    let piAn := Fintype.piFinset (fun _ : Fin n ↦ A)
    have hpow : ∀ x ∈ piD, higherRepCount m A x ^ n =
        (piAn.filter fun b ↦ ∀ (j : Fin n) (i : Fin (m - 1)), b j - x i ∈ A).card := by
      intro x _
      rw [higherRepCount_def, ← Fintype.card_piFinset_const]
      congr 1
      ext b
      simp only [Fintype.mem_piFinset, Finset.mem_filter]
      constructor
      · intro hb
        exact ⟨Fintype.mem_piFinset.mpr fun j ↦ (hb j).1, fun j i ↦ (hb j).2 i⟩
      · rintro ⟨hbA, hbx⟩
        have hbA' := Fintype.mem_piFinset.mp hbA
        exact fun j ↦ ⟨hbA' j, hbx j⟩
    rw [Finset.sum_congr rfl hpow, ← Finset.card_sigma]
    refine Finset.card_bij
      (fun (xb : Σ _ : Fin (m - 1) → G, Fin n → G) _ ↦
        (fun i : Fin m ↦ if hi : i.val = 0 then xb.2 ⟨0, by omega⟩
          else xb.2 ⟨0, by omega⟩ - xb.1 ⟨i.val - 1, by omega⟩, xb.2))
      ?_ ?_ ?_
    · intro xb hxb
      rw [Finset.mem_sigma, Finset.mem_filter] at hxb
      rcases hxb with ⟨_, hbA, hbx⟩
      have hbA' : ∀ j : Fin n, xb.2 j ∈ A := Fintype.mem_piFinset.mp hbA
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hbA⟩, ?_, ?_⟩
      · dsimp only
        split_ifs with hi
        · exact hbA' ⟨0, by omega⟩
        · exact hbx ⟨0, by omega⟩ ⟨i.val - 1, by omega⟩
      · simp
      · intro i j
        dsimp only
        simp only [↓reduceDIte]
        split_ifs with hi
        · simpa using hbA' j
        · have heq :
              xb.2 ⟨0, by omega⟩ - xb.1 ⟨i.val - 1, by omega⟩ + xb.2 j - xb.2 ⟨0, by omega⟩ =
                xb.2 j - xb.1 ⟨i.val - 1, by omega⟩ := by abel
          rw [heq]
          exact hbx j ⟨i.val - 1, by omega⟩
    · intro xb₁ _ xb₂ _ h
      rw [Prod.ext_iff] at h
      rcases h with ⟨ha, hb⟩
      have hxb2 : xb₁.2 = xb₂.2 := hb
      have hxb1 : xb₁.1 = xb₂.1 := by
        ext i
        have hi := congr_fun ha ⟨i.val + 1, by omega⟩
        dsimp only at hi
        rw [dite_eq_right_iff.mpr (fun _ ↦ by omega),
          dite_eq_right_iff.mpr (fun _ ↦ by omega), hxb2] at hi
        exact sub_right_inj.mp hi
      cases xb₁; cases xb₂
      simp only at hxb1 hxb2
      subst hxb1; subst hxb2; rfl
    · intro ab hab
      rw [Finset.mem_filter, Finset.mem_product] at hab
      rcases hab with ⟨⟨haA, hbA⟩, ha0b0, hab_mem⟩
      have haA' : ∀ i : Fin m, ab.1 i ∈ A := Fintype.mem_piFinset.mp haA
      have hbA' : ∀ j : Fin n, ab.2 j ∈ A := Fintype.mem_piFinset.mp hbA
      refine ⟨⟨fun i : Fin (m - 1) ↦ ab.1 ⟨0, by omega⟩ - ab.1 ⟨i.val + 1, by omega⟩, ab.2⟩,
        Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Finset.sub_mem_sub (haA' _) (haA' _), Finset.mem_filter.mpr ⟨hbA, fun j i ↦ ?_⟩⟩, ?_⟩
      · have heq : ab.2 j - (ab.1 ⟨0, by omega⟩ - ab.1 ⟨i.val + 1, by omega⟩) =
            ab.1 ⟨i.val + 1, by omega⟩ + ab.2 j - ab.1 ⟨0, by omega⟩ := by abel
        rw [heq]
        exact hab_mem ⟨i.val + 1, by omega⟩ j
      · apply Prod.ext
        · funext i
          dsimp only
          split_ifs with hi
          · rw [← ha0b0]
            exact congr_arg ab.1 (Fin.ext hi.symm)
          · rw [ha0b0, sub_sub_cancel]
            exact congr_arg ab.1 (Fin.ext (by dsimp only; omega))
        · rfl
  rw [hcount hk hl, hcount hl hk]
  refine Finset.card_bij (fun ab _ ↦ (ab.2, ab.1)) ?_ ?_ ?_
  · intro ab hab
    rw [Finset.mem_filter, Finset.mem_product] at hab ⊢
    rcases hab with ⟨⟨ha, hb⟩, h0, hmem⟩
    refine ⟨⟨hb, ha⟩, h0.symm, fun j i ↦ ?_⟩
    have heq : ab.2 j + ab.1 i - ab.2 ⟨0, by omega⟩ =
        ab.1 i + ab.2 j - ab.1 ⟨0, by omega⟩ := by
      rw [h0]
      abel
    rw [heq]
    exact hmem i j
  · intro ab₁ _ ab₂ _ h
    exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1
  · intro ba hba
    rw [Finset.mem_filter, Finset.mem_product] at hba
    rcases hba with ⟨⟨hb, ha⟩, h0, hmem⟩
    refine ⟨(ba.2, ba.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, h0.symm,
      fun i j ↦ ?_⟩, rfl⟩
    have heq : ba.2 i + ba.1 j - ba.2 ⟨0, by omega⟩ =
        ba.1 j + ba.2 i - ba.1 ⟨0, by omega⟩ := by
      rw [h0]
      abel
    rw [heq]
    exact hmem j i

/-- The $k$-th additive energy $\mathsf{E}_k(A) = \mathsf{E}_{k,2}(A) = \sum_{x} r_A(x)^k$. -/
def energyK (k : ℕ) (A : Finset G) : ℕ :=
  higherEnergy k 2 A

/-- Unfolding lemma for `energyK`. -/
theorem energyK_def (k : ℕ) (A : Finset G) :
    energyK k A = higherEnergy k 2 A :=
  rfl

/-- Representation of `energyK k A` as $\sum_{x \in A - A} r_A(x)^k$ for `2 ≤ k`. -/
theorem energyK_eq_sum_repCount_pow {k : ℕ} (hk : 2 ≤ k) (A : Finset G) :
    energyK k A = ∑ x ∈ A - A, repCount A x ^ k := by
  rw [energyK_def, higherEnergy_symm hk le_rfl A, higherEnergy_def]
  let e : (Fin (2 - 1) → G) ≃ G := Equiv.funUnique (Fin 1) G
  refine Finset.sum_nbij e ?_ ?_ ?_ ?_
  · intro x hx
    exact Fintype.mem_piFinset.mp hx 0
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    refine ⟨fun _ ↦ y, Fintype.mem_piFinset.mpr fun _ ↦ hy, rfl⟩
  · intro x _
    simp [e]

/-- Second largest representation count $\mu(A) = \max \{r_A(d) : d \in A - A, d \ne 0\}$. -/
def secondMaxRep (A : Finset G) : ℕ :=
  ((A - A).erase 0).sup (repCount A)

/-- Unfolding lemma for `secondMaxRep`. -/
theorem secondMaxRep_def (A : Finset G) :
    secondMaxRep A = ((A - A).erase 0).sup (repCount A) :=
  rfl

/-- For every `d ≠ 0`, `repCount A d ≤ secondMaxRep A`. -/
theorem repCount_le_secondMaxRep (A : Finset G) {d : G} (hd : d ≠ 0) :
    repCount A d ≤ secondMaxRep A := by
  by_cases hmem : d ∈ A - A
  · rw [secondMaxRep_def]
    exact Finset.le_sup (Finset.mem_erase.mpr ⟨hd, hmem⟩)
  · rw [repCount_eq_zero_of_not_mem hmem]
    exact Nat.zero_le _

/-- Upper bound `\label{e:Emu}`: $\mathsf{E}_k(A) \le |A|^k + \mu(A)^{k-1} |A|^2$ for `2 ≤ k`. -/
theorem energyK_le {k : ℕ} (hk : 2 ≤ k) (A : Finset G) :
    energyK k A ≤ A.card ^ k + secondMaxRep A ^ (k - 1) * A.card ^ 2 := by
  rw [energyK_eq_sum_repCount_pow hk A]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have h0 : (0 : G) ∈ A - A := by
    simpa using Finset.sub_mem_sub hA.choose_spec hA.choose_spec
  rw [← Finset.add_sum_erase (A - A) (fun x ↦ repCount A x ^ k) h0, repCount_zero]
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hrest :
      ∑ x ∈ (A - A).erase 0, repCount A x ^ k ≤ secondMaxRep A ^ (k - 1) * A.card ^ 2 := by
    calc
      ∑ x ∈ (A - A).erase 0, repCount A x ^ k
          = ∑ x ∈ (A - A).erase 0, repCount A x ^ (k - 1) * repCount A x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← pow_succ, hk1]
      _ ≤ ∑ x ∈ (A - A).erase 0, secondMaxRep A ^ (k - 1) * repCount A x := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            exact Nat.mul_le_mul_right _
              (Nat.pow_le_pow_left (repCount_le_secondMaxRep A (Finset.mem_erase.mp hx).1) _)
      _ = secondMaxRep A ^ (k - 1) * ∑ x ∈ (A - A).erase 0, repCount A x := by
            rw [← Finset.mul_sum]
      _ ≤ secondMaxRep A ^ (k - 1) * ∑ x ∈ A - A, repCount A x := by
            exact Nat.mul_le_mul_left _
              (Finset.sum_le_sum_of_subset (Finset.erase_subset 0 (A - A)))
      _ = secondMaxRep A ^ (k - 1) * A.card ^ 2 := by
            rw [sum_repCount_sub_eq_sq]
  exact Nat.add_le_add_left hrest _

/-- Restricted tuple count
$T^{(k)}_D(A) = |\{(a_1, \dots, a_k) \in A^k : a_i - a_j \in D \text{ for all } i, j\}|$. -/
def restrictedTupleCount (k : ℕ) (D A : Finset G) : ℕ :=
  ((Fintype.piFinset (fun _ : Fin k ↦ A)).filter fun a ↦ ∀ i j : Fin k, a i - a j ∈ D).card

/-- Unfolding lemma for `restrictedTupleCount`. -/
theorem restrictedTupleCount_def (k : ℕ) (D A : Finset G) :
    restrictedTupleCount k D A =
      ((Fintype.piFinset (fun _ : Fin k ↦ A)).filter fun a ↦ ∀ i j : Fin k, a i - a j ∈ D).card :=
  rfl

/-- For `k = 1` and `0 ∈ D`, `restrictedTupleCount 1 D A = A.card`. -/
theorem restrictedTupleCount_one {D : Finset G} (h0 : (0 : G) ∈ D) (A : Finset G) :
    restrictedTupleCount 1 D A = A.card := by
  rw [restrictedTupleCount_def]
  have hfilt :
      (Fintype.piFinset (fun _ : Fin 1 ↦ A)).filter
        (fun a : Fin 1 → G ↦ ∀ i j : Fin 1, a i - a j ∈ D) =
          Fintype.piFinset (fun _ : Fin 1 ↦ A) := by
    rw [Finset.filter_eq_self]
    intro a _ i j
    fin_cases i; fin_cases j
    simpa using h0
  rw [hfilt, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]

/-- Translation invariance $T^{(k)}_D(g + A) = T^{(k)}_D(A)$. -/
theorem restrictedTupleCount_vadd (k : ℕ) (D A : Finset G) (g : G) :
    restrictedTupleCount k D (g +ᵥ A) = restrictedTupleCount k D A := by
  rw [restrictedTupleCount_def, restrictedTupleCount_def]
  refine Finset.card_bij (fun a _ i ↦ -g + a i) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ha
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, fun i j ↦ ?_⟩
    · obtain ⟨b, hb, hbi⟩ := Finset.mem_vadd_finset.mp (ha.1 i)
      simpa [← hbi] using hb
    · have heq : (-g + a i) - (-g + a j) = a i - a j := by abel
      rw [heq]
      exact ha.2 i j
  · intro a₁ _ a₂ _ h
    ext i
    exact add_left_cancel (congr_fun h i)
  · intro b hb
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hb
    refine ⟨fun i ↦ g + b i, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
      fun i j ↦ ?_⟩, ?_⟩
    · exact Finset.mem_vadd_finset.mpr ⟨b i, hb.1 i, rfl⟩
    · have heq : (g + b i) - (g + b j) = b i - b j := by abel
      rw [heq]
      exact hb.2 i j
    · ext i
      simp

/-- Support bound `\label{e:nfc}`: $|\mathrm{supp}(R^{(k)}_A)| \le T^{(k-1)}_{A-A}(A-A)$. -/
theorem card_support_higherRepCount_le (k : ℕ) (A : Finset G) :
    ((Fintype.piFinset (fun _ : Fin (k - 1) ↦ A - A)).filter
      fun x ↦ 0 < higherRepCount k A x).card ≤
        restrictedTupleCount (k - 1) (A - A) (A - A) := by
  rw [restrictedTupleCount_def]
  refine Finset.card_le_card fun x hx ↦ ?_
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, (higherRepCount_pos_imp_mem_sub hx.2).2⟩

/-- Fundamental Cauchy–Schwarz energy bound `\label{e:basic}`:
$|A|^{2k+2} \le T^{(k)}_{A-A}(A-A) \cdot (|A|^{k+1} + \mu(A)^k |A|^2)$ for `1 ≤ k`. -/
theorem card_pow_le_restrictedTupleCount_mul_energyK {k : ℕ} (hk : 1 ≤ k) (A : Finset G) :
    A.card ^ (2 * k + 2) ≤
      restrictedTupleCount k (A - A) (A - A) *
        (A.card ^ (k + 1) + secondMaxRep A ^ k * A.card ^ 2) := by
  let D := A - A
  let piD := Fintype.piFinset (fun _ : Fin k ↦ D)
  let supp := piD.filter (fun x ↦ 0 < higherRepCount (k + 1) A x)
  have hk_sub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  have hsum_eq :
      ∑ x ∈ supp, higherRepCount (k + 1) A x = A.card ^ (k + 1) := by
    have h1 :
        ∑ x ∈ supp, higherRepCount (k + 1) A x = ∑ x ∈ piD, higherRepCount (k + 1) A x := by
      refine Finset.sum_subset (Finset.filter_subset _ piD) fun x hx hnot ↦ ?_
      have : ¬ 0 < higherRepCount (k + 1) A x := fun hpos ↦
        hnot (Finset.mem_filter.mpr ⟨hx, hpos⟩)
      omega
    rw [h1]
    have h2 := sum_higherRepCount (by omega : 2 ≤ k + 1) A
    simpa [hk_sub, piD, D] using h2
  have hcs :
      (A.card ^ (k + 1)) ^ 2 ≤ supp.card * energyK (k + 1) A := by
    rw [← hsum_eq]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq supp (fun _ ↦ (1 : ℕ))
      (fun x ↦ higherRepCount (k + 1) A x)
    simp only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one] at hsq
    refine hsq.trans (Nat.mul_le_mul_left _ ?_)
    rw [energyK_def, higherEnergy_def]
    have hsub : supp ⊆ Fintype.piFinset (fun _ : Fin (k + 1 - 1) ↦ A - A) := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).1
      simpa [hk_sub, piD, D] using hx'
    exact Finset.sum_le_sum_of_subset hsub
  have hpow : A.card ^ (2 * k + 2) = (A.card ^ (k + 1)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow]
  have hsupp_le : supp.card ≤ restrictedTupleCount k D D := by
    simpa [supp, piD, D, hk_sub] using card_support_higherRepCount_le (k + 1) A
  have henergy_le : energyK (k + 1) A ≤ A.card ^ (k + 1) + secondMaxRep A ^ k * A.card ^ 2 := by
    simpa [hk_sub] using energyK_le (by omega : 2 ≤ k + 1) A
  exact hcs.trans (Nat.mul_le_mul hsupp_le henergy_le)

end GroupDefinitions

section Monotonicity

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Monotonicity of `restrictedTupleCount k D A` in `D`. -/
theorem restrictedTupleCount_mono_left (k : ℕ) {D₁ D₂ : Finset G} (hD : D₁ ⊆ D₂) (A : Finset G) :
    restrictedTupleCount k D₁ A ≤ restrictedTupleCount k D₂ A := by
  rw [restrictedTupleCount_def, restrictedTupleCount_def]
  exact Finset.card_le_card fun a ha ↦ by
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, fun i j ↦ hD (ha.2 i j)⟩

/-- Monotonicity of `restrictedTupleCount k D A` in `A`. -/
theorem restrictedTupleCount_mono_right (k : ℕ) (D : Finset G) {A₁ A₂ : Finset G} (hA : A₁ ⊆ A₂) :
    restrictedTupleCount k D A₁ ≤ restrictedTupleCount k D A₂ := by
  rw [restrictedTupleCount_def, restrictedTupleCount_def]
  exact Finset.card_le_card fun a ha ↦ by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at ha ⊢
    exact ⟨fun i ↦ hA (ha.1 i), ha.2⟩

end Monotonicity

section Intervals

/-- Centered interval $\overline{S} \subset \mathbb{Z}$ of cardinality `n`:
$[-(m-1), m]$ when `n = 2m`, $[-m, m]$ when `n = 2m + 1`, and $\emptyset$ when `n = 0`. -/
def centeredIntervalZ (n : ℕ) : Finset ℤ :=
  if n = 0 then ∅
  else Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n / 2 : ℕ) : ℤ))

/-- Cardinality of `centeredIntervalZ n` is `n`. -/
@[simp]
theorem card_centeredIntervalZ (n : ℕ) :
    (centeredIntervalZ n).card = n := by
  rw [centeredIntervalZ]
  split_ifs with hn
  · simp [hn]
  · rw [Int.card_Icc]
    omega

/-- `0 ∈ centeredIntervalZ n` whenever `1 ≤ n`. -/
theorem zero_mem_centeredIntervalZ {n : ℕ} (hn : 1 ≤ n) :
    (0 : ℤ) ∈ centeredIntervalZ n := by
  rw [centeredIntervalZ, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), Finset.mem_Icc]
  omega

/-- Symmetry `-centeredIntervalZ n = centeredIntervalZ n` when `Odd n`. -/
theorem neg_centeredIntervalZ_of_odd {n : ℕ} (hn : Odd n) :
    -(centeredIntervalZ n) = centeredIntervalZ n := by
  obtain ⟨m, rfl⟩ := hn
  rw [centeredIntervalZ, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  rw [show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
  ext x
  simp only [Finset.mem_neg, Finset.mem_Icc]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩

/-- Centered interval $\overline{S} \subseteq \mathbb{Z}/p\mathbb{Z}$ of cardinality `n`
(`n ≤ p`). -/
def centeredIntervalZMod (p n : ℕ) : Finset (ZMod p) :=
  (centeredIntervalZ n).image Int.cast

/-- Initial interval $J_n = [1, n] \subseteq \mathbb{Z}/p\mathbb{Z}$. -/
def initIntervalZMod (p n : ℕ) : Finset (ZMod p) :=
  (Finset.Icc (1 : ℤ) (n : ℤ)).image Int.cast

/-- Cardinality of `centeredIntervalZMod p n` is `n` whenever `n ≤ p`. -/
theorem card_centeredIntervalZMod {p n : ℕ} (hnp : n ≤ p) :
    (centeredIntervalZMod p n).card = n := by
  rw [centeredIntervalZMod, Finset.card_image_of_injOn, card_centeredIntervalZ]
  intro a ha b hb hab
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [centeredIntervalZ] at ha
  rw [centeredIntervalZ, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
    Finset.coe_Icc, Set.mem_Icc] at ha hb
  have hdvd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp hab
  obtain ⟨q, hq⟩ := hdvd
  have hbound : -(p : ℤ) < b - a ∧ b - a < (p : ℤ) := by omega
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  omega

/-- Cardinality of `initIntervalZMod p n` is `n` whenever `n ≤ p`. -/
theorem card_initIntervalZMod {p n : ℕ} (hnp : n ≤ p) :
    (initIntervalZMod p n).card = n := by
  rw [initIntervalZMod, Finset.card_image_of_injOn, Int.card_Icc]
  · omega
  · intro a ha b hb hab
    rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have hdvd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp hab
    obtain ⟨q, hq⟩ := hdvd
    have hbound : -(p : ℤ) < b - a ∧ b - a < (p : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega

/-- `initIntervalZMod p n` is a translate of `centeredIntervalZMod p n` for `1 ≤ n`. -/
theorem vadd_centeredIntervalZMod_eq_initIntervalZMod (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((((n - 1) / 2 + 1 : ℕ) : ℤ) : ZMod p) +ᵥ centeredIntervalZMod p n = initIntervalZMod p n := by
  rw [centeredIntervalZMod, initIntervalZMod, centeredIntervalZ,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  ext x
  simp only [Finset.mem_vadd_finset, Finset.mem_image, Finset.mem_Icc, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(((n - 1) / 2 + 1 : ℕ) : ℤ) + z, ⟨by omega, by omega⟩, ?_⟩
    push_cast
    rfl
  · rintro ⟨w, hw, rfl⟩
    refine ⟨((w - (((n - 1) / 2 + 1 : ℕ) : ℤ) : ℤ) : ZMod p),
      ⟨w - (((n - 1) / 2 + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    push_cast
    ring

/-- `0 ∈ centeredIntervalZMod p n` whenever `1 ≤ n`. -/
theorem zero_mem_centeredIntervalZMod (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (0 : ZMod p) ∈ centeredIntervalZMod p n := by
  rw [centeredIntervalZMod]
  exact Finset.mem_image.mpr ⟨0, zero_mem_centeredIntervalZ hn, Int.cast_zero⟩

/-- Symmetry `-centeredIntervalZMod p n = centeredIntervalZMod p n` when `Odd n`. -/
theorem neg_centeredIntervalZMod_of_odd (p : ℕ) {n : ℕ} (hn : Odd n) :
    -(centeredIntervalZMod p n) = centeredIntervalZMod p n := by
  ext x
  simp only [Finset.mem_neg, centeredIntervalZMod, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
    refine ⟨-z, ?_, ?_⟩
    · have hmem : -z ∈ -(centeredIntervalZ n) := Finset.mem_neg.mpr (by simpa using hz)
      rwa [neg_centeredIntervalZ_of_odd hn] at hmem
    · push_cast
      exact hzx
  · rintro ⟨z, hz, rfl⟩
    refine ⟨((-z : ℤ) : ZMod p), ⟨-z, ?_, rfl⟩, by simp⟩
    have hmem : -z ∈ -(centeredIntervalZ n) := Finset.mem_neg.mpr (by simpa using hz)
    rwa [neg_centeredIntervalZ_of_odd hn] at hmem

end Intervals

end Papers.arxiv_2210_09614
