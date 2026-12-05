module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Oliver Janzer, "Rational
   exponents near two", arXiv:2203.03375, https://arxiv.org/abs/2203.03375, DOI:
   https://doi.org/10.19086/aic.2022.9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Papers.arxiv_2203_03375.Defs

import PaperLib.Combinatorics.ExtremalGraphTheory.RootedPowerShift
import PaperLib.Combinatorics.ExtremalGraphTheory.ThetaTuran
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2203_03375.AlmostRegularEmbedding
import Papers.arxiv_2203_03375.ConcludingRemarks

/-!
# Main Theorems: Extremal Bounds for $F_{r,s}^t$ and Rational Exponents Near Two

Assembles the main extremal upper bounds, tight $\Theta$-asymptotics, and realisable rational
exponent theorems of David Conlon and Oliver Janzer, *Rational Exponents Near Two*
(`arXiv:2203.03375`, *Advances in Combinatorics* 2022:9):

1. **Upper bound and tight order of magnitude for $F_{r,s}^t$**:
   `exists_extremalNumber_fPower_le` deduces
   $\mathrm{ex}(n, F_{r,s}^t) \le C n^{2 - \frac{r+1}{rs+r}}$ for all $s \ge 1$, $r \ge s + 2$,
   and $t \ge 1$ from `exists_card_edgeFinset_le_of_fPower_free`; `extremalNumber_fPower_isBigO`
   records the asymptotic $O$-bound; and `exists_extremalNumber_fPower_isTheta` combines it with
   the Bukh–Conlon lower bound for sufficiently large $t$.
2. **Tight order of magnitude for balanced $T_{r,s,s'}^t$** (Section 3):
   `exists_extremalNumber_tPower_isTheta` combines `extremalNumber_tPower_isBigO` with
   `exists_le_extremalNumber_tPower` when $1 \le r$, $1 \le s'$, $s' \le s + 1$, and
   $s + 1 \le r + s'$.
3. **Realisability of rational exponents near two**:
   `isRealisableExponent_two_sub_div`, `isRealisableExponent_two_sub_div_of_pos`, and
   `isRealisableExponent_rat_near_two` prove that every rational $2 - a / b$ with
   $b \ge \max(a, (a - 1)^2)$ and $b \ge 1$ is a realisable Turán exponent by combining the
   complete graph $K_3$ ($a = 0$), Kang–Kim–Liu rooted-power shifts of $(K_2, \{0\})$
   ($b \equiv 0 \pmod{a}$), rooted path powers / uniform theta graphs ($b \equiv 1 \pmod{a}$),
   rooted trees $T_{a-1, 1, 1}$ ($b \equiv a - 1 \pmod{a}$), and the new rooted tree family
   $F_{a-1, a-1-(b \bmod a)}$ ($2 \le b \bmod a \le a - 2$).

## Main declarations

* `Papers.arxiv_2203_03375.exists_extremalNumber_fPower_le`
* `Papers.arxiv_2203_03375.extremalNumber_fPower_isBigO`
* `Papers.arxiv_2203_03375.exists_extremalNumber_fPower_isTheta`
* `Papers.arxiv_2203_03375.exists_extremalNumber_tPower_isTheta`
* `Papers.arxiv_2203_03375.isRealisableExponent_two`
* `Papers.arxiv_2203_03375.isRealisableExponent_two_sub_div`
* `Papers.arxiv_2203_03375.isRealisableExponent_two_sub_div_of_pos`
* `Papers.arxiv_2203_03375.isRealisableExponent_rat_near_two`
* `Papers.arxiv_2203_03375.isRealisableExponent_seven_fifths`
* `Papers.arxiv_2203_03375.isRealisableExponent_eight_fifths`
* `Papers.arxiv_2203_03375.isRealisableExponent_twenty_nine_seventeenths`

## Source correspondence

Corresponds to `aic_oliver.tex`:
- Section 1 (, lines 168–170 and 225–231):
  `isRealisableExponent_two_sub_div`, `isRealisableExponent_two_sub_div_of_pos`,
  `isRealisableExponent_rat_near_two`.
- Section 1 ( and , lines 216–221):
  `exists_extremalNumber_fPower_le`, `extremalNumber_fPower_isBigO`,
  `exists_extremalNumber_fPower_isTheta`.
- Section 3 (`\section{Concluding remarks}`, lines 397–402):
  `exists_extremalNumber_tPower_isTheta`.

## Formalization Notes

None. All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_03375

open Asymptotics Filter Finset SimpleGraph

/-! ### 1. Extremal Bounds and $\Theta$-Asymptotics for $F_{r,s}^t$ and $T_{r,s,s'}^t$ -/

/-- Quantitative Turán upper bound for $F_{r,s}^t$: for any integers `s ≥ 1`, `r ≥ s + 2`, and
`t ≥ 1`, there exists `C > 0` such that
$\mathrm{ex}(n, F_{r,s}^t) \le C n^{2 - \frac{r+1}{rs+r}}$ for all `n : ℕ`. -/
theorem exists_extremalNumber_fPower_le
    {r s t : ℕ} (hs : 1 ≤ s) (hsr : s + 2 ≤ r) (ht : 1 ≤ t) :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n (fPower r s t) : ℝ) ≤
        C * (n : ℝ) ^ ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) := by
  obtain ⟨C, hC, hfree_le⟩ := exists_card_edgeFinset_le_of_fPower_free.{0} hs hsr ht
  refine ⟨C, hC, fun n ↦ ?_⟩
  let B : ℝ := C * (n : ℝ) ^ ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ)))
  have hB_nonneg : 0 ≤ B := by positivity
  have hex_le : extremalNumber n (fPower r s t) ≤ ⌊B⌋₊ := by
    rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hfree
    refine Nat.le_floor ?_
    simpa [Fintype.card_fin, B] using hfree_le G hfree
  exact (by exact_mod_cast hex_le : _ ≤ (⌊B⌋₊ : ℝ)).trans (Nat.floor_le hB_nonneg)

/-- Asymptotic Turán upper bound $\mathrm{ex}(n, F_{r,s}^t) = O(n^{2 - \frac{r+1}{rs+r}})$ for all
integers `s ≥ 1`, `r ≥ s + 2`, and `t ≥ 1`. -/
theorem extremalNumber_fPower_isBigO
    {r s t : ℕ} (hs : 1 ≤ s) (hsr : s + 2 ≤ r) (ht : 1 ≤ t) :
    (fun n : ℕ ↦ (extremalNumber n (fPower r s t) : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) := by
  obtain ⟨C, _, hbound⟩ := exists_extremalNumber_fPower_le hs hsr ht
  refine IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hbound n

/-- Tight order of magnitude $\mathrm{ex}(n, F_{r,s}^t) = \Theta(n^{2 - \frac{r+1}{rs+r}})$ for
`s ≥ 1`, `r ≥ s + 2`, and all sufficiently large `t ≥ t₀`. -/
theorem exists_extremalNumber_fPower_isTheta
    {r s : ℕ} (hs : 1 ≤ s) (hsr : s + 2 ≤ r) :
    ∃ t₀ ≥ 1, ∀ t ≥ t₀,
      (fun n : ℕ ↦ (extremalNumber n (fPower r s t) : ℝ)) =Θ[Filter.atTop]
        fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ))) := by
  obtain ⟨t₀, ht₀, hlow⟩ := rpow_isBigO_extremalNumber_fPower hs (by omega : s ≤ r)
  exact ⟨t₀, ht₀, fun t ht ↦ ⟨extremalNumber_fPower_isBigO hs hsr (ht₀.trans ht), hlow t ht⟩⟩

/-- Tight order of magnitude $\mathrm{ex}(n, T_{r,s,s'}^t) = \Theta(n^{2 - \frac{r+1}{rs+r+s'}})$
for `1 ≤ r`, `1 ≤ s'`, `s' ≤ s + 1`, `s + 1 ≤ r + s'`, and all sufficiently large `t ≥ t₀`. -/
theorem exists_extremalNumber_tPower_isTheta
    {r s s' : ℕ} (hr1 : 1 ≤ r) (hs' : 1 ≤ s') (hs1 : s' ≤ s + 1) (hr : s + 1 ≤ r + s') :
    ∃ t₀ ≥ 1, ∀ t ≥ t₀,
      (fun n : ℕ ↦ (extremalNumber n (tPower r s s' t) : ℝ)) =Θ[Filter.atTop]
        fun n : ℕ ↦
          (n : ℝ) ^ ((2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ) + (s' : ℝ))) := by
  obtain ⟨t₀, ht₀, hlow⟩ :=
    exists_le_extremalNumber_tPower hr1 (by omega : 1 ≤ s + s') hs1 (by omega : s ≤ r + s')
  refine ⟨t₀, ht₀, fun t ht ↦ ⟨extremalNumber_tPower_isBigO hs' hs1 hr (ht₀.trans ht), ?_⟩⟩
  obtain ⟨c, hc, N₀, hN₀⟩ := hlow t ht
  refine IsBigO.of_bound c⁻¹ (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
    le_inv_mul_iff₀ hc]
  exact hN₀ n hn

/-! ### 2. Structural Helpers for Rooted Power Shifting -/

private lemma isRealisableExponent_shift_of_rooted
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (R : Finset V) (hconn : H.Connected) (hbal : H.IsBalancedRooted R)
    (hρ : 1 ≤ H.rootedDensity R) (c : H.Coloring (Fin 2))
    (hEx : ∀ t : ℕ, 1 ≤ t → ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n (H.rootedPower R t) : ℝ) ≤ C * (n : ℝ) ^ (2 - 1 / H.rootedDensity R))
    (p : ℕ) :
    IsRealisableExponent (2 - 1 / (H.rootedDensity R + (p : ℝ))) := by
  obtain ⟨W, iFW, _, H', _, R', _, _, _, _, _, t₀, _, hTheta⟩ :=
    SimpleGraph.exists_shift_realisable_family H R hconn hbal hρ c hEx p
  let _ : Fintype W := iFW
  exact SimpleGraph.isRealisableExponent_of_fintype (H'.rootedPower R' t₀) (hTheta t₀ le_rfl)

private def treeRootedGraphColoring (r s s' : ℕ) :
    (treeRootedGraph r s s').Coloring (Fin 2) :=
  Coloring.mk
    (fun v ↦ match v with
      | .center => 0
      | .mid _ => 1
      | .leaf _ _ => 0
      | .extra _ => 1)
    (by
      intro u v hadj
      cases u <;> cases v <;> dsimp only <;> first | exact False.elim hadj | decide)

private lemma treeRootedGraph_connected (r s s' : ℕ) :
    (treeRootedGraph r s s').Connected := by
  have hreach : ∀ v : TreeRootedVertex r s s', (treeRootedGraph r s s').Reachable .center v := by
    intro v
    rcases v with _ | i | ⟨i, j⟩ | m
    · exact Reachable.rfl
    · exact (treeRootedGraph_adj_center_mid i).reachable
    · exact (treeRootedGraph_adj_center_mid i).reachable.trans
        ((treeRootedGraph_adj_mid_leaf i i j).mpr rfl).reachable
    · exact (treeRootedGraph_adj_center_extra m).reachable
  have _ : Nonempty (TreeRootedVertex r s s') := ⟨.center⟩
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private def pathGraphColoring (n : ℕ) : (pathGraph n).Coloring (Fin 2) :=
  Coloring.mk (fun v : Fin n ↦ ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} hadj hEq ↦ by
    have hval : u.1 % 2 = v.1 % 2 := congrArg Fin.val hEq
    rcases pathGraph_adj.mp hadj with h | h <;> omega

private lemma pathGraph_connected_succ (ℓ : ℕ) : (pathGraph (ℓ + 1)).Connected := by
  have hreach :
      ∀ (k : ℕ) (hk : k < ℓ + 1), (pathGraph (ℓ + 1)).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reachable.rfl
    | succ k ih =>
      intro hk
      have hk' : k < ℓ + 1 := Nat.lt_of_succ_lt hk
      exact (ih hk').trans (Adj.reachable (pathGraph_adj.mpr (Or.inl rfl)))
  have _ : Nonempty (Fin (ℓ + 1)) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun u v ↦ (hreach u.1 u.2).symm.trans (hreach v.1 v.2)⟩

/-! ### 3. Case Analysis for Rational Exponents Near Two -/

/-- The exponent `2` is realisable, witnessed by the triangle $K_3$ via Turán's theorem
$\mathrm{ex}(n, K_3) = \lfloor n^2 / 4 \rfloor$. -/
theorem isRealisableExponent_two : IsRealisableExponent 2 :=
  SimpleGraph.isRealisableExponent_two

private lemma isRealisableExponent_case_mod_zero {a q : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ q) :
    IsRealisableExponent ((2 : ℝ) - (a : ℝ) / ((a : ℝ) * (q : ℝ))) := by
  let p : ℕ := q - 1
  have hexp : (2 : ℝ) - (a : ℝ) / ((a : ℝ) * (q : ℝ)) = 2 - 1 / (1 + (p : ℝ)) := by
    have ha0 : (a : ℝ) ≠ 0 := by positivity
    have hqp : (1 : ℝ) + (p : ℝ) = (q : ℝ) := by
      have hp : 1 + p = q := by omega
      exact_mod_cast hp
    rw [hqp]
    field_simp
  rw [hexp]
  exact SimpleGraph.isRealisableExponent_one_add_inv p

private lemma isRealisableExponent_case_mod_one {a q : ℕ} (ha : 1 ≤ a) (hq : 1 ≤ q) :
    IsRealisableExponent ((2 : ℝ) - (a : ℝ) / ((a : ℝ) * (q : ℝ) + 1)) := by
  let ℓ : ℕ := a + 1
  have hℓ : 2 ≤ ℓ := by omega
  let p : ℕ := q - 1
  have hρ_eq :
      (pathGraph (ℓ + 1)).rootedDensity (pathGraphEndpoints ℓ) = ((a : ℝ) + 1) / (a : ℝ) := by
    rw [SimpleGraph.rootedDensity_pathGraphEndpoints hℓ]
    have hℓR : (ℓ : ℝ) = (a : ℝ) + 1 := by exact_mod_cast (rfl : ℓ = a + 1)
    rw [hℓR]
    ring
  have hρ1 : 1 ≤ (pathGraph (ℓ + 1)).rootedDensity (pathGraphEndpoints ℓ) := by
    rw [hρ_eq, le_div_iff₀ (by positivity)]
    linarith
  have hEx : ∀ t : ℕ, 1 ≤ t → ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n ((pathGraph (ℓ + 1)).rootedPower (pathGraphEndpoints ℓ) t) : ℝ) ≤
        C * (n : ℝ) ^ (2 - 1 / (pathGraph (ℓ + 1)).rootedDensity (pathGraphEndpoints ℓ)) := by
    intro t ht
    obtain ⟨C, hC, hbound⟩ := SimpleGraph.exists_extremalNumber_thetaGraph_le (t := t) hℓ ht
    have hexp_θ :
        (1 : ℝ) + 1 / (ℓ : ℝ) =
          2 - 1 / (pathGraph (ℓ + 1)).rootedDensity (pathGraphEndpoints ℓ) := by
      rw [hρ_eq]
      have hℓR : (ℓ : ℝ) = (a : ℝ) + 1 := by exact_mod_cast (rfl : ℓ = a + 1)
      have ha1_ne : (a : ℝ) + 1 ≠ 0 := by positivity
      rw [hℓR]
      field_simp
      ring
    refine ⟨C, hC, fun n ↦ ?_⟩
    rw [← extremalNumber_congr_right (SimpleGraph.thetaGraphIsoRootedPowerPathGraph hℓ), ← hexp_θ]
    exact hbound n
  have hshift :=
    isRealisableExponent_shift_of_rooted (pathGraph (ℓ + 1)) (pathGraphEndpoints ℓ)
      (pathGraph_connected_succ ℓ) (SimpleGraph.isBalancedRooted_pathGraphEndpoints hℓ)
      hρ1 (pathGraphColoring (ℓ + 1)) hEx p
  have hexp :
      2 - 1 / ((pathGraph (ℓ + 1)).rootedDensity (pathGraphEndpoints ℓ) + (p : ℝ)) =
        (2 : ℝ) - (a : ℝ) / ((a : ℝ) * (q : ℝ) + 1) := by
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    have hpR : (p : ℝ) = (q : ℝ) - 1 := by
      have hp : p + 1 = q := by omega
      have hp' : (p : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hp
      linarith
    have hsum :
        (pathGraph (ℓ + 1)).rootedDensity (pathGraphEndpoints ℓ) + (p : ℝ) =
          ((a : ℝ) * (q : ℝ) + 1) / (a : ℝ) := by
      rw [hρ_eq, hpR]
      field_simp
      ring
    rw [hsum, one_div_div]
  rwa [hexp] at hshift

private lemma isRealisableExponent_case_mod_pred {a q : ℕ} (ha : 3 ≤ a) (hq : 1 ≤ q) :
    IsRealisableExponent ((2 : ℝ) - (a : ℝ) / ((a : ℝ) * (q : ℝ) + ((a - 1 : ℕ) : ℝ))) := by
  let r : ℕ := a - 1
  have hr1 : 1 ≤ r := by omega
  let p : ℕ := q - 1
  have hbal : (treeRootedGraph r 1 1).IsBalancedRooted (treeRootSet r 1 1) :=
    (isBalancedRooted_treeRootedGraph_iff hr1 (by omega)).mpr ⟨by omega, by omega⟩
  have hρ_eq :
      (treeRootedGraph r 1 1).rootedDensity (treeRootSet r 1 1) =
        (2 * (r : ℝ) + 1) / ((r : ℝ) + 1) := by
    rw [rootedDensity_treeRootedGraph]
    push_cast
    ring
  have hρ1 : 1 ≤ (treeRootedGraph r 1 1).rootedDensity (treeRootSet r 1 1) := by
    rw [hρ_eq, le_div_iff₀ (by positivity)]
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    linarith
  have hEx : ∀ t : ℕ, 1 ≤ t → ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n ((treeRootedGraph r 1 1).rootedPower (treeRootSet r 1 1) t) : ℝ) ≤
        C * (n : ℝ) ^
          (2 - 1 / (treeRootedGraph r 1 1).rootedDensity (treeRootSet r 1 1)) := by
    intro t ht
    obtain ⟨C, hC, hbound⟩ :=
      exists_extremalNumber_tPower_le (r := r) (s := 1) (s' := 1)
        le_rfl (by omega) (by omega) ht
    have hexp_t :
        (2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * ((1 : ℕ) : ℝ) + (r : ℝ) + ((1 : ℕ) : ℝ)) =
          2 - 1 / (treeRootedGraph r 1 1).rootedDensity (treeRootSet r 1 1) := by
      rw [hρ_eq, one_div_div]
      push_cast
      ring
    refine ⟨C, hC, fun n ↦ ?_⟩
    rw [← hexp_t]
    exact hbound n
  have hshift :=
    isRealisableExponent_shift_of_rooted (treeRootedGraph r 1 1) (treeRootSet r 1 1)
      (treeRootedGraph_connected r 1 1) hbal hρ1 (treeRootedGraphColoring r 1 1) hEx p
  have hexp :
      2 - 1 / ((treeRootedGraph r 1 1).rootedDensity (treeRootSet r 1 1) + (p : ℝ)) =
        (2 : ℝ) - (a : ℝ) / ((a : ℝ) * (q : ℝ) + ((a - 1 : ℕ) : ℝ)) := by
    have hra : (r : ℝ) + 1 = (a : ℝ) := by
      have h : r + 1 = a := by omega
      exact_mod_cast h
    have hpR : (p : ℝ) = (q : ℝ) - 1 := by
      have h : p + 1 = q := by omega
      have h' : (p : ℝ) + 1 = (q : ℝ) := by exact_mod_cast h
      linarith
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    have hsum :
        (treeRootedGraph r 1 1).rootedDensity (treeRootSet r 1 1) + (p : ℝ) =
          ((a : ℝ) * (q : ℝ) + (r : ℝ)) / (a : ℝ) := by
      rw [hρ_eq, hra, hpR]
      field_simp
      linarith [hra]
    change 2 - 1 / ((treeRootedGraph r 1 1).rootedDensity (treeRootSet r 1 1) + (p : ℝ)) =
      (2 : ℝ) - (a : ℝ) / ((a : ℝ) * (q : ℝ) + (r : ℝ))
    rw [hsum, one_div_div]
  rwa [hexp] at hshift

private lemma isRealisableExponent_case_mod_mid {a q rem : ℕ}
    (hrem_lo : 2 ≤ rem) (hrem_hi : rem + 2 ≤ a)
    (hsq : (a - 1) ^ 2 ≤ a * q + rem) :
    IsRealisableExponent ((2 : ℝ) - (a : ℝ) / ((a : ℝ) * (q : ℝ) + (rem : ℝ))) := by
  have ha4 : 4 ≤ a := by omega
  let r : ℕ := a - 1
  let s : ℕ := r - rem
  have hs : 1 ≤ s := by omega
  have hsr : s + 2 ≤ r := by omega
  have hsq_le_q : s ≤ q := by
    by_contra hlt
    have hqs : q + 1 ≤ s := by omega
    have hZ_sq : ((a : ℤ) - 1) ^ 2 ≤ (a : ℤ) * (q : ℤ) + (rem : ℤ) := by
      have ha1 : (((a - 1 : ℕ) : ℤ)) = (a : ℤ) - 1 := by omega
      have hcast : (((a - 1) ^ 2 : ℕ) : ℤ) ≤ ((a * q + rem : ℕ) : ℤ) := by exact_mod_cast hsq
      simpa [ha1] using hcast
    have hZ_q : (q : ℤ) ≤ (a : ℤ) - 2 - (rem : ℤ) := by omega
    have hZ_rem : (2 : ℤ) ≤ (rem : ℤ) := by omega
    have hZ_a : (4 : ℤ) ≤ (a : ℤ) := by omega
    nlinarith
  let p : ℕ := q - s
  have hbal : (fGraph r s).IsBalancedRooted (fRootSet r s) :=
    isBalancedRooted_fGraph hs (by omega : s ≤ r)
  have hρ_eq :
      (fGraph r s).rootedDensity (fRootSet r s) =
        ((r : ℝ) * (s : ℝ) + (r : ℝ)) / ((r : ℝ) + 1) :=
    rootedDensity_fGraph r s
  have hρ1 : 1 ≤ (fGraph r s).rootedDensity (fRootSet r s) := by
    rw [hρ_eq, le_div_iff₀ (by positivity)]
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    nlinarith
  have hEx : ∀ t : ℕ, 1 ≤ t → ∃ C > (0 : ℝ), ∀ n : ℕ,
      (extremalNumber n ((fGraph r s).rootedPower (fRootSet r s) t) : ℝ) ≤
        C * (n : ℝ) ^ (2 - 1 / (fGraph r s).rootedDensity (fRootSet r s)) := by
    intro t ht
    obtain ⟨C, hC, hbound⟩ := exists_extremalNumber_fPower_le hs hsr ht
    have hexp_f :
        (2 : ℝ) - ((r : ℝ) + 1) / ((r : ℝ) * (s : ℝ) + (r : ℝ)) =
          2 - 1 / (fGraph r s).rootedDensity (fRootSet r s) := by
      rw [hρ_eq, one_div_div]
    refine ⟨C, hC, fun n ↦ ?_⟩
    rw [← hexp_f]
    exact hbound n
  have hshift :=
    isRealisableExponent_shift_of_rooted (fGraph r s) (fRootSet r s)
      (treeRootedGraph_connected r s 0) hbal hρ1 (treeRootedGraphColoring r s 0) hEx p
  have hexp :
      2 - 1 / ((fGraph r s).rootedDensity (fRootSet r s) + (p : ℝ)) =
        (2 : ℝ) - (a : ℝ) / ((a : ℝ) * (q : ℝ) + (rem : ℝ)) := by
    have hra : (r : ℝ) + 1 = (a : ℝ) := by
      have h : r + 1 = a := by omega
      exact_mod_cast h
    have hsrem : (s : ℝ) + (rem : ℝ) = (r : ℝ) := by
      have h : s + rem = r := by omega
      exact_mod_cast h
    have hpR : (p : ℝ) + (s : ℝ) = (q : ℝ) := by
      have h : p + s = q := by omega
      exact_mod_cast h
    have ha_ne : (a : ℝ) ≠ 0 := by positivity
    have hsum :
        (fGraph r s).rootedDensity (fRootSet r s) + (p : ℝ) =
          ((a : ℝ) * (q : ℝ) + (rem : ℝ)) / (a : ℝ) := by
      rw [hρ_eq, hra]
      field_simp
      nlinarith [hra, hsrem, hpR]
    rw [hsum, one_div_div]
  rwa [hexp] at hshift

/-! ### 4. Rational Exponents Near Two and Concrete Witnesses -/

/-- For all natural numbers `a` and `b ≥ max a ((a - 1) ^ 2)` with `1 ≤ b` (so
`2 - a / b ∈ [1, 2]`), the rational exponent `2 - (a : ℝ) / (b : ℝ)` is realisable. -/
theorem isRealisableExponent_two_sub_div
    {a b : ℕ} (hb_pos : 1 ≤ b) (hb : max a ((a - 1) ^ 2) ≤ b) :
    IsRealisableExponent ((2 : ℝ) - (a : ℝ) / (b : ℝ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb_ne : (b : ℝ) ≠ 0 := by positivity
    have hexp : (2 : ℝ) - ((0 : ℕ) : ℝ) / (b : ℝ) = 2 := by
      rw [sub_eq_self, div_eq_iff hb_ne, zero_mul, Nat.cast_zero]
    rw [hexp]
    exact isRealisableExponent_two
  · have hab : a ≤ b := (le_max_left _ _).trans hb
    have hsq : (a - 1) ^ 2 ≤ b := (le_max_right _ _).trans hb
    let q : ℕ := b / a
    let rem : ℕ := b % a
    have hb_div : a * q + rem = b := Nat.div_add_mod b a
    have hrem_lt : rem < a := Nat.mod_lt b ha
    have hq_pos : 1 ≤ q := by nlinarith
    have hb_real : (b : ℝ) = (a : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hb_div.symm
    rcases rem with _ | _ | rem'
    · have hb_mul : (b : ℝ) = (a : ℝ) * (q : ℝ) := by simpa using hb_real
      rw [hb_mul]
      exact isRealisableExponent_case_mod_zero ha hq_pos
    · have hb_one : (b : ℝ) = (a : ℝ) * (q : ℝ) + 1 := by simpa using hb_real
      rw [hb_one]
      exact isRealisableExponent_case_mod_one ha hq_pos
    · by_cases hlast : rem' + 2 = a - 1
      · have ha3 : 3 ≤ a := by omega
        have hb_pred : (b : ℝ) = (a : ℝ) * (q : ℝ) + ((a - 1 : ℕ) : ℝ) := by
          rw [hb_real, show ((rem' + 2 : ℕ) : ℝ) = ((a - 1 : ℕ) : ℝ) by exact_mod_cast hlast]
        rw [hb_pred]
        exact isRealisableExponent_case_mod_pred ha3 hq_pos
      · rw [hb_real]
        exact isRealisableExponent_case_mod_mid (by omega) (by omega) (hb_div.symm ▸ hsq)

/-- For all positive integers `a ≥ 1` and `b ≥ max a ((a - 1) ^ 2)`, the rational exponent
`2 - (a : ℝ) / (b : ℝ) ∈ [1, 2)` is realisable. -/
theorem isRealisableExponent_two_sub_div_of_pos
    {a : ℕ} (ha : 1 ≤ a) {b : ℕ} (hb : max a ((a - 1) ^ 2) ≤ b) :
    IsRealisableExponent ((2 : ℝ) - (a : ℝ) / (b : ℝ)) :=
  isRealisableExponent_two_sub_div (ha.trans ((le_max_left _ _).trans hb)) hb

/-- Every rational `q : ℚ` expressible as `q = 2 - (a : ℚ) / (b : ℚ)` for integers `a ≥ 1` and
`b ≥ max a ((a - 1) ^ 2)` is a realisable Turán exponent. -/
theorem isRealisableExponent_rat_near_two
    (q : ℚ) {a b : ℕ} (ha : 1 ≤ a) (hb : max a ((a - 1) ^ 2) ≤ b)
    (hq : q = 2 - (a : ℚ) / (b : ℚ)) :
    IsRealisableExponent (q : ℝ) := by
  have hcast : (q : ℝ) = (2 : ℝ) - (a : ℝ) / (b : ℝ) := by
    rw [hq]
    push_cast
    rfl
  rw [hcast]
  exact isRealisableExponent_two_sub_div_of_pos ha hb

/-- Concrete realisability witness: `7 / 5 = 2 - 3 / 5` (`a = 3, b = 5 ≥ max 3 4`) is a realisable
Turán exponent. -/
theorem isRealisableExponent_seven_fifths : IsRealisableExponent (7 / 5 : ℝ) := by
  have h := isRealisableExponent_two_sub_div_of_pos (a := 3) (b := 5) (by decide) (by decide)
  norm_num at h
  exact h

/-- Concrete realisability witness: `8 / 5 = 2 - 4 / 10` (`a = 4, b = 10 ≥ max 4 9`, exercising the
shifted $F_{3, 1}$ branch `b mod 4 = 2`) is a realisable Turán exponent. -/
theorem isRealisableExponent_eight_fifths : IsRealisableExponent (8 / 5 : ℝ) := by
  have h := isRealisableExponent_two_sub_div_of_pos (a := 4) (b := 10) (by decide) (by decide)
  norm_num at h
  exact h

/-- Concrete realisability witness in lowest terms: `29 / 17 = 2 - 5 / 17` (`a = 5, b = 17 ≥ 16`,
exercising the $F_{4, 2}$ branch `r = 4, s = 2` where `r < s ^ 3 - 1`) is a realisable Turán
exponent. -/
theorem isRealisableExponent_twenty_nine_seventeenths : IsRealisableExponent (29 / 17 : ℝ) := by
  have h := isRealisableExponent_two_sub_div_of_pos (a := 5) (b := 17) (by decide) (by decide)
  norm_num at h
  exact h

end Papers.arxiv_2203_03375
