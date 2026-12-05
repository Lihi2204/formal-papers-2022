module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Brian M. Kamau, J. Carlos
   Martínez Mori, Roger Tian, "On the Outcome Map of MVP Parking Functions: Permutations
   Avoiding 321 and 3412, and Motzkin Paths", arXiv:2207.13041,
   https://arxiv.org/abs/2207.13041, DOI: https://doi.org/10.54550/ECA2023V3S2R11. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import PaperLib.Combinatorics.Enumerative.Lukasiewicz
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Papers.arxiv_2207_13041.Outcome
import PaperLib.Combinatorics.Enumerative.Motzkin
import Mathlib.Tactic.FinCases

/-!
# Forward Map from the Longest-Word MVP Fiber to Motzkin Paths

This module formalizes the first part of Section 4 of `arXiv:2207.13041`, constructing the lattice
path map $\Phi : [n]^n \to \mathcal{P}_n$ and proving that its restriction to the MVP outcome fiber
$\mathcal{O}_{\mathrm{MVP}_n}^{-1}(w_0)$ of the longest permutation
$w_0 = (n, n-1, \ldots, 2, 1)$ (`Fin.revPerm`) lands in the set $\mathcal{M}_n$ of Motzkin paths of
length $n$ (`MotzkinPath n`).

## Main declarations

- `Papers.arxiv_2207_13041.motzkinStepInt`:
  vertical step displacement in `{-1, 0, 1} ⊆ ℤ` for `Combinatorics.MotzkinStep`.
- `Papers.arxiv_2207_13041.prefLatticePath`, `Papers.arxiv_2207_13041.prefStepInt`:
  the preference-multiplicity lattice path map $\Phi : [n]^n \to \mathcal{P}_n$ and its integer
  step displacements.
- `Papers.arxiv_2207_13041.prefLatticePath_example_first`,
  `Papers.arxiv_2207_13041.prefLatticePath_example_second`:
  evaluation of $\Phi$ on $(2, 2, 1, 3)$ and $(2, 1, 2, 3)$ yielding $HUHD$.
- `Papers.arxiv_2207_13041.prefCount_le_two_of_mem_mvpFiber_revPerm`,
  `Papers.arxiv_2207_13041.prefStepInt_eq_prefCount_sub_one`:
  at most two cars prefer any spot when $\mathcal{O}_{\mathrm{MVP}_n}(\alpha) = w_0$, so
  $\mathrm{prefStepInt}(\alpha, j) = \mathrm{prefCount}(\alpha, j) - 1$.
- `Papers.arxiv_2207_13041.card_down_le_card_up_prefix`,
  `Papers.arxiv_2207_13041.card_down_le_card_up_Iic`,
  `Papers.arxiv_2207_13041.prefLatticePath_zero_eq_level_or_up`,
  `Papers.arxiv_2207_13041.card_up_le_card_down_Ici`,
  `Papers.arxiv_2207_13041.card_up_le_card_down_suffix`:
  prefix upward-step dominance, initial-step non-negativity, and suffix downward-step dominance.
- `Papers.arxiv_2207_13041.prefMotzkinPath`:
  induced forward map $\Phi : \mathcal{O}_{\mathrm{MVP}_n}^{-1}(w_0) \to \mathcal{M}_n$ under
  standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2207.13041`):
  - Motzkin path preliminaries and `\label{fig:Motzkin path}` (lines 876–960):
    `MotzkinPath`, `card_motzkinPath_four`, `card_motzkinPath_eq_sum_choose_mul_catalan`,
    `motzkinStepInt`.
  - `\label{lattice}` (lines 964–974): `prefLatticePath`, `prefStepInt`.
  - `\label{fig:path}` (lines 976–997):
    `prefLatticePath_example_first`, `prefLatticePath_example_second`.
  - `\label{twoOnes}` (lines 1007–1014):
    `prefCount_le_two_of_mem_mvpFiber_revPerm`, `prefStepInt_eq_prefCount_sub_one`.
  - `\label{lem:down}` (lines 1017–1025):
    `card_down_le_card_up_prefix`, `card_down_le_card_up_Iic`.
  - `\label{start at (0,0)}` (lines 1027–1032): `prefLatticePath_zero_eq_level_or_up`.
  - `\label{lem:up}` (lines 1034–1039):
    `card_up_le_card_down_Ici`, `card_up_le_card_down_suffix`.
  - `\label{parking to motzkin}` (lines 1043–1048):
    `card_up_eq_card_down_of_mem_mvpFiber_revPerm`, `prefMotzkinPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_13041

open Equiv Finset

/-! ### Motzkin path preliminaries, step displacements, and the longest permutation -/

/-- There are exactly `9` Motzkin paths of length `4`. -/
theorem card_motzkinPath_four : Fintype.card (MotzkinPath 4) = 9 := by
  rw [card_motzkinPath, Nat.motzkin_four]

/-- Closed Catalan-binomial formula for the number of Motzkin paths of length `n`:
$|\mathcal{M}_n| = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} C_k$. -/
theorem card_motzkinPath_eq_sum_choose_mul_catalan (n : ℕ) :
    Fintype.card (MotzkinPath n) =
      ∑ k ∈ Finset.range (n / 2 + 1), n.choose (2 * k) * catalan k := by
  rw [card_motzkinPath, Nat.motzkin_eq_sum_choose_mul_catalan]

/-- Vertical displacement in `ℤ` associated with a step in `{U, H, D}`: `+1` for `.up`, `0` for
`.level`, and `-1` for `.down`. -/
def motzkinStepInt : Combinatorics.MotzkinStep → ℤ
  | .up => 1
  | .level => 0
  | .down => -1

/-- Unfolding formula for `motzkinStepInt`. -/
theorem motzkinStepInt_def :
    motzkinStepInt = fun
      | .up => 1
      | .level => 0
      | .down => -1 := by
  rfl

@[simp] theorem motzkinStepInt_up : motzkinStepInt .up = 1 := by
  rfl

@[simp] theorem motzkinStepInt_level : motzkinStepInt .level = 0 := by
  rfl

@[simp] theorem motzkinStepInt_down : motzkinStepInt .down = -1 := by
  rfl

/-- Every Motzkin step has vertical displacement at most `1`. -/
theorem motzkinStepInt_le_one (s : Combinatorics.MotzkinStep) : motzkinStepInt s ≤ 1 := by
  cases s <;> decide

/-- Every Motzkin step has vertical displacement at least `-1`. -/
theorem neg_one_le_motzkinStepInt (s : Combinatorics.MotzkinStep) : -1 ≤ motzkinStepInt s := by
  cases s <;> decide

/-- The integer displacement map on `Combinatorics.MotzkinStep` is injective. -/
theorem motzkinStepInt_injective : Function.Injective motzkinStepInt := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> simp_all

@[simp] theorem motzkinStepInt_eq_one_iff {s : Combinatorics.MotzkinStep} :
    motzkinStepInt s = 1 ↔ s = .up := by
  cases s <;> decide

@[simp] theorem motzkinStepInt_eq_zero_iff {s : Combinatorics.MotzkinStep} :
    motzkinStepInt s = 0 ↔ s = .level := by
  cases s <;> decide

@[simp] theorem motzkinStepInt_eq_neg_one_iff {s : Combinatorics.MotzkinStep} :
    motzkinStepInt s = -1 ↔ s = .down := by
  cases s <;> decide

private theorem revPerm_lt_revPerm {n : ℕ} {i j : Fin n} :
    Fin.revPerm i < Fin.revPerm j ↔ j < i := by
  simp [Fin.rev_lt_rev]

private theorem revPerm_lt_iff {n : ℕ} {i j : Fin n} :
    Fin.revPerm i < j ↔ Fin.revPerm j < i := by
  simp [Fin.rev_lt_iff]

/-! ### Preference-multiplicity lattice paths -/

/-- The lattice path map $\Phi : [n]^n \to \mathcal{P}_n$ assigning to a preference vector
`v : Fin n → Fin n` and spot `j : Fin n` a downward step `.down` if no cars prefer `j`, a
horizontal step `.level` if exactly one car prefers `j`, and an upward step `.up` if at least two
cars prefer `j`. -/
def prefLatticePath {n : ℕ} (v : Fin n → Fin n) (j : Fin n) : Combinatorics.MotzkinStep :=
  if Combinatorics.prefCount v j = 0 then .down
  else if Combinatorics.prefCount v j = 1 then .level
  else .up

/-- Unapplied unfolding formula for `prefLatticePath`. -/
theorem prefLatticePath_def {n : ℕ} (v : Fin n → Fin n) :
    prefLatticePath v = fun j ↦
      if Combinatorics.prefCount v j = 0 then .down
      else if Combinatorics.prefCount v j = 1 then .level
      else .up := by
  rfl

/-- Pointwise unfolding formula for `prefLatticePath`. -/
theorem prefLatticePath_apply {n : ℕ} (v : Fin n → Fin n) (j : Fin n) :
    prefLatticePath v j =
      if Combinatorics.prefCount v j = 0 then .down
      else if Combinatorics.prefCount v j = 1 then .level
      else .up := by
  rfl

@[simp] theorem prefLatticePath_eq_down_iff {n : ℕ} {v : Fin n → Fin n} {j : Fin n} :
    prefLatticePath v j = .down ↔ Combinatorics.prefCount v j = 0 := by
  rw [prefLatticePath_apply]
  split_ifs with h0 h1 <;> simp_all

@[simp] theorem prefLatticePath_eq_level_iff {n : ℕ} {v : Fin n → Fin n} {j : Fin n} :
    prefLatticePath v j = .level ↔ Combinatorics.prefCount v j = 1 := by
  rw [prefLatticePath_apply]
  split_ifs with h0 h1 <;> simp_all

@[simp] theorem prefLatticePath_eq_up_iff {n : ℕ} {v : Fin n → Fin n} {j : Fin n} :
    prefLatticePath v j = .up ↔ 2 ≤ Combinatorics.prefCount v j := by
  rw [prefLatticePath_apply]
  split_ifs with h0 h1
  · simp [h0]
  · simp [h1]
  · simp only [true_iff]
    omega

/-- Integer vertical displacement of the `j`th step of `prefLatticePath v`. -/
def prefStepInt {n : ℕ} (v : Fin n → Fin n) (j : Fin n) : ℤ :=
  motzkinStepInt (prefLatticePath v j)

/-- Unapplied unfolding formula for `prefStepInt`. -/
theorem prefStepInt_def {n : ℕ} (v : Fin n → Fin n) :
    prefStepInt v = fun j ↦ motzkinStepInt (prefLatticePath v j) := by
  rfl

@[simp] theorem prefStepInt_apply {n : ℕ} (v : Fin n → Fin n) (j : Fin n) :
    prefStepInt v j = motzkinStepInt (prefLatticePath v j) := by
  rfl

/-- For any subset of spots `S`, the sum of `prefStepInt v` over `S` equals the number of upward
steps in `S` minus the number of downward steps in `S`. -/
theorem sum_prefStepInt_eq_sub_card {n : ℕ} (v : Fin n → Fin n) (S : Finset (Fin n)) :
    ∑ j ∈ S, prefStepInt v j =
      ((S.filter fun j ↦ prefLatticePath v j = .up).card : ℤ) -
        ((S.filter fun j ↦ prefLatticePath v j = .down).card : ℤ) := by
  have hpt : ∀ j : Fin n, prefStepInt v j =
      (if prefLatticePath v j = .up then (1 : ℤ) else 0) -
        (if prefLatticePath v j = .down then (1 : ℤ) else 0) := by
    intro j
    rw [prefStepInt_apply]
    cases hs : prefLatticePath v j <;> simp
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_boole]

/-- For the 1-indexed preference vector $v = (2, 2, 1, 3) \in [4]^4$ (`![1, 1, 0, 2]`), the
associated lattice path is $HUHD$ (`![.level, .up, .level, .down]`). -/
theorem prefLatticePath_example_first :
    prefLatticePath (![1, 1, 0, 2] : Fin 4 → Fin 4) = ![.level, .up, .level, .down] := by
  funext j
  fin_cases j <;> decide

/-- For the 1-indexed preference vector $v' = (2, 1, 2, 3) \in [4]^4$ (`![1, 0, 1, 2]`), the
associated lattice path is also $HUHD$ (`![.level, .up, .level, .down]`). -/
theorem prefLatticePath_example_second :
    prefLatticePath (![1, 0, 1, 2] : Fin 4 → Fin 4) = ![.level, .up, .level, .down] := by
  funext j
  fin_cases j <;> decide

/-! ### Multiplicity bound for the longest-word fiber -/

/-- If `α` is an MVP parking function, then at every step `t ≤ n`, every car `c` that has already
arrived (`c.1 < t`) occupies some spot in `mvpStreet α t`. -/
theorem exists_mvpStreet_eq_some_of_lt {n : ℕ} {α : Fin n → Fin n}
    (hα : IsMVPParkingFunction α) {t : ℕ} (ht : t ≤ n) {c : Fin n} (hc : c.1 < t) :
    ∃ j : Fin n, mvpStreet α t j = some c := by
  have hn : 0 < n := Nat.zero_lt_of_lt c.isLt
  let k : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hpf : Combinatorics.IsParkingFunction α :=
    (isMVPParkingFunction_iff_isParkingFunction α).mp hα
  have hcap : ∀ j₀ : Fin n, j₀ ≤ k →
      (Finset.univ.filter fun d : Fin n ↦ d.1 < t ∧ j₀ ≤ α d ∧ α d ≤ k).card ≤
        k.1 + 1 - j₀.1 := by
    intro j₀ _
    have hex : Combinatorics.excess α j₀ ≤ 0 :=
      (Combinatorics.isParkingFunction_iff_excess_le_zero α).mp hpf j₀
    rw [Combinatorics.excess_def] at hex
    have hsub : (Finset.univ.filter fun d : Fin n ↦ d.1 < t ∧ j₀ ≤ α d ∧ α d ≤ k) ⊆
        Finset.univ.filter fun d : Fin n ↦ j₀ ≤ α d := by
      intro d hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, (Finset.mem_filter.mp hd).2.2.1⟩
    have hle : (Finset.univ.filter fun d : Fin n ↦ d.1 < t ∧ j₀ ≤ α d ∧ α d ≤ k).card ≤
        (Finset.univ.filter fun d : Fin n ↦ j₀ ≤ α d).card :=
      Finset.card_le_card hsub
    have hk_val : k.1 + 1 = n := Nat.sub_add_cancel hn
    omega
  have hc_le : α c ≤ k := Fin.le_def.mpr (Nat.le_sub_one_of_lt (α c).isLt)
  obtain ⟨j, _, hj⟩ := (mvpStreet_prefix_closure α ht k hcap).2.1 c hc hc_le
  exact ⟨j, hj⟩

/-- If an MVP parking function `α` has outcome `Fin.revPerm` ($w_0 = (n, n-1, \ldots, 2, 1)$), then
every spot `i` is preferred by at most two cars. -/
theorem prefCount_le_two_of_mem_mvpFiber_revPerm {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) (i : Fin n) :
    Combinatorics.prefCount α i ≤ 2 := by
  have hout : IsMVPOutcome α Fin.revPerm := mem_mvpFiber.mp hα
  have hmvp : IsMVPParkingFunction α := isMVPParkingFunction_of_isMVPOutcome hout
  have hfinal : ∀ j : Fin n, mvpStreet α n j = some (Fin.revPerm j) := isMVPOutcome_iff.mp hout
  by_contra hgt
  let S : Finset (Fin n) := Finset.univ.filter fun c : Fin n ↦ α c = i
  have hScard : 3 ≤ S.card := by
    have heq : S.card = Combinatorics.prefCount α i := (Combinatorics.prefCount_def α i).symm
    omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let z : Fin n := S.max' hS_ne
  have hz_mem : z ∈ S := Finset.max'_mem S hS_ne
  have hz_pref : α z = i := (Finset.mem_filter.mp hz_mem).2
  have hz_eq : z = Fin.revPerm i := by
    have hmax := mvpStreet_final_eq_max_pref α i hS_ne
    rw [hfinal i, Option.some.injEq] at hmax
    exact hmax.symm
  let S' : Finset (Fin n) := S.erase z
  have hS'card : 2 ≤ S'.card := by
    have hcard : S'.card = S.card - 1 := Finset.card_erase_of_mem hz_mem
    omega
  have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
  let y : Fin n := S'.max' hS'_ne
  have hy_mem : y ∈ S' := Finset.max'_mem S' hS'_ne
  have hy_ne_z : y ≠ z := (Finset.mem_erase.mp hy_mem).1
  have hy_S : y ∈ S := (Finset.mem_erase.mp hy_mem).2
  have hy_pref : α y = i := (Finset.mem_filter.mp hy_S).2
  have hyz : y < z := lt_of_le_of_ne (Finset.le_max' S y hy_S) hy_ne_z
  have hnopref_yz : ∀ d : Fin n, y.1 + 1 ≤ d.1 → d.1 < z.1 → α d ≠ i := by
    intro d hdy hdz hdi
    have hd_S : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdi⟩
    have hd_ne_z : d ≠ z := by
      rintro rfl
      exact lt_irrefl z.1 hdz
    have hd_S' : d ∈ S' := Finset.mem_erase.mpr ⟨hd_ne_z, hd_S⟩
    have hd_le_y : d ≤ y := Finset.le_max' S' d hd_S'
    exact not_lt_of_ge (Fin.le_def.mp hd_le_y) hdy
  let S'' : Finset (Fin n) := S'.erase y
  have hS''_ne : S''.Nonempty := by
    have hcard : S''.card = S'.card - 1 := Finset.card_erase_of_mem hy_mem
    exact Finset.card_pos.mp (by omega)
  obtain ⟨x, hx_mem⟩ := hS''_ne
  have hx_ne_y : x ≠ y := (Finset.mem_erase.mp hx_mem).1
  have hx_S' : x ∈ S' := (Finset.mem_erase.mp hx_mem).2
  have hx_pref : α x = i := (Finset.mem_filter.mp (Finset.mem_erase.mp hx_S').2).2
  have hxy : x < y := lt_of_le_of_ne (Finset.le_max' S' x hx_S') hx_ne_y
  have hxz : x < z := hxy.trans hyz
  have hy_succ : mvpStreet α (y.1 + 1) i = some y := by
    simpa [hy_pref] using mvpStreet_apply_pref_succ α y
  have hy_at_z : mvpStreet α z.1 i = some y :=
    mvpStreet_eq_of_no_pref α (Nat.succ_le_of_lt (Fin.lt_def.mp hyz)) hy_succ hnopref_yz
  obtain ⟨sx, hsx_at_z⟩ :=
    exists_mvpStreet_eq_some_of_lt hmvp z.isLt.le (Fin.lt_def.mp hxz)
  have hsx_ne_i : sx ≠ i := by
    rintro rfl
    rw [hy_at_z, Option.some.injEq] at hsx_at_z
    exact hx_ne_y hsx_at_z.symm
  obtain ⟨hi_le_sx, hicc⟩ := mvpStreet_pref_le_and_Icc_isSome α z.1 hsx_at_z
  rw [hx_pref] at hi_le_sx hicc
  have hi_lt_sx : i < sx := lt_of_le_of_ne hi_le_sx hsx_ne_i.symm
  have hgt_some : (firstEmptyGt (mvpStreet α z.1) i).isSome = true := by
    have hz_ok := isMVPParkingFunction_iff.mp hmvp z
    rw [hz_pref, hy_at_z] at hz_ok
    simpa using hz_ok
  obtain ⟨qy, hqy_gt⟩ := Option.isSome_iff_exists.mp hgt_some
  obtain ⟨hi_lt_qy, hqy_none, _⟩ := firstEmptyGt_eq_some_iff.mp hqy_gt
  have hsx_lt_qy : sx < qy := by
    by_contra hle
    have his := hicc qy hi_lt_qy.le (not_lt.mp hle)
    simp [hqy_none] at his
  have hstep_z : mvpStreet α (z.1 + 1) =
      Function.update (Function.update (mvpStreet α z.1) i (some z)) qy (some y) := by
    rw [mvpStreet_succ_of_lt α z.isLt, hz_pref, mvpStep_of_eq_some_of_eq_some hy_at_z hqy_gt]
  have hqy_succ : mvpStreet α (z.1 + 1) qy = some y := by
    rw [hstep_z, Function.update_self]
  have hsx_succ : mvpStreet α (z.1 + 1) sx = some x := by
    rw [hstep_z, Function.update_of_ne (ne_of_lt hsx_lt_qy), Function.update_of_ne hsx_ne_i,
      hsx_at_z]
  have hlat_lt_i : ∀ d : Fin n, z.1 + 1 ≤ d.1 → α d < i := by
    intro d hd
    have hzd : Fin.revPerm i < d := hz_eq ▸ Fin.lt_def.mpr hd
    let r : Fin n := Fin.revPerm d
    have hr_lt_i : r < i := revPerm_lt_iff.mp hzd
    have hd_final : mvpStreet α n r = some d := by
      simpa [r] using hfinal r
    exact (mvpStreet_pref_le α hd_final).trans_lt hr_lt_i
  have hsx_final : mvpStreet α n sx = some x :=
    mvpStreet_final_eq_of_no_later_pref α hsx_succ z.isLt fun d hd hdsx ↦
      ne_of_lt ((hlat_lt_i d hd).trans hi_lt_sx) hdsx
  have hqy_final : mvpStreet α n qy = some y :=
    mvpStreet_final_eq_of_no_later_pref α hqy_succ z.isLt fun d hd hdqy ↦
      ne_of_lt ((hlat_lt_i d hd).trans hi_lt_qy) hdqy
  have hsx_rev : Fin.revPerm sx = x := by
    have h := hfinal sx
    rw [hsx_final, Option.some.injEq] at h
    exact h.symm
  have hqy_rev : Fin.revPerm qy = y := by
    have h := hfinal qy
    rw [hqy_final, Option.some.injEq] at h
    exact h.symm
  have hy_lt_x : y < x := by
    rw [← hqy_rev, ← hsx_rev]
    exact revPerm_lt_revPerm.mpr hsx_lt_qy
  exact lt_asymm hxy hy_lt_x

/-- Sharpness witness for the multiplicity bound `≤ 2` on `mvpFiber Fin.revPerm`: for `n = 3`,
`![1, 1, 0]` belongs to `mvpFiber Fin.revPerm` and spot `1` is preferred by `2` cars. -/
theorem mem_mvpFiber_revPerm_sharp_witness :
    (![1, 1, 0] : Fin 3 → Fin 3) ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin 3)) ∧
      Combinatorics.prefCount (![1, 1, 0] : Fin 3 → Fin 3) 1 = 2 := by
  refine ⟨mem_mvpFiber.mpr (isMVPOutcome_iff.mpr ?_), by decide⟩
  let α : Fin 3 → Fin 3 := ![1, 1, 0]
  have hs0 : mvpStreet α 0 = fun _ ↦ none := funext (mvpStreet_zero α)
  have hs1 : mvpStreet α 1 = Function.update (fun _ ↦ none) 1 (some 0) := by
    rw [mvpStreet_succ_of_lt α (by decide : 0 < 3)]
    change mvpStep (mvpStreet α 0) 0 1 = _
    rw [mvpStep_of_eq_none (mvpStreet_zero α 1), hs0]
  have hgt1 : firstEmptyGt (mvpStreet α 1) 1 = some 2 := by
    refine firstEmptyGt_eq_some_iff.mpr ⟨by decide, by simp [hs1], ?_⟩
    intro k hk1 hk2
    fin_cases k <;> simp at hk1 hk2
  have hs2 : mvpStreet α 2 =
      Function.update (Function.update (mvpStreet α 1) 1 (some 1)) 2 (some 0) := by
    rw [mvpStreet_succ_of_lt α (by decide : 1 < 3)]
    change mvpStep (mvpStreet α 1) 1 1 = _
    exact mvpStep_of_eq_some_of_eq_some (by simp [hs1]) hgt1
  have hs3 : mvpStreet α 3 = Function.update (mvpStreet α 2) 0 (some 2) := by
    rw [mvpStreet_succ_of_lt α (by decide : 2 < 3)]
    change mvpStep (mvpStreet α 2) 2 0 = _
    exact mvpStep_of_eq_none (by simp [hs2, hs1])
  intro j
  fin_cases j <;> simp [α, hs3, hs2, hs1]

/-- For any `α ∈ mvpFiber Fin.revPerm`, an upward step at spot `j` occurs if and only if spot `j`
is preferred by exactly two cars. -/
theorem prefLatticePath_eq_up_iff_of_mem_mvpFiber_revPerm {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) (j : Fin n) :
    prefLatticePath α j = .up ↔ Combinatorics.prefCount α j = 2 := by
  have hle := prefCount_le_two_of_mem_mvpFiber_revPerm hα j
  rw [prefLatticePath_eq_up_iff]
  omega

/-- Key displacement identity on `mvpFiber Fin.revPerm`: at every spot `j`, the integer step
displacement `prefStepInt α j` equals `(Combinatorics.prefCount α j : ℤ) - 1`. -/
theorem prefStepInt_eq_prefCount_sub_one {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) (j : Fin n) :
    prefStepInt α j = (Combinatorics.prefCount α j : ℤ) - 1 := by
  have hle : Combinatorics.prefCount α j ≤ 2 :=
    prefCount_le_two_of_mem_mvpFiber_revPerm hα j
  rw [prefStepInt_apply, prefLatticePath_apply]
  rcases h : Combinatorics.prefCount α j with _ | _ | _ | k
  · simp
  · simp
  · simp
  · omega

/-- Summing `prefStepInt α` over any `S : Finset (Fin n)` for `α ∈ mvpFiber Fin.revPerm` yields
the number of cars preferring a spot in `S` minus `S.card`. -/
theorem sum_prefStepInt_eq_sum_prefCount_sub_card {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) (S : Finset (Fin n)) :
    ∑ j ∈ S, prefStepInt α j =
      (∑ j ∈ S, (Combinatorics.prefCount α j : ℤ)) - (S.card : ℤ) := by
  simp only [prefStepInt_eq_prefCount_sub_one hα, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-! ### Prefix and suffix step inequalities and the forward map to Motzkin paths -/

private theorem card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rcases eq_or_lt_of_le hk with rfl | hklt
    · have hset : (Finset.univ.filter fun j : Fin k ↦ j.1 < k) = Finset.univ := by
        ext j
        simp
      rw [hset, Finset.card_fin]
    · have hset : (Finset.univ.filter fun j : Fin n ↦ j.1 < k) = Finset.Iio ⟨k, hklt⟩ := by
        ext j
        simp [Fin.lt_def]
      rw [hset, Fin.card_Iio]

/-- For `α ∈ mvpFiber Fin.revPerm` and any `k ≤ n`, the prefix sum of the first `k` step
displacements of `prefLatticePath α` is nonnegative. -/
theorem sum_ite_lt_prefStepInt_nonneg {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) {k : ℕ} (hk : k ≤ n) :
    0 ≤ ∑ j : Fin n, if (j : ℕ) < k then prefStepInt α j else 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  have hsum_eq : (∑ j : Fin n, if (j : ℕ) < k then prefStepInt α j else 0) =
      ∑ j ∈ S, prefStepInt α j :=
    (Finset.sum_filter (fun j : Fin n ↦ j.1 < k) (prefStepInt α)).symm
  rw [hsum_eq, sum_prefStepInt_eq_sum_prefCount_sub_card hα S, card_filter_lt_eq hk,
    ← Nat.cast_sum, Combinatorics.sum_prefCount_eq_card_filter]
  have hpf : Combinatorics.IsParkingFunction α :=
    (isMVPParkingFunction_iff_isParkingFunction α).mp
      (isMVPParkingFunction_of_isMVPOutcome (mem_mvpFiber.mp hα))
  have hge : k ≤ (Finset.univ.filter fun c : Fin n ↦ (α c : ℕ) < k).card :=
    (Combinatorics.isParkingFunction_iff_card_lt_ge α).mp hpf k hk
  have hfilt : (Finset.univ.filter fun c : Fin n ↦ α c ∈ S) =
      Finset.univ.filter fun c : Fin n ↦ (α c : ℕ) < k := by
    ext c
    simp [S]
  rw [hfilt]
  omega

/-- Prefix dominance of upward steps over downward steps (`k ≤ n` prefix form): among the first `k`
steps of `prefLatticePath α` for `α ∈ mvpFiber Fin.revPerm`, there are at least as many upward
diagonals as downward diagonals. -/
theorem card_down_le_card_up_prefix {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) {k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ prefLatticePath α j = .down).card ≤
      (Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ prefLatticePath α j = .up).card := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < k
  have h0 : 0 ≤ ∑ j ∈ S, prefStepInt α j := by
    rw [Finset.sum_filter]
    exact sum_ite_lt_prefStepInt_nonneg hα hk
  rw [sum_prefStepInt_eq_sub_card] at h0
  have hd : (S.filter fun j ↦ prefLatticePath α j = .down) =
      Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ prefLatticePath α j = .down := by
    ext j
    simp [S]
  have hu : (S.filter fun j ↦ prefLatticePath α j = .up) =
      Finset.univ.filter fun j : Fin n ↦ j.1 < k ∧ prefLatticePath α j = .up := by
    ext j
    simp [S]
  rw [hd, hu] at h0
  omega

/-- Prefix dominance of upward steps over downward steps (`Finset.Iic` form): for every `i : Fin n`
and `α ∈ mvpFiber Fin.revPerm`, the steps in `Finset.Iic i` contain at least as many upward
diagonals as downward diagonals. -/
theorem card_down_le_card_up_Iic {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) (i : Fin n) :
    ((Finset.Iic i).filter fun j ↦ prefLatticePath α j = .down).card ≤
      ((Finset.Iic i).filter fun j ↦ prefLatticePath α j = .up).card := by
  have h := card_down_le_card_up_prefix hα (Nat.succ_le_of_lt i.isLt)
  have hd : ((Finset.Iic i).filter fun j ↦ prefLatticePath α j = .down) =
      Finset.univ.filter fun j : Fin n ↦ j.1 < i.1 + 1 ∧ prefLatticePath α j = .down := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_univ, true_and, Fin.le_def]
    exact and_congr_left fun _ ↦ by omega
  have hu : ((Finset.Iic i).filter fun j ↦ prefLatticePath α j = .up) =
      Finset.univ.filter fun j : Fin n ↦ j.1 < i.1 + 1 ∧ prefLatticePath α j = .up := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_univ, true_and, Fin.le_def]
    exact and_congr_left fun _ ↦ by omega
  rwa [hd, hu]

/-- For `n > 0` and `α ∈ mvpFiber Fin.revPerm`, the initial step of `prefLatticePath α` is either
a horizontal step `.level` or an upward diagonal step `.up`. -/
theorem prefLatticePath_zero_eq_level_or_up {n : ℕ} (hn : 0 < n) {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) :
    prefLatticePath α ⟨0, hn⟩ = .level ∨ prefLatticePath α ⟨0, hn⟩ = .up := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hle := card_down_le_card_up_Iic hα i₀
  have hiic : Finset.Iic i₀ = {i₀} := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_def, Fin.ext_iff, i₀]
    omega
  rw [hiic] at hle
  cases hs : prefLatticePath α i₀ with
  | up => exact Or.inr rfl
  | level => exact Or.inl rfl
  | down =>
    have hc0 : Combinatorics.prefCount α i₀ = 0 := prefLatticePath_eq_down_iff.mp hs
    simp [Finset.filter_singleton, hc0] at hle

/-- Suffix dominance of downward steps over upward steps (`Finset.Ici` form): for every
`j₀ : Fin n` and `α ∈ mvpFiber Fin.revPerm`, the steps in `Finset.Ici j₀` contain at least as many
downward diagonals as upward diagonals. -/
theorem card_up_le_card_down_Ici {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) (j₀ : Fin n) :
    ((Finset.Ici j₀).filter fun j ↦ prefLatticePath α j = .up).card ≤
      ((Finset.Ici j₀).filter fun j ↦ prefLatticePath α j = .down).card := by
  have hpf : Combinatorics.IsParkingFunction α :=
    (isMVPParkingFunction_iff_isParkingFunction α).mp
      (isMVPParkingFunction_of_isMVPOutcome (mem_mvpFiber.mp hα))
  have hex : Combinatorics.excess α j₀ ≤ 0 :=
    (Combinatorics.isParkingFunction_iff_excess_le_zero α).mp hpf j₀
  rw [Combinatorics.excess_eq_sum_prefCount_ge] at hex
  have hset : (Finset.univ.filter fun k : Fin n ↦ j₀ ≤ k) = Finset.Ici j₀ := by
    ext k
    simp
  rw [hset] at hex
  have hsum : ∑ j ∈ Finset.Ici j₀, prefStepInt α j ≤ 0 := by
    rw [sum_prefStepInt_eq_sum_prefCount_sub_card hα (Finset.Ici j₀), Fin.card_Ici]
    omega
  rw [sum_prefStepInt_eq_sub_card] at hsum
  omega

/-- Suffix dominance of downward steps over upward steps (`k ≤ n` suffix form): among the last `k`
steps `{j | n - k ≤ j.1}` of `prefLatticePath α` for `α ∈ mvpFiber Fin.revPerm`, there are at least
as many downward diagonals as upward diagonals. -/
theorem card_up_le_card_down_suffix {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) {k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ n - k ≤ j.1 ∧ prefLatticePath α j = .up).card ≤
      (Finset.univ.filter fun j : Fin n ↦ n - k ≤ j.1 ∧ prefLatticePath α j = .down).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hemp_u : (Finset.univ.filter fun j : Fin n ↦
        n - 0 ≤ j.1 ∧ prefLatticePath α j = .up) = ∅ := by
      ext j
      simp [Nat.not_le_of_gt j.isLt]
    have hemp_d : (Finset.univ.filter fun j : Fin n ↦
        n - 0 ≤ j.1 ∧ prefLatticePath α j = .down) = ∅ := by
      ext j
      simp [Nat.not_le_of_gt j.isLt]
    rw [hemp_u, hemp_d]
  · let j₀ : Fin n := ⟨n - k, by omega⟩
    have h := card_up_le_card_down_Ici hα j₀
    have hu : ((Finset.Ici j₀).filter fun j ↦ prefLatticePath α j = .up) =
        Finset.univ.filter fun j : Fin n ↦ n - k ≤ j.1 ∧ prefLatticePath α j = .up := by
      ext j
      simp [Fin.le_def, j₀]
    have hd : ((Finset.Ici j₀).filter fun j ↦ prefLatticePath α j = .down) =
        Finset.univ.filter fun j : Fin n ↦ n - k ≤ j.1 ∧ prefLatticePath α j = .down := by
      ext j
      simp [Fin.le_def, j₀]
    rwa [hu, hd] at h

/-- For `α ∈ mvpFiber Fin.revPerm`, `prefLatticePath α` has the same total number of upward
diagonal steps and downward diagonal steps. -/
theorem card_up_eq_card_down_of_mem_mvpFiber_revPerm {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) :
    (Finset.univ.filter fun j : Fin n ↦ prefLatticePath α j = .up).card =
      (Finset.univ.filter fun j : Fin n ↦ prefLatticePath α j = .down).card := by
  have h1 := card_up_le_card_down_suffix hα (le_rfl : n ≤ n)
  have h2 := card_down_le_card_up_prefix hα (le_rfl : n ≤ n)
  simp only [Nat.sub_self, zero_le, Fin.is_lt, true_and] at h1 h2
  exact le_antisymm h1 h2

/-- For `α ∈ mvpFiber Fin.revPerm`, the total vertical displacement across all `n` steps of
`prefLatticePath α` is zero. -/
theorem sum_prefStepInt_eq_zero {n : ℕ} {α : Fin n → Fin n}
    (hα : α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))) :
    ∑ j : Fin n, prefStepInt α j = 0 := by
  rw [sum_prefStepInt_eq_sub_card, card_up_eq_card_down_of_mem_mvpFiber_revPerm hα, sub_self]

/-- Forward map sending any MVP parking function `α` in the longest-word fiber
$\mathcal{O}_{\mathrm{MVP}_n}^{-1}(w_0)$ to its Motzkin path $\Phi(\alpha) \in \mathcal{M}_n$. -/
def prefMotzkinPath {n : ℕ}
    (α : {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))}) :
    MotzkinPath n :=
  ⟨{ steps := prefStepInt α.1
     step_ge := fun j ↦ by
       rw [prefStepInt_apply]
       exact neg_one_le_motzkinStepInt _
     prefix_nonneg := fun _ hk ↦ sum_ite_lt_prefStepInt_nonneg α.2 hk
     final_zero := sum_prefStepInt_eq_zero α.2 },
   fun j ↦ by
     dsimp only
     rw [prefStepInt_apply]
     exact motzkinStepInt_le_one _⟩

/-- Unapplied step-function projection for `prefMotzkinPath`. -/
theorem prefMotzkinPath_val_steps {n : ℕ}
    (α : {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))}) :
    (prefMotzkinPath α).1.steps = prefStepInt α.1 := by
  rfl

@[simp] theorem prefMotzkinPath_steps {n : ℕ}
    (α : {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))}) (j : Fin n) :
    (prefMotzkinPath α).1.steps j = prefStepInt α.1 j := by
  rfl

/-- Step displacement of `prefMotzkinPath α` expressed via `Combinatorics.prefCount`. -/
theorem prefMotzkinPath_steps_eq_prefCount_sub_one {n : ℕ}
    (α : {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))}) (j : Fin n) :
    (prefMotzkinPath α).1.steps j = (Combinatorics.prefCount α.1 j : ℤ) - 1 :=
  prefStepInt_eq_prefCount_sub_one α.2 j

/-- Step `j` of `prefMotzkinPath α` is `-1` (downward) iff zero cars prefer spot `j`. -/
theorem prefMotzkinPath_steps_eq_neg_one_iff {n : ℕ}
    (α : {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))}) (j : Fin n) :
    (prefMotzkinPath α).1.steps j = -1 ↔ Combinatorics.prefCount α.1 j = 0 := by
  rw [prefMotzkinPath_steps_eq_prefCount_sub_one]
  omega

/-- Step `j` of `prefMotzkinPath α` is `0` (horizontal) iff exactly one car prefers spot `j`. -/
theorem prefMotzkinPath_steps_eq_zero_iff {n : ℕ}
    (α : {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))}) (j : Fin n) :
    (prefMotzkinPath α).1.steps j = 0 ↔ Combinatorics.prefCount α.1 j = 1 := by
  rw [prefMotzkinPath_steps_eq_prefCount_sub_one]
  omega

/-- Step `j` of `prefMotzkinPath α` is `1` (upward) iff exactly two cars prefer spot `j`. -/
theorem prefMotzkinPath_steps_eq_one_iff {n : ℕ}
    (α : {α : Fin n → Fin n // α ∈ mvpFiber (Fin.revPerm : Equiv.Perm (Fin n))}) (j : Fin n) :
    (prefMotzkinPath α).1.steps j = 1 ↔ Combinatorics.prefCount α.1 j = 2 := by
  rw [prefMotzkinPath_steps_eq_prefCount_sub_one]
  omega

end Papers.arxiv_2207_13041
