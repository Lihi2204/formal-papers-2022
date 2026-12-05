module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03098.ChromaticAlgebra
import Papers.arxiv_2201_03098.BasicFamilies
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Walecki Coloring and Algebras `E_{n+1}^{\{2,3\}}` (`arxiv-2201.03098`, Section 7)

Formalizes Section 7 of Al Juaid–Jackson–Koussas–Kowalski (`arXiv:2201.03098`): the cyclic shift
map `s_m`, the Walecki edge `n`-coloring on `K_{2n}` (Figure `walecki`), Lemma `map-s` showing
that every non-monochromatic triangle is realized while no monochromatic triangle occurs, and
the main theorem that every Ramsey algebra `E_{n+1}^{\{2,3\}}` is qualitatively representable.

## Main declarations

- `Papers.arxiv_2201_03098.cyclicShift`: 1-based cyclic residue map `s_m : ℤ → ℕ` taking values
  in `{1, ..., m}`.
- `Papers.arxiv_2201_03098.waleckiColor`, `Papers.arxiv_2201_03098.waleckiColoring`:
  0-based Walecki edge `n`-coloring on `Fin (2 * n)` (`n ≥ 1`).
- `Papers.arxiv_2201_03098.waleckiColor_shiftVertex`: rotational shift formula
  `s_n(⌈(s + 1) / 2⌉ + i - 1)` for `(u_i, u_{s_{2n}(i+s)})`.
- `Papers.arxiv_2201_03098.isQualColoring_waleckiColoring`: Lemma `map-s`, proving
  `waleckiColoring` is a qualitative `{2, 3}`-coloring.
- `Papers.arxiv_2201_03098.isQualitativelyRepresentable_ramsey`: Section 7 main theorem for all
  `n : ℕ`.

## Formalization Notes

- Section 7 (`main.tex` L1360–1363) asserts qualitative representability of `E_{n+1}^{\{2,3\}}`
  on `K_{2n}` for any `n : ℕ`. For `n = 0`, `K_0` (`Fin 0`) cannot host any herd embedding
  (`not_isQualRep_ramsey_fin_zero` in `BoundaryErrata.lean`); qualitative (and strong)
  representability at `n = 0` holds instead on `K_1` (`Unit`).
-/

namespace Papers.arxiv_2201_03098

public section

section CyclicShift

/-- The cyclic shift map `s_m : ℤ → {1, ..., m}` given by `s_m(x) = R_m(x - 1) + 1`, where
`R_m(k)` is the nonnegative residue of `k` modulo `m` (Section 7). -/
def cyclicShift (m : ℕ) (x : ℤ) : ℕ :=
  (x - 1).natMod m + 1

lemma cyclicShift_def (m : ℕ) (x : ℤ) :
    cyclicShift m x = (x - 1).natMod m + 1 := by
  unfold cyclicShift; rfl

lemma cyclicShift_pos (m : ℕ) (x : ℤ) : 0 < cyclicShift m x := by
  rw [cyclicShift_def]; omega

lemma cyclicShift_le (m : ℕ) [NeZero m] (x : ℤ) : cyclicShift m x ≤ m := by
  rw [cyclicShift_def]
  have hm : 0 < m := NeZero.pos m
  have hlt : (x - 1).natMod m < m := Int.natMod_lt (by omega)
  omega

lemma cyclicShift_sub_one_eq_natMod (m : ℕ) (x : ℤ) :
    cyclicShift m x - 1 = (x - 1).natMod m := by
  rw [cyclicShift_def]; omega

private lemma natMod_eq_zmod_val {m : ℕ} [NeZero m] (x : ℤ) :
    x.natMod m = (x : ZMod m).val := by
  have hm : 0 < m := NeZero.pos m
  have hcast : ((x.natMod m : ℕ) : ℤ) = x % (m : ℤ) := by
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hval : ((x : ZMod m).val : ℤ) = x % (m : ℤ) := ZMod.val_intCast x
  omega

private lemma cast_natMod_zmod {m k : ℕ} [NeZero m] (hdvd : k ∣ m) (x : ℤ) :
    ((x.natMod m : ℕ) : ZMod k) = (x : ZMod k) := by
  rw [natMod_eq_zmod_val, ZMod.natCast_val, ZMod.cast_intCast hdvd]

lemma cyclicShift_add_mod {m : ℕ} [NeZero m] (a b : ℤ) :
    cyclicShift m (↑(cyclicShift (2 * m) a) + ↑(cyclicShift (2 * m) b)) =
      cyclicShift m (a + b) := by
  have hm2 : NeZero (2 * m) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩
  rw [cyclicShift_def, cyclicShift_def, cyclicShift_def, cyclicShift_def]
  congr 1
  rw [natMod_eq_zmod_val (m := m), natMod_eq_zmod_val (m := m)]
  congr 1
  simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_sub, Int.cast_natCast,
    Int.cast_one]
  rw [cast_natMod_zmod (dvd_mul_left m 2) (a - 1),
    cast_natMod_zmod (dvd_mul_left m 2) (b - 1)]
  push_cast
  ring

end CyclicShift

section WaleckiDef

private lemma nat_add_mod_cancel {a b c m : ℕ} (hm : 0 < m) (ha : a < m) (hb : b < m)
    (h : (a + c) % m = (b + c) % m) : a = b := by
  have hred : ∀ u : ℕ, u < m → (u + c) % m =
      if u + c % m < m then u + c % m else u + c % m - m := by
    intro u hu
    have h1 : (u + c) % m = (u + c % m) % m := by
      calc (u + c) % m = (u % m + c % m) % m := Nat.add_mod u c m
        _ = (u + c % m) % m := by rw [Nat.mod_eq_of_lt hu]
    rw [h1]
    have hc_lt : c % m < m := Nat.mod_lt _ hm
    split_ifs with hsum
    · exact Nat.mod_eq_of_lt hsum
    · have hu1 : u + c % m = (u + c % m - m) + m := by omega
      conv_lhs => rw [hu1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hred a ha, hred b hb] at h
  split_ifs at h <;> omega

private lemma nat_diff_mod_eq {x y m : ℕ} (hx : x < m) (hy : y < m) (hxy : x ≠ y) :
    (x + (y + m - x) % m) % m = y := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have h1 : y + m - x = (y - x) + m := by omega
    have h2 : y - x < m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have h3 : x + (y - x) = y := by omega
    rw [h3, Nat.mod_eq_of_lt hy]
  · have h1 : y + m - x < m := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : x + (y + m - x) = y + m := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private lemma nat_diff_mod_pos {x y m : ℕ} (hx : x < m) (hy : y < m) (hxy : x ≠ y) :
    0 < (y + m - x) % m := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have h1 : y + m - x = (y - x) + m := by omega
    have h2 : y - x < m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma nat_diff_mod_symm {x y m : ℕ} (hx : x < m) (hy : y < m) (hxy : x ≠ y) :
    (x + m - y) % m = m - (y + m - x) % m := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have h1 : y + m - x = (y - x) + m := by omega
    have h1lt : y - x < m := by omega
    have h2 : x + m - y < m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2]
    omega
  · have h1 : x + m - y = (x - y) + m := by omega
    have h1lt : x - y < m := by omega
    have h2 : y + m - x < m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2]
    omega

/-- 0-based Walecki color assigned to vertices `i, j : Fin (2 * n)` (`n ≥ 1`):
`(((j - i) mod 2n) / 2 + i) mod n`, corresponding to `s_n(⌈(s+1)/2⌉ + i - 1) - 1`. -/
def waleckiColor (n : ℕ) [NeZero n] (i j : Fin (2 * n)) : Fin n :=
  ⟨(((j.val + 2 * n - i.val) % (2 * n)) / 2 + i.val) % n,
    Nat.mod_lt _ (NeZero.pos n)⟩

lemma waleckiColor_def (n : ℕ) [NeZero n] (i j : Fin (2 * n)) :
    (waleckiColor n i j).val = (((j.val + 2 * n - i.val) % (2 * n)) / 2 + i.val) % n := by
  unfold waleckiColor; rfl

lemma waleckiColor_symm (n : ℕ) [NeZero n] (i j : Fin (2 * n)) :
    waleckiColor n i j = waleckiColor n j i := by
  ext
  simp only [waleckiColor_def]
  have hn : 0 < n := NeZero.pos n
  have hi : i.val < 2 * n := i.isLt
  have hj : j.val < 2 * n := j.isLt
  by_cases hij : i.val = j.val
  · simp [hij]
  · set s := (j.val + 2 * n - i.val) % (2 * n)
    set t := (i.val + 2 * n - j.val) % (2 * n)
    have hs_pos : 0 < s := nat_diff_mod_pos hi hj hij
    have hs_lt : s < 2 * n := Nat.mod_lt _ (by omega)
    have ht_eq : t = 2 * n - s := nat_diff_mod_symm hi hj hij
    have hj_eq : j.val = (i.val + s) % (2 * n) := (nat_diff_mod_eq hi hj hij).symm
    have hj_mod_n : j.val % n = (i.val + s) % n := by
      have hdiv : n ∣ 2 * n := ⟨2, by ring⟩
      conv_lhs => rw [hj_eq]
      rw [Nat.mod_mod_of_dvd _ hdiv]
    rw [ht_eq]
    have hdiv_sum : (2 * n - s) / 2 + s = n + s / 2 := by omega
    calc
      (s / 2 + i.val) % n = ((s / 2 + i.val) + n) % n := (Nat.add_mod_right _ n).symm
      _ = ((n + s / 2) + i.val) % n := by congr 1; ring
      _ = (((2 * n - s) / 2 + s) + i.val) % n := by rw [hdiv_sum]
      _ = ((2 * n - s) / 2 + (i.val + s)) % n := by congr 1; ring
      _ = ((2 * n - s) / 2 % n + (i.val + s) % n) % n := Nat.add_mod _ _ _
      _ = ((2 * n - s) / 2 % n + j.val % n) % n := by rw [← hj_mod_n]
      _ = ((2 * n - s) / 2 + j.val) % n := (Nat.add_mod _ _ _).symm

/-- The Walecki complete-graph edge `n`-coloring on `K_{2n}` (`n ≥ 1`, Figure `walecki`). -/
def waleckiColoring (n : ℕ) [NeZero n] : SimpleGraph.TopEdgeLabeling (Fin (2 * n)) (Fin n) :=
  SimpleGraph.EdgeLabeling.mk (fun i j _ ↦ waleckiColor n i j)
    (fun i j _ ↦ waleckiColor_symm n j i)

@[simp] lemma waleckiColoring_get (n : ℕ) [NeZero n] (i j : Fin (2 * n)) (h : i ≠ j) :
    (waleckiColoring n).get i j h = waleckiColor n i j := by
  unfold waleckiColoring
  exact SimpleGraph.EdgeLabeling.get_mk _ _ i j h

/-- The integer vertex shift `u_i ↦ u_{s_{2n}(i + s)}` on 0-based `Fin (2 * n)`. -/
def shiftVertex (n : ℕ) [NeZero n] (i : Fin (2 * n)) (s : ℤ) : Fin (2 * n) :=
  ⟨((i.val : ℤ) + s).natMod ((2 * n : ℕ) : ℤ),
    Int.natMod_lt (Nat.mul_ne_zero (by decide) (NeZero.ne n))⟩

@[simp] lemma shiftVertex_val (n : ℕ) [NeZero n] (i : Fin (2 * n)) (s : ℤ) :
    (shiftVertex n i s).val = ((i.val : ℤ) + s).natMod ((2 * n : ℕ) : ℤ) := by
  unfold shiftVertex; rfl

lemma shiftVertex_one_based (n : ℕ) [NeZero n] (i : Fin (2 * n)) (s : ℤ) :
    (shiftVertex n i s).val + 1 = cyclicShift (2 * n) ((i.val + 1 : ℤ) + s) := by
  rw [shiftVertex_val, cyclicShift_def]
  congr 2
  ring

lemma shiftVertex_zero (n : ℕ) [NeZero n] (i : Fin (2 * n)) :
    shiftVertex n i 0 = i := by
  ext
  rw [shiftVertex_val, add_zero, Int.natMod,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.isLt), Int.toNat_natCast]

private lemma natMod_eq_natMod_iff {m : ℕ} [NeZero m] (x y : ℤ) :
    x.natMod (m : ℤ) = y.natMod (m : ℤ) ↔ (x : ZMod m) = (y : ZMod m) := by
  rw [natMod_eq_zmod_val, natMod_eq_zmod_val]
  exact (ZMod.val_injective m).eq_iff

lemma shiftVertex_add (n : ℕ) [NeZero n] (i : Fin (2 * n)) (s t : ℤ) :
    shiftVertex n (shiftVertex n i s) t = shiftVertex n i (s + t) := by
  have h2n : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  ext
  rw [shiftVertex_val, shiftVertex_val, shiftVertex_val, natMod_eq_natMod_iff,
    Int.cast_add, Int.cast_natCast, cast_natMod_zmod (dvd_refl (2 * n)) ((i.val : ℤ) + s)]
  push_cast
  ring

lemma shiftVertex_ne_self {n : ℕ} [NeZero n] (i : Fin (2 * n)) {s : ℤ}
    (hs : s % (2 * n : ℤ) ≠ 0) :
    shiftVertex n i s ≠ i := by
  have h2n : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  intro heq
  have hval : ((i.val : ℤ) + s).natMod ((2 * n : ℕ) : ℤ) = i.val := by
    simpa [shiftVertex_val] using congrArg Fin.val heq
  have hmod : (((i.val : ℤ) + s : ℤ) : ZMod (2 * n)) = (i.val : ZMod (2 * n)) := by
    apply ZMod.val_injective (2 * n)
    rw [← natMod_eq_zmod_val, hval, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  have hs0 : (s : ZMod (2 * n)) = 0 := by
    push_cast at hmod
    exact add_left_cancel (a := (i.val : ZMod (2 * n))) (by rw [add_zero]; exact hmod)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hs0
  have hdvd : (2 * n : ℤ) ∣ s := by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hs0
  exact hs (Int.emod_eq_zero_of_dvd hdvd)

lemma shiftVertex_ne_shiftVertex {n : ℕ} [NeZero n] (i : Fin (2 * n)) {s t : ℤ}
    (hst : (t - s) % (2 * n : ℤ) ≠ 0) :
    shiftVertex n i s ≠ shiftVertex n i t := by
  intro heq
  have h0 : shiftVertex n (shiftVertex n i s) (-s) = shiftVertex n (shiftVertex n i t) (-s) :=
    congrArg (fun v ↦ shiftVertex n v (-s)) heq
  rw [shiftVertex_add, shiftVertex_add, add_neg_cancel, shiftVertex_zero,
    ← sub_eq_add_neg] at h0
  exact (shiftVertex_ne_self i hst).symm h0

private lemma fdiv_two_spec (s : ℤ) : s = 2 * s.fdiv 2 ∨ s = 2 * s.fdiv 2 + 1 := by
  have h1 := Int.mul_fdiv_add_fmod s 2
  have h2 : 0 ≤ s.fmod 2 := Int.fmod_nonneg_of_pos s (by decide)
  have h3 : s.fmod 2 < 2 := Int.fmod_lt_of_pos s (by decide)
  omega

private lemma ceil_half_sub_one (s : ℤ) :
    -((-((s + 1) : ℤ)).fdiv 2) - 1 = s.fdiv 2 := by
  rcases fdiv_two_spec s with h | h <;>
    rcases fdiv_two_spec (-(s + 1)) with h' | h' <;> omega

/-- Rotational shift formula (Section 7): for `i : Fin (2 * n)` and `s : ℤ`, the Walecki color
of `(u_i, u_{s_{2n}(i+s)})` has 0-based value `(⌊s/2⌋ + i) mod n`, which equals
`s_n(⌈(s+1)/2⌉ + i_1 - 1) - 1`. -/
lemma waleckiColor_shiftVertex (n : ℕ) [NeZero n] (i : Fin (2 * n)) (s : ℤ) :
    (waleckiColor n i (shiftVertex n i s)).val = (s.fdiv 2 + (i.val : ℤ)).natMod n := by
  have h2n : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  rw [waleckiColor_def, shiftVertex_val]
  have hn : 0 < n := NeZero.pos n
  have h2n_coe : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
  set r : ℤ := s % ((2 * n : ℕ) : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg s (by omega)
  have hr_lt : r < ((2 * n : ℕ) : ℤ) := Int.emod_lt_of_pos s (by omega)
  have hdiff :
      (((i.val : ℤ) + s).natMod ((2 * n : ℕ) : ℤ) + 2 * n - i.val) % (2 * n) = r.toNat := by
    have hnat : ((((i.val : ℤ) + s).natMod ((2 * n : ℕ) : ℤ) : ℕ) : ℤ) =
        ((i.val : ℤ) + r) % ((2 * n : ℕ) : ℤ) := by
      rw [natMod_eq_zmod_val (m := 2 * n)]
      have hcast : (((i.val : ℤ) + s : ℤ) : ZMod (2 * n)) =
          (((i.val : ℤ) + r : ℤ) : ZMod (2 * n)) := by
        rw [Int.cast_add, Int.cast_add,
          show (r : ZMod (2 * n)) = (s : ZMod (2 * n)) from ZMod.intCast_mod s (2 * n)]
      rw [hcast, ZMod.val_intCast]
    have hi_lt : i.val < 2 * n := i.isLt
    have hr_int : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
    by_cases hsum : (i.val : ℤ) + r < ((2 * n : ℕ) : ℤ)
    · have hmod : ((i.val : ℤ) + r) % ((2 * n : ℕ) : ℤ) = (i.val : ℤ) + r :=
        Int.emod_eq_of_lt (by omega) hsum
      rw [hmod] at hnat
      have hnat' : ((i.val : ℤ) + s).natMod ((2 * n : ℕ) : ℤ) = i.val + r.toNat := by omega
      rw [hnat']
      have heq : i.val + r.toNat + 2 * n - i.val = r.toNat + 2 * n := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hmod : ((i.val : ℤ) + r) % ((2 * n : ℕ) : ℤ) =
          (i.val : ℤ) + r - ((2 * n : ℕ) : ℤ) := by
        have h1 : ((i.val : ℤ) + r) % ((2 * n : ℕ) : ℤ) =
            ((i.val : ℤ) + r - ((2 * n : ℕ) : ℤ)) % ((2 * n : ℕ) : ℤ) := by
          have hsub : (i.val : ℤ) + r =
              ((i.val : ℤ) + r - ((2 * n : ℕ) : ℤ)) + ((2 * n : ℕ) : ℤ) := by ring
          conv_lhs => rw [hsub]
          rw [Int.add_emod_right]
        rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod] at hnat
      have hnat' : ((i.val : ℤ) + s).natMod ((2 * n : ℕ) : ℤ) =
          i.val + r.toNat - 2 * n := by omega
      rw [hnat']
      have heq : i.val + r.toNat - 2 * n + 2 * n - i.val = r.toNat := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
  rw [hdiff, natMod_eq_zmod_val]
  have hr_int : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  have hdiv : ∃ k : ℤ, s = 2 * ((n : ℤ) * k) + r := ⟨s.fdiv ((2 * n : ℕ) : ℤ), by
    have hq := Int.mul_fdiv_add_fmod s ((2 * n : ℕ) : ℤ)
    have hmod_eq : s.fmod ((2 * n : ℕ) : ℤ) = r :=
      Int.fmod_eq_emod_of_nonneg s (by omega)
    rw [hmod_eq] at hq
    calc s = ((2 * n : ℕ) : ℤ) * s.fdiv ((2 * n : ℕ) : ℤ) + r := hq.symm
      _ = (2 * (n : ℤ)) * s.fdiv ((2 * n : ℕ) : ℤ) + r := by rw [h2n_coe]
      _ = 2 * ((n : ℤ) * s.fdiv ((2 * n : ℕ) : ℤ)) + r := by ring⟩
  rcases hdiv with ⟨k, hk⟩
  have hf_spec := fdiv_two_spec s
  have hf_eq : s.fdiv 2 = (n : ℤ) * k + ((r.toNat / 2 : ℕ) : ℤ) := by
    have hr_div : r.toNat = 2 * (r.toNat / 2) + r.toNat % 2 := (Nat.div_add_mod r.toNat 2).symm
    have hm : r.toNat % 2 = 0 ∨ r.toNat % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hf_spec with h | h <;> rcases hm with hm0 | hm1 <;> omega
  have hcast : ((s.fdiv 2 + (i.val : ℤ) : ℤ) : ZMod n) =
      ((r.toNat / 2 + i.val : ℕ) : ZMod n) := by
    rw [hf_eq, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add,
      Nat.cast_add, add_comm ((r.toNat / 2 : ℕ) : ZMod n)]
  rw [hcast, ZMod.val_natCast]

lemma waleckiColor_shiftVertex_cyclicShift (n : ℕ) [NeZero n] (i : Fin (2 * n)) (s : ℤ) :
    (waleckiColor n i (shiftVertex n i s)).val + 1 =
      cyclicShift n (-((-((s + 1) : ℤ)).fdiv 2) + (i.val + 1 : ℤ) - 1) := by
  rw [waleckiColor_shiftVertex n i s, cyclicShift_def]
  congr 1
  have hsub : -((-((s + 1) : ℤ)).fdiv 2) + (i.val + 1 : ℤ) - 1 - 1 = s.fdiv 2 + (i.val : ℤ) := by
    linarith [ceil_half_sub_one s]
  rw [hsub]

lemma waleckiColoring_get_shiftVertex (n : ℕ) [NeZero n] (i : Fin (2 * n)) {s : ℤ}
    (hs : s % (2 * n : ℤ) ≠ 0) :
    ((waleckiColoring n).get i (shiftVertex n i s) (shiftVertex_ne_self i hs).symm).val =
      (s.fdiv 2 + (i.val : ℤ)).natMod n := by
  rw [waleckiColoring_get]
  exact waleckiColor_shiftVertex n i s

lemma waleckiColoring_shift (n : ℕ) [NeZero n] (i : Fin (2 * n)) {s : ℤ}
    (hs : s % (2 * n : ℤ) ≠ 0) :
    ((waleckiColoring n).get i (shiftVertex n i s) (shiftVertex_ne_self i hs).symm).val + 1 =
      cyclicShift n (-((-((s + 1) : ℤ)).fdiv 2) + (i.val + 1 : ℤ) - 1) := by
  rw [waleckiColoring_get]
  exact waleckiColor_shiftVertex_cyclicShift n i s

end WaleckiDef

section MapS

/-- Surjectivity of `waleckiColoring n` for `n ≥ 1`. -/
private lemma waleckiColoring_surjective (n : ℕ) [NeZero n] :
    Nonempty (Fin (2 * n)) ∧
      ∀ a : Fin n, ∃ (x y : Fin (2 * n)) (h : x ≠ y), (waleckiColoring n).get x y h = a := by
  refine ⟨⟨⟨0, by have := NeZero.pos n; omega⟩⟩, fun a ↦ ?_⟩
  have hn : 0 < n := NeZero.pos n
  let x : Fin (2 * n) := ⟨a.val, by omega⟩
  have hs : ((1 : ℤ) % (2 * n : ℤ)) ≠ 0 := by
    have : (1 : ℤ) < 2 * n := by omega
    rw [Int.emod_eq_of_lt (by norm_num) this]
    norm_num
  refine ⟨x, shiftVertex n x 1, (shiftVertex_ne_self x hs).symm, ?_⟩
  ext
  rw [waleckiColoring_get_shiftVertex n x hs]
  have hf : (1 : ℤ).fdiv 2 = 0 := by
    rcases fdiv_two_spec 1 with h | h <;> omega
  rw [hf, zero_add, natMod_eq_zmod_val]
  have hcast : (((x.val : ℤ) : ZMod n)) = (a.val : ZMod n) := by simp [x]
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]

/-- No monochromatic triangles occur in `waleckiColoring n`. -/
private lemma waleckiColoring_no_mono (n : ℕ) [NeZero n]
    (x y z : Fin (2 * n)) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y) :
    ({(waleckiColoring n).get x z hxz, (waleckiColoring n).get z y hzy,
      (waleckiColoring n).get x y hxy} : Set (Fin n)).ncard ∈ ({2, 3} : Set ℕ) := by
  have h123 := ncard_triple_mem_123 ((waleckiColoring n).get x z hxz)
    ((waleckiColoring n).get z y hzy) ((waleckiColoring n).get x y hxy)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h123 ⊢
  rcases h123 with h1 | h2 | h3
  · exfalso
    rw [ncard_triple_eq_one] at h1
    rcases h1 with ⟨hc1, hc2⟩
    have hc13 : (waleckiColoring n).get x z hxz = (waleckiColoring n).get x y hxy := hc1.trans hc2
    simp only [waleckiColoring_get, Fin.ext_iff, waleckiColor_def] at hc1 hc2 hc13
    set s1 := (z.val + 2 * n - x.val) % (2 * n)
    set s2 := (y.val + 2 * n - x.val) % (2 * n)
    have hn : 0 < n := NeZero.pos n
    have hx : x.val < 2 * n := x.isLt
    have hy : y.val < 2 * n := y.isLt
    have hz : z.val < 2 * n := z.isLt
    have hxz_val : x.val ≠ z.val := fun h ↦ hxz (Fin.ext h)
    have hxy_val : x.val ≠ y.val := fun h ↦ hxy (Fin.ext h)
    have hzy_val : z.val ≠ y.val := fun h ↦ hzy (Fin.ext h)
    have hs1_pos : 0 < s1 := nat_diff_mod_pos hx hz hxz_val
    have hs2_pos : 0 < s2 := nat_diff_mod_pos hx hy hxy_val
    have hs1_lt : s1 < 2 * n := Nat.mod_lt _ (by omega)
    have hs2_lt : s2 < 2 * n := Nat.mod_lt _ (by omega)
    have hzd : z.val = (x.val + s1) % (2 * n) := (nat_diff_mod_eq hx hz hxz_val).symm
    have hyd : y.val = (x.val + s2) % (2 * n) := (nat_diff_mod_eq hx hy hxy_val).symm
    have hs1_ne_s2 : s1 ≠ s2 := by
      intro heq
      apply hzy_val
      rw [hzd, hyd, heq]
    have hdiv12 : s1 / 2 = s2 / 2 :=
      nat_add_mod_cancel hn (by omega) (by omega) hc13
    set m := s1 / 2
    have hm_lt : m < n := by omega
    have hs1_pair : s1 = 2 * m ∨ s1 = 2 * m + 1 := by omega
    have hs2_pair : s2 = 2 * m ∨ s2 = 2 * m + 1 := by omega
    have hm_pos : 0 < m := by
      rcases hs1_pair with hs1e | hs1o <;> rcases hs2_pair with hs2e | hs2o <;> omega
    set d := (y.val + 2 * n - z.val) % (2 * n)
    have hd_eq : (z.val + d) % (2 * n) = y.val := nat_diff_mod_eq hz hy hzy_val
    have hd_lt : d < 2 * n := Nat.mod_lt _ (by omega)
    have hs_diff : (x.val + s1 + d) % (2 * n) = (x.val + s2) % (2 * n) := by
      calc (x.val + s1 + d) % (2 * n)
          = ((x.val + s1) % (2 * n) + d % (2 * n)) % (2 * n) := Nat.add_mod _ _ _
        _ = (z.val + d % (2 * n)) % (2 * n) := by rw [← hzd]
        _ = (z.val + d) % (2 * n) := by
            rw [Nat.add_mod z.val (d % (2 * n)), Nat.mod_mod, ← Nat.add_mod]
        _ = y.val := hd_eq
        _ = (x.val + s2) % (2 * n) := hyd
    have hd_sum : (s1 + d) % (2 * n) = s2 := by
      have hmod_add : ((s1 + d) % (2 * n) + x.val) % (2 * n) = (s2 + x.val) % (2 * n) := by
        calc ((s1 + d) % (2 * n) + x.val) % (2 * n)
            = ((s1 + d) % (2 * n) % (2 * n) + x.val % (2 * n)) % (2 * n) := Nat.add_mod _ _ _
          _ = ((s1 + d) % (2 * n) + x.val % (2 * n)) % (2 * n) := by rw [Nat.mod_mod]
          _ = ((s1 + d) + x.val) % (2 * n) := (Nat.add_mod _ _ _).symm
          _ = (x.val + s1 + d) % (2 * n) := by congr 1; ring
          _ = (x.val + s2) % (2 * n) := hs_diff
          _ = (s2 + x.val) % (2 * n) := by congr 1; ring
      exact nat_add_mod_cancel (by omega) (Nat.mod_lt _ (by omega)) hs2_lt hmod_add
    have hd_cases : d = 1 ∨ d = 2 * n - 1 := by
      rcases hs1_pair with hs1e | hs1o <;> rcases hs2_pair with hs2e | hs2o
      · exact False.elim (hs1_ne_s2 (hs1e.trans hs2e.symm))
      · left
        by_cases hlt : s1 + d < 2 * n
        · rw [Nat.mod_eq_of_lt hlt] at hd_sum; omega
        · have hsub : s1 + d = (s1 + d - 2 * n) + 2 * n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd_sum
          omega
      · right
        by_cases hlt : s1 + d < 2 * n
        · rw [Nat.mod_eq_of_lt hlt] at hd_sum; omega
        · have hsub : s1 + d = (s1 + d - 2 * n) + 2 * n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd_sum
          omega
      · exact False.elim (hs1_ne_s2 (hs1o.trans hs2o.symm))
    have hz_mod_n : z.val % n = (x.val + s1) % n := by
      have hdiv : n ∣ 2 * n := ⟨2, by ring⟩
      conv_lhs => rw [hzd]
      rw [Nat.mod_mod_of_dvd _ hdiv]
    have hzy_color : (d / 2 + z.val) % n = (m + m + x.val) % n := by
      rcases hd_cases with hd1 | hd2
      · rw [hd1]
        have hzero : 1 / 2 = 0 := rfl
        rw [hzero, Nat.zero_add, hz_mod_n]
        have hs1_2m : s1 = 2 * m := by
          rcases hs1_pair with hs1e | hs1o
          · exact hs1e
          · exfalso
            rcases hs2_pair with hs2e | hs2o
            · have hs_eq : (2 * m + 2) % (2 * n) = 2 * m := by
                have hadd : (s1 + 1) % (2 * n) = s2 := hd1 ▸ hd_sum
                rw [hs1o, hs2e] at hadd
                have h2m2 : 2 * m + 1 + 1 = 2 * m + 2 := by ring
                rw [← h2m2, hadd]
              by_cases h2n : 2 * m + 2 < 2 * n
              · rw [Nat.mod_eq_of_lt h2n] at hs_eq; omega
              · have hsub : 2 * m + 2 = 2 * n := by omega
                rw [hsub, Nat.mod_self] at hs_eq
                omega
            · exact hs1_ne_s2 (hs1o.trans hs2o.symm)
        rw [hs1_2m]
        congr 1; ring
      · rw [hd2]
        have hs1_2m1 : s1 = 2 * m + 1 := by
          rcases hs1_pair with hs1e | hs1o
          · exfalso
            rcases hs2_pair with hs2e | hs2o
            · exact hs1_ne_s2 (hs1e.trans hs2e.symm)
            · have hadd : (2 * m + (2 * n - 1)) % (2 * n) = 2 * m + 1 := by
                have h1 : (s1 + d) % (2 * n) = s2 := hd_sum
                rw [hs1e, hs2o, hd2] at h1
                exact h1
              have hsub : 2 * m + (2 * n - 1) = (2 * m - 1) + 2 * n := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hadd
              omega
          · exact hs1o
        have hdiv_d : (2 * n - 1) / 2 = n - 1 := by omega
        rw [hdiv_d]
        calc
          (n - 1 + z.val) % n = ((n - 1) % n + z.val % n) % n := Nat.add_mod _ _ _
          _ = ((n - 1) % n + (x.val + (2 * m + 1)) % n) % n := by rw [hz_mod_n, hs1_2m1]
          _ = ((n - 1) + (x.val + (2 * m + 1))) % n := (Nat.add_mod _ _ _).symm
          _ = ((m + m + x.val) + n) % n := by congr 1; omega
          _ = (m + m + x.val) % n := Nat.add_mod_right _ n
    have hcontra : (m + x.val) % n = (m + m + x.val) % n :=
      hc1.trans hzy_color
    have hcontra' : (m + (m + x.val)) % n = (0 + (m + x.val)) % n := by
      calc (m + (m + x.val)) % n
          = (m + m + x.val) % n := by congr 1; ring
        _ = (m + x.val) % n := hcontra.symm
        _ = (0 + (m + x.val)) % n := by rw [Nat.zero_add]
    have hm0 : m = 0 := nat_add_mod_cancel hn hm_lt (by omega) hcontra'
    exact hm_pos.ne' hm0
  · exact Or.inl h2
  · exact Or.inr h3

/-- Realization of a triangle with edge colors `(i, j, k)` when `k ≠ i` or `k ≠ j` (Lemma `map-s`).
Here `(x, z)` gets color `i`, `(z, y)` gets color `j`, and `(x, y)` gets color `k`. -/
private lemma waleckiColoring_realizes_of_ne {n : ℕ} [NeZero n] (i j k : Fin n)
    (hne : k ≠ i ∨ k ≠ j) :
    ∃ (x y z : Fin (2 * n)) (hxz : x ≠ z) (hzy : z ≠ y) (hxy : x ≠ y),
      (waleckiColoring n).get x z hxz = i ∧
        (waleckiColoring n).get z y hzy = j ∧
        (waleckiColoring n).get x y hxy = k := by
  have h2n : NeZero (2 * n) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩
  have hn : 0 < n := NeZero.pos n
  have hodd_ne_zero : ∀ m : ℤ, (2 * m + 1) % (2 * n : ℤ) ≠ 0 := by
    intro m h
    rcases Int.dvd_of_emod_eq_zero h with ⟨q, hq⟩
    have hmul : (2 * (n : ℤ)) * q = 2 * ((n : ℤ) * q) := by ring
    rw [hmul] at hq
    omega
  have heven_ne_zero : ∀ a b : Fin n, a ≠ b →
      (2 * ((a.val : ℤ) - (b.val : ℤ))) % (2 * n : ℤ) ≠ 0 := by
    intro a b hab h
    rcases Int.dvd_of_emod_eq_zero h with ⟨q, hq⟩
    have ha_lt : (a.val : ℤ) < n := by have := a.isLt; omega
    have hb_lt : (b.val : ℤ) < n := by have := b.isLt; omega
    have hdiff : (a.val : ℤ) - (b.val : ℤ) = (n : ℤ) * q := by linarith
    have hq0 : q = 0 := by
      by_contra hqne
      rcases lt_or_gt_of_ne hqne with hql | hqg
      · have : (n : ℤ) * q ≤ -(n : ℤ) := by
          have : q ≤ -1 := by omega
          nlinarith
        omega
      · have : (n : ℤ) ≤ (n : ℤ) * q := by
          have : 1 ≤ q := by omega
          nlinarith
        omega
    rw [hq0, mul_zero] at hdiff
    exact hab (Fin.ext (by omega))
  let v0 : Fin (2 * n) :=
    ⟨((i.val : ℤ) + (j.val : ℤ) - (k.val : ℤ)).natMod ((2 * n : ℕ) : ℤ),
      Int.natMod_lt h2n.ne⟩
  have hv0_zmod : (v0.val : ZMod n) =
      (((i.val : ℤ) + (j.val : ℤ) - (k.val : ℤ) : ℤ) : ZMod n) := by
    dsimp [v0]
    exact cast_natMod_zmod (dvd_mul_left n 2) ((i.val : ℤ) + (j.val : ℤ) - (k.val : ℤ))
  rcases hne with hki | hkj
  · -- Case 1: k ≠ i; put s = 2k - 2j + 1, t = 2k - 2i
    let s : ℤ := 2 * (k.val : ℤ) - 2 * (j.val : ℤ) + 1
    let t : ℤ := 2 * (k.val : ℤ) - 2 * (i.val : ℤ)
    have hs_ne : s % (2 * n : ℤ) ≠ 0 := by
      have : s = 2 * ((k.val : ℤ) - (j.val : ℤ)) + 1 := by ring
      rw [this]; exact hodd_ne_zero _
    have ht_ne : t % (2 * n : ℤ) ≠ 0 := by
      have : t = 2 * ((k.val : ℤ) - (i.val : ℤ)) := by ring
      rw [this]; exact heven_ne_zero k i hki
    have hts_ne : (t - s) % (2 * n : ℤ) ≠ 0 := by
      have : t - s = 2 * ((j.val : ℤ) - (i.val : ℤ) - 1) + 1 := by ring
      rw [this]; exact hodd_ne_zero _
    let v1 := shiftVertex n v0 s
    let v2 := shiftVertex n v0 t
    have hv01 : v1 ≠ v0 := shiftVertex_ne_self v0 hs_ne
    have hv02 : v0 ≠ v2 := (shiftVertex_ne_self v0 ht_ne).symm
    have hv12 : v1 ≠ v2 := shiftVertex_ne_shiftVertex v0 hts_ne
    refine ⟨v1, v2, v0, hv01, hv02, hv12, ?_, ?_, ?_⟩
    · rw [SimpleGraph.EdgeLabeling.get_comm]
      ext
      rw [waleckiColoring_get_shiftVertex n v0 hs_ne, natMod_eq_zmod_val]
      have hf : s.fdiv 2 = (k.val : ℤ) - (j.val : ℤ) := by
        rcases fdiv_two_spec s with hs' | hs' <;> omega
      have hz : ((s.fdiv 2 + (v0.val : ℤ) : ℤ) : ZMod n) = (i.val : ZMod n) := by
        push_cast; rw [hf]; push_cast; rw [hv0_zmod]; push_cast; ring
      rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    · ext
      rw [waleckiColoring_get_shiftVertex n v0 ht_ne, natMod_eq_zmod_val]
      have hf : t.fdiv 2 = (k.val : ℤ) - (i.val : ℤ) := by
        rcases fdiv_two_spec t with ht' | ht' <;> omega
      have hz : ((t.fdiv 2 + (v0.val : ℤ) : ℤ) : ZMod n) = (j.val : ZMod n) := by
        push_cast; rw [hf]; push_cast; rw [hv0_zmod]; push_cast; ring
      rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
    · have hv2_shift : v2 = shiftVertex n v1 (t - s) := by
        dsimp [v1, v2]; rw [shiftVertex_add]; congr 1; ring
      ext
      have hget : (waleckiColoring n).get v1 v2 hv12 =
          (waleckiColoring n).get v1 (shiftVertex n v1 (t - s))
            (shiftVertex_ne_self v1 hts_ne).symm := by
        congr 1
      rw [hget, waleckiColoring_get_shiftVertex n v1 hts_ne, natMod_eq_zmod_val]
      have hf : (t - s).fdiv 2 = (j.val : ℤ) - (i.val : ℤ) - 1 := by
        rcases fdiv_two_spec (t - s) with hts' | hts' <;> omega
      have hv1_zmod : (v1.val : ZMod n) = (v0.val : ZMod n) + (s : ZMod n) := by
        dsimp [v1]
        rw [shiftVertex_val]
        have h := cast_natMod_zmod (dvd_mul_left n 2) ((v0.val : ℤ) + s)
        push_cast at h ⊢
        exact h
      have hz : (((t - s).fdiv 2 + (v1.val : ℤ) : ℤ) : ZMod n) = (k.val : ZMod n) := by
        push_cast; rw [hf]; push_cast; rw [hv1_zmod, hv0_zmod]; dsimp [s]; push_cast; ring
      rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
  · -- Case 2: k ≠ j; put s = 2k - 2j, t = 2k - 2i + 1
    let s : ℤ := 2 * (k.val : ℤ) - 2 * (j.val : ℤ)
    let t : ℤ := 2 * (k.val : ℤ) - 2 * (i.val : ℤ) + 1
    have hs_ne : s % (2 * n : ℤ) ≠ 0 := by
      have : s = 2 * ((k.val : ℤ) - (j.val : ℤ)) := by ring
      rw [this]; exact heven_ne_zero k j hkj
    have ht_ne : t % (2 * n : ℤ) ≠ 0 := by
      have : t = 2 * ((k.val : ℤ) - (i.val : ℤ)) + 1 := by ring
      rw [this]; exact hodd_ne_zero _
    have hts_ne : (t - s) % (2 * n : ℤ) ≠ 0 := by
      have : t - s = 2 * ((j.val : ℤ) - (i.val : ℤ)) + 1 := by ring
      rw [this]; exact hodd_ne_zero _
    let v1 := shiftVertex n v0 s
    let v2 := shiftVertex n v0 t
    have hv01 : v1 ≠ v0 := shiftVertex_ne_self v0 hs_ne
    have hv02 : v0 ≠ v2 := (shiftVertex_ne_self v0 ht_ne).symm
    have hv12 : v1 ≠ v2 := shiftVertex_ne_shiftVertex v0 hts_ne
    refine ⟨v1, v2, v0, hv01, hv02, hv12, ?_, ?_, ?_⟩
    · rw [SimpleGraph.EdgeLabeling.get_comm]
      ext
      rw [waleckiColoring_get_shiftVertex n v0 hs_ne, natMod_eq_zmod_val]
      have hf : s.fdiv 2 = (k.val : ℤ) - (j.val : ℤ) := by
        rcases fdiv_two_spec s with hs' | hs' <;> omega
      have hz : ((s.fdiv 2 + (v0.val : ℤ) : ℤ) : ZMod n) = (i.val : ZMod n) := by
        push_cast; rw [hf]; push_cast; rw [hv0_zmod]; push_cast; ring
      rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    · ext
      rw [waleckiColoring_get_shiftVertex n v0 ht_ne, natMod_eq_zmod_val]
      have hf : t.fdiv 2 = (k.val : ℤ) - (i.val : ℤ) := by
        rcases fdiv_two_spec t with ht' | ht' <;> omega
      have hz : ((t.fdiv 2 + (v0.val : ℤ) : ℤ) : ZMod n) = (j.val : ZMod n) := by
        push_cast; rw [hf]; push_cast; rw [hv0_zmod]; push_cast; ring
      rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
    · have hv2_shift : v2 = shiftVertex n v1 (t - s) := by
        dsimp [v1, v2]; rw [shiftVertex_add]; congr 1; ring
      ext
      have hget : (waleckiColoring n).get v1 v2 hv12 =
          (waleckiColoring n).get v1 (shiftVertex n v1 (t - s))
            (shiftVertex_ne_self v1 hts_ne).symm := by
        congr 1
      rw [hget, waleckiColoring_get_shiftVertex n v1 hts_ne, natMod_eq_zmod_val]
      have hf : (t - s).fdiv 2 = (j.val : ℤ) - (i.val : ℤ) := by
        rcases fdiv_two_spec (t - s) with hts' | hts' <;> omega
      have hv1_zmod : (v1.val : ZMod n) = (v0.val : ZMod n) + (s : ZMod n) := by
        dsimp [v1]
        rw [shiftVertex_val]
        have h := cast_natMod_zmod (dvd_mul_left n 2) ((v0.val : ℤ) + s)
        push_cast at h ⊢
        exact h
      have hz : (((t - s).fdiv 2 + (v1.val : ℤ) : ℤ) : ZMod n) = (k.val : ZMod n) := by
        push_cast; rw [hf]; push_cast; rw [hv1_zmod, hv0_zmod]; dsimp [s]; push_cast; ring
      rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]

/-- Lemma `map-s`: for every `n ≥ 1`, `waleckiColoring n` is a qualitative `{2, 3}`-coloring of
`K_{2n}` (realizing all non-monochromatic triangles and no monochromatic triangles). -/
theorem isQualColoring_waleckiColoring (n : ℕ) [NeZero n] :
    IsQualColoring ({2, 3} : Set ℕ) (waleckiColoring n) := by
  rw [isQualColoring_iff, isSurjectiveColoring_iff]
  refine ⟨waleckiColoring_surjective n, fun a b d ↦ ⟨fun hmem ↦ ?_, ?_⟩⟩
  · have hne_all : d ≠ a ∨ d ≠ b := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨rfl, rfl⟩
      simp at hmem
    exact waleckiColoring_realizes_of_ne a b d hne_all
  · rintro ⟨x, y, z, hxz, hzy, hxy, rfl, rfl, rfl⟩
    exact waleckiColoring_no_mono n x y z hxz hzy hxy

end MapS

section MainTheorem

/-- Section 7 theorem (`n ≥ 1`): the Ramsey algebra `E_{n+1}^{\{2,3\}}` admits a qualitative
coloring on `K_{2n}` via `waleckiColoring n`. -/
theorem isQualitativelyRepresentable_ramsey_of_pos (n : ℕ) [NeZero n] :
    ∃ c : SimpleGraph.TopEdgeLabeling (Fin (2 * n)) (Fin n),
      IsQualColoring ({2, 3} : Set ℕ) c :=
  ⟨waleckiColoring n, isQualColoring_waleckiColoring n⟩

/-- Section 7 main theorem: for every natural number `n`, the Ramsey algebra
`E_{n+1}^{\{2,3\}}` is qualitatively representable (on `K_1` (`Unit`) for `n = 0` since `K_0`
cannot carry a herd embedding — see `BoundaryErrata.lean` and `README.md#formalization-notes`, and
on `K_{2n}` via
`waleckiColoring n` for `n ≥ 1`). -/
theorem isQualitativelyRepresentable_ramsey (n : ℕ) :
    RelationAlgebra.IsQualitativelyRepresentable (ChromaticAlg (Fin n) {2, 3}) := by
  rcases n with _ | m
  · exact isQualitativelyRepresentable_of_isStronglyRepresentable
      (isStronglyRepresentable_zero {2, 3})
  · exact (isQualitativelyRepresentable_iff_coloring {2, 3}).mpr
      ⟨Fin (2 * (m + 1)), waleckiColoring (m + 1), isQualColoring_waleckiColoring (m + 1)⟩

end MainTheorem

end

end Papers.arxiv_2201_03098
