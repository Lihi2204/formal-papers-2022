module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658 (v1),
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00658.Q1GaloisTheory

import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

/-!
# Bare-Centralizer and Discrete-Topology Obstructions over $\mathbb{Q}_1^{\mathrm{ur}}$

Continuation of `Papers.arxiv_2204_00658.Q1GaloisTheory` formalizing the bare-centralizer
and discrete-topology counterexamples for unramified automorphisms of
$\mathbb{Q}_1^{\mathrm{ur}}$ in Appendix A.3 (`app:q1-galois`) of Xavier Caruso, Agnès David,
and Ariane Mézard, *Can we dream of a 1-adic Langlands correspondence?* (`arXiv:2204.00658v1`),
proved under standard Lean axioms.

## Main declarations

- `discrete_q1UnramMax_frobShiftNorm_nonTranslation`, `DiscreteAutQ1UnramMax`,
  `mem_DiscreteAutQ1UnramMax`, `not_nonempty_mulEquiv_discreteAutQ1UnramMax_zHat`:
  norm-preserving centralizer without profinite continuity and its non-isomorphism with
  $\hat{\mathbb{Z}}$.
- `ContBareAutQ1UnramMax`, `mem_ContBareAutQ1UnramMax`, `contBareAutQ1UnramMax_mulEquiv`,
  `not_nonempty_mulEquiv_contBareAutQ1UnramMax_zHat`:
  continuous centralizer omitting norm preservation ($\simeq \hat{\mathbb{Z}} \times \mathbb{Z}$)
  and its non-isomorphism with $\hat{\mathbb{Z}}$.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658v1`):
  Appendix A.3 (`app:q1-galois`, lines 1343--1370).

## Formalization notes

See `Papers/arxiv_2204_00658/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2204_00658

universe u

private def addFstHom {α β : Type*} [AddCommGroup α] :
    Multiplicative α →* Equiv.Perm (α × β) where
  toFun c :=
    { toFun := fun p ↦ (p.1 + c.toAdd, p.2), invFun := fun p ↦ (p.1 - c.toAdd, p.2),
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  map_one' := Equiv.ext fun _ ↦ by simp
  map_mul' c₁ c₂ := Equiv.ext fun p ↦ Prod.ext
    (by change p.1 + (c₁.toAdd + c₂.toAdd) = p.1 + c₂.toAdd + c₁.toAdd; abel) rfl

private def mulSndHom {α : Type*} : Multiplicative ℤ →* Equiv.Perm (α × Multiplicative ℤ) where
  toFun v :=
    { toFun := fun p ↦ (p.1, v * p.2), invFun := fun p ↦ (p.1, v⁻¹ * p.2),
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  map_one' := Equiv.ext fun _ ↦ by simp
  map_mul' _ _ := Equiv.ext fun _ ↦ Prod.ext rfl (by simp [mul_assoc])

private theorem apply_eq_of_commute_mulSnd {α : Type*} {f : Equiv.Perm (α × Multiplicative ℤ)}
    (hshift : Commute f (mulSndHom (Multiplicative.ofAdd 1))) (p : α × Multiplicative ℤ) :
    f p = ((f (p.1, 1)).1, p.2 * (f (p.1, 1)).2) := by
  have hcomm := congrArg (fun g : Equiv.Perm _ ↦ g (p.1, 1)) (hshift.zpow_right p.2.toAdd)
  have hpow : (mulSndHom (α := α) (Multiplicative.ofAdd 1)) ^ p.2.toAdd = mulSndHom p.2 := by
    rw [← map_zpow]; congr 1; exact Multiplicative.toAdd.injective (by simp)
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hpow] at hcomm
  simpa [mulSndHom] using hcomm

private theorem fst_eq_of_commute_mulSnd {α : Type*} {f : Equiv.Perm (α × Multiplicative ℤ)}
    (hshift : Commute f (mulSndHom (Multiplicative.ofAdd 1))) (p : α × Multiplicative ℤ) :
    (f p).1 = (f (p.1, 1)).1 :=
  (congrArg Prod.fst (apply_eq_of_commute_mulSnd hshift p)).trans rfl

private theorem q1UnramMaxFrob_zpow (k : ℤ)
    (p : Additive TauCeti.zHat.{u} × Multiplicative ℤ) :
    (q1UnramMaxFrob.{u} ^ k) p = (p.1 + k, p.2) := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, q1UnramMaxFrob_apply]
    exact Prod.ext (by push_cast; abel) rfl
  | pred k ih =>
    have hinv : q1UnramMaxFrob.{u}⁻¹ p = (p.1 - 1, p.2) :=
      q1UnramMaxFrob.{u}.injective (by simp [q1UnramMaxFrob_apply])
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
    exact Prod.ext (by push_cast; abel) rfl

private theorem q1UnramMaxShift_zpow (k : ℤ)
    (p : Additive TauCeti.zHat.{u} × Multiplicative ℤ) :
    (q1UnramMaxShift.{u} ^ k) p = (p.1, Multiplicative.ofAdd k * p.2) := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, q1UnramMaxShift_apply]
    exact Prod.ext rfl (Multiplicative.toAdd.injective (by simp; abel))
  | pred k ih =>
    have hinv : q1UnramMaxShift.{u}⁻¹ p = (p.1, Multiplicative.ofAdd (-1 : ℤ) * p.2) :=
      q1UnramMaxShift.{u}.injective (by
        change q1UnramMaxShift.{u} (q1UnramMaxShift.{u}.symm p) = _
        rw [Equiv.apply_symm_apply, q1UnramMaxShift_apply]
        exact Prod.ext rfl (Multiplicative.toAdd.injective (by simp)))
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
    exact Prod.ext rfl (Multiplicative.toAdd.injective (by simp; abel))

private theorem apply_eq_of_commute_q1UnramMaxShift
    {f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)}
    (hshift : Commute f q1UnramMaxShift.{u}) (p : Additive TauCeti.zHat.{u} × Multiplicative ℤ) :
    f p = ((f (p.1, 1)).1, p.2 * (f (p.1, 1)).2) := by
  have hcomm := congrArg (fun g : Equiv.Perm _ ↦ g (p.1, 1)) (hshift.zpow_right p.2.toAdd)
  simpa [Equiv.Perm.mul_apply, q1UnramMaxShift_zpow] using hcomm

private theorem q1UnramMax_apply_int_one
    {f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)}
    (hfrob : Commute f q1UnramMaxFrob.{u}) (k : ℤ) :
    f ((k : Additive TauCeti.zHat.{u}), 1) =
      ((k : Additive TauCeti.zHat.{u}) + (f (0, 1)).1, (f (0, 1)).2) := by
  have hcomm := congrArg (fun g : Equiv.Perm _ ↦ g (0, 1)) (hfrob.zpow_right k)
  simp only [Equiv.Perm.mul_apply, q1UnramMaxFrob_zpow, zero_add] at hcomm
  rw [hcomm, add_comm]

private theorem sum_factorial_lt : ∀ m : ℕ, 3 ≤ m →
    ∑ k ∈ Finset.range m, k.factorial < m.factorial
  | 0, hm | 1, hm | 2, hm => absurd hm (by decide)
  | 3, _ => by decide
  | m + 4, _ => by
    have ih := sum_factorial_lt (m + 3) (by omega)
    rw [Finset.sum_range_succ, Nat.factorial_succ]
    calc (∑ k ∈ Finset.range (m + 3), k.factorial) + (m + 3).factorial
      _ < (m + 3).factorial + (m + 3).factorial := Nat.add_lt_add_right ih _
      _ = 2 * (m + 3).factorial := (two_mul _).symm
      _ ≤ (m + 4) * (m + 3).factorial := Nat.mul_le_mul_right _ (by omega)

private theorem exists_not_mem_range_intCast_zHat :
    ∃ c : Additive TauCeti.zHat.{0},
      c ∉ Set.range (Int.cast : ℤ → Additive TauCeti.zHat.{0}) := by
  let x : ∀ n : ℕ+, ZMod n := fun n ↦ ∑ k ∈ Finset.range (n : ℕ), (k.factorial : ZMod n)
  have hx : ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (x n) = x m :=
    fun m n h ↦ by
      simp only [x, map_sum, map_natCast]
      refine (Finset.sum_subset (Finset.range_mono (Nat.le_of_dvd n.pos h)) fun k _ hk ↦ ?_).symm
      exact (ZMod.natCast_eq_zero_iff _ _).mpr
        (Nat.dvd_factorial m.pos (not_lt.mp (Finset.mem_range.not.mp hk)))
  obtain ⟨c, hc, _⟩ := TauCeti.zHat.existsUnique_forall_toZMod_eq x hx
  refine ⟨c, ?_⟩
  rintro ⟨z, hz⟩
  let m : ℕ := z.natAbs + 3
  let N : ℕ := m + 1
  let n : ℕ+ := ⟨N.factorial, Nat.factorial_pos N⟩
  let S : ℕ := ∑ k ∈ Finset.range N, k.factorial
  have hxn : x n = (S : ZMod n) := by
    change ∑ k ∈ Finset.range (n : ℕ), (k.factorial : ZMod n) =
      ((∑ k ∈ Finset.range N, k.factorial : ℕ) : ZMod n)
    rw [Nat.cast_sum]
    refine (Finset.sum_subset (Finset.range_mono (Nat.self_le_factorial N)) fun k _ hk ↦ ?_).symm
    exact (ZMod.natCast_eq_zero_iff _ _).mpr
      (Nat.factorial_dvd_factorial (not_lt.mp (Finset.mem_range.not.mp hk)))
  have hmod : (((S : ℤ) - z : ℤ) : ZMod n) = 0 := by
    have hcz : (z : ZMod n) = x n := by
      simpa using (congrArg (TauCeti.zHat.toZMod n) hz).trans (hc n)
    rw [Int.cast_sub, Int.cast_natCast, hcz, hxn, sub_self]
  have hdvd : (N.factorial : ℤ) ∣ (S : ℤ) - z :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((S : ℤ) - z) N.factorial).mp hmod
  have hN_le_S : N ≤ S := by
    calc N = ∑ _k ∈ Finset.range N, (1 : ℕ) := by simp
      _ ≤ ∑ k ∈ Finset.range N, k.factorial :=
        Finset.sum_le_sum fun k _ ↦ Nat.factorial_pos k
  have hS_lt : S < 2 * m.factorial := by
    have hm_lt := sum_factorial_lt m (by omega)
    have hsplit : S = (∑ k ∈ Finset.range m, k.factorial) + m.factorial :=
      Finset.sum_range_succ _ m
    omega
  have hm_fac : m ≤ m.factorial := Nat.self_le_factorial m
  have h3F : 3 * m.factorial ≤ N.factorial := by
    rw [show N = m + 1 from rfl, Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (by omega)
  have hpos : 0 < (S : ℤ) - z := by omega
  have hlt : (S : ℤ) - z < (N.factorial : ℤ) := by omega
  exact absurd (Int.le_of_dvd hpos hdvd) (not_le.mpr hlt)

/-- Without profinite continuity on $\hat{\mathbb{Z}}$, there exist permutations of
$\hat{\mathbb{Z}} \times \varpi^{\mathbb{Z}}$ commuting with Frobenius and $\varpi$-multiplication
and preserving $\|\varpi^v\|$ that are not translations by any element of $\hat{\mathbb{Z}}$. -/
theorem discrete_q1UnramMax_frobShiftNorm_nonTranslation (r : ℝ) :
    ∃ f : Equiv.Perm (Additive TauCeti.zHat.{0} × Multiplicative ℤ),
      Commute f q1UnramMaxFrob ∧ Commute f q1UnramMaxShift ∧
        (∀ p, q1IntNorm r (f p).2 = q1IntNorm r p.2) ∧
        ¬ ∃ a : Additive TauCeti.zHat.{0}, ∀ p, f p = (p.1 + a, p.2) := by
  classical
  obtain ⟨c, hc⟩ := exists_not_mem_range_intCast_zHat
  let S : Set (Additive TauCeti.zHat.{0}) := Set.range Int.cast
  have hadd : ∀ x : Additive TauCeti.zHat.{0}, x + 1 ∈ S ↔ x ∈ S := fun x ↦
    ⟨by rintro ⟨k, hk⟩
        exact ⟨k - 1, by rw [Int.cast_sub, Int.cast_one, hk, add_sub_cancel_right]⟩,
     by rintro ⟨k, rfl⟩; exact ⟨k + 1, by rw [Int.cast_add, Int.cast_one]⟩⟩
  have hsub : ∀ x : Additive TauCeti.zHat.{0}, x - 1 ∈ S ↔ x ∈ S := fun x ↦ by
    simpa [sub_add_cancel] using (hadd (x - 1)).symm
  let f : Equiv.Perm (Additive TauCeti.zHat.{0} × Multiplicative ℤ) :=
    { toFun := fun p ↦ (if p.1 ∈ S then p.1 + 1 else p.1, p.2)
      invFun := fun p ↦ (if p.1 ∈ S then p.1 - 1 else p.1, p.2)
      left_inv := fun p ↦ by by_cases hp : p.1 ∈ S <;> simp [hp, hadd]
      right_inv := fun p ↦ by by_cases hp : p.1 ∈ S <;> simp [hp, hsub] }
  refine ⟨f, ?_, Equiv.ext fun p ↦ by simp [Equiv.Perm.mul_apply, f], fun _ ↦ rfl, ?_⟩
  · refine Equiv.ext fun p ↦ Prod.ext ?_ (by simp [Equiv.Perm.mul_apply, f])
    simp only [Equiv.Perm.mul_apply, q1UnramMaxFrob_apply, f]
    by_cases hp : p.1 ∈ S <;> simp [hp, hadd]
  · rintro ⟨a, ha⟩
    have h0S : (0 : Additive TauCeti.zHat.{0}) ∈ S := ⟨0, Int.cast_zero⟩
    have ha1 : a = 1 := by
      have h0 := congrArg Prod.fst (ha (0, 1))
      simpa [f, h0S] using h0.symm
    have hcS : c ∉ S := hc
    have hc1 : c = c + 1 := by
      simpa [f, hcS, ha1] using congrArg Prod.fst (ha (c, 1))
    have heq : (0 : Additive TauCeti.zHat.{0}) = 1 :=
      add_left_cancel (a := c) (by rw [add_zero]; exact hc1)
    have h01 := congrArg (TauCeti.zHat.toZMod ⟨2, by decide⟩) heq
    rw [map_zero, map_one] at h01
    exact absurd h01 (by decide)

/-- Norm-preserving centralizer of Frobenius and $\varpi$-multiplication inside
$\mathrm{Sym}(\hat{\mathbb{Z}} \times \varpi^{\mathbb{Z}})$, omitting profinite continuity. -/
noncomputable def DiscreteAutQ1UnramMax (r : ℝ) :
    Subgroup (Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)) where
  carrier := { f | Commute f q1UnramMaxFrob.{u} ∧ Commute f q1UnramMaxShift.{u} ∧
    ∀ p, q1IntNorm r (f p).2 = q1IntNorm r p.2 }
  one_mem' := ⟨Commute.one_left _, Commute.one_left _, fun _ ↦ rfl⟩
  mul_mem' := fun ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩ ↦
    ⟨f1.mul_left g1, f2.mul_left g2, fun p ↦ (f3 _).trans (g3 p)⟩
  inv_mem' := fun {f} ⟨f1, f2, f3⟩ ↦
    ⟨f1.inv_left, f2.inv_left, fun p ↦ by simpa using (f3 (f⁻¹ p)).symm⟩

/-- Membership characterization for `DiscreteAutQ1UnramMax`. -/
@[simp]
theorem mem_DiscreteAutQ1UnramMax (r : ℝ)
    (f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)) :
    f ∈ DiscreteAutQ1UnramMax.{u} r ↔ Commute f q1UnramMaxFrob.{u} ∧
      Commute f q1UnramMaxShift.{u} ∧ ∀ p, q1IntNorm r (f p).2 = q1IntNorm r p.2 := by rfl

private theorem zHat_eq_one_of_sq_eq_one {z : TauCeti.zHat.{u}} (hz : z ^ 2 = 1) : z = 1 := by
  refine Additive.ofMul.injective <| TauCeti.zHat.ext_of_toZMod fun n ↦ ?_
  have ha2 : Additive.ofMul z + Additive.ofMul z = 0 := by
    simpa [sq, ofMul_mul] using congrArg Additive.ofMul hz
  have hm0 : ((2 * (TauCeti.zHat.toZMod (2 * n) (Additive.ofMul z)).val : ℕ) :
      ZMod ((2 * n : ℕ+) : ℕ)) = 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, two_mul, ← map_add, ha2, map_zero]
  rw [ofMul_one, map_zero, ← @TauCeti.zHat.castHom_comp_toZMod n (2 * n) (dvd_mul_left (n : ℕ) 2),
    RingHom.comp_apply, ← ZMod.natCast_zmod_val (TauCeti.zHat.toZMod (2 * n) _), map_natCast,
    (ZMod.natCast_eq_zero_iff _ n).mpr <|
      Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ (2 * n)).mp hm0)]

/-- Without profinite continuity, `DiscreteAutQ1UnramMax r` admits a nontrivial involution
swapping $\mathbb{Z}$ with $c + \mathbb{Z}$, so it is not isomorphic to $\hat{\mathbb{Z}}$. -/
theorem not_nonempty_mulEquiv_discreteAutQ1UnramMax_zHat (r : ℝ) :
    ¬ Nonempty (DiscreteAutQ1UnramMax.{0} r ≃* TauCeti.zHat.{0}) := by
  classical
  rintro ⟨e⟩; obtain ⟨c, hc⟩ := exists_not_mem_range_intCast_zHat
  let S : Set (Additive TauCeti.zHat.{0}) := Set.range Int.cast
  have hadd : ∀ x, x + 1 ∈ S ↔ x ∈ S := fun x ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by rw [Int.cast_sub, Int.cast_one, hk, add_sub_cancel_right]⟩,
     fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [Int.cast_add, Int.cast_one, hk]⟩⟩
  have hdisj : ∀ x ∈ S, x + c ∉ S := fun x ⟨k, hk⟩ ⟨j, hj⟩ ↦
    hc ⟨j - k, by rw [Int.cast_sub, hj, hk, add_sub_cancel_left]⟩
  let σ (x : Additive TauCeti.zHat.{0}) := if x ∈ S then x + c else if x - c ∈ S then x - c else x
  have hσ_inv : ∀ x, σ (σ x) = x := fun x ↦ by
    by_cases h1 : x ∈ S
    · simp [σ, h1, hdisj x h1]
    · by_cases h2 : x - c ∈ S <;> simp [σ, h1, h2]
  have hσ_add : ∀ x, σ (x + 1) = σ x + 1 := fun x ↦ by
    have h2 : x + 1 - c ∈ S ↔ x - c ∈ S := by
      rw [show x + 1 - c = x - c + 1 by abel]; exact hadd (x - c)
    dsimp only [σ]; rw [hadd x, h2]; split_ifs <;> abel
  let g : DiscreteAutQ1UnramMax.{0} r :=
    ⟨⟨fun p ↦ (σ p.1, p.2), fun p ↦ (σ p.1, p.2), fun p ↦ Prod.ext (hσ_inv p.1) rfl,
      fun p ↦ Prod.ext (hσ_inv p.1) rfl⟩,
     Equiv.ext fun p ↦ by simp [Equiv.Perm.mul_apply, hσ_add p.1],
     Equiv.ext fun p ↦ by simp [Equiv.Perm.mul_apply], fun _ ↦ rfl⟩
  have hg1 : g = 1 := e.injective <| (zHat_eq_one_of_sq_eq_one (by
    rw [← map_pow, show g ^ 2 = 1 from Subtype.ext <| Equiv.ext fun p ↦ Prod.ext (hσ_inv p.1) rfl,
      map_one])).trans (map_one e).symm
  have h0S : (0 : Additive TauCeti.zHat.{0}) ∈ S := ⟨0, Int.cast_zero⟩
  have hc0 : c = 0 := by
    simpa [g, σ, h0S] using congrArg (fun h : DiscreteAutQ1UnramMax.{0} r ↦ (h.1 (0, 1)).1) hg1
  exact hc (hc0 ▸ h0S)

/-- Continuous bare centralizer of Frobenius and $\varpi$-multiplication inside
$\mathrm{Sym}(\hat{\mathbb{Z}} \times \varpi^{\mathbb{Z}})$, omitting norm preservation. -/
noncomputable def ContBareAutQ1UnramMax :
    Subgroup (Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)) where
  carrier := { f | Commute f q1UnramMaxFrob.{u} ∧ Commute f q1UnramMaxShift.{u} ∧
    Continuous f ∧ Continuous f.symm }
  one_mem' := ⟨Commute.one_left _, Commute.one_left _, continuous_id, continuous_id⟩
  mul_mem' := fun ⟨f1, f2, f3, f4⟩ ⟨g1, g2, g3, g4⟩ ↦
    ⟨f1.mul_left g1, f2.mul_left g2, f3.comp g3, g4.comp f4⟩
  inv_mem' := fun ⟨f1, f2, f3, f4⟩ ↦ ⟨f1.inv_left, f2.inv_left, f4, f3⟩

/-- Membership characterization for `ContBareAutQ1UnramMax`. -/
@[simp]
theorem mem_ContBareAutQ1UnramMax
    (f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)) :
    f ∈ ContBareAutQ1UnramMax.{u} ↔ Commute f q1UnramMaxFrob.{u} ∧
      Commute f q1UnramMaxShift.{u} ∧ Continuous f ∧ Continuous f.symm := by rfl

private theorem contBareAutQ1UnramMax_eq
    {f : Equiv.Perm (Additive TauCeti.zHat.{u} × Multiplicative ℤ)}
    (hf : f ∈ ContBareAutQ1UnramMax.{u}) (p : Additive TauCeti.zHat.{u} × Multiplicative ℤ) :
    f p = (p.1 + (f (0, 1)).1, p.2 * (f (0, 1)).2) := by
  obtain ⟨hfrob, hshift, hcont, _⟩ := hf
  have hs : Continuous fun a : Additive TauCeti.zHat.{u} ↦ f (a, 1) :=
    hcont.comp (continuous_id.prodMk continuous_const)
  have h1 := TauCeti.zHat.denseRange_intCast.equalizer
    (continuous_toMul.comp (continuous_fst.comp hs))
    (continuous_toMul.comp (continuous_id.add continuous_const))
    (funext fun k ↦ congrArg (fun q ↦ Additive.toMul q.1) (q1UnramMax_apply_int_one hfrob k))
  have h2 := TauCeti.zHat.denseRange_intCast.equalizer (continuous_snd.comp hs) continuous_const
    (funext fun k ↦ by simpa [hs] using congrArg Prod.snd (q1UnramMax_apply_int_one hfrob k))
  rw [apply_eq_of_commute_q1UnramMaxShift hshift p]
  exact Prod.ext (Additive.toMul.injective (congrFun h1 p.1)) (congrArg (p.2 * ·) (congrFun h2 p.1))

/-- With profinite continuity but without norm preservation, the centralizer of Frobenius and
$\varpi$-multiplication is isomorphic to $\hat{\mathbb{Z}} \times \mathbb{Z}$. -/
noncomputable def contBareAutQ1UnramMax_mulEquiv :
    ContBareAutQ1UnramMax.{u} ≃* TauCeti.zHat.{u} × Multiplicative ℤ where
  toFun f := (Additive.toMul (f.1 (0, 1)).1, (f.1 (0, 1)).2)
  invFun cv :=
    ⟨⟨fun p ↦ (p.1 + Additive.ofMul cv.1, p.2 * cv.2),
      fun p ↦ (p.1 - Additive.ofMul cv.1, p.2 * cv.2⁻¹),
      fun _ ↦ Prod.ext (by simp) (by simp [mul_assoc]),
      fun _ ↦ Prod.ext (by simp) (by simp [mul_assoc])⟩,
     ⟨Equiv.ext fun p ↦ by simp [Equiv.Perm.mul_apply, add_right_comm],
      Equiv.ext fun p ↦ by simp [Equiv.Perm.mul_apply, mul_assoc],
      (continuous_fst.add continuous_const).prodMk
        ((continuous_of_discreteTopology (f := (· * cv.2))).comp continuous_snd),
      (continuous_fst.sub continuous_const).prodMk
        ((continuous_of_discreteTopology (f := (· * cv.2⁻¹))).comp continuous_snd)⟩⟩
  left_inv f := Subtype.ext <| Equiv.ext fun p ↦ (contBareAutQ1UnramMax_eq f.2 p).symm
  right_inv _ := Prod.ext (by simp) (by simp)
  map_mul' f g := by
    have hf := contBareAutQ1UnramMax_eq f.2 (g.1 (0, 1))
    exact Prod.ext
      (by change Additive.toMul (f.1 (g.1 (0, 1))).1 = _; rw [hf, add_comm, toMul_add]; rfl)
      (by change (f.1 (g.1 (0, 1))).2 = _; rw [hf, mul_comm]; rfl)

private theorem exists_add_self_of_toZMod_two_eq_zero {a : Additive TauCeti.zHat.{0}}
    (ha : (TauCeti.zHat.toZMod 2 a : ZMod 2) = 0) : ∃ b : Additive TauCeti.zHat.{0}, b + b = a := by
  have heven : ∀ n : ℕ+, 2 ∣ (TauCeti.zHat.toZMod (2 * n) a).val := fun n ↦
    (ZMod.natCast_eq_zero_iff _ 2).mp <| by
      have hd : ((2 : ℕ+) : ℕ) ∣ ((2 * n : ℕ+) : ℕ) := dvd_mul_right 2 (n : ℕ)
      have hc := congrArg (fun g : Additive TauCeti.zHat.{0} →+* ZMod ((2 : ℕ+) : ℕ) ↦ g a)
        (@TauCeti.zHat.castHom_comp_toZMod 2 (2 * n) hd)
      rw [RingHom.comp_apply, ← ZMod.natCast_zmod_val (TauCeti.zHat.toZMod (2 * n) a),
        map_natCast] at hc
      exact hc.trans ha
  let y (n : ℕ+) : ZMod n := (((TauCeti.zHat.toZMod (2 * n) a).val / 2 : ℕ) : ZMod n)
  have hy : ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (y n) = y m := fun m n h ↦ by
    dsimp only [y]; rw [map_natCast]
    have hc := congrArg (fun g : Additive TauCeti.zHat.{0} →+* ZMod ((2 * m : ℕ+) : ℕ) ↦ g a)
      (@TauCeti.zHat.castHom_comp_toZMod (2 * m) (2 * n) (mul_dvd_mul_left 2 h))
    rw [RingHom.comp_apply, ← ZMod.natCast_zmod_val (TauCeti.zHat.toZMod (2 * n) a),
      ← ZMod.natCast_zmod_val (TauCeti.zHat.toZMod (2 * m) a), map_natCast] at hc
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ (2 * m)).mp hc
    rw [← Nat.mul_div_cancel' (heven n), ← Nat.mul_div_cancel' (heven m),
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
    exact (ZMod.natCast_eq_natCast_iff' _ _ m).mpr (by omega)
  obtain ⟨b, hb, _⟩ := TauCeti.zHat.existsUnique_forall_toZMod_eq y hy
  exact ⟨b, TauCeti.zHat.ext_of_toZMod fun n ↦ by
    rw [map_add, hb n, ← @TauCeti.zHat.castHom_comp_toZMod n (2 * n) (dvd_mul_left (n : ℕ) 2),
      RingHom.comp_apply, ← ZMod.natCast_zmod_val (TauCeti.zHat.toZMod (2 * n) a), map_natCast,
      ← Nat.mul_div_cancel' (heven n), Nat.cast_mul, Nat.cast_ofNat, two_mul]⟩

/-- Even with profinite continuity, omitting norm preservation yields
`ContBareAutQ1UnramMax` $\simeq \hat{\mathbb{Z}} \times \mathbb{Z}$, which admits four
homomorphisms to $\mathbb{Z}/2\mathbb{Z}$ whereas $\hat{\mathbb{Z}}$ admits only two, so
`ContBareAutQ1UnramMax` is not isomorphic to $\hat{\mathbb{Z}}$. -/
theorem not_nonempty_mulEquiv_contBareAutQ1UnramMax_zHat :
    ¬ Nonempty (ContBareAutQ1UnramMax.{0} ≃* TauCeti.zHat.{0}) := by
  rintro ⟨e⟩; let to2 : Additive TauCeti.zHat.{0} →+* ZMod 2 := TauCeti.zHat.toZMod 2
  have hsq1 : ∀ u : Multiplicative (ZMod 2), u ^ 2 = 1 := fun u ↦
    Multiplicative.toAdd.injective (by change 2 • u.toAdd = 0; fin_cases u <;> decide)
  have hdet : Function.Injective
      (fun φ : TauCeti.zHat.{0} →* Multiplicative (ZMod 2) ↦ φ TauCeti.zHat.gen) := fun φ₁ φ₂ hφ ↦
    MonoidHom.ext fun z ↦ by
      dsimp only at hφ; by_cases h0 : to2 (Additive.ofMul z) = 0
      · obtain ⟨b, hb⟩ := exists_add_self_of_toZMod_two_eq_zero h0
        have hz : Additive.toMul b ^ 2 = z := by
          simpa [sq, toMul_add] using congrArg Additive.toMul hb
        rw [← hz, map_pow, map_pow, hsq1, hsq1]
      · have h1 : to2 (Additive.ofMul z - 1) = 0 := by
          rw [map_sub, map_one]; generalize to2 (Additive.ofMul z) = t at h0 ⊢
          fin_cases t; · exact absurd rfl h0
          · decide
        obtain ⟨b, hb⟩ := exists_add_self_of_toZMod_two_eq_zero h1
        have hz : TauCeti.zHat.gen * Additive.toMul b ^ 2 = z := by
          simpa [sq, toMul_add] using congrArg Additive.toMul
            (by rw [hb, add_sub_cancel] : 1 + (b + b) = Additive.ofMul z)
        rw [← hz, map_mul, map_mul, map_pow, map_pow, hsq1, hsq1, hφ]
  let ψ (ab : ZMod 2 × ZMod 2) : TauCeti.zHat.{0} × Multiplicative ℤ →* Multiplicative (ZMod 2) :=
    ⟨⟨fun zv ↦ Multiplicative.ofAdd
        (ab.1 * to2 (Additive.ofMul zv.1) + ab.2 * (zv.2.toAdd : ZMod 2)), by simp⟩,
     fun _ _ ↦ Multiplicative.toAdd.injective (by
       simp only [Prod.fst_mul, Prod.snd_mul, ofMul_mul, map_add, toAdd_mul, Int.cast_add,
         toAdd_ofAdd]; ring)⟩
  have hψ_inj : Function.Injective ψ := fun ab cd h ↦ Prod.ext
    (by simpa [ψ] using congrArg (fun f ↦ (f (TauCeti.zHat.gen, 1)).toAdd) h)
    (by simpa [ψ] using congrArg (fun f ↦ (f (1, Multiplicative.ofAdd 1)).toAdd) h)
  let e' := e.symm.trans contBareAutQ1UnramMax_mulEquiv
  have hcard := Fintype.card_le_of_injective
    (fun ab : ZMod 2 × ZMod 2 ↦ (((ψ ab).comp e'.toMonoidHom) TauCeti.zHat.gen).toAdd)
    (fun ab cd h ↦ hψ_inj <| MonoidHom.ext fun x ↦ by
      have hc := hdet (Multiplicative.toAdd.injective h)
      simpa using congrArg (fun f : TauCeti.zHat.{0} →* Multiplicative (ZMod 2) ↦ f (e'.symm x)) hc)
  simp only [Fintype.card_prod, ZMod.card] at hcard; omega

end Papers.arxiv_2204_00658
