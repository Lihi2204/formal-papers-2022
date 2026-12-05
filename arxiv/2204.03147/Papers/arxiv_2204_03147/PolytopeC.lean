module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03147.Defs

import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Sections 2.1, 2.2.1, 2.3–2.4: Geometry and Visibility of $\mathscr{C}$ and $\mathscr{G}$

Elementary visibility, exact distance, visual-spectrum, and quadratic-sum results for
$\mathscr{C}$ and $\mathscr{G}$ from *Visibility phenomena in hypercubes* (`arXiv:2204.03147`):
- Section 2.1 (`TheoremCG` part 1, `eqInvVisible`, `eqgc`, `eqppe4p1`): origin and mutual
  visibility of $\mathscr{C}$ and $\mathscr{G}$, cardinalities, disjointness, and `eqppe4p1`.
- Section 2.2.1 (`eqSymmetry`, `PropositionC`, `TheoremCG` part 2): exact squared distances in
  $\mathscr{C}$ and the limit set $[0, 1/2]$.
- Section 2.3 (`eqDistancesCGZ`, `TheoremCG` part 5): origin norms, isosceles-triangle angle/sine
  identities, and the visual spectrum limit $[0, \sqrt{39}/8]$ of $\sigma(\mathscr{C})$.
- Section 2.4 (`eqAverageT1`): exact sum $T_1 = ((d + 1)^5 - (d + 1)^3) / 6$.
-/

public section

namespace Papers.arxiv_2204_03147

open scoped RealInnerProductSpace

/-! ### Modular-inverse and circular-shift helpers -/

private theorem zmod_ne_zero_of_pos_lt {p n : ℕ} (h1 : 1 ≤ n) (h2 : n < p) : (n : ZMod p) ≠ 0 :=
  fun h0 ↦ by have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n p).mp h0); omega
private theorem mod_eq_of_zmod {n a b : ℕ} (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a % n = b := by
  have hv := congr_arg ZMod.val h; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hb] at hv
private theorem eq_of_zmod {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congr_arg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
private theorem modInvRep_mod (p a : ℕ) : modInvRep p (a % p) = modInvRep p a := by
  rw [modInvRep_def, modInvRep_def, ZMod.natCast_mod]
private theorem modInvRep_eq_zero_iff {p : ℕ} (hp : p.Prime) (n : ℕ) :
    modInvRep p n = 0 ↔ (n : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩; rw [modInvRep_def, ZMod.val_eq_zero, inv_eq_zero]
private theorem modInvRep_mem_Icc {p n : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hnp : n ≤ p - 1) :
    1 ≤ modInvRep p n ∧ modInvRep p n ≤ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have := mt (modInvRep_eq_zero_iff hp n).mp (zmod_ne_zero_of_pos_lt hn1 (by omega))
  have := modInvRep_lt (p := p) n; omega
private theorem modInvRep_eq_iff {p n x : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hn : n < p)
    (hx : x < p) : modInvRep p n = x ↔ (n : ZMod p) * (x : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [modInvRep_def, mul_comm, mul_eq_one_iff_eq_inv₀ (zmod_ne_zero_of_pos_lt hn1 hn)]
  exact ⟨fun h ↦ by simpa [ZMod.natCast_zmod_val] using congr_arg (Nat.cast (R := ZMod p)) h.symm,
    fun h ↦ by rw [← h, ZMod.val_natCast_of_lt hx]⟩
private theorem modInvRep_one {p : ℕ} (hp : p.Prime) : modInvRep p 1 = 1 :=
  (modInvRep_eq_iff hp le_rfl hp.one_lt hp.one_lt).mpr (by simp)
private theorem modInvRep_sub_one {p : ℕ} (hp : p.Prime) : modInvRep p (p - 1) = p - 1 :=
  (modInvRep_eq_iff hp (by have := hp.two_le; omega) (by have := hp.pos; omega)
    (by have := hp.pos; omega)).mpr (by
      rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]; ring)
private theorem modInvRep_involutive {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    modInvRep p (modInvRep p n) = n := by
  have : Fact p.Prime := ⟨hp⟩
  rw [modInvRep_def, modInvRep_def, ZMod.natCast_zmod_val, inv_inv, ZMod.val_natCast_of_lt hn]
private theorem modInvRep_sub {p n : ℕ} (hp : p.Prime) (hn1 : 1 ≤ n) (hnp : n ≤ p - 1) :
    modInvRep p (p - n) = p - modInvRep p n := by
  have : Fact p.Prime := ⟨hp⟩; have hn' := modInvRep_mem_Icc hp hn1 hnp
  exact (modInvRep_eq_iff hp (by omega) (by omega) (by omega)).mpr (by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, zero_sub,
      neg_mul_neg, modInvRep_def, ZMod.natCast_zmod_val,
      mul_inv_cancel₀ (zmod_ne_zero_of_pos_lt hn1 (by omega))])
private theorem fin_shift_pos {n : ℕ} {k l : Fin n} (hkl : k ≠ l) :
    1 ≤ (l.val + n - k.val) % n := by
  have : NeZero n := ⟨(lt_of_le_of_lt (Nat.zero_le _) k.isLt).ne'⟩
  refine Nat.pos_of_ne_zero fun h0 ↦ hkl (Fin.ext (eq_of_zmod l.isLt k.isLt ?_).symm)
  have hz : ((l.val + n - k.val : ℕ) : ZMod n) = 0 := by rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
  rw [Nat.cast_sub (by have := k.isLt; omega), Nat.cast_add, ZMod.natCast_self, add_zero] at hz
  exact sub_eq_zero.mp hz
private theorem mod_add_shift {n : ℕ} (k l j : Fin n) :
    (k.val + (j.val + (l.val + n - k.val) % n) % n) % n = (l.val + j.val) % n := by
  have hk := k.isLt; rw [Nat.add_mod_mod, ← add_assoc, Nat.add_mod_mod,
    show k.val + j.val + (l.val + n - k.val) = l.val + j.val + n by omega, Nat.add_mod_right]
private def finAddEquiv {n : ℕ} (k : Fin n) : Fin n ≃ Fin n where
  toFun j := ⟨(k.val + j.val) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
  invFun i := ⟨(i.val + n - k.val) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩
  left_inv j := by
    have : NeZero n := ⟨(lt_of_le_of_lt (Nat.zero_le _) k.isLt).ne'⟩
    exact Fin.ext (mod_eq_of_zmod j.isLt (by
      rw [Nat.cast_sub (by have := k.isLt; omega), Nat.cast_add, ZMod.natCast_mod,
        ZMod.natCast_self, Nat.cast_add]; ring))
  right_inv i := by
    have : NeZero n := ⟨(lt_of_le_of_lt (Nat.zero_le _) k.isLt).ne'⟩
    exact Fin.ext (mod_eq_of_zmod i.isLt (by
      rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by have := k.isLt; omega), Nat.cast_add,
        ZMod.natCast_self]; ring))
private theorem finAddEquiv_apply_symm {n : ℕ} (k r : Fin n) :
    (k.val + ((finAddEquiv k).symm r).val) % n = r.val :=
  congr_arg Fin.val ((finAddEquiv k).apply_symm_apply r)
private theorem pointC_mem (d : ℕ) (k : Fin (d + 1)) : pointC d k ∈ polytopeC d := by
  rw [polytopeC_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
private theorem ne_sub_of_odd_prime {p x : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h1 : 1 ≤ x) (h2 : x < p) : x ≠ p - x := fun hx ↦ by
  have : Fact p.Prime := ⟨hp⟩
  exact mul_ne_zero (zmod_ne_zero_of_pos_lt (p := p) (n := 2) (by omega) (by omega))
    (zmod_ne_zero_of_pos_lt h1 h2)
    (by rw [← Nat.cast_mul, show 2 * x = p by omega, ZMod.natCast_self])

/-! ### Part 1: Visibility of $\mathscr{C}$ and $\mathscr{G}$ (Section 2.1) -/

private theorem isVisible_zero_of_eq_one {d : ℕ} {v : Fin d → ℤ} (j : Fin d) (hj : v j = 1) :
    IsVisible 0 v := by
  rw [isVisible_zero_iff]
  have hdvd := Finset.gcd_dvd (s := Finset.univ) (f := fun i ↦ Int.natAbs (v i)) (Finset.mem_univ j)
  rw [hj] at hdvd; exact Nat.dvd_one.mp hdvd

/-- Every vertex $\mathfrak{c}_k \in \mathscr{C}$ ($d \ge 1$) is visible from $\mathbf{0}$. -/
theorem isVisible_zero_pointC {d : ℕ} (hd : 1 ≤ d) (k : Fin (d + 1)) :
    IsVisible 0 (pointC d k) :=
  isVisible_zero_of_eq_one ((finAddEquiv k).symm ⟨1, by omega⟩)
    (by rw [pointC_def, finAddEquiv_apply_symm]; rfl)

/-- Every vertex $\mathfrak{g}_k \in \mathscr{G}$ ($p$ prime) is visible from $\mathbf{0}$. -/
theorem isVisible_zero_pointG {p : ℕ} (hp : p.Prime) (k : Fin p) : IsVisible 0 (pointG p k) :=
  isVisible_zero_of_eq_one ((finAddEquiv k).symm ⟨1, hp.one_lt⟩)
    (by rw [pointG_def, ← modInvRep_mod, finAddEquiv_apply_symm, modInvRep_one hp]; rfl)

/-- The indexing map $k \mapsto \mathfrak{c}_k$ of $\mathscr{C}$ is injective. -/
theorem pointC_injective (d : ℕ) : Function.Injective (pointC d) := fun k₁ k₂ h ↦ by
  have h0 := congr_fun h ⟨0, Nat.succ_pos d⟩; rw [pointC_def, pointC_def] at h0
  simp only [add_zero, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt, Nat.cast_inj] at h0
  exact Fin.ext h0

private theorem fin_eq_of_modInvRep_add_zero {p : ℕ} (hp : p.Prime) {k₁ k₂ : Fin p}
    (h : modInvRep p (k₂.val + ((finAddEquiv k₁).symm ⟨0, hp.pos⟩).val) = 0) : k₁ = k₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hz1 : ((k₁.val + ((finAddEquiv k₁).symm ⟨0, hp.pos⟩).val : ℕ) : ZMod p) = 0 := by
    rw [← ZMod.natCast_mod, finAddEquiv_apply_symm]; simp
  have hz2 := (modInvRep_eq_zero_iff hp _).mp h
  exact Fin.ext (eq_of_zmod k₁.isLt k₂.isLt (by push_cast at hz1 hz2; linear_combination hz1 - hz2))

/-- The indexing map $k \mapsto \mathfrak{g}_k$ of $\mathscr{G}$ is injective for prime $p$. -/
theorem pointG_injective {p : ℕ} (hp : p.Prime) : Function.Injective (pointG p) := fun k₁ k₂ h ↦ by
  have h0 := congr_fun h ((finAddEquiv k₁).symm ⟨0, hp.pos⟩)
  rw [pointG_def, pointG_def, ← modInvRep_mod p (k₁.val + _), finAddEquiv_apply_symm,
    modInvRep_zero] at h0
  exact fin_eq_of_modInvRep_add_zero hp (by exact_mod_cast h0.symm)

/-- The polytope $\mathscr{C}$ has cardinality $d + 1$. -/
theorem card_polytopeC (d : ℕ) : (polytopeC d).card = d + 1 := by
  rw [polytopeC_def, Finset.card_image_of_injective _ (pointC_injective d), Finset.card_fin]

/-- The polytope $\mathscr{G}$ has cardinality $p$ for prime $p$. -/
theorem card_polytopeG {p : ℕ} (hp : p.Prime) : (polytopeG p).card = p := by
  rw [polytopeG_def, Finset.card_image_of_injective _ (pointG_injective hp), Finset.card_fin]

/-- For prime $p = d + 1 \ge 5$ (i.e. $d \ge 4$), $\mathscr{C}$ and $\mathscr{G}$ are disjoint. -/
theorem polytopeC_disjoint_polytopeG {d : ℕ} (hd : 4 ≤ d) (hp : (d + 1).Prime) :
    Disjoint (polytopeC d) (polytopeG (d + 1)) := by
  have : Fact (d + 1).Prime := ⟨hp⟩; rw [Finset.disjoint_left]; intro x hxC hxG
  rw [polytopeC_def, Finset.mem_image] at hxC; rw [polytopeG_def, Finset.mem_image] at hxG
  rcases hxC with ⟨k, -, rfl⟩; rcases hxG with ⟨l, -, hkl⟩
  have h0 := congr_fun hkl ((finAddEquiv k).symm ⟨0, hp.pos⟩)
  rw [pointG_def, pointC_def, finAddEquiv_apply_symm] at h0
  obtain rfl : k = l := fin_eq_of_modInvRep_add_zero hp (by exact_mod_cast h0)
  have h2 := congr_fun hkl ((finAddEquiv k).symm ⟨2, by omega⟩)
  rw [pointG_def, pointC_def, ← modInvRep_mod, finAddEquiv_apply_symm] at h2
  have h22 := (modInvRep_eq_iff (n := 2) (x := 2) hp (by omega) (by omega) (by omega)).mp
    (by exact_mod_cast h2)
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 3 (d + 1)).mp
    (show ((3 : ℕ) : ZMod (d + 1)) = 0 by push_cast at h22 ⊢; linear_combination h22)); omega

private theorem isVisible_of_circular_shift {p : ℕ} (hp : p.Prime) {v w : Fin p → ℤ} {h : ℕ}
    (hh1 : 1 ≤ h) (hhp : h < p) (h0 : ∃ j₀ : Fin p, v j₀ = 0) (h1 : ∃ j₁ : Fin p, v j₁ = 1)
    (hrot : ∀ j : Fin p, w j = v ⟨(j.val + h) % p, Nat.mod_lt _ hp.pos⟩) : IsVisible v w := by
  have : Fact p.Prime := ⟨hp⟩
  have hstep : ∀ b : ℕ, (∀ j : Fin p, (b : ℤ) ∣ v j - w j) → (b : ℤ) ∣ 1 := fun b hb ↦ by
    have hind : ∀ m : ℕ, ∀ j : Fin p,
        (b : ℤ) ∣ v j - v ⟨(j.val + m * h) % p, Nat.mod_lt _ hp.pos⟩ := fun m ↦ by
      induction m with
      | zero => intro j; simp [Nat.mod_eq_of_lt j.isLt]
      | succ m ih =>
        intro j; let jm : Fin p := ⟨(j.val + m * h) % p, Nat.mod_lt _ hp.pos⟩
        have hjm : (⟨(jm.val + h) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) =
            ⟨(j.val + (m + 1) * h) % p, Nat.mod_lt _ hp.pos⟩ :=
          Fin.ext (by dsimp only [jm]; rw [Nat.mod_add_mod, add_mul, one_mul, add_assoc])
        have h1' : (b : ℤ) ∣ v jm - v ⟨(j.val + (m + 1) * h) % p, Nat.mod_lt _ hp.pos⟩ := by
          simpa only [hrot jm, hjm] using hb jm
        simpa [jm, sub_add_sub_cancel] using dvd_add (ih j) h1'
    rcases h0 with ⟨j₀, hj₀⟩; rcases h1 with ⟨j₁, hj₁⟩
    let m : ℕ := (((j₁.val : ZMod p) - (j₀.val : ZMod p)) * (h : ZMod p)⁻¹).val
    have hm_eq : (j₀.val + m * h) % p = j₁.val := mod_eq_of_zmod j₁.isLt (by
      push_cast; dsimp only [m]
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ (zmod_ne_zero_of_pos_lt hh1 hhp),
        mul_one, add_sub_cancel])
    have hd := hind m j₀
    rw [show (⟨(j₀.val + m * h) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = j₁ from Fin.ext hm_eq,
      hj₀, hj₁, zero_sub] at hd; exact dvd_neg.mp hd
  rw [isVisible_iff_forall_dvd]
  refine ⟨fun heq ↦ ?_, fun b hb hdiv ↦ by have := Int.le_of_dvd one_pos (hstep b hdiv); omega⟩
  have := Int.le_of_dvd one_pos (hstep 2 fun j ↦ by rw [heq, sub_self]; exact dvd_zero _); omega

/-- Any two distinct vertices of $\mathscr{C}$ are mutually visible when $d + 1$ is prime. -/
theorem isVisible_pointC_of_prime {d : ℕ} (hp : (d + 1).Prime) {k l : Fin (d + 1)} (hkl : k ≠ l) :
    IsVisible (pointC d k) (pointC d l) :=
  isVisible_of_circular_shift hp (fin_shift_pos hkl) (Nat.mod_lt _ hp.pos)
    ⟨(finAddEquiv k).symm ⟨0, hp.pos⟩, by rw [pointC_def, finAddEquiv_apply_symm]; rfl⟩
    ⟨(finAddEquiv k).symm ⟨1, hp.one_lt⟩, by rw [pointC_def, finAddEquiv_apply_symm]; rfl⟩
    fun j ↦ by rw [pointC_def, pointC_def, mod_add_shift]

/-- Any two distinct vertices of $\mathscr{G}$ are mutually visible for prime $p$. -/
theorem isVisible_pointG {p : ℕ} (hp : p.Prime) {k l : Fin p} (hkl : k ≠ l) :
    IsVisible (pointG p k) (pointG p l) :=
  isVisible_of_circular_shift hp (fin_shift_pos hkl) (Nat.mod_lt _ hp.pos)
    ⟨(finAddEquiv k).symm ⟨0, hp.pos⟩, by
      rw [pointG_def, ← modInvRep_mod, finAddEquiv_apply_symm, modInvRep_zero]; rfl⟩
    ⟨(finAddEquiv k).symm ⟨1, hp.one_lt⟩, by
      rw [pointG_def, ← modInvRep_mod, finAddEquiv_apply_symm, modInvRep_one hp]; rfl⟩
    fun j ↦ by rw [pointG_def, pointG_def, ← modInvRep_mod p (l.val + j.val),
      ← modInvRep_mod p (k.val + _), mod_add_shift]

/-- For prime $p = d + 1$ and $k \ne l$, $\mathfrak{c}_k \in \mathscr{C}$ and
$\mathfrak{g}_l \in \mathscr{G}$ are mutually visible. -/
theorem isVisible_pointC_pointG_ne {d : ℕ} (hp : (d + 1).Prime) {k l : Fin (d + 1)} (hkl : k ≠ l) :
    IsVisible (pointC d k) (pointG (d + 1) l) := by
  have : Fact (d + 1).Prime := ⟨hp⟩
  let p := d + 1; let h := (k.val + p - l.val) % p
  have hh1 : 1 ≤ h := fin_shift_pos hkl.symm; have hhp : h < p := Nat.mod_lt _ hp.pos
  let j₁ := (finAddEquiv l).symm ⟨0, hp.pos⟩
  let j₂ := (finAddEquiv l).symm ⟨p - 1, by have := hp.pos; omega⟩
  have hmod : ∀ r : Fin p, ((k.val + ((finAddEquiv l).symm r).val : ℕ) : ZMod p) =
      (h : ZMod p) + (r.val : ZMod p) := fun r ↦ by
    dsimp only [finAddEquiv, Equiv.coe_fn_symm_mk, h]
    rw [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
      Nat.cast_sub (by have := l.isLt; omega), Nat.cast_sub (by have := l.isLt; omega)]
    dsimp only [p]; push_cast; ring
  have hd1 : Int.natAbs (pointC d k j₁ - pointG p l j₁) = h := by
    rw [pointC_def, pointG_def, ← modInvRep_mod, finAddEquiv_apply_symm,
      mod_eq_of_zmod hhp (by simpa [j₁] using hmod ⟨0, hp.pos⟩), modInvRep_zero]; simp
  have hd2 : Int.natAbs (pointC d k j₂ - pointG p l j₂) = p - h := by
    rw [pointC_def, pointG_def, ← modInvRep_mod, finAddEquiv_apply_symm, modInvRep_sub_one hp,
      mod_eq_of_zmod (b := h - 1) (by omega) (by
        have hz := hmod ⟨p - 1, by have := hp.pos; omega⟩; dsimp only [j₂]
        rw [hz, Nat.cast_sub hh1, Nat.cast_sub hp.one_le, ZMod.natCast_self]; ring),
      show ((h - 1 : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) = -((p - h : ℕ) : ℤ) by omega,
      Int.natAbs_neg, Int.natAbs_natCast]
  rw [isVisible_def]
  set g := (Finset.univ : Finset (Fin p)).gcd (fun j ↦ Int.natAbs (pointC d k j - pointG p l j))
  have hdvd := fun j : Fin p ↦ Finset.gcd_dvd (s := Finset.univ)
    (f := fun i : Fin p ↦ Int.natAbs (pointC d k i - pointG p l i)) (Finset.mem_univ j)
  have hg1 : g ∣ h := hd1 ▸ hdvd j₁; have hg2 : g ∣ p - h := hd2 ▸ hdvd j₂
  rcases hp.eq_one_or_self_of_dvd g (by simpa [Nat.add_sub_of_le hhp.le] using Nat.dvd_add hg1 hg2)
    with hg | hg
  · exact hg
  · exfalso; rw [hg] at hg1; have := Nat.le_of_dvd (by omega) hg1; omega

private theorem fiber_abs_sub_modInvRep {p n : ℕ} (hp : p.Prime) (hn : n ∈ Finset.Icc 1 (p - 1)) :
    (Finset.Icc 1 (p - 1)).filter (fun m : ℕ ↦
      Int.natAbs ((m : ℤ) - (modInvRep p m : ℤ)) =
        Int.natAbs ((n : ℤ) - (modInvRep p n : ℤ))) =
      {n, modInvRep p n, p - n, p - modInvRep p n} := by
  have : Fact p.Prime := ⟨hp⟩; rw [Finset.mem_Icc] at hn
  have hn' := modInvRep_mem_Icc hp hn.1 hn.2; have hn_lt : n < p := by omega
  have hn_ne : (n : ZMod p) ≠ 0 := zmod_ne_zero_of_pos_lt hn.1 hn_lt
  ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hm, heq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hm_ne : (m : ZMod p) ≠ 0 := zmod_ne_zero_of_pos_lt hm.1 (by omega)
    have hsq := congr_arg (Int.cast (R := ZMod p))
      (show ((m : ℤ) - (modInvRep p m : ℤ)) ^ 2 = ((n : ℤ) - (modInvRep p n : ℤ)) ^ 2 by
        rcases Int.natAbs_eq_natAbs_iff.mp heq with h | h <;> rw [h]; ring)
    simp only [Int.cast_pow, Int.cast_sub, Int.cast_natCast, modInvRep_def,
      ZMod.natCast_zmod_val] at hsq
    field_simp [hm_ne, hn_ne] at hsq
    have hprod : ((m : ZMod p) - (n : ZMod p)) * ((m : ZMod p) + (n : ZMod p)) *
        ((m : ZMod p) * (n : ZMod p) - 1) * ((m : ZMod p) * (n : ZMod p) + 1) = 0 := by
      linear_combination hsq
    have hvm : (m : ZMod p).val = m := ZMod.val_natCast_of_lt (by omega)
    rcases mul_eq_zero.mp hprod with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · left; rw [← hvm, sub_eq_zero.mp h1, ZMod.val_natCast_of_lt hn_lt]
        · right; right; left; rw [← hvm, eq_neg_of_add_eq_zero_left h2, ZMod.neg_val]
          simp [hn_ne, ZMod.val_natCast_of_lt hn_lt]
      · right; left
        rw [← hvm, (mul_eq_one_iff_eq_inv₀ hn_ne).mp (sub_eq_zero.mp h3), ← modInvRep_def]
    · right; right; right
      have hm_eq : (m : ZMod p) = -(n : ZMod p)⁻¹ :=
        neg_eq_iff_eq_neg.mp ((mul_eq_one_iff_eq_inv₀ hn_ne).mp (by linear_combination -h4))
      rw [← hvm, hm_eq, ZMod.neg_val]; simp [inv_ne_zero hn_ne, ← modInvRep_def]
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨hn, rfl⟩
    · exact ⟨hn', by rw [modInvRep_involutive hp hn_lt, ← Int.natAbs_neg, neg_sub]⟩
    · exact ⟨⟨by omega, by omega⟩, by
        rw [modInvRep_sub hp hn.1 hn.2, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          show ((p : ℤ) - n) - ((p : ℤ) - modInvRep p n) = -((n : ℤ) - modInvRep p n) by ring,
          Int.natAbs_neg]⟩
    · exact ⟨⟨by omega, by omega⟩, by
        rw [modInvRep_sub hp hn'.1 hn'.2, modInvRep_involutive hp hn_lt,
          Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; congr 1; ring⟩

private theorem card_orbit_four_of_prime {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : n ∈ Finset.Icc 1 (p - 1)) :
    ({n, modInvRep p n, p - n, p - modInvRep p n} : Finset ℕ).card =
      if (n : ZMod p) ^ 2 = 1 ∨ (n : ZMod p) ^ 2 = -1 then 2 else 4 := by
  have : Fact p.Prime := ⟨hp⟩; rw [Finset.mem_Icc] at hn
  have hn' := modInvRep_mem_Icc hp hn.1 hn.2
  have hne1 := ne_sub_of_odd_prime hp hp3 hn.1 (by omega)
  have hself : modInvRep p n = n ↔ (n : ZMod p) ^ 2 = 1 := by
    rw [modInvRep_eq_iff hp hn.1 (by omega) (by omega), sq]
  have hsub : modInvRep p n = p - n ↔ (n : ZMod p) ^ 2 = -1 := by
    rw [modInvRep_eq_iff hp hn.1 (by omega) (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      zero_sub, mul_neg, neg_eq_iff_eq_neg, sq]
  split_ifs with hsq
  · rcases hsq with h1 | hm1
    · rw [hself.mpr h1, show ({n, n, p - n, p - n} : Finset ℕ) = {n, p - n} by ext x; simp]
      exact Finset.card_pair hne1
    · rw [hsub.mpr hm1, show p - (p - n) = n by omega,
        show ({n, p - n, p - n, n} : Finset ℕ) = {n, p - n} by ext x; simp; tauto]
      exact Finset.card_pair hne1
  · push Not at hsq
    have h12 : n ≠ modInvRep p n := fun h ↦ hsq.1 (hself.mp h.symm)
    have h14 : n ≠ p - modInvRep p n := fun h ↦ hsq.2 (hsub.mp (by omega))
    have h23 : modInvRep p n ≠ p - n := fun h ↦ hsq.2 (hsub.mp h)
    rw [Finset.card_insert_of_notMem (by simp [h12, hne1, h14]),
      Finset.card_insert_of_notMem (by simp [h23, ne_sub_of_odd_prime hp hp3 hn'.1 (by omega)]),
      Finset.card_pair (fun h ↦ h12 (by omega))]

private theorem filter_sq_eq {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a ≠ 0) :
    ((Finset.Icc 1 (p - 1)).filter fun n : ℕ ↦ (n : ZMod p) ^ 2 = a ^ 2) = {a.val, p - a.val} := by
  have : Fact p.Prime := ⟨hp⟩; have ha_lt := ZMod.val_lt a
  have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha)
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hn, hsq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases mul_eq_zero.mp (show ((n : ZMod p) - a) * ((n : ZMod p) + a) = 0 by
        linear_combination hsq) with h | h
    · left; have := congr_arg ZMod.val (sub_eq_zero.mp h)
      rwa [ZMod.val_natCast_of_lt (by omega)] at this
    · right; have := congr_arg ZMod.val (eq_neg_of_add_eq_zero_left h)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.neg_val] at this; simpa [ha] using this
  · rcases h with rfl | rfl
    · exact ⟨⟨ha_pos, by omega⟩, by rw [ZMod.natCast_zmod_val]⟩
    · exact ⟨⟨by omega, by omega⟩, by
        rw [Nat.cast_sub ha_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_sq]⟩

/-- **Equation `eqppe4p1`** (Section 2.1.2): for every prime $p$, the number of distinct values of
$|n - n^{-1}|$ for $1 \le n \le p - 1$ equals $\lfloor p / 4 \rfloor + 1$. -/
theorem card_image_abs_sub_modInvRep {p : ℕ} (hp : p.Prime) :
    ((Finset.Icc 1 (p - 1)).image fun n : ℕ ↦
      Int.natAbs ((n : ℤ) - (modInvRep p n : ℤ))).card = p / 4 + 1 := by
  have : Fact p.Prime := ⟨hp⟩; set S : Finset ℕ := Finset.Icc 1 (p - 1)
  set f : ℕ → ℕ := fun n ↦ Int.natAbs ((n : ℤ) - (modInvRep p n : ℤ))
  by_cases hp2 : p = 2
  · subst hp2; rw [show S = {1} by ext x; simp [S], Finset.image_singleton, Finset.card_singleton]
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let P : ℕ → Prop := fun n ↦ (n : ZMod p) ^ 2 = 1 ∨ (n : ZMod p) ^ 2 = -1
  set Bad1 : Finset ℕ := S.filter fun n : ℕ ↦ (n : ZMod p) ^ 2 = 1
  set BadM1 : Finset ℕ := S.filter fun n : ℕ ↦ (n : ZMod p) ^ 2 = -1
  set Bad : Finset ℕ := S.filter P
  have hP_sub : ∀ {x : ℕ}, x ≤ p → (P (p - x) ↔ P x) := fun {x} hx ↦ by
    simp only [P, Nat.cast_sub hx, ZMod.natCast_self, zero_sub, neg_sq]
  have hP_inv : ∀ x : ℕ, P (modInvRep p x) ↔ P x := fun x ↦ by
    simp only [P, modInvRep_def, ZMod.natCast_zmod_val, inv_pow, inv_eq_iff_eq_inv,
      inv_one, inv_neg]
  have hP_orbit : ∀ {n : ℕ}, n ∈ S →
      ∀ m ∈ ({n, modInvRep p n, p - n, p - modInvRep p n} : Finset ℕ), (P m ↔ P n) := by
    intro n hn m hm; have hn' := Finset.mem_Icc.mp hn; have := modInvRep_mem_Icc hp hn'.1 hn'.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact hP_inv n
    · exact hP_sub (by omega)
    · exact (hP_sub (by omega)).trans (hP_inv n)
  have hfib_sum : ∀ r ∈ S.image f,
      (S.filter fun m ↦ f m = r).card + (Bad.filter fun m ↦ f m = r).card = 4 := by
    intro r hr; rcases Finset.mem_image.mp hr with ⟨n, hn, rfl⟩
    have hS_f := fiber_abs_sub_modInvRep hp hn
    rw [show Bad.filter (fun m ↦ f m = f n) = (S.filter (fun m ↦ f m = f n)).filter P by
      ext m; simp [Bad]; tauto]
    by_cases hPn : P n
    · rw [Finset.filter_true_of_mem fun m hm ↦ (hP_orbit hn m (hS_f ▸ hm)).mpr hPn, hS_f,
        card_orbit_four_of_prime hp hp3 hn]; simp [P] at hPn; simp [hPn]
    · rw [Finset.filter_false_of_mem fun m hm ↦ mt (hP_orbit hn m (hS_f ▸ hm)).mp hPn,
        Finset.card_empty, hS_f, card_orbit_four_of_prime hp hp3 hn]; simp [P] at hPn; simp [hPn]
  have htot : S.card + Bad.card = 4 * (S.image f).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := S.image f)
        (fun n hn ↦ Finset.mem_image_of_mem f hn),
      Finset.card_eq_sum_card_fiberwise (f := f) (s := Bad) (t := S.image f)
        (fun n hn ↦ Finset.mem_image_of_mem f (Finset.mem_filter.mp hn).1),
      ← Finset.sum_add_distrib, Finset.sum_congr rfl hfib_sum, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have hBad_disj : Disjoint Bad1 BadM1 := Finset.disjoint_left.mpr fun n h1 h2 ↦
    zmod_ne_zero_of_pos_lt (p := p) (n := 2) (by omega) (by omega) (by
      push_cast; linear_combination (Finset.mem_filter.mp h2).2 - (Finset.mem_filter.mp h1).2)
  have hBad1 : Bad1 = {1, p - 1} := by
    simpa [Bad1, S, ZMod.val_one] using filter_sq_eq hp (one_ne_zero (α := ZMod p))
  rw [show S.card = p - 1 by simp [S],
    show Bad = Bad1 ∪ BadM1 by ext n; simp [Bad, Bad1, BadM1, P, and_or_left],
    Finset.card_union_of_disjoint hBad_disj, hBad1, Finset.card_pair (by omega)] at htot
  by_cases hp4 : p % 4 = 3
  · rw [show BadM1 = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun n hn ↦
      ZMod.mod_four_ne_three_of_sq_eq_neg_one (Finset.mem_filter.mp hn).2 hp4,
      Finset.card_empty] at htot; omega
  · obtain ⟨a, ha⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hp4
    have ha_sq : a ^ 2 = -1 := by rw [sq]; exact ha.symm
    have ha_ne : a ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by norm_num)] at ha_sq; exact one_ne_zero (neg_eq_zero.mp ha_sq.symm)
    have ha_pos : 1 ≤ a.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha_ne)
    rw [show BadM1 = {a.val, p - a.val} by simpa [BadM1, S, ha_sq] using filter_sq_eq hp ha_ne,
      Finset.card_pair (ne_sub_of_odd_prime hp hp3 ha_pos (ZMod.val_lt a))] at htot; omega

/-- For prime $p \ge 13$ and prime $q$, if $q \mid (n - n^{-1})$ for all $1 \le n \le p - 1$,
then $q = 2$ or $q = 3$. -/
theorem prime_dvd_sub_modInvRep_eq_two_or_three {p q : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hq : q.Prime)
    (hdvd : ∀ n ∈ Finset.Icc 1 (p - 1), (q : ℤ) ∣ (n : ℤ) - (modInvRep p n : ℤ)) :
    q = 2 ∨ q = 3 := by
  by_contra hq23
  have hq5 : 5 ≤ q := by
    have := hq.two_le; have : q ≠ 4 := fun h4 ↦ by subst h4; exact absurd hq (by decide)
    omega
  set img := (Finset.Icc 1 (p - 1)).image fun n : ℕ ↦ Int.natAbs ((n : ℤ) - (modInvRep p n : ℤ))
  have hsub : img ⊆ (Finset.range ((p - 1) / q + 1)).image (· * q) := by
    intro r hr; rcases Finset.mem_image.mp hr with ⟨n, hn, rfl⟩
    have hn' := Finset.mem_Icc.mp hn; have := modInvRep_mem_Icc hp hn'.1 hn'.2
    exact Finset.mem_image.mpr ⟨Int.natAbs ((n : ℤ) - (modInvRep p n : ℤ)) / q,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
      Nat.div_mul_cancel (Int.natCast_dvd.mp (hdvd n hn))⟩
  have := (card_image_abs_sub_modInvRep hp).symm.le.trans
    ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le))
  have := Nat.div_le_div_left (a := p - 1) hq5 (by omega)
  have : (p - 1) / 5 < p / 4 := Nat.div_lt_of_lt_mul (by omega); omega

/-- For prime $p = d + 1 \ge 13$, if neither $2$ nor $3$ divides all differences $n - n^{-1}$
for $1 \le n \le d$, then $\mathfrak{c}_k$ and $\mathfrak{g}_k$ are mutually visible. -/
theorem isVisible_pointC_pointG_of_not_dvd_two_three {d : ℕ} (hd : 12 ≤ d) (hp : (d + 1).Prime)
    (k : Fin (d + 1))
    (h2 : ¬ ∀ n ∈ Finset.Icc 1 d, (2 : ℤ) ∣ (n : ℤ) - (modInvRep (d + 1) n : ℤ))
    (h3 : ¬ ∀ n ∈ Finset.Icc 1 d, (3 : ℤ) ∣ (n : ℤ) - (modInvRep (d + 1) n : ℤ)) :
    IsVisible (pointC d k) (pointG (d + 1) k) := by
  rw [isVisible_iff_forall_dvd]
  refine ⟨fun heq ↦ Finset.disjoint_left.mp (polytopeC_disjoint_polytopeG (by omega) hp)
      (pointC_mem d k) (by
        rw [heq, polytopeG_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)),
    fun b hb hdiv ↦ ?_⟩
  have hall : ∀ n ∈ Finset.Icc 1 d, (b.minFac : ℤ) ∣ (n : ℤ) - (modInvRep (d + 1) n : ℤ) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    have hdj := dvd_trans (Int.ofNat_dvd.mpr (Nat.minFac_dvd b))
      (hdiv ((finAddEquiv k).symm ⟨n, by omega⟩))
    rwa [pointC_def, pointG_def, ← modInvRep_mod, finAddEquiv_apply_symm] at hdj
  rcases prime_dvd_sub_modInvRep_eq_two_or_three hp (by omega) (Nat.minFac_prime (by omega))
      hall with hq2 | hq3
  · rw [hq2] at hall; exact h2 hall
  · rw [hq3] at hall; exact h3 hall

/-! ### Part 2: Exact Distances & `PropositionC` (Section 2.2.1) -/

/-- Exact squared Euclidean distance between any two vertices $\mathfrak{c}_k, \mathfrak{c}_l \in
\mathscr{C}$ (`eqSymmetry`, `eqSymmetryAllDistancesA`). -/
theorem eucDist_sq_pointC (d : ℕ) (k l : Fin (d + 1)) :
    eucDist (pointC d k) (pointC d l) ^ 2 =
      (d + 1 : ℝ) * (((l.val + (d + 1) - k.val) % (d + 1) : ℕ) : ℝ) *
        ((d + 1 : ℝ) - (((l.val + (d + 1) - k.val) % (d + 1) : ℕ) : ℝ)) := by
  let n := d + 1; let h := (l.val + n - k.val) % n; have hh : h < n := Nat.mod_lt _ (Nat.succ_pos d)
  rw [eucDist_sq]
  have hreindex : ∑ j : Fin n, ((pointC d l j : ℝ) - (pointC d k j : ℝ)) ^ 2 =
      ∑ i : Fin n, ((((i.val + h) % n : ℕ) : ℝ) - (i.val : ℝ)) ^ 2 := by
    refine Fintype.sum_equiv (finAddEquiv k) _ _ fun j ↦ ?_
    rw [pointC_def, pointC_def]; dsimp only [finAddEquiv, Equiv.coe_fn_mk]
    rw [show (l.val + j.val) % n = ((k.val + j.val) % n + h) % n by
      dsimp only [h]; rw [Nat.mod_add_mod, Nat.add_mod_mod,
        show k.val + j.val + (l.val + n - k.val) = l.val + j.val + n by have := k.isLt; omega,
        Nat.add_mod_right]]; push_cast; rfl
  have hsplit := Finset.sum_range_add (fun i : ℕ ↦ ((((i + h) % n : ℕ) : ℝ) - (i : ℝ)) ^ 2)
    (n - h) h
  rw [Nat.sub_add_cancel hh.le] at hsplit
  rw [hreindex, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ((((i + h) % n : ℕ) : ℝ) - (i : ℝ)) ^ 2),
    hsplit, Finset.sum_congr (g := fun _ ↦ (h : ℝ) ^ 2) rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [Nat.mod_eq_of_lt (by omega), Nat.cast_add]; ring,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_congr (g := fun _ ↦ ((n : ℝ) - (h : ℝ)) ^ 2) rfl fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [show n - h + i + h = i + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.cast_add, Nat.cast_sub hh.le]; ring,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hh.le,
    show (n : ℝ) = (d : ℝ) + 1 by simp [n]]; ring

/-- Squared Euclidean distance from $\mathfrak{c}_0$ to $\mathfrak{c}_x$ ($x < d + 1$). -/
theorem eucDist_sq_pointC_zero {d x : ℕ} (hx : x < d + 1) :
    eucDist (pointC d 0) (pointC d ⟨x, hx⟩) ^ 2 =
      (d + 1 : ℝ) * (x : ℝ) * ((d + 1 : ℝ) - (x : ℝ)) := by
  rw [eucDist_sq_pointC]; simp [Nat.mod_eq_of_lt hx]

/-- **Proposition `PropositionC`** (`eqPropositionC`, Section 2.2.1): for $d \ge 1$, the set of
normalized Euclidean distances between points of $\mathscr{C}$ equals
$\{\sqrt{(d + 1) x (d + 1 - x)} / d^{3/2} : 0 \le x \le \lfloor (d + 1) / 2 \rfloor\}$. -/
theorem propositionC_set {d : ℕ} (hd : 1 ≤ d) :
    {r : ℝ | ∃ c₁ ∈ polytopeC d, ∃ c₂ ∈ polytopeC d, r = polytopeNormDist d c₁ c₂} =
      {r : ℝ | ∃ x : ℕ, x ≤ (d + 1) / 2 ∧
        r = Real.sqrt ((d + 1 : ℝ) * (x : ℝ) * ((d + 1 : ℝ) - (x : ℝ))) /
          ((d : ℝ) * Real.sqrt d)} := by
  ext r; constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, rfl⟩; rw [polytopeC_def, Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨k, -, rfl⟩; rcases hc₂ with ⟨l, -, rfl⟩
    let h := (l.val + (d + 1) - k.val) % (d + 1)
    have hh : h < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
    refine ⟨min h (d + 1 - h), by omega, ?_⟩; rw [polytopeNormDist_def]; congr 1
    have hmul : ((min h (d + 1 - h) : ℕ) : ℝ) * ((d + 1 : ℝ) - ((min h (d + 1 - h) : ℕ) : ℝ)) =
        (h : ℝ) * ((d + 1 : ℝ) - (h : ℝ)) := by
      by_cases hle : h ≤ d + 1 - h
      · simp [min_eq_left hle]
      · rw [min_eq_right (by omega), Nat.cast_sub hh.le, Nat.cast_add, Nat.cast_one]; ring
    rw [mul_assoc, hmul, ← mul_assoc, ← eucDist_sq_pointC d k l, Real.sqrt_sq (eucDist_nonneg _ _)]
  · rintro ⟨x, hx, rfl⟩; have hx_lt : x < d + 1 := by omega
    refine ⟨pointC d 0, pointC_mem d 0, pointC d ⟨x, hx_lt⟩, pointC_mem d ⟨x, hx_lt⟩, ?_⟩
    rw [polytopeNormDist_def, ← eucDist_sq_pointC_zero hx_lt, Real.sqrt_sq (eucDist_nonneg _ _)]

/-! ### Unified discrete-curve limit-set engine -/

private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  rw [← Real.sqrt_sq (abs_nonneg _)]; apply Real.sqrt_le_sqrt
  have hle : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b :=
    abs_le.mpr ⟨by linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b],
      by linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
  have hmul : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b), ← abs_mul]
    congr 1; rw [show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
      Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [sq]; exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq hmul
private theorem sqrt_div_lt_of_ceil {c ε : ℝ} {d : ℕ} (hc : 0 < c) (hε : 0 < ε)
    (hd : Nat.ceil (c / ε ^ 2) + 1 ≤ d) : Real.sqrt (c / (d : ℝ)) < ε := by
  have h2 : (Nat.ceil (c / ε ^ 2) : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_gt : c / ε ^ 2 < (d : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  have hdiv : c / (d : ℝ) < ε ^ 2 := by
    rw [div_lt_iff₀ (lt_trans (by positivity) hd_gt)]
    linarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hd_gt]
  exact (Real.sqrt_lt_sqrt (by positivity) hdiv).trans_eq (Real.sqrt_sq hε.le)
private theorem exists_mem_Icc_abs_sub_le {g : ℕ → ℝ} {M : ℕ} {y δ : ℝ} (hM : 1 ≤ M)
    (hy0 : 0 ≤ y) (hyM : y ≤ g M) (hg1 : g 1 ≤ δ)
    (hstep : ∀ x, 1 ≤ x → x < M → g (x + 1) - g x ≤ δ) : ∃ x ∈ Finset.Icc 1 M, |g x - y| ≤ δ := by
  classical
  by_cases hy1 : y ≤ g 1
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, by rw [abs_of_nonneg (sub_nonneg.mpr hy1)]; linarith⟩
  · push Not at hy1; let S := (Finset.Icc 1 M).filter fun x ↦ y ≤ g x
    have hSne : S.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hM, le_rfl⟩, hyM⟩⟩
    set x := S.min' hSne
    have hxS : x ∈ Finset.Icc 1 M ∧ y ≤ g x := Finset.mem_filter.mp (Finset.min'_mem S hSne)
    have hxI := Finset.mem_Icc.mp hxS.1
    have hx_ge2 : 2 ≤ x := by have : x ≠ 1 := fun h1 ↦ by rw [h1] at hxS; linarith
                              omega
    have hxm1 : g (x - 1) < y := by
      by_contra! hge
      have := Finset.min'_le S (x - 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩); omega
    have hst := hstep (x - 1) (by omega) (by omega); rw [Nat.sub_add_cancel (by omega)] at hst
    exact ⟨x, hxS.1, by rw [abs_of_nonneg (sub_nonneg.mpr hxS.2)]; linarith⟩
private theorem isLimitSet_Icc_of_quad {φ : ℝ → ℝ} {c : ℕ → ℝ} {S : ℕ → Set ℝ} {L C : ℝ} {D₀ : ℕ}
    (hD₀ : 2 ≤ D₀) (hL0 : 0 ≤ L) (hC : 0 < C) (hLC : L + C / (D₀ : ℝ) ≤ 1) (hφ_zero : φ 0 = 0)
    (hφ0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ s)
    (hφ_mono : ∀ {a b}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b → φ a ≤ φ b)
    (hφ_lip : ∀ {a b}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      |φ a - φ b| ≤ Real.sqrt |a - b|)
    (hc : ∀ d ≥ D₀, 0 ≤ c d ∧ c d * (d + 1 : ℝ) ^ 2 / 4 ≤ L + C / (d : ℝ) ∧
      c d * (d : ℝ) ≤ C / (d : ℝ) ∧ L ≤ c d * ((d + 1 : ℝ) ^ 2 - 1) / 4)
    (hS_ub : ∀ d ≥ D₀, ∀ r ∈ S d, ∃ x ≤ d + 1, r = φ (c d * (x : ℝ) * ((d + 1 : ℝ) - (x : ℝ))))
    (hS_lb : ∀ d ≥ D₀, ∀ x ∈ Finset.Icc 1 ((d + 1) / 2),
      φ (c d * (x : ℝ) * ((d + 1 : ℝ) - (x : ℝ))) ∈ S d) :
    IsLimitSet Filter.atTop S (Set.Icc 0 (φ L)) := by
  have hD₀_pos : (0 : ℝ) < D₀ := Nat.cast_pos.mpr (by omega)
  have hL1 : L ≤ 1 := by linarith [div_nonneg hC.le hD₀_pos.le]
  have ht_prop : ∀ {d x : ℕ}, D₀ ≤ d → x ≤ d + 1 →
      c d * (x : ℝ) * ((d + 1 : ℝ) - (x : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∧
        c d * (x : ℝ) * ((d + 1 : ℝ) - (x : ℝ)) ≤ L + C / (d : ℝ) := fun {d x} hd0 hx ↦ by
    obtain ⟨hcp, hcu, -, -⟩ := hc d hd0; have hxR : (x : ℝ) ≤ d + 1 := by exact_mod_cast hx
    have h4 : 4 * ((x : ℝ) * ((d + 1 : ℝ) - (x : ℝ))) ≤ (d + 1 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((d + 1 : ℝ) - 2 * (x : ℝ))]
    have hle : c d * (x : ℝ) * ((d + 1 : ℝ) - (x : ℝ)) ≤ L + C / (d : ℝ) :=
      (show _ ≤ c d * (d + 1 : ℝ) ^ 2 / 4 by linarith [mul_le_mul_of_nonneg_left h4 hcp]).trans hcu
    have hd_le : C / (d : ℝ) ≤ C / (D₀ : ℝ) :=
      div_le_div_of_nonneg_left hC.le hD₀_pos (by exact_mod_cast hd0)
    exact ⟨⟨mul_nonneg (mul_nonneg hcp (Nat.cast_nonneg x)) (by linarith), by linarith⟩, hle⟩
  rw [isLimitSet_def]
  refine ⟨fun ε hε ↦ Filter.eventually_atTop.mpr
      ⟨max D₀ (Nat.ceil (C / ε ^ 2) + 1), fun d hd r hr ↦ ?_⟩,
    fun y hy ε hε ↦ Filter.eventually_atTop.mpr
      ⟨max D₀ (Nat.ceil (C / ε ^ 2) + 1), fun d hd ↦ ?_⟩⟩
  · have hd0 : D₀ ≤ d := le_trans (le_max_left _ _) hd
    rcases hS_ub d hd0 r hr with ⟨x, hx, rfl⟩
    set t := c d * (x : ℝ) * ((d + 1 : ℝ) - (x : ℝ)); set t' := min t L
    obtain ⟨ht_mem, ht_ub⟩ := ht_prop hd0 hx
    have ht'_mem : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min ht_mem.1 hL0, (min_le_right _ _).trans hL1⟩
    have hdt : |t - t'| ≤ C / (d : ℝ) := by
      by_cases hle : t ≤ L
      · rw [show t' = t from min_eq_left hle, sub_self, abs_zero]; positivity
      · rw [show t' = L from min_eq_right (le_of_not_ge hle), abs_of_nonneg (by linarith)]; linarith
    exact ⟨φ t', ⟨hφ0 t' ht'_mem, hφ_mono ht'_mem ⟨hL0, hL1⟩ (min_le_right _ _)⟩,
      ((hφ_lip ht_mem ht'_mem).trans (Real.sqrt_le_sqrt hdt)).trans_lt
        (sqrt_div_lt_of_ceil hC hε (le_trans (le_max_right _ _) hd))⟩
  · have hd0 : D₀ ≤ d := le_trans (le_max_left _ _) hd; obtain ⟨hcp, -, hcs, hcl⟩ := hc d hd0
    let t : ℕ → ℝ := fun x ↦ c d * (x : ℝ) * ((d + 1 : ℝ) - (x : ℝ))
    have hg1 : φ (t 1) ≤ Real.sqrt (C / (d : ℝ)) := by
      have ht1 := (ht_prop hd0 (by omega : 1 ≤ d + 1)).1
      have hlip := hφ_lip ht1 ⟨le_rfl, zero_le_one⟩
      rw [hφ_zero, sub_zero, sub_zero, abs_of_nonneg (hφ0 _ ht1), abs_of_nonneg ht1.1] at hlip
      refine hlip.trans (Real.sqrt_le_sqrt ?_)
      rw [show c d * (1 : ℕ) * ((d + 1 : ℝ) - (1 : ℕ)) = c d * (d : ℝ) by push_cast; ring]
      exact hcs
    have hgM : φ L ≤ φ (t ((d + 1) / 2)) := by
      have hcast : (d + 1 : ℝ) = 2 * (((d + 1) / 2 : ℕ) : ℝ) + (((d + 1) % 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod (d + 1) 2).symm
      have hmod_le : (((d + 1) % 2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt (d + 1) (by omega : 0 < 2))
      have h4 : (d + 1 : ℝ) ^ 2 - 1 ≤
          4 * ((((d + 1) / 2 : ℕ) : ℝ) * ((d + 1 : ℝ) - (((d + 1) / 2 : ℕ) : ℝ))) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) ((d + 1) % 2)]
      exact hφ_mono ⟨hL0, hL1⟩ (ht_prop hd0 (by omega)).1
        (hcl.trans (by have := mul_le_mul_of_nonneg_left h4 hcp; dsimp only [t]; linarith))
    have hstep : ∀ x, 1 ≤ x → x < (d + 1) / 2 →
        φ (t (x + 1)) - φ (t x) ≤ Real.sqrt (C / (d : ℝ)) := fun x hx1 hxM ↦ by
      have hx2 : 2 * (x : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 * x ≤ d)
      have hdt : |t (x + 1) - t x| ≤ C / (d : ℝ) := by
        rw [show t (x + 1) - t x = c d * ((d : ℝ) - 2 * (x : ℝ)) by dsimp only [t]; push_cast; ring,
          abs_of_nonneg (mul_nonneg hcp (by linarith))]
        exact (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) x]) hcp).trans hcs
      exact (le_abs_self _).trans ((hφ_lip (ht_prop hd0 (by omega)).1
        (ht_prop hd0 (by omega)).1).trans (Real.sqrt_le_sqrt hdt))
    obtain ⟨x, hx, hclose⟩ := exists_mem_Icc_abs_sub_le (g := fun x ↦ φ (t x))
      (by omega : 1 ≤ (d + 1) / 2) hy.1 (hy.2.trans hgM) hg1 hstep
    exact ⟨φ (t x), hS_lb d hd0 x hx, hclose.trans_lt
      (sqrt_div_lt_of_ceil hC hε (le_trans (le_max_right _ _) hd))⟩
private theorem polytopeNormDist_pointC_eq {d : ℕ} (k l : Fin (d + 1)) :
    polytopeNormDist d (pointC d k) (pointC d l) =
      Real.sqrt ((d + 1 : ℝ) / (d : ℝ) ^ 3 * (((l.val + (d + 1) - k.val) % (d + 1) : ℕ) : ℝ) *
        ((d + 1 : ℝ) - (((l.val + (d + 1) - k.val) % (d + 1) : ℕ) : ℝ))) := by
  rw [← Real.sqrt_sq (polytopeNormDist_nonneg _ _ _), polytopeNormDist_def, div_pow,
    eucDist_sq_pointC, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    show (d : ℝ) ^ 2 * (d : ℝ) = (d : ℝ) ^ 3 by ring]; congr 1; ring
private theorem isLimitSet_dist_polytopeC_of {S : ℕ → Set ℝ}
    (hS_ub : ∀ d ≥ 3, ∀ r ∈ S d,
      ∃ c₁ ∈ polytopeC d, ∃ c₂ ∈ polytopeC d, r = polytopeNormDist d c₁ c₂)
    (hS_lb : ∀ d ≥ 3, ∀ x, 1 ≤ x → x ≤ (d + 1) / 2 → ∀ hx : x < d + 1,
      polytopeNormDist d (pointC d 0) (pointC d ⟨x, hx⟩) ∈ S d) :
    IsLimitSet Filter.atTop S (Set.Icc 0 (1 / 2)) := by
  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine isLimitSet_Icc_of_quad (φ := Real.sqrt) (c := fun d ↦ (d + 1 : ℝ) / (d : ℝ) ^ 3)
    (L := 1 / 4) (C := 2) (D₀ := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    Real.sqrt_zero (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ h ↦ Real.sqrt_le_sqrt h)
    (fun ha hb ↦ abs_sqrt_sub_sqrt_le ha.1 hb.1) (fun d hd ↦ ?_) (fun d hd r hr ↦ ?_)
    (fun d hd x hx ↦ ?_)
  · have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    refine ⟨by positivity, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith [sq_nonneg (d : ℝ)]
  · rcases hS_ub d hd r hr with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    rw [polytopeC_def, Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨k, -, rfl⟩; rcases hc₂ with ⟨l, -, rfl⟩
    exact ⟨_, (Nat.mod_lt _ (Nat.succ_pos d)).le, polytopeNormDist_pointC_eq k l⟩
  · have hx' := Finset.mem_Icc.mp hx
    simpa [polytopeNormDist_pointC_eq, Fin.val_zero, Nat.mod_eq_of_lt (by omega : x < d + 1)]
      using hS_lb d hd x hx'.1 hx'.2 (by omega)

/-- **Proposition `PropositionC` / Theorem 3, part 2** (all pairs): as $d \to \infty$, the limit
set of the normalized distances between all pairs of points in $\mathscr{C}$ is $[0, 1/2]$. -/
theorem isLimitSet_dist_polytopeC_all :
    IsLimitSet Filter.atTop
      (fun d ↦ {r : ℝ | ∃ c₁ ∈ polytopeC d, ∃ c₂ ∈ polytopeC d, r = polytopeNormDist d c₁ c₂})
      (Set.Icc 0 (1 / 2)) :=
  isLimitSet_dist_polytopeC_of (fun _ _ _ h ↦ h) fun d _ x _ _ hx ↦
    ⟨pointC d 0, pointC_mem d 0, pointC d ⟨x, hx⟩, pointC_mem d ⟨x, hx⟩, rfl⟩

/-- **Theorem 3, part 2** (distinct pairs): as $d \to \infty$, the limit set of the normalized
distances between distinct vertices of $\mathscr{C}$ is $[0, 1/2]$. -/
theorem isLimitSet_dist_polytopeC :
    IsLimitSet Filter.atTop
      (fun d ↦ {r : ℝ | ∃ c₁ ∈ polytopeC d, ∃ c₂ ∈ polytopeC d,
        c₁ ≠ c₂ ∧ r = polytopeNormDist d c₁ c₂})
      (Set.Icc 0 (1 / 2)) :=
  isLimitSet_dist_polytopeC_of (fun _ _ _ ⟨c₁, hc₁, c₂, hc₂, _, hr⟩ ↦ ⟨c₁, hc₁, c₂, hc₂, hr⟩)
    fun d _ x hx1 _ hx ↦ ⟨pointC d 0, pointC_mem d 0, pointC d ⟨x, hx⟩, pointC_mem d ⟨x, hx⟩,
      fun heq ↦ by have hv := congr_arg Fin.val (pointC_injective d heq)
                   dsimp only [Fin.val_zero] at hv; omega, rfl⟩

/-! ### Part 3: Origin Norms, Isosceles-Triangle Sine Identity & $\sigma(\mathscr{C})$ -/

private theorem sum_range_id_real (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
private theorem sum_range_sq_real (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Exact squared Euclidean norm of every $\mathfrak{c}_k \in \mathscr{C}$ (`eqDistancesCGZ`). -/
theorem norm_sq_toEuclidean_pointC (d : ℕ) (k : Fin (d + 1)) :
    ‖toEuclidean (pointC d k)‖ ^ 2 = (d : ℝ) * (d + 1 : ℝ) * (2 * d + 1 : ℝ) / 6 := by
  rw [norm_sq_toEuclidean, Fintype.sum_equiv (finAddEquiv k) _
      (fun i : Fin (d + 1) ↦ (i.val : ℝ) ^ 2)
      (fun j ↦ by rw [pointC_def]; simp only [finAddEquiv, Equiv.coe_fn_mk, Int.cast_natCast]),
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ) ^ 2), sum_range_sq_real]; push_cast; ring

/-- Exact squared distance from $\mathbf{0}$ to every $\mathfrak{c}_k \in \mathscr{C}$. -/
theorem eucDist_sq_zero_pointC (d : ℕ) (k : Fin (d + 1)) :
    eucDist 0 (pointC d k) ^ 2 = (d : ℝ) * (d + 1 : ℝ) * (2 * d + 1 : ℝ) / 6 := by
  rw [eucDist_zero_left, norm_sq_toEuclidean_pointC]

/-- Exact squared Euclidean norm of every $\mathfrak{g}_k \in \mathscr{G}$ for prime $p$. -/
theorem norm_sq_toEuclidean_pointG {p : ℕ} (hp : p.Prime) (k : Fin p) :
    ‖toEuclidean (pointG p k)‖ ^ 2 =
      ((p - 1 : ℕ) : ℝ) * (p : ℝ) * (2 * ((p - 1 : ℕ) : ℝ) + 1) / 6 := by
  have : Fact p.Prime := ⟨hp⟩; rw [norm_sq_toEuclidean]
  let f : Fin p → Fin p := fun j ↦ ⟨modInvRep p (k.val + j.val), modInvRep_lt _⟩
  have hfinj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hv := Fin.mk.inj h; rw [modInvRep_def, modInvRep_def] at hv
    have hz := congr_arg Inv.inv (show (((k.val + j₁.val : ℕ) : ZMod p)⁻¹) =
      (((k.val + j₂.val : ℕ) : ZMod p)⁻¹) by
        simpa [ZMod.natCast_zmod_val] using congr_arg (Nat.cast (R := ZMod p)) hv)
    simp only [inv_inv] at hz
    exact Fin.ext (eq_of_zmod j₁.isLt j₂.isLt (by push_cast at hz; linear_combination hz))
  rw [Fintype.sum_bijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩) _
      (fun i : Fin p ↦ (i.val : ℝ) ^ 2)
      (fun j ↦ by rw [pointG_def]; simp only [f, Int.cast_natCast]),
    Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ) ^ 2), sum_range_sq_real,
    Nat.cast_sub hp.one_le, Nat.cast_one]; ring

/-- Exact squared distance from $\mathbf{0}$ to every $\mathfrak{g}_k \in \mathscr{G}$
($p$ prime). -/
theorem eucDist_sq_zero_pointG {p : ℕ} (hp : p.Prime) (k : Fin p) :
    eucDist 0 (pointG p k) ^ 2 =
      ((p - 1 : ℕ) : ℝ) * (p : ℝ) * (2 * ((p - 1 : ℕ) : ℝ) + 1) / 6 := by
  rw [eucDist_zero_left, norm_sq_toEuclidean_pointG hp]

/-- Normalized origin distance bound for $\mathscr{C}$ (`eqDistancesCGZ`):
$|\mathfrak{d}_d(\mathbf{0}, \mathfrak{c}_k) - 1/\sqrt{3}| \le 3 / d$ for all $d \ge 2$. -/
theorem abs_polytopeNormDist_zero_pointC_sub_inv_sqrt_three_le {d : ℕ} (hd : 2 ≤ d)
    (k : Fin (d + 1)) :
    |polytopeNormDist d 0 (pointC d k) - 1 / Real.sqrt 3| ≤ 3 / (d : ℝ) := by
  set x := polytopeNormDist d 0 (pointC d k); have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hx_nn : 0 ≤ x := polytopeNormDist_nonneg d 0 (pointC d k)
  have hx_sq : x ^ 2 = 1 / 3 + (3 * (d : ℝ) + 1) / (6 * (d : ℝ) ^ 2) := by
    dsimp only [x]; rw [polytopeNormDist_def, div_pow, eucDist_sq_zero_pointC, mul_pow,
      Real.sq_sqrt (by linarith : (0 : ℝ) ≤ d)]; field_simp; ring
  have hsq3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hdiff_nn : (0 : ℝ) ≤ (3 * (d : ℝ) + 1) / (6 * (d : ℝ) ^ 2) := by positivity
  have hx_ge : 1 / Real.sqrt 3 ≤ x := by nlinarith [div_nonneg zero_le_one hsq3.le]
  have hsum_ge : 1 ≤ x + 1 / Real.sqrt 3 := by
    have : 1 ≤ 2 / Real.sqrt 3 :=
      (one_le_div hsq3).mpr (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
    linarith [show 1 / Real.sqrt 3 + 1 / Real.sqrt 3 = 2 / Real.sqrt 3 by ring]
  rw [abs_of_nonneg (sub_nonneg.mpr hx_ge)]
  calc x - 1 / Real.sqrt 3 ≤ (3 * (d : ℝ) + 1) / (6 * (d : ℝ) ^ 2) := by nlinarith
    _ ≤ 3 / (d : ℝ) := by field_simp; nlinarith

private theorem cos_angle_toEuclidean_of_norm_eq {d : ℕ} {v w : Fin d → ℤ}
    (hnorm : ‖toEuclidean v‖ = ‖toEuclidean w‖) (hv : v ≠ 0) :
    Real.cos (InnerProductGeometry.angle (toEuclidean v) (toEuclidean w)) =
      1 - eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 / 2 := by
  have hne : ‖toEuclidean v‖ ≠ 0 := norm_ne_zero_iff.mpr (mt toEuclidean_eq_zero_iff.mp hv)
  rw [InnerProductGeometry.cos_angle, ← hnorm,
    show eucDist v w ^ 2 = 2 * ‖toEuclidean v‖ ^ 2 - 2 * ⟪toEuclidean v, toEuclidean w⟫ by
      rw [eucDist_def, dist_eq_norm, norm_sub_sq_real, ← hnorm]; ring]
  field_simp [hne]; ring

/-- Isosceles-triangle angle identity for nonzero points equidistant from $\mathbf{0}$. -/
theorem angle_toEuclidean_eq_of_norm_eq {d : ℕ} {v w : Fin d → ℤ}
    (hnorm : ‖toEuclidean v‖ = ‖toEuclidean w‖) (hv : v ≠ 0) :
    InnerProductGeometry.angle (toEuclidean v) (toEuclidean w) =
      Real.arccos (1 - eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 / 2) := by
  rw [← cos_angle_toEuclidean_of_norm_eq hnorm hv,
    Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)]

/-- Isosceles-triangle sine identity: with $t = \mathfrak{d}(\mathbf{v}, \mathbf{w})^2 /
\|\mathbf{v}\|^2$, $\sin \angle(\mathbf{v}, \mathbf{w}) = \sqrt{t (1 - t / 4)}$. -/
theorem raySin_eq_of_norm_eq {d : ℕ} {v w : Fin d → ℤ}
    (hnorm : ‖toEuclidean v‖ = ‖toEuclidean w‖) (hv : v ≠ 0) :
    raySin v w =
      Real.sqrt (eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 *
        (1 - eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 / 4)) := by
  have hsc := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle (toEuclidean v) (toEuclidean w))
  rw [cos_angle_toEuclidean_of_norm_eq hnorm hv] at hsc
  rw [← Real.sqrt_sq (raySin_nonneg v w), raySin_def]; congr 1
  linarith [show 1 - (1 - eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 / 2) ^ 2 =
    eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 * (1 - eucDist v w ^ 2 / ‖toEuclidean v‖ ^ 2 / 4) by ring]

private theorem raySin_pointC_eq {d : ℕ} (hd : 1 ≤ d) (k l : Fin (d + 1)) :
    raySin (pointC d k) (pointC d l) =
      let h := (l.val + (d + 1) - k.val) % (d + 1)
      let t := 6 / ((d : ℝ) * (2 * (d : ℝ) + 1)) * (h : ℝ) * ((d + 1 : ℝ) - (h : ℝ))
      Real.sqrt (t * (1 - t / 4)) := by
  have hnorm : ‖toEuclidean (pointC d k)‖ = ‖toEuclidean (pointC d l)‖ := by
    have : ‖toEuclidean (pointC d k)‖ ^ 2 = ‖toEuclidean (pointC d l)‖ ^ 2 := by
      rw [norm_sq_toEuclidean_pointC, norm_sq_toEuclidean_pointC]
    nlinarith [norm_nonneg (toEuclidean (pointC d k)), norm_nonneg (toEuclidean (pointC d l))]
  rw [raySin_eq_of_norm_eq hnorm (ne_of_isVisible (isVisible_zero_pointC hd k)).symm,
    eucDist_sq_pointC, norm_sq_toEuclidean_pointC]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set h := (((l.val + (d + 1) - k.val) % (d + 1) : ℕ) : ℝ)
  have ht : (d + 1 : ℝ) * h * ((d + 1 : ℝ) - h) / ((d : ℝ) * (d + 1 : ℝ) * (2 * (d : ℝ) + 1) / 6) =
      6 / ((d : ℝ) * (2 * (d : ℝ) + 1)) * h * ((d + 1 : ℝ) - h) := by field_simp
  dsimp only; rw [ht]

/-- **Theorem 3, part 5**: as $d \to \infty$, the limit set of the visual spectrum
$\sigma(\mathscr{C})$ is the interval $[0, \sqrt{39}/8]$. -/
theorem isLimitSet_visualSpectrumSelf_polytopeC :
    IsLimitSet Filter.atTop
      (fun d ↦ visualSpectrumSelf (polytopeC d : Set (Fin (d + 1) → ℤ)))
      (Set.Icc 0 (Real.sqrt 39 / 8)) := by
  let φ : ℝ → ℝ := fun s ↦ Real.sqrt (s * (1 - s / 4))
  rw [show Real.sqrt 39 / 8 = φ (3 / 4) by
    dsimp only [φ]; rw [show (3 / 4 : ℝ) * (1 - (3 / 4 : ℝ) / 4) = 39 / 64 by norm_num,
      Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine isLimitSet_Icc_of_quad (φ := φ) (c := fun d ↦ 6 / ((d : ℝ) * (2 * (d : ℝ) + 1)))
    (L := 3 / 4) (C := 3) (D₀ := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp [φ]) (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun {a b} ha hb hab ↦ Real.sqrt_le_sqrt (by
      have : b * (1 - b / 4) - a * (1 - a / 4) = (b - a) * (1 - (a + b) / 4) := by ring
      nlinarith [ha.1, hb.2]))
    (fun {a b} ha hb ↦ (abs_sqrt_sub_sqrt_le (mul_nonneg ha.1 (by linarith [ha.2]))
        (mul_nonneg hb.1 (by linarith [hb.2]))).trans (Real.sqrt_le_sqrt (by
      rw [show a * (1 - a / 4) - b * (1 - b / 4) = (a - b) * (1 - (a + b) / 4) by ring,
        abs_mul, abs_of_nonneg (a := 1 - (a + b) / 4) (by linarith [ha.2, hb.2])]
      nlinarith [abs_nonneg (a - b), ha.1, hb.1])))
    (fun d hd ↦ ?_) (fun d hd s hs ↦ ?_) (fun d hd x hx ↦ ?_)
  · have hd12 : (12 : ℝ) ≤ d := by exact_mod_cast hd
    refine ⟨by positivity, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith
  · rw [visualSpectrumSelf_def, visualSpectrum_def] at hs
    rcases hs with ⟨m₁, hm₁, m₂, hm₂, _, rfl⟩
    rw [Finset.mem_coe, polytopeC_def, Finset.mem_image] at hm₁ hm₂
    rcases hm₁ with ⟨k, -, rfl⟩; rcases hm₂ with ⟨l, -, rfl⟩
    exact ⟨_, (Nat.mod_lt _ (Nat.succ_pos d)).le, raySin_pointC_eq (by omega) k l⟩
  · have hx' := Finset.mem_Icc.mp hx; have hx_lt : x < d + 1 := by omega
    rw [visualSpectrumSelf_def, visualSpectrum_def]
    refine ⟨pointC d 0, Finset.mem_coe.mpr (pointC_mem d 0), pointC d ⟨x, hx_lt⟩,
      Finset.mem_coe.mpr (pointC_mem d ⟨x, hx_lt⟩), fun heq ↦ ?_, ?_⟩
    · have hv := congr_arg Fin.val (pointC_injective d heq); dsimp only [Fin.val_zero] at hv; omega
    · simpa [φ, Fin.val_zero, Nat.mod_eq_of_lt hx_lt] using
        (raySin_pointC_eq (by omega) 0 ⟨x, hx_lt⟩).symm

/-! ### Part 4: Exact Sum $T_1$ for `SubsectionAverageCG` (Section 2.4) -/

/-- **Equation `eqAverageT1`** (Section 2.4): exact sum of squared Euclidean distances over all
ordered pairs of vertices in $\mathscr{C}$:
$\sum_{\mathfrak{c}_1, \mathfrak{c}_2 \in \mathscr{C}} \mathfrak{d}(\mathfrak{c}_1,
\mathfrak{c}_2)^2 = ((d + 1)^5 - (d + 1)^3) / 6$. -/
theorem sum_eucDist_sq_polytopeC (d : ℕ) :
    ∑ c₁ ∈ polytopeC d, ∑ c₂ ∈ polytopeC d, eucDist c₁ c₂ ^ 2 =
      ((d + 1 : ℝ) ^ 5 - (d + 1 : ℝ) ^ 3) / 6 := by
  have hinj := pointC_injective d
  rw [polytopeC_def, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  simp_rw [Finset.sum_image (fun a _ b _ h ↦ hinj h), eucDist_sq_pointC]
  have hinner : ∀ k : Fin (d + 1),
      ∑ l : Fin (d + 1),
        (d + 1 : ℝ) * (((l.val + (d + 1) - k.val) % (d + 1) : ℕ) : ℝ) *
          ((d + 1 : ℝ) - (((l.val + (d + 1) - k.val) % (d + 1) : ℕ) : ℝ)) =
      ∑ h ∈ Finset.range (d + 1), (d + 1 : ℝ) * (h : ℝ) * ((d + 1 : ℝ) - (h : ℝ)) := fun k ↦ by
    rw [Fintype.sum_equiv (finAddEquiv k).symm _
        (fun h : Fin (d + 1) ↦ (d + 1 : ℝ) * (h.val : ℝ) * ((d + 1 : ℝ) - (h.val : ℝ)))
        (fun l ↦ by simp only [finAddEquiv, Equiv.coe_fn_symm_mk]),
      Fin.sum_univ_eq_sum_range (fun h : ℕ ↦ (d + 1 : ℝ) * (h : ℝ) * ((d + 1 : ℝ) - (h : ℝ)))]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show ∑ h ∈ Finset.range (d + 1), (d + 1 : ℝ) * (h : ℝ) * ((d + 1 : ℝ) - (h : ℝ)) =
        (d + 1 : ℝ) ^ 2 * (∑ h ∈ Finset.range (d + 1), (h : ℝ)) -
          (d + 1 : ℝ) * (∑ h ∈ Finset.range (d + 1), (h : ℝ) ^ 2) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by ring,
    sum_range_id_real, sum_range_sq_real]; push_cast; ring

end Papers.arxiv_2204_03147

end
