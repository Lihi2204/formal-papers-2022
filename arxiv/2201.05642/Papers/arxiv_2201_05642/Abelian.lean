module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariagrazia Bianchi, Rachel D. Camina,
   and Mark L. Lewis, "Conjugacy classes of maximal cyclic subgroups and nilpotence class of
   p-groups", arXiv:2201.05642 (v1), https://arxiv.org/abs/2201.05642. Original paper copyright
   (c) 2022 Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2201_05642.Defs

import PaperLib.GroupTheory.FiniteAbelian.CyclicCochainCard
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Maximal Cyclic Subgroups of Finite Abelian $p$-Groups

Section 2 of Mariagrazia Bianchi, Rachel D. Camina, and Mark L. Lewis, *Conjugacy classes of
maximal cyclic subgroups and nilpotence class of $p$-groups* (`arXiv:2201.05642v1`), formalized in
standard Lean axioms:

1. **$p$-th power set and maximal cyclic generator criterion**:
   For a group $G$ and $p \in \mathbb{N}$, `powSet G p` is the set
   $G^{\{p\}} = \{g^p \mid g \in G\}$. In any finite nontrivial $p$-group $G$, the cyclic subgroup
   $\langle g \rangle$ is maximal among cyclic subgroups of $G$ if and only if
   $g \notin G^{\{p\}}$ (`isMaximalCyclic_zpowers_iff`).
2. **Exact count on two-factor abelian $p$-groups and lower bound on $g_p(a, b)$**:
   For a prime $p$ and integers $a \ge b \ge 1$, the direct product $C_{p^a} \times C_{p^b}$ has
   $\eta(C_{p^a} \times C_{p^b}) = p^{b - 1}((a - b)(p - 1) + p + 1) \ge a + b$
   (`maxCyclicConjCount_zmod_pow_prod`, `maxCyclicConjCount_of_mulEquiv_zmod_pow_prod`).
   Encapsulating this formula symmetrically via `twoCyclicMaxCyclicCount`, every pair of positive
   integers $a, b \ge 1$ satisfies
   $g_p(a, b) \ge (p - 1)(a + b - 2) + p + 1 \ge a + b + 1$ (`le_twoCyclicMaxCyclicCount`).
3. **Direct product with a cyclic $p$-group and general abelian $p$-group lower bounds**:
   For any finite nontrivial abelian $p$-group $H$ and $a \ge 1$,
   $\eta(H \times C_{p^a}) \ge (a + 1)\eta(H) + 1$ (`le_maxCyclicConjCount_prod_zmod_pow`).
   Combining the structure theorem of finite abelian groups with induction on the invariant-factor
   rank yields $\eta(G) \ge (p - 1)(n - 2) + p + 1 \ge n + 1$ for every noncyclic abelian group $G$
   of order $p^n$ (`le_maxCyclicConjCount_of_commGroup`), improving to
   $\eta(G) \ge \frac{p + 1}{2}\,n$ when $p$ is odd
   (`odd_prime_mul_le_maxCyclicConjCount_of_commGroup`,
   `odd_prime_div_two_mul_le_maxCyclicConjCount_of_commGroup`).

## Main declarations

- **$p$-th power set & generator criterion**: `powSet`, `powSet_def`, `mem_powSet_iff`,
  `prod_mk_mem_powSet_iff`, `isMaximalCyclic_zpowers_iff`.
- **Two-cyclic $p$-group count & $g_p(a, b)$ bounds**: `maxCyclicConjCount_zmod_pow_prod`,
  `maxCyclicConjCount_of_mulEquiv_zmod_pow_prod`, `twoCyclicMaxCyclicCount`,
  `twoCyclicMaxCyclicCount_def`, `twoCyclicMaxCyclicCount_comm`,
  `twoCyclicMaxCyclicCount_self`, `twoCyclicMaxCyclicCount_of_ge`,
  `maxCyclicConjCount_zmod_pow_prod_eq_twoCyclicMaxCyclicCount`,
  `le_twoCyclicMaxCyclicCount`.
- **Cyclic factor step & abelian $p$-group bounds**: `le_maxCyclicConjCount_prod_zmod_pow`,
  `le_maxCyclicConjCount_of_mulEquiv_prod_zmod_pow`,
  `two_le_of_not_isCyclic_of_natCard_eq_pow`, `le_maxCyclicConjCount_of_commGroup`,
  `odd_prime_mul_le_maxCyclicConjCount_of_commGroup`,
  `odd_prime_div_two_mul_le_maxCyclicConjCount_of_commGroup`.

## Source correspondence

- `main.tex` (`arXiv:2201.05642v1`, Section 2, lines 48–202):
  - Line 54 ($G^{\{p\}}$ and maximal cyclic subgroup criterion): `powSet`,
    `isMaximalCyclic_zpowers_iff`.
  - `\label{two}` (lines 57–104): `maxCyclicConjCount_zmod_pow_prod`,
    `maxCyclicConjCount_of_mulEquiv_zmod_pow_prod`.
  - Line 107 and `\label{compute g_p}` (lines 107–123): `twoCyclicMaxCyclicCount`,
    `maxCyclicConjCount_zmod_pow_prod_eq_twoCyclicMaxCyclicCount`,
    `le_twoCyclicMaxCyclicCount`.
  - `\label{direct}` (lines 127–137): `le_maxCyclicConjCount_prod_zmod_pow`,
    `le_maxCyclicConjCount_of_mulEquiv_prod_zmod_pow`.
  - `\label{one}` (lines 141–186): `two_le_of_not_isCyclic_of_natCard_eq_pow`,
    `le_maxCyclicConjCount_of_commGroup`.
  - Corollary at lines 190–201: `odd_prime_mul_le_maxCyclicConjCount_of_commGroup`,
    `odd_prime_div_two_mul_le_maxCyclicConjCount_of_commGroup`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2201_05642

/-! ### 1. The $p$-th power set $G^{\{p\}}$ and maximal cyclic generator criterion -/

/-- The set $G^{\{p\}} = \{g^p \mid g \in G\}$ of $p$-th powers of elements of a group `G`. -/
def powSet (G : Type*) [Group G] (p : ℕ) : Set G :=
  Set.range fun g : G ↦ g ^ p

/-- Definitional expansion of `powSet`. -/
theorem powSet_def (G : Type*) [Group G] (p : ℕ) :
    powSet G p = Set.range fun g : G ↦ g ^ p := by
  rfl

/-- An element `x : G` belongs to `powSet G p` if and only if `x = g ^ p` for some `g : G`. -/
@[simp, grind =]
theorem mem_powSet_iff {G : Type*} [Group G] {p : ℕ} {x : G} :
    x ∈ powSet G p ↔ ∃ g : G, g ^ p = x := by
  exact Set.mem_range

/-- In a direct product `G × H`, a pair `(x, y)` is a $p$-th power if and only if both coordinates
are $p$-th powers. -/
@[grind =]
theorem prod_mk_mem_powSet_iff {G H : Type*} [Group G] [Group H] {p : ℕ} {x : G} {y : H} :
    (x, y) ∈ powSet (G × H) p ↔ x ∈ powSet G p ∧ y ∈ powSet H p := by
  simp only [mem_powSet_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨⟨z.1, congrArg Prod.fst hz⟩, ⟨z.2, congrArg Prod.snd hz⟩⟩,
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), Prod.ext ha hb⟩⟩

/-- In a finite nontrivial $p$-group `G` with `p` prime, the cyclic subgroup generated by `g : G`
is a maximal cyclic subgroup of `G` if and only if `g` is not a $p$-th power in `G`. -/
theorem isMaximalCyclic_zpowers_iff {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (g : G) :
    IsMaximalCyclic (Subgroup.zpowers g) ↔ g ∉ powSet G p := by
  refine ⟨fun hmax hg ↦ ?_, fun hg ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := mem_powSet_iff.mp hg
    have hle : Subgroup.zpowers (h ^ p) ≤ Subgroup.zpowers h :=
      Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers h p)
    have heq : Subgroup.zpowers (h ^ p) = Subgroup.zpowers h :=
      hmax.eq_of_le (Subgroup.isCyclic_zpowers h) hle
    have hord_eq : orderOf (h ^ p) = orderOf h := by
      rw [← Nat.card_zpowers, heq, Nat.card_zpowers]
    obtain ⟨k₀, hk₀⟩ := hG.exists_orderOf_dvd_pow h
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hk₀
    rcases k with _ | k
    · have hh1 : h = 1 := orderOf_eq_one_iff.mp (by simpa using hk)
      obtain ⟨x, hx⟩ := exists_ne (1 : G)
      have hbot_max : IsMaximalCyclic (⊥ : Subgroup G) := by
        simpa [hh1] using hmax
      have hbot_eq : (⊥ : Subgroup G) = Subgroup.zpowers x :=
        hbot_max.eq_of_le (Subgroup.isCyclic_zpowers x) bot_le
      have hx_mem : x ∈ (⊥ : Subgroup G) := hbot_eq ▸ Subgroup.mem_zpowers x
      exact hx (Subgroup.mem_bot.mp hx_mem)
    · have hp_dvd : p ∣ orderOf h := by
        rw [hk, pow_succ]
        exact dvd_mul_left p (p ^ k)
      rw [orderOf_pow_of_dvd hp.ne_zero hp_dvd, hk, pow_succ,
        Nat.mul_div_cancel _ hp.pos] at hord_eq
      have hpos : 0 < p ^ k := pow_pos hp.pos k
      have hlt : p ^ k < p ^ k * p := lt_mul_of_one_lt_right hpos hp.one_lt
      omega
  · rw [isMaximalCyclic_iff]
    refine ⟨Subgroup.isCyclic_zpowers g, fun K hK hle ↦ ?_⟩
    obtain ⟨h, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hK
    have hg_mem : g ∈ Submonoid.powers h :=
      mem_powers_iff_mem_zpowers.mpr (hle (Subgroup.mem_zpowers g))
    obtain ⟨m, rfl⟩ := (Submonoid.mem_powers_iff g h).mp hg_mem
    have hnot_dvd : ¬ p ∣ m := by
      rintro ⟨q, rfl⟩
      exact hg (mem_powSet_iff.mpr ⟨h ^ q, by rw [← pow_mul, mul_comm]⟩)
    obtain ⟨k₀, hk₀⟩ := hG.exists_orderOf_dvd_pow h
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hk₀
    have hcop_pm : p.Coprime m := hp.coprime_iff_not_dvd.mpr hnot_dvd
    have hcop : (orderOf h).Coprime m := by
      rw [hk]
      exact hcop_pm.pow_left k
    have hcard_ge : Nat.card (Subgroup.zpowers h) ≤ Nat.card (Subgroup.zpowers (h ^ m)) := by
      rw [Nat.card_zpowers, Nat.card_zpowers, hcop.orderOf_pow]
    exact Subgroup.eq_of_le_of_card_ge hle hcard_ge

/-! ### 2. Exact maximal cyclic count on $C_{p^a} \times C_{p^b}$ and $g_p(a, b)$ bounds -/

section ArithmeticBounds

private lemma pow_succ_sub_pow {p m : ℕ} (hp : 1 ≤ p) :
    p ^ (m + 1) - p ^ m = p ^ m * (p - 1) := by
  calc
    p ^ (m + 1) - p ^ m = p ^ m * (p - 1 + 1) - p ^ m := by
      rw [pow_succ, Nat.sub_add_cancel hp]
    _ = p ^ m * (p - 1) + p ^ m - p ^ m := by rw [mul_add, mul_one]
    _ = p ^ m * (p - 1) := Nat.add_sub_cancel _ _

private lemma pow_add_two_sub_pow {p m : ℕ} (hp : 1 ≤ p) :
    p ^ (m + 2) - p ^ m = p ^ m * ((p - 1) * (p + 1)) := by
  have hdiff : (p - 1) * (p + 1) + 1 = p ^ 2 := by
    zify [hp]
    ring
  calc
    p ^ (m + 2) - p ^ m = p ^ m * p ^ 2 - p ^ m := by rw [pow_add]
    _ = p ^ m * ((p - 1) * (p + 1) + 1) - p ^ m := by rw [← hdiff]
    _ = p ^ m * ((p - 1) * (p + 1)) + p ^ m - p ^ m := by rw [mul_add, mul_one]
    _ = p ^ m * ((p - 1) * (p + 1)) := Nat.add_sub_cancel _ _

private lemma le_twoCyclic_formula {p a b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hba : b ≤ a) :
    (p - 1) * (a + b - 2) + p + 1 ≤ p ^ (b - 1) * ((a - b) * (p - 1) + p + 1) ∧
      a + b + 1 ≤ (p - 1) * (a + b - 2) + p + 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hright : a + b + 1 ≤ (p - 1) * (a + b - 2) + p + 1 := by
    have hmul : 1 * (a + b - 2) ≤ (p - 1) * (a + b - 2) :=
      Nat.mul_le_mul_right (a + b - 2) (by omega)
    omega
  refine ⟨?_, hright⟩
  set d := a - b
  have ha_eq : a = d + b := (Nat.sub_add_cancel hba).symm
  set X := d * (p - 1) + p + 1
  have hX3 : 3 ≤ X := by omega
  have hmain : ∀ k : ℕ, (p - 1) * (d + 2 * k) + p + 1 ≤ p ^ k * X := by
    intro k
    induction k with
    | zero =>
      have h0 : (p - 1) * d + p + 1 = d * (p - 1) + p + 1 := by ring
      simpa [X] using h0.le
    | succ k ih =>
      have hpow_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have h2_le_powX : 2 ≤ p ^ k * X := by
        calc
          2 ≤ 1 * 3 := by omega
          _ ≤ p ^ k * X := Nat.mul_le_mul hpow_pos hX3
      have hinc : 2 * (p - 1) ≤ p ^ k * X * (p - 1) :=
        Nat.mul_le_mul_right (p - 1) h2_le_powX
      have hlhs : (p - 1) * (d + 2 * (k + 1)) + p + 1 =
          ((p - 1) * (d + 2 * k) + p + 1) + 2 * (p - 1) := by ring
      have hrhs : p ^ (k + 1) * X = p ^ k * X + p ^ k * X * (p - 1) := by
        have hp1 : 1 + (p - 1) = p := by omega
        calc
          p ^ (k + 1) * X = p ^ k * p * X := by rw [pow_succ]
          _ = p ^ k * X * (1 + (p - 1)) := by rw [hp1]; ring
          _ = p ^ k * X + p ^ k * X * (p - 1) := by ring
      rw [hlhs, hrhs]
      exact Nat.add_le_add ih hinc
  have hab_sub : a + b - 2 = d + 2 * (b - 1) := by omega
  rw [hab_sub]
  exact hmain (b - 1)

end ArithmeticBounds

section TwoCyclicCount

private lemma mem_powSet_multiplicative_zmod_pow_iff {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (x : Multiplicative (ZMod (p ^ r))) :
    x ∈ powSet (Multiplicative (ZMod (p ^ r))) p ↔ x ^ (p ^ (r - 1)) = 1 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    rw [← pow_mul, mul_comm, ← pow_succ, Nat.sub_add_cancel hr]
    exact Multiplicative.toAdd.injective (by change (p ^ r) • Multiplicative.toAdd y = 0; simp)
  · let z : ZMod (p ^ r) := Multiplicative.toAdd x
    have hz : (p ^ (r - 1)) • z = 0 := by simpa using congrArg Multiplicative.toAdd hx
    let u : ℕ := z.val
    have hval : (((p ^ (r - 1) * u : ℕ) : ZMod (p ^ r))) = 0 := by
      rw [Nat.cast_mul, ← nsmul_eq_mul]; dsimp [u]; rw [ZMod.natCast_zmod_val, hz]
    have hdvd : p ^ r ∣ p ^ (r - 1) * u := (ZMod.natCast_eq_zero_iff _ _).mp hval
    have hp_dvd : p ∣ u := by
      rw [show p ^ r = p ^ (r - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hr]] at hdvd
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (r - 1))).mp hdvd
    obtain ⟨q, hq⟩ := hp_dvd
    refine ⟨Multiplicative.ofAdd (q : ZMod (p ^ r)), Multiplicative.toAdd.injective ?_⟩
    change p • (q : ZMod (p ^ r)) = z
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

private lemma natCard_pow_eq_one_multiplicative_zmod_pow {p r m : ℕ} (hp : p.Prime) :
    Nat.card {x : Multiplicative (ZMod (p ^ r)) // x ^ (p ^ m) = 1} = p ^ min m r := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  let N : ℕ := p ^ m
  let e : {x : Multiplicative (ZMod (p ^ r)) // x ^ N = 1} ≃
      AddSubgroup.torsionBy (ZMod (p ^ r)) (N : ℤ) :=
    { toFun := fun x ↦ ⟨Multiplicative.toAdd x.1, AddSubgroup.torsionBy.nsmul_iff.mpr
        (by change N • Multiplicative.toAdd x.1 = 0; exact congrArg Multiplicative.toAdd x.2)⟩
      invFun := fun z ↦ ⟨Multiplicative.ofAdd z.1,
        Multiplicative.toAdd.injective (AddSubgroup.torsionBy.nsmul_iff.mp z.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change Nat.card {x : Multiplicative (ZMod (p ^ r)) // x ^ N = 1} = p ^ min m r
  rw [Nat.card_congr e, ZMod.natCard_torsionBy]
  rcases le_total m r with hle | hle
  · rw [min_eq_left hle]; exact Nat.gcd_eq_left (Nat.pow_dvd_pow p hle)
  · rw [min_eq_right hle]; exact Nat.gcd_eq_right (Nat.pow_dvd_pow p hle)

private lemma ncard_pow_eq_one_and_not_mem_powSet_prod {p a b : ℕ} (hp : p.Prime)
    (hb : 1 ≤ b) (hba : b ≤ a) (m : ℕ) :
    ({g : Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b)) |
        g ^ (p ^ m) = 1 ∧ g ∉ powSet _ p}).ncard =
      p ^ (min m a + min m b) - p ^ (min m (a - 1) + min m (b - 1)) := by
  have ha : 1 ≤ a := hb.trans hba
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))
  let U : Set G := {g | g ^ (p ^ m) = 1}
  let V : Set G := {g | g ^ (p ^ m) = 1 ∧ g ∈ powSet G p}
  have hsub : V ⊆ U := fun _ hg ↦ hg.1
  have hsdiff : {g : G | g ^ (p ^ m) = 1 ∧ g ∉ powSet G p} = U \ V :=
    Set.ext fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, h3⟩ ↦ h2 h3⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 ⟨h1, h3⟩⟩⟩
  rw [hsdiff, Set.ncard_sdiff hsub]
  have hU_card : U.ncard = p ^ (min m a + min m b) := by
    rw [← Nat.card_coe_set_eq]
    let eU : U ≃ {x : Multiplicative (ZMod (p ^ a)) // x ^ (p ^ m) = 1} ×
        {y : Multiplicative (ZMod (p ^ b)) // y ^ (p ^ m) = 1} :=
      { toFun := fun g ↦ (⟨g.1.1, congrArg Prod.fst g.2⟩, ⟨g.1.2, congrArg Prod.snd g.2⟩)
        invFun := fun xy ↦ ⟨(xy.1.1, xy.2.1), Prod.ext xy.1.2 xy.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eU, Nat.card_prod, natCard_pow_eq_one_multiplicative_zmod_pow hp,
      natCard_pow_eq_one_multiplicative_zmod_pow hp, pow_add]
  have hpow_min_iff {r : ℕ} (x : Multiplicative (ZMod (p ^ r))) (n₁ n₂ : ℕ) :
      (x ^ (p ^ n₁) = 1 ∧ x ^ (p ^ n₂) = 1) ↔ x ^ (p ^ min n₁ n₂) = 1 := by
    rcases le_total n₁ n₂ with hle | hle
    · rw [min_eq_left hle]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [pow_add, pow_mul, h, one_pow]
    · rw [min_eq_right hle]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; rw [pow_add, pow_mul, h, one_pow]
  have hV_card : V.ncard = p ^ (min m (a - 1) + min m (b - 1)) := by
    rw [← Nat.card_coe_set_eq]
    have hV_mem (g : G) : g ∈ V ↔
        g.1 ^ (p ^ min m (a - 1)) = 1 ∧ g.2 ^ (p ^ min m (b - 1)) = 1 := by
      have hg_pow : g ^ (p ^ m) = 1 ↔ g.1 ^ (p ^ m) = 1 ∧ g.2 ^ (p ^ m) = 1 :=
        ⟨fun h ↦ ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
          fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2⟩
      change (g ^ (p ^ m) = 1 ∧ g ∈ powSet G p) ↔ _
      rw [hg_pow, ← Prod.eta g, prod_mk_mem_powSet_iff,
        mem_powSet_multiplicative_zmod_pow_iff hp ha,
        mem_powSet_multiplicative_zmod_pow_iff hp hb]
      exact and_and_and_comm.trans (and_congr (hpow_min_iff g.1 m (a - 1))
        (hpow_min_iff g.2 m (b - 1)))
    let eV : V ≃ {x : Multiplicative (ZMod (p ^ a)) // x ^ (p ^ min m (a - 1)) = 1} ×
        {y : Multiplicative (ZMod (p ^ b)) // y ^ (p ^ min m (b - 1)) = 1} :=
      { toFun := fun g ↦ (⟨g.1.1, ((hV_mem g.1).mp g.2).1⟩, ⟨g.1.2, ((hV_mem g.1).mp g.2).2⟩)
        invFun := fun xy ↦ ⟨(xy.1.1, xy.2.1), (hV_mem _).mpr ⟨xy.1.2, xy.2.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eV, Nat.card_prod,
      natCard_pow_eq_one_multiplicative_zmod_pow hp,
      natCard_pow_eq_one_multiplicative_zmod_pow hp,
      min_eq_left (min_le_right m (a - 1) |>.trans (Nat.sub_le a 1)),
      min_eq_left (min_le_right m (b - 1) |>.trans (Nat.sub_le b 1)), pow_add]
  rw [hU_card, hV_card]

private lemma ncard_maximalCyclic_card_eq_pow_mul_totient {G : Type*} [CommGroup G] [Finite G]
    [Nontrivial G] {p k : ℕ} (hp : p.Prime) (hG : IsPGroup p G) (hk : 1 ≤ k) :
    ({g : G | g ∉ powSet G p ∧ orderOf g = p ^ k}).ncard =
      Nat.card {M : MaximalCyclic G // Nat.card M.1 = p ^ k} *
        (p ^ (k - 1) * (p - 1)) := by
  classical
  rw [← Nat.card_coe_set_eq]
  let Mk := {M : MaximalCyclic G // Nat.card M.1 = p ^ k}
  let Sk := {g : G | g ∉ powSet G p ∧ orderOf g = p ^ k}
  have hzpow_eq_of_mem_order {M : Mk} {x : M.1.1} (hx : orderOf x = p ^ k) :
      Subgroup.zpowers (x : G) = M.1.1 := by
    have hle : Subgroup.zpowers (x : G) ≤ M.1.1 := Subgroup.zpowers_le.mpr x.2
    have hcard : Nat.card M.1.1 ≤ Nat.card (Subgroup.zpowers (x : G)) := by
      rw [M.2, Nat.card_zpowers, Subgroup.orderOf_coe, hx]
    exact Subgroup.eq_of_le_of_card_ge hle hcard
  let e : (Σ M : Mk, {x : M.1.1 // orderOf x = p ^ k}) ≃ Sk :=
    { toFun := fun ⟨M, x⟩ ↦ ⟨(x.1 : G), by
        have hz_eq : Subgroup.zpowers (x.1 : G) = M.1.1 := hzpow_eq_of_mem_order x.2
        have hmax : IsMaximalCyclic (Subgroup.zpowers (x.1 : G)) := by
          rw [hz_eq]
          exact M.1.2
        exact ⟨(isMaximalCyclic_zpowers_iff hp hG (x.1 : G)).mp hmax,
          (Subgroup.orderOf_coe x.1).trans x.2⟩⟩
      invFun := fun g ↦
        ⟨⟨⟨Subgroup.zpowers g.1, (isMaximalCyclic_zpowers_iff hp hG g.1).mpr g.2.1⟩,
            (Nat.card_zpowers g.1).trans g.2.2⟩,
          ⟨⟨g.1, Subgroup.mem_zpowers g.1⟩, (Subgroup.orderOf_coe _).symm.trans g.2.2⟩⟩
      left_inv := fun ⟨⟨⟨Msub, hMmax⟩, hMcard⟩, ⟨⟨xval, hxmem⟩, hxord⟩⟩ ↦ by
        have hz_eq : Subgroup.zpowers xval = Msub :=
          hzpow_eq_of_mem_order (M := ⟨⟨Msub, hMmax⟩, hMcard⟩) (x := ⟨xval, hxmem⟩) hxord
        dsimp only
        subst hz_eq
        rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← Nat.card_congr e]
  cases nonempty_fintype Mk
  rw [Nat.card_sigma]
  have hfiber (M : Mk) : Nat.card {x : M.1.1 // orderOf x = p ^ k} = p ^ (k - 1) * (p - 1) := by
    have _ : IsCyclic M.1.1 := M.1.2.isCyclic
    cases nonempty_fintype M.1.1
    have hfintype_card : Fintype.card M.1.1 = p ^ k := by
      rw [← Nat.card_eq_fintype_card, M.2]
    have htot : #{a : M.1.1 | orderOf a = p ^ k} = Nat.totient (p ^ k) :=
      IsCyclic.card_orderOf_eq_totient (by rw [hfintype_card])
    have hcard_sub : Nat.card {x : M.1.1 // orderOf x = p ^ k} =
        #{a : M.1.1 | orderOf a = p ^ k} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hcard_sub, htot, Nat.totient_prime_pow hp (by omega)]
  rw [Finset.sum_congr rfl fun M _ ↦ hfiber M, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.card_eq_fintype_card]

private lemma ncard_not_mem_powSet_and_orderOf_eq_pow_prod {p a b k : ℕ} (hp : p.Prime)
    (hb : 1 ≤ b) (hba : b ≤ a) (hk : 1 ≤ k) :
    ({g : Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b)) |
        g ∉ powSet _ p ∧ orderOf g = p ^ k}).ncard =
      (p ^ (min k a + min k b) - p ^ (min k (a - 1) + min k (b - 1))) -
        (p ^ (min (k - 1) a + min (k - 1) b) -
          p ^ (min (k - 1) (a - 1) + min (k - 1) (b - 1))) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))
  let Tk : Set G := {g | g ^ (p ^ k) = 1 ∧ g ∉ powSet G p}
  let Tprev : Set G := {g | g ^ (p ^ (k - 1)) = 1 ∧ g ∉ powSet G p}
  have hsub : Tprev ⊆ Tk := fun g hg ↦ by
    refine ⟨?_, hg.2⟩
    have hk_eq : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hk_eq, pow_mul, hg.1, one_pow]
  have hsdiff : {g : G | g ∉ powSet G p ∧ orderOf g = p ^ k} = Tk \ Tprev := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Tk, Tprev]
    refine ⟨fun ⟨hnot, hord⟩ ↦ ⟨⟨?_, hnot⟩, fun ⟨hprev, _⟩ ↦ ?_⟩,
      fun ⟨⟨hk1, hnot⟩, hnot_prev⟩ ↦ ⟨hnot, ?_⟩⟩
    · rw [← hord, pow_orderOf_eq_one]
    · have hdvd : p ^ k ∣ p ^ (k - 1) := hord ▸ orderOf_dvd_of_pow_eq_one hprev
      have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
      omega
    · have hprev_ne : g ^ (p ^ (k - 1)) ≠ 1 := fun h1 ↦ hnot_prev ⟨h1, hnot⟩
      obtain ⟨j, hj_le, hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hk1)
      rcases eq_or_lt_of_le hj_le with rfl | hj_lt
      · exact hj
      · exfalso
        apply hprev_ne
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ k - 1)
        rw [hd, pow_add, pow_mul, ← hj, pow_orderOf_eq_one, one_pow]
  rw [hsdiff, Set.ncard_sdiff hsub,
    ncard_pow_eq_one_and_not_mem_powSet_prod hp hb hba k,
    ncard_pow_eq_one_and_not_mem_powSet_prod hp hb hba (k - 1)]

private lemma natCard_maximalCyclic_card_eq_pow_prod_of_lt {p a b k : ℕ} (hp : p.Prime)
    (hb : 1 ≤ b) (hba_lt : b < a) (hk1 : 1 ≤ k) (hka : k ≤ a) :
    Nat.card {M : MaximalCyclic
        (Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))) //
      Nat.card M.1 = p ^ k} =
      if k < b then 0
      else if k = b then p ^ b
      else if k < a then p ^ (b - 1) * (p - 1)
      else p ^ b := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))
  have hcardG : Nat.card G = p ^ (a + b) := by simp [G, pow_add]
  have hP : IsPGroup p G := IsPGroup.of_card hcardG
  have hnt : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (hcardG ▸ one_lt_pow₀ hp.one_lt (by omega))
  have hMk_of_mul (c : ℕ)
      (hc : ({g : G | g ∉ powSet G p ∧ orderOf g = p ^ k}).ncard =
        c * (p ^ (k - 1) * (p - 1))) :
      Nat.card {M : MaximalCyclic G // Nat.card M.1 = p ^ k} = c :=
    Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (pow_pos hp.pos (k - 1)) (Nat.sub_pos_of_lt hp.one_lt))
      ((ncard_maximalCyclic_card_eq_pow_mul_totient hp hP hk1).symm.trans hc)
  have hp1 : 1 ≤ p := hp.one_lt.le
  split_ifs with hkb hk_eq_b hka_lt
  · refine hMk_of_mul 0 ?_
    rw [ncard_not_mem_powSet_and_orderOf_eq_pow_prod hp hb hba_lt.le hk1, zero_mul]
    simp [min_eq_left hka, min_eq_left hkb.le, min_eq_left (by omega : k ≤ a - 1),
      min_eq_left (by omega : k ≤ b - 1), min_eq_left (by omega : k - 1 ≤ a),
      min_eq_left (by omega : k - 1 ≤ b), min_eq_left (by omega : k - 1 ≤ a - 1),
      min_eq_left (by omega : k - 1 ≤ b - 1)]
  · subst hk_eq_b
    refine hMk_of_mul (p ^ k) ?_
    rw [ncard_not_mem_powSet_and_orderOf_eq_pow_prod hp hb hba_lt.le hk1]
    simp only [min_eq_left hka, min_self, min_eq_left (by omega : k ≤ a - 1),
      min_eq_right (Nat.sub_le k 1), min_eq_left (by omega : k - 1 ≤ a),
      min_eq_left (Nat.sub_le k 1), min_eq_left (by omega : k - 1 ≤ a - 1), tsub_self, tsub_zero]
    rw [show k + k = (k + (k - 1)) + 1 by omega, pow_succ_sub_pow hp1, pow_add]
    ring
  · have hbk : b < k := lt_of_le_of_ne (not_lt.mp hkb) (Ne.symm hk_eq_b)
    refine hMk_of_mul (p ^ (b - 1) * (p - 1)) ?_
    rw [ncard_not_mem_powSet_and_orderOf_eq_pow_prod hp hb hba_lt.le hk1,
      min_eq_left hka, min_eq_right hbk.le, min_eq_left (by omega : k ≤ a - 1),
      min_eq_right (by omega : b - 1 ≤ k), min_eq_left (by omega : k - 1 ≤ a),
      min_eq_right (by omega : b ≤ k - 1), min_eq_left (by omega : k - 1 ≤ a - 1),
      min_eq_right (by omega : b - 1 ≤ k - 1),
      show k + b = (k + (b - 1)) + 1 by omega, pow_succ_sub_pow hp1,
      show k - 1 + b = (k - 1 + (b - 1)) + 1 by omega, pow_succ_sub_pow hp1,
      show k + (b - 1) = (k - 1 + (b - 1)) + 1 by omega]
    set m := k - 1 + (b - 1)
    rw [← Nat.sub_mul, pow_succ_sub_pow hp1]
    dsimp [m]
    rw [pow_add]
    ring
  · have hk_eq_a : k = a := le_antisymm hka (not_lt.mp hka_lt)
    subst hk_eq_a
    refine hMk_of_mul (p ^ b) ?_
    rw [ncard_not_mem_powSet_and_orderOf_eq_pow_prod hp hb hba_lt.le hk1,
      min_self, min_eq_right hba_lt.le, min_eq_right (Nat.sub_le k 1),
      min_eq_right (by omega : b - 1 ≤ k), min_eq_left (Nat.sub_le k 1),
      min_eq_right (by omega : b ≤ k - 1), min_self, min_eq_right (by omega : b - 1 ≤ k - 1)]
    set m := k - 1 + (b - 1)
    rw [show k + b = m + 2 by omega, pow_add_two_sub_pow hp1,
      show k - 1 + b = m + 1 by omega, pow_succ_sub_pow hp1]
    have hb_eq : b = (b - 1) + 1 := (Nat.sub_add_cancel hb).symm
    calc
      p ^ m * ((p - 1) * (p + 1)) - p ^ m * (p - 1) =
          p ^ m * (p - 1) * p + p ^ m * (p - 1) - p ^ m * (p - 1) := by ring_nf
      _ = p ^ m * (p - 1) * p := Nat.add_sub_cancel _ _
      _ = p ^ ((b - 1) + 1) * (p ^ (k - 1) * (p - 1)) := by
          dsimp [m]; rw [pow_add, pow_succ]; ring
      _ = p ^ b * (p ^ (k - 1) * (p - 1)) := by rw [← hb_eq]

/-- For a prime `p` and integers `1 ≤ b ≤ a`, the number of conjugacy classes of maximal cyclic
subgroups of $C_{p^a} \times C_{p^b}$ equals $p^{b - 1}((a - b)(p - 1) + p + 1)$. -/
theorem maxCyclicConjCount_zmod_pow_prod {p a b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (hba : b ≤ a) :
    maxCyclicConjCount (Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))) =
      p ^ (b - 1) * ((a - b) * (p - 1) + p + 1) := by
  classical
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))
  have hcardG : Nat.card G = p ^ (a + b) := by simp [G, pow_add]
  have hP : IsPGroup p G := IsPGroup.of_card hcardG
  have hnt : Nontrivial G :=
    Finite.one_lt_card_iff_nontrivial.mp (hcardG ▸ one_lt_pow₀ hp.one_lt (by omega))
  rw [maxCyclicConjCount_eq_natCard_maximalCyclic]
  have hy_pow_a (y : Multiplicative (ZMod (p ^ b))) : y ^ (p ^ a) = 1 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hba
    have hyb : y ^ (p ^ b) = 1 :=
      Multiplicative.toAdd.injective (by change (p ^ b) • Multiplicative.toAdd y = 0; simp)
    rw [hd, pow_add, pow_mul, hyb, one_pow]
  have hM_exp (M : MaximalCyclic G) :
      ∃ k ∈ Finset.Icc 1 a, Nat.card M.1 = p ^ k := by
    obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq M.1).mp M.2.isCyclic
    have hg_max : IsMaximalCyclic (Subgroup.zpowers g) := by rw [hg]; exact M.2
    have hg_not_pow : g ∉ powSet G p := (isMaximalCyclic_zpowers_iff hp hP g).mp hg_max
    have hg_ne_one : g ≠ 1 := fun h1 ↦
      hg_not_pow (mem_powSet_iff.mpr ⟨1, by rw [one_pow, h1]⟩)
    have hg_exp : g ^ (p ^ a) = 1 :=
      Prod.ext (Multiplicative.toAdd.injective
        (by change (p ^ a) • Multiplicative.toAdd g.1 = 0; simp)) (hy_pow_a g.2)
    obtain ⟨k, hk_le, hk_ord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hg_exp)
    have hk_pos : 1 ≤ k := by
      rcases k with _ | k
      · exact False.elim (hg_ne_one (orderOf_eq_one_iff.mp (by simpa using hk_ord)))
      · omega
    exact ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, by rw [← hg, Nat.card_zpowers, hk_ord]⟩
  have hM_fac_mem (M : MaximalCyclic G) :
      (Nat.card M.1).factorization p ∈ Finset.Icc 1 a := by
    obtain ⟨k, hk_mem, hk_eq⟩ := hM_exp M
    rwa [hk_eq, hp.factorization_pow, Finsupp.single_eq_same]
  have hM_fac_pow (M : MaximalCyclic G) :
      Nat.card M.1 = p ^ ((Nat.card M.1).factorization p) := by
    obtain ⟨k, -, hk_eq⟩ := hM_exp M
    rw [hk_eq, hp.factorization_pow, Finsupp.single_eq_same]
  let ePart : MaximalCyclic G ≃
      Σ k : Finset.Icc 1 a, {M : MaximalCyclic G // Nat.card M.1 = p ^ (k : ℕ)} :=
    { toFun := fun M ↦ ⟨⟨(Nat.card M.1).factorization p, hM_fac_mem M⟩, ⟨M, hM_fac_pow M⟩⟩
      invFun := fun ⟨_, M⟩ ↦ M.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨k, hk⟩, ⟨M, hM⟩⟩ ↦ by
        have hk_eq : (Nat.card M.1).factorization p = k := by
          rw [hM, hp.factorization_pow, Finsupp.single_eq_same]
        dsimp only; subst hk_eq; rfl }
  rw [Nat.card_congr ePart, Nat.card_sigma, Finset.sum_coe_sort (Finset.Icc 1 a)
    (fun k ↦ Nat.card {M : MaximalCyclic G // Nat.card M.1 = p ^ k})]
  have hp1 : 1 ≤ p := hp.one_lt.le
  rcases eq_or_lt_of_le hba with rfl | hba_lt
  · have hMk_of_mul (k c : ℕ) (hk : 1 ≤ k)
        (hc : ({g : G | g ∉ powSet G p ∧ orderOf g = p ^ k}).ncard =
          c * (p ^ (k - 1) * (p - 1))) :
        Nat.card {M : MaximalCyclic G // Nat.card M.1 = p ^ k} = c :=
      Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (pow_pos hp.pos (k - 1)) (Nat.sub_pos_of_lt hp.one_lt))
        ((ncard_maximalCyclic_card_eq_pow_mul_totient hp hP hk).symm.trans hc)
    rw [Finset.sum_eq_single b]
    · have hMk_eq : Nat.card {M : MaximalCyclic G // Nat.card M.1 = p ^ b} =
          p ^ (b - 1) * (p + 1) := by
        refine hMk_of_mul b (p ^ (b - 1) * (p + 1)) hb ?_
        rw [ncard_not_mem_powSet_and_orderOf_eq_pow_prod hp hb le_rfl hb]
        simp only [min_self, min_eq_right (Nat.sub_le b 1), min_eq_left (Nat.sub_le b 1),
          tsub_self, tsub_zero]
        rw [show b + b = (b - 1 + (b - 1)) + 2 by omega, pow_add_two_sub_pow hp1, pow_add]
        ring
      rw [hMk_eq]
      simp
    · intro k hk hne
      rw [Finset.mem_Icc] at hk
      have hkb : k < b := lt_of_le_of_ne hk.2 hne
      refine hMk_of_mul k 0 hk.1 ?_
      rw [ncard_not_mem_powSet_and_orderOf_eq_pow_prod hp hb le_rfl hk.1, zero_mul]
      simp [min_eq_left hkb.le, min_eq_left (by omega : k ≤ b - 1),
        min_eq_left (by omega : k - 1 ≤ b), min_eq_left (by omega : k - 1 ≤ b - 1)]
    · intro hnot
      exact False.elim (hnot (Finset.mem_Icc.mpr ⟨hb, le_rfl⟩))
  · have hsum_congr :
        (∑ k ∈ Finset.Icc 1 a,
          Nat.card {M : MaximalCyclic G // Nat.card M.1 = p ^ k}) =
        ∑ k ∈ Finset.Icc 1 a,
          (if k < b then 0 else if k = b then p ^ b
           else if k < a then p ^ (b - 1) * (p - 1) else p ^ b) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      exact natCard_maximalCyclic_card_eq_pow_prod_of_lt hp hb hba_lt hk.1 hk.2
    rw [hsum_congr]
    have hsplit1 : Finset.Icc 1 a = Finset.Ico 1 b ∪ Finset.Icc b a := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.Ico 1 b) (Finset.Icc b a) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1; rw [Finset.mem_Icc] at hx2; omega
    rw [hsplit1, Finset.sum_union hdisj1]
    have hsum_lt : (∑ k ∈ Finset.Ico 1 b,
        (if k < b then 0 else if k = b then p ^ b
         else if k < a then p ^ (b - 1) * (p - 1) else p ^ b)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_Ico.mp hk).2]
    rw [hsum_lt, zero_add]
    have hsplit2 : Finset.Icc b a = insert b (insert a (Finset.Ico (b + 1) a)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hb_not_mem : b ∉ insert a (Finset.Ico (b + 1) a) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit2, Finset.sum_insert hb_not_mem, Finset.sum_insert (by simp)]
    simp only [lt_irrefl, not_lt.mpr hba_lt.le, hba_lt.ne', ↓reduceIte]
    have hsum_mid : (∑ k ∈ Finset.Ico (b + 1) a,
        (if k < b then 0 else if k = b then p ^ b
         else if k < a then p ^ (b - 1) * (p - 1) else p ^ b)) =
        (a - (b + 1)) * (p ^ (b - 1) * (p - 1)) := by
      have hcongr : ∀ k ∈ Finset.Ico (b + 1) a,
          (if k < b then 0 else if k = b then p ^ b
           else if k < a then p ^ (b - 1) * (p - 1) else p ^ b) = p ^ (b - 1) * (p - 1) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        simp [show ¬ k < b by omega, show k ≠ b by omega, hk.2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    rw [hsum_mid, show p ^ b = p ^ (b - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hb],
      show a - b = (a - (b + 1)) + 1 by omega]
    zify [hp1]
    ring

/-- If `G` is isomorphic to $C_{p^a} \times C_{p^b}$ with `p` prime and `1 ≤ b ≤ a`, then
$\eta(G) = p^{b - 1}((a - b)(p - 1) + p + 1)$ and $a + b \le \eta(G)$. -/
theorem maxCyclicConjCount_of_mulEquiv_zmod_pow_prod {G : Type*} [Group G] {p a b : ℕ}
    (hp : p.Prime) (hb : 1 ≤ b) (hba : b ≤ a)
    (e : G ≃* Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))) :
    maxCyclicConjCount G = p ^ (b - 1) * ((a - b) * (p - 1) + p + 1) ∧
      a + b ≤ maxCyclicConjCount G := by
  have heq : maxCyclicConjCount G = p ^ (b - 1) * ((a - b) * (p - 1) + p + 1) :=
    (maxCyclicConjCount_eq_of_mulEquiv e).trans (maxCyclicConjCount_zmod_pow_prod hp hb hba)
  refine ⟨heq, ?_⟩
  rw [heq]
  have hbounds := le_twoCyclic_formula hp hb hba
  exact (Nat.le_succ (a + b)).trans (hbounds.2.trans hbounds.1)

end TwoCyclicCount

/-! ### 3. Auxiliary function $g_p(a, b)$ and lower bound -/

/-- The symmetric two-factor maximal cyclic count function
$g_p(a, b) = p^{\min(a, b) - 1}((\max(a, b) - \min(a, b))(p - 1) + p + 1)$. -/
def twoCyclicMaxCyclicCount (p a b : ℕ) : ℕ :=
  p ^ (min a b - 1) * ((max a b - min a b) * (p - 1) + p + 1)

/-- Definitional expansion of `twoCyclicMaxCyclicCount`. -/
theorem twoCyclicMaxCyclicCount_def (p a b : ℕ) :
    twoCyclicMaxCyclicCount p a b =
      p ^ (min a b - 1) * ((max a b - min a b) * (p - 1) + p + 1) := by
  rfl

/-- Symmetry of `twoCyclicMaxCyclicCount` in its two exponent arguments. -/
@[grind =]
theorem twoCyclicMaxCyclicCount_comm (p a b : ℕ) :
    twoCyclicMaxCyclicCount p a b = twoCyclicMaxCyclicCount p b a := by
  rw [twoCyclicMaxCyclicCount_def, twoCyclicMaxCyclicCount_def, min_comm, max_comm]

/-- Diagonal evaluation $g_p(a, a) = p^{a - 1}(p + 1)$. -/
@[simp, grind =]
theorem twoCyclicMaxCyclicCount_self (p a : ℕ) :
    twoCyclicMaxCyclicCount p a a = p ^ (a - 1) * (p + 1) := by
  simp [twoCyclicMaxCyclicCount_def]

/-- Evaluation of `twoCyclicMaxCyclicCount` when `b ≤ a`. -/
theorem twoCyclicMaxCyclicCount_of_ge {p a b : ℕ} (hba : b ≤ a) :
    twoCyclicMaxCyclicCount p a b = p ^ (b - 1) * ((a - b) * (p - 1) + p + 1) := by
  rw [twoCyclicMaxCyclicCount_def, min_eq_right hba, max_eq_left hba]

/-- For a prime `p` and positive integers `1 ≤ a` and `1 ≤ b`, $\eta(C_{p^a} \times C_{p^b})$
coincides with `twoCyclicMaxCyclicCount p a b`. -/
theorem maxCyclicConjCount_zmod_pow_prod_eq_twoCyclicMaxCyclicCount {p a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    maxCyclicConjCount (Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b))) =
      twoCyclicMaxCyclicCount p a b := by
  rcases le_total b a with hba | hab
  · rw [maxCyclicConjCount_zmod_pow_prod hp hb hba, twoCyclicMaxCyclicCount_of_ge hba]
  · rw [maxCyclicConjCount_eq_of_mulEquiv
        (MulEquiv.prodComm : Multiplicative (ZMod (p ^ a)) × Multiplicative (ZMod (p ^ b)) ≃*
          Multiplicative (ZMod (p ^ b)) × Multiplicative (ZMod (p ^ a))),
      maxCyclicConjCount_zmod_pow_prod hp ha hab, twoCyclicMaxCyclicCount_comm,
      twoCyclicMaxCyclicCount_of_ge hab]

/-- For a prime `p` and positive integers `1 ≤ a` and `1 ≤ b`,
$(p - 1)(a + b - 2) + p + 1 \le g_p(a, b)$ and $a + b + 1 \le (p - 1)(a + b - 2) + p + 1$. -/
theorem le_twoCyclicMaxCyclicCount {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (p - 1) * (a + b - 2) + p + 1 ≤ twoCyclicMaxCyclicCount p a b ∧
      a + b + 1 ≤ (p - 1) * (a + b - 2) + p + 1 := by
  rcases le_total b a with hba | hab
  · rw [twoCyclicMaxCyclicCount_of_ge hba]
    exact le_twoCyclic_formula hp hb hba
  · rw [twoCyclicMaxCyclicCount_comm, twoCyclicMaxCyclicCount_of_ge hab, add_comm a b]
    exact le_twoCyclic_formula hp ha hab

/-! ### 4. Direct product of an abelian $p$-group with a cyclic $p$-group -/

section DirectProductCyclic

/-- If `H` is a finite nontrivial commutative $p$-group (`p` prime) and `1 ≤ a`, then
$(a + 1)\,\eta(H) + 1 \le \eta(H \times C_{p^a})$. -/
theorem le_maxCyclicConjCount_prod_zmod_pow {H : Type*} [CommGroup H] [Finite H] [Nontrivial H]
    {p a : ℕ} (hp : p.Prime) (hH : IsPGroup p H) (ha : 1 ≤ a) :
    (a + 1) * maxCyclicConjCount H + 1 ≤
      maxCyclicConjCount (H × Multiplicative (ZMod (p ^ a))) := by
  classical
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let Y := Multiplicative (ZMod (p ^ a))
  let P := H × Y
  have hY_p : IsPGroup p Y := IsPGroup.of_card (n := a) (by simp [Y])
  have hP_p : IsPGroup p P := by
    rw [isPGroup_iff_orderOf_dvd_pow]
    intro x
    obtain ⟨k₁, q₁, hq₁⟩ := hH.exists_orderOf_dvd_pow x.1
    obtain ⟨k₂, q₂, hq₂⟩ := hY_p.exists_orderOf_dvd_pow x.2
    refine ⟨k₁ + k₂, ?_⟩
    have hx : x ^ (p ^ (k₁ + k₂)) = 1 := by
      apply Prod.ext
      · change x.1 ^ (p ^ (k₁ + k₂)) = 1
        rw [pow_add, pow_mul, hq₁, pow_mul, pow_orderOf_eq_one, one_pow, one_pow]
      · change x.2 ^ (p ^ (k₁ + k₂)) = 1
        rw [add_comm, pow_add, pow_mul, hq₂, pow_mul, pow_orderOf_eq_one,
          one_pow, one_pow]
    exact orderOf_dvd_of_pow_eq_one hx
  let genH (M : MaximalCyclic H) : H :=
    ((Subgroup.isCyclic_iff_exists_zpowers_eq M.1).mp M.2.isCyclic).choose
  have hgenH_eq (M : MaximalCyclic H) : Subgroup.zpowers (genH M) = M.1 :=
    ((Subgroup.isCyclic_iff_exists_zpowers_eq M.1).mp M.2.isCyclic).choose_spec
  have hgenH_not_pow (M : MaximalCyclic H) : genH M ∉ powSet H p :=
    (isMaximalCyclic_zpowers_iff hp hH (genH M)).mp (by rw [hgenH_eq M]; exact M.2)
  have hgenH_ne_one (M : MaximalCyclic H) : genH M ≠ 1 := fun h1 ↦
    hgenH_not_pow M (mem_powSet_iff.mpr ⟨1, by rw [one_pow, h1]⟩)
  let y : Y := Multiplicative.ofAdd (1 : ZMod (p ^ a))
  have hord_y : orderOf y = p ^ a := ZMod.addOrderOf_one (p ^ a)
  have hy_not_pow : y ∉ powSet Y p := fun hy ↦ by
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (hord_y ▸ orderOf_dvd_of_pow_eq_one ((mem_powSet_multiplicative_zmod_pow_iff hp ha y).mp hy))
    omega
  let φ : (Fin (a + 1) × MaximalCyclic H) ⊕ Unit → MaximalCyclic P := fun s ↦
    match s with
    | Sum.inl (c, M) =>
      ⟨Subgroup.zpowers (genH M, y ^ (p ^ c.1)), (isMaximalCyclic_zpowers_iff hp hP_p _).mpr
        (by rw [prod_mk_mem_powSet_iff]; exact fun h ↦ hgenH_not_pow M h.1)⟩
    | Sum.inr () =>
      ⟨Subgroup.zpowers (1, y), (isMaximalCyclic_zpowers_iff hp hP_p _).mpr
        (by rw [prod_mk_mem_powSet_iff]; exact fun h ↦ hy_not_pow h.2)⟩
  have hord_yc (c : Fin (a + 1)) : orderOf (y ^ (p ^ c.1)) = p ^ (a - c.1) := by
    have hc_le : c.1 ≤ a := Nat.le_of_lt_succ c.2
    rw [orderOf_pow_of_dvd (pow_ne_zero c.1 hp.ne_zero) (hord_y.symm ▸ Nat.pow_dvd_pow p hc_le),
      hord_y, Nat.pow_div hc_le hp.pos]
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ hs
    have hval : (φ s₁).1 = (φ s₂).1 := congrArg Subtype.val hs
    match s₁, s₂ with
    | Sum.inr (), Sum.inr () => rfl
    | Sum.inl (c, M), Sum.inr () =>
      have hfst : Subgroup.zpowers (genH M) = Subgroup.zpowers (1 : H) := by
        simpa only [φ, MonoidHom.map_zpowers, MonoidHom.coe_fst] using
          congrArg (Subgroup.map (MonoidHom.fst H Y)) hval
      rw [Subgroup.zpowers_one_eq_bot] at hfst
      exact False.elim (hgenH_ne_one M (Subgroup.mem_bot.mp (hfst ▸ Subgroup.mem_zpowers _)))
    | Sum.inr (), Sum.inl (c, M) =>
      have hfst : Subgroup.zpowers (1 : H) = Subgroup.zpowers (genH M) := by
        simpa only [φ, MonoidHom.map_zpowers, MonoidHom.coe_fst] using
          congrArg (Subgroup.map (MonoidHom.fst H Y)) hval
      rw [Subgroup.zpowers_one_eq_bot] at hfst
      exact False.elim (hgenH_ne_one M (Subgroup.mem_bot.mp (hfst.symm ▸ Subgroup.mem_zpowers _)))
    | Sum.inl (c₁, M₁), Sum.inl (c₂, M₂) =>
      have hfst : Subgroup.zpowers (genH M₁) = Subgroup.zpowers (genH M₂) := by
        simpa only [φ, MonoidHom.map_zpowers, MonoidHom.coe_fst] using
          congrArg (Subgroup.map (MonoidHom.fst H Y)) hval
      rw [hgenH_eq M₁, hgenH_eq M₂] at hfst
      have hsnd : Subgroup.zpowers (y ^ (p ^ c₁.1)) = Subgroup.zpowers (y ^ (p ^ c₂.1)) := by
        simpa only [φ, MonoidHom.map_zpowers, MonoidHom.coe_snd] using
          congrArg (Subgroup.map (MonoidHom.snd H Y)) hval
      have hcard_eq : orderOf (y ^ (p ^ c₁.1)) = orderOf (y ^ (p ^ c₂.1)) := by
        rw [← Nat.card_zpowers, hsnd, Nat.card_zpowers]
      rw [hord_yc c₁, hord_yc c₂] at hcard_eq
      have hsub_eq : a - c₁.1 = a - c₂.1 := Nat.pow_right_injective hp.two_le hcard_eq
      have hc₁_le : c₁.1 ≤ a := Nat.le_of_lt_succ c₁.2
      have hc₂_le : c₂.1 ≤ a := Nat.le_of_lt_succ c₂.2
      rw [show c₁ = c₂ from Fin.ext (by omega), Subtype.ext hfst]
  rw [maxCyclicConjCount_eq_natCard_maximalCyclic, maxCyclicConjCount_eq_natCard_maximalCyclic]
  have hle_card := Nat.card_le_card_of_injective φ hφ_inj
  cases nonempty_fintype (MaximalCyclic H)
  have hdom_card : Nat.card ((Fin (a + 1) × MaximalCyclic H) ⊕ Unit) =
      (a + 1) * Nat.card (MaximalCyclic H) + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_punit, ← Nat.card_eq_fintype_card]
  rwa [hdom_card] at hle_card

/-- If `G` is isomorphic to $H \times C_{p^a}$ where `H` is a finite nontrivial commutative
$p$-group (`p` prime) and `1 ≤ a`, then $(a + 1)\,\eta(H) + 1 \le \eta(G)$. -/
theorem le_maxCyclicConjCount_of_mulEquiv_prod_zmod_pow {G H : Type*} [Group G] [CommGroup H]
    [Finite H] [Nontrivial H] {p a : ℕ} (hp : p.Prime) (hH : IsPGroup p H) (ha : 1 ≤ a)
    (e : G ≃* H × Multiplicative (ZMod (p ^ a))) :
    (a + 1) * maxCyclicConjCount H + 1 ≤ maxCyclicConjCount G := by
  rw [maxCyclicConjCount_eq_of_mulEquiv e]
  exact le_maxCyclicConjCount_prod_zmod_pow hp hH ha

end DirectProductCyclic

/-! ### 5. General abelian $p$-group lower bound and odd-prime corollary -/

section AbelianMainBound

/-- Every noncyclic group `G` of prime-power order `Nat.card G = p ^ n` satisfies `2 ≤ n`. -/
theorem two_le_of_not_isCyclic_of_natCard_eq_pow {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hcyc : ¬ IsCyclic G) (hcard : Nat.card G = p ^ n) :
    2 ≤ n := by
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  rcases n with _ | (_ | m)
  · exfalso
    have hsub : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using hcard)).1
    exact hcyc isCyclic_of_subsingleton
  · exfalso
    have : Fact p.Prime := ⟨hp⟩
    exact hcyc (isCyclic_of_prime_card (by simpa using hcard))
  · omega

private def piCongrLeftMulEquiv {ι κ : Type*} (σ : κ ≃ ι) (A : ι → Type*) [∀ i, Monoid (A i)] :
    (∀ i : ι, A i) ≃* (∀ j : κ, A (σ j)) :=
  { Equiv.piCongrLeft' A σ.symm with map_mul' := fun _ _ ↦ rfl }

private def piFinTwoMulEquiv (A : Fin 2 → Type*) [∀ i, Monoid (A i)] :
    (∀ i : Fin 2, A i) ≃* A 0 × A 1 where
  toFun f := (f 0, f 1)
  invFun xy i := match i with | ⟨0, _⟩ => xy.1 | ⟨1, _⟩ => xy.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def piFinSnocMulEquiv {m : ℕ} (A : Fin (m + 1) → Type*) [∀ i, Monoid (A i)] :
    (∀ i : Fin (m + 1), A i) ≃* (∀ j : Fin m, A j.castSucc) × A (Fin.last m) where
  toFun f := (fun j ↦ f j.castSucc, f (Fin.last m))
  invFun pair i := Fin.lastCases pair.2 pair.1 i
  left_inv f := by ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv _ := by ext <;> simp
  map_mul' _ _ := rfl

private lemma le_maxCyclicConjCount_pi_zmod_pow {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) (d : Fin (k + 2) → ℕ), (∀ j, 1 ≤ d j) →
      (p - 1) * ((∑ j : Fin (k + 2), d j) - 2) + p + 1 ≤
        maxCyclicConjCount (∀ j : Fin (k + 2), Multiplicative (ZMod (p ^ d j)))
  | 0, d, hd => by
    have e := piFinTwoMulEquiv (fun j ↦ Multiplicative (ZMod (p ^ d j)))
    rw [maxCyclicConjCount_eq_of_mulEquiv e,
      maxCyclicConjCount_zmod_pow_prod_eq_twoCyclicMaxCyclicCount hp (hd 0) (hd 1),
      Fin.sum_univ_two]
    exact (le_twoCyclicMaxCyclicCount hp (hd 0) (hd 1)).1
  | k + 1, d, hd => by
    let d' : Fin (k + 2) → ℕ := fun j ↦ d j.castSucc
    let a : ℕ := d (Fin.last (k + 2))
    have hd' : ∀ j, 1 ≤ d' j := fun j ↦ hd j.castSucc
    have ha : 1 ≤ a := hd (Fin.last (k + 2))
    have ih := le_maxCyclicConjCount_pi_zmod_pow hp k d' hd'
    let H := ∀ j : Fin (k + 2), Multiplicative (ZMod (p ^ d' j))
    have : ∀ j : Fin (k + 2), NeZero (p ^ d' j) := fun j ↦ ⟨pow_ne_zero (d' j) hp.ne_zero⟩
    have hcardH : Nat.card H = p ^ ∑ j : Fin (k + 2), d' j := by
      simp [H, Finset.prod_pow_eq_pow_sum]
    have hH_p : IsPGroup p H := IsPGroup.of_card hcardH
    have hH_nt : Nontrivial H := by
      have h0_nt : Nontrivial (Multiplicative (ZMod (p ^ d' 0))) := by
        refine Finite.one_lt_card_iff_nontrivial.mp ?_
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
        exact one_lt_pow₀ hp.one_lt (Nat.ne_of_gt (hd' 0))
      exact Function.Surjective.nontrivial (f := fun f : H ↦ f 0) fun x ↦ by
        classical
        exact ⟨Function.update 1 0 x, by simp⟩
    let e := piFinSnocMulEquiv (m := k + 2) (fun j ↦ Multiplicative (ZMod (p ^ d j)))
    have hstep := le_maxCyclicConjCount_of_mulEquiv_prod_zmod_pow hp hH_p ha e
    set h := ∑ j : Fin (k + 2), d' j
    have hh2 : 2 ≤ h := by
      have h1 : ∑ _j : Fin (k + 2), 1 ≤ ∑ j : Fin (k + 2), d' j :=
        Finset.sum_le_sum fun j _ ↦ hd' j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
      omega
    have hsum : (∑ j : Fin (k + 3), d j) = h + a := Fin.sum_univ_castSucc d
    rw [hsum]
    have harith : (p - 1) * (h + a - 2) + p + 1 ≤
        (a + 1) * ((p - 1) * (h - 2) + p + 1) + 1 := by
      have hsub : h + a - 2 = (h - 2) + a := by omega
      rw [hsub]
      have h1 : (p - 1) * ((h - 2) + a) + p + 1 =
          (p - 1) * (h - 2) + a * (p - 1) + p + 1 := by ring
      have h2 : (a + 1) * ((p - 1) * (h - 2) + p + 1) + 1 =
          (p - 1) * (h - 2) + a * ((p - 1) * (h - 2)) + a * (p + 1) + p + 2 := by ring
      have ha_le : a * (p - 1) ≤ a * (p + 1) := Nat.mul_le_mul_left a (by omega)
      omega
    exact harith.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left (a + 1) ih) 1).trans hstep)

/-- For every noncyclic commutative group `G` of prime-power order `Nat.card G = p ^ n`,
$(p - 1)(n - 2) + p + 1 \le \eta(G)$ and $n + 1 \le (p - 1)(n - 2) + p + 1$. -/
theorem le_maxCyclicConjCount_of_commGroup {G : Type*} [CommGroup G] {p n : ℕ}
    (hp : p.Prime) (hcyc : ¬ IsCyclic G) (hcard : Nat.card G = p ^ n) :
    (p - 1) * (n - 2) + p + 1 ≤ maxCyclicConjCount G ∧
      n + 1 ≤ (p - 1) * (n - 2) + p + 1 := by
  classical
  have hn2 : 2 ≤ n := two_le_of_not_isCyclic_of_natCard_eq_pow hp hcyc hcard
  have hp2 : 2 ≤ p := hp.two_le
  have hright : n + 1 ≤ (p - 1) * (n - 2) + p + 1 := by
    have hmul : 1 * (n - 2) ≤ (p - 1) * (n - 2) :=
      Nat.mul_le_mul_right (n - 2) (by omega)
    omega
  refine ⟨?_, hright⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero n hp.ne_zero)
  obtain ⟨ι, hι, m, hm_gt, ⟨e₀⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have : Finite ι := hι.finite
  obtain ⟨r, ⟨σ⟩⟩ : ∃ r : ℕ, Nonempty (Fin r ≃ ι) := ⟨Nat.card ι, ⟨(Finite.equivFin ι).symm⟩⟩
  let e₁ : G ≃* ∀ j : Fin r, Multiplicative (ZMod (m (σ j))) :=
    e₀.trans (piCongrLeftMulEquiv σ (fun i ↦ Multiplicative (ZMod (m i))))
  have hm_ne : ∀ j : Fin r, NeZero (m (σ j)) :=
    fun j ↦ ⟨Nat.ne_of_gt ((Nat.zero_lt_one).trans (hm_gt (σ j)))⟩
  have hprod : ∏ j : Fin r, m (σ j) = p ^ n := by
    have hcard_pi : Nat.card (∀ j : Fin r, Multiplicative (ZMod (m (σ j)))) =
        ∏ j : Fin r, m (σ j) := by
      simp
    rw [← hcard_pi, ← Nat.card_congr e₁.toEquiv, hcard]
  have hd_ex : ∀ j : Fin r, ∃ d : ℕ, 1 ≤ d ∧ m (σ j) = p ^ d := fun j ↦ by
    have hdvd : m (σ j) ∣ p ^ n :=
      hprod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    refine ⟨d, ?_, hd⟩
    rcases d with _ | d
    · exfalso
      rw [pow_zero] at hd
      have hgt := hm_gt (σ j)
      omega
    · omega
  choose d hd_pos hd_eq using hd_ex
  let e₂ : G ≃* ∀ j : Fin r, Multiplicative (ZMod (p ^ d j)) :=
    e₁.trans (MulEquiv.piCongrRight fun j ↦
      MulEquiv.toAdditive.symm (ZMod.ringEquivCongr (hd_eq j)).toAddEquiv)
  have hn_sum : n = ∑ j : Fin r, d j := by
    have hpow_eq : p ^ (∑ j : Fin r, d j) = p ^ n := by
      rw [← Finset.prod_pow_eq_pow_sum]
      simpa only [← hd_eq] using hprod
    exact (Nat.pow_right_injective hp.two_le hpow_eq).symm
  rcases r with _ | (_ | k)
  · exfalso
    have _ : Subsingleton (∀ j : Fin 0, Multiplicative (ZMod (p ^ d j))) := inferInstance
    exact hcyc ((MulEquiv.isCyclic e₂).mpr isCyclic_of_subsingleton)
  · exfalso
    let eUnique : (∀ j : Fin 1, Multiplicative (ZMod (p ^ d j))) ≃*
        Multiplicative (ZMod (p ^ d 0)) :=
      MulEquiv.piUnique (fun j : Fin 1 ↦ Multiplicative (ZMod (p ^ d j)))
    have : NeZero (p ^ d 0) := ⟨pow_ne_zero (d 0) hp.ne_zero⟩
    have hcyc_zmod : IsCyclic (Multiplicative (ZMod (p ^ d 0))) := inferInstance
    exact hcyc ((MulEquiv.isCyclic (e₂.trans eUnique)).mpr hcyc_zmod)
  · rw [maxCyclicConjCount_eq_of_mulEquiv e₂, hn_sum]
    exact le_maxCyclicConjCount_pi_zmod_pow hp k d hd_pos

private lemma odd_prime_mul_le_two_mul_abelian_bound {p n : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hn : 2 ≤ n) :
    (p + 1) * n ≤ 2 * ((p - 1) * (n - 2) + p + 1) := by
  have hp2_ne : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hodd; omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, (Nat.sub_add_cancel hp3).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  rw [show q + 3 - 1 = q + 2 by omega, show m + 2 - 2 = m by omega]
  have hdiff : 2 * ((q + 2) * m + (q + 3) + 1) = (q + 3 + 1) * (m + 2) + q * m := by ring
  omega

/-- For an odd prime `p` and a noncyclic commutative group `G` of order $p^n$,
$\frac{p + 1}{2}\,n \le \eta(G)$ in $\mathbb{R}$. -/
theorem odd_prime_mul_le_maxCyclicConjCount_of_commGroup {G : Type*} [CommGroup G] {p n : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hcyc : ¬ IsCyclic G) (hcard : Nat.card G = p ^ n) :
    ((p + 1 : ℝ) / 2) * (n : ℝ) ≤ (maxCyclicConjCount G : ℝ) := by
  have hn2 : 2 ≤ n := two_le_of_not_isCyclic_of_natCard_eq_pow hp hcyc hcard
  have hmain := (le_maxCyclicConjCount_of_commGroup hp hcyc hcard).1
  have hnat : (p + 1) * n ≤ 2 * maxCyclicConjCount G :=
    (odd_prime_mul_le_two_mul_abelian_bound hp hodd hn2).trans (Nat.mul_le_mul_left 2 hmain)
  have hreal : ((p + 1 : ℝ) * (n : ℝ)) ≤ 2 * (maxCyclicConjCount G : ℝ) := by exact_mod_cast hnat
  rw [div_mul_eq_mul_div, div_le_iff₀ zero_lt_two]
  linarith

/-- For an odd prime `p` and a noncyclic commutative group `G` of order $p^n$,
$((p + 1) / 2) \cdot n \le \eta(G)$ in $\mathbb{N}$. -/
theorem odd_prime_div_two_mul_le_maxCyclicConjCount_of_commGroup {G : Type*} [CommGroup G]
    {p n : ℕ} (hp : p.Prime) (hodd : Odd p) (hcyc : ¬ IsCyclic G) (hcard : Nat.card G = p ^ n) :
    (p + 1) / 2 * n ≤ maxCyclicConjCount G := by
  have hn2 : 2 ≤ n := two_le_of_not_isCyclic_of_natCard_eq_pow hp hcyc hcard
  have hmain := (le_maxCyclicConjCount_of_commGroup hp hcyc hcard).1
  have hnat : (p + 1) * n ≤ 2 * maxCyclicConjCount G :=
    (odd_prime_mul_le_two_mul_abelian_bound hp hodd hn2).trans (Nat.mul_le_mul_left 2 hmain)
  obtain ⟨k, rfl⟩ := hodd
  rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have h2 : 2 * ((k + 1) * n) = (2 * k + 1 + 1) * n := by ring
  omega

end AbelianMainBound

end Papers.arxiv_2201_05642

end
