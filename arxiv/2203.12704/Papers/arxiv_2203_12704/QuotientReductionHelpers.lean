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

public import Papers.arxiv_2203_12704.SemidirectOrbits

/-!
# Quotient Reductions for `acdSubfield` and Minimal Normal Subgroups

This module provides auxiliary reduction lemmas used in the inductive proof of Theorem 5.1
and Theorem 1.1 of Elsharif and Lewis (`arXiv:2203.12704` v1):

* `acdSubfieldPPrime_le_acdSubfield_of_le_three`: $\mathrm{acd}_{k,p'}(G) \le \mathrm{acd}_k(G)$
  whenever $p \ge 3$ and $\mathrm{acd}_k(G) \le 3$.
* `acdSubfield_quotient_le_of_le_commutator`: $\mathrm{acd}_k(G / N) \le \mathrm{acd}_k(G)$
  whenever $N \trianglelefteq G$, $N \le G'$, and $\mathrm{acd}_k(G) \le 3$.
* `acdSubfield_quotient_le_of_isAtom_disjoint_commutator`:
  $\mathrm{acd}_k(G / K) \le \mathrm{acd}_k(G)$ whenever $G$ has odd order, $K \trianglelefteq G$ is
  minimal normal with $K \cap G' = 1$, and $\mathrm{acd}_k(G) \le 3$.
* `exists_minimal_normal_le` and `isElemAbelianPGroup_of_minimal_normal_of_solvable`: existence and
  elementary abelian structure of minimal normal subgroups in finite solvable groups.
-/

public section

namespace Papers.arxiv_2203_12704

open scoped commutatorElement Pointwise IsMulCommutative

section MainTheoremHelpers

/-- When $p \ge 3$ and $\mathrm{acd}_k(G) \le 3$, restricting from $\mathrm{Irr}_k(G)$ to
$\mathrm{Irr}_{k,p'}(G)$ does not increase the average degree. -/
theorem acdSubfieldPPrime_le_acdSubfield_of_le_three {G : Type*} [Group G] [Finite G]
    (k : Subfield ℂ) {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (havg : acdSubfield k G ≤ 3) :
    acdSubfieldPPrime k p G ≤ acdSubfield k G := by
  classical
  have hsub : irrSubfieldPPrime k p G ⊆ irrSubfield k G := by
    intro χ hχ
    rw [mem_irrSubfieldPPrime_iff] at hχ
    rw [mem_irrSubfield_iff]
    exact ⟨hχ.1, hχ.2.1⟩
  have hne : (irrSubfieldPPrime k p G).Nonempty := irrSubfieldPPrime_nonempty k hp
  have hge3 : ∀ χ ∈ irrSubfield k G \ irrSubfieldPPrime k p G, (3 : ℝ) ≤ charDeg χ := by
    intro χ hχ
    rw [Finset.mem_sdiff, mem_irrSubfield_iff, mem_irrSubfieldPPrime_iff] at hχ
    obtain ⟨⟨hirr, hk⟩, hnot⟩ := hχ
    have hdvd : p ∣ charDeg χ := by
      by_contra hndvd
      exact hnot ⟨hirr, hk, hndvd⟩
    have hpos : 0 < charDeg χ := charDeg_pos hirr
    have hle : p ≤ charDeg χ := Nat.le_of_dvd hpos hdvd
    exact_mod_cast le_trans hp3 hle
  simpa only [acdSubfieldPPrime_def, acdSubfield_def] using
    sum_div_card_le_of_subset hsub hne (fun χ ↦ (charDeg χ : ℝ)) hge3 havg

/-- If $G$ has odd order, $N \trianglelefteq G$ lies in $G'$, and $\mathrm{acd}_k(G) \le 3$,
then $\mathrm{acd}_k(G / N) \le \mathrm{acd}_k(G)$. -/
theorem acdSubfield_quotient_le_of_le_commutator {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (k : Subfield ℂ)
    (N : Subgroup G) [N.Normal] (hN : N ≤ commutator G)
    (havg : acdSubfield k G ≤ 3) :
    acdSubfield k (G ⧸ N) ≤ acdSubfield k G := by
  classical
  let infSet : Finset (G → ℂ) := (irrSubfield k (G ⧸ N)).image (inflateChar N)
  have hsub : infSet ⊆ irrSubfield k G := by
    intro ψ hψ
    rcases Finset.mem_image.mp hψ with ⟨χ, hχ, rfl⟩
    rw [mem_irrSubfield_iff] at hχ ⊢
    refine ⟨inflateChar_mem_irreducibleCharacters N hχ.1, fun g ↦ hχ.2 _⟩
  have hne : infSet.Nonempty := by
    refine ⟨inflateChar N (fun _ ↦ 1), Finset.mem_image.mpr ⟨fun _ ↦ 1, ?_, rfl⟩⟩
    rw [mem_irrSubfield_iff]
    exact ⟨mem_irrSet_iff.mp one_mem_irrSet, fun _ ↦ k.one_mem⟩
  have hge3 : ∀ ψ ∈ irrSubfield k G \ infSet, (3 : ℝ) ≤ charDeg ψ := by
    intro ψ hψ
    rw [Finset.mem_sdiff, mem_irrSubfield_iff] at hψ
    obtain ⟨⟨hψ_irr, hψ_k⟩, hnot_inf⟩ := hψ
    have hnl : charDeg ψ ≠ 1 := by
      intro hdeg1
      obtain ⟨φ, hφ⟩ := (charDeg_eq_one_iff_exists_mulHom hψ_irr).mp hdeg1
      have hN_ker : N ≤ φ.ker := hN.trans (Group.Abelianization.commutator_le_ker φ)
      have hker : ∀ n ∈ N, ψ n = (charDeg ψ : ℂ) := fun n hn ↦ by
        rw [hφ n, MonoidHom.mem_ker.mp (hN_ker hn), Units.val_one, hdeg1, Nat.cast_one]
      obtain ⟨χ, hχ_irr, rfl⟩ := (mem_range_inflateChar_iff N hψ_irr).mpr hker
      have hχ_k : ∀ q : G ⧸ N, χ q ∈ k := by
        intro q
        obtain ⟨g, rfl⟩ := @QuotientGroup.mk_surjective G _ N q
        exact hψ_k g
      exact hnot_inf (Finset.mem_image.mpr ⟨χ, mem_irrSubfield_iff.mpr ⟨hχ_irr, hχ_k⟩, rfl⟩)
    exact_mod_cast three_le_charDeg_of_odd_natCard hodd hψ_irr hnl
  have hle := sum_div_card_le_of_subset hsub hne (fun ψ ↦ (charDeg ψ : ℝ)) hge3 havg
  have hcard_eq : infSet.card = (irrSubfield k (G ⧸ N)).card :=
    Finset.card_image_of_injective _ (inflateChar_injective N)
  have hsum_eq : ∑ ψ ∈ infSet, (charDeg ψ : ℝ) =
      ∑ χ ∈ irrSubfield k (G ⧸ N), (charDeg χ : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ inflateChar_injective N hab)]
    simp
  simpa only [acdSubfield_def, hcard_eq, hsum_eq] using hle

/-- If $G$ has odd order, $K \trianglelefteq G$ is a minimal normal subgroup with $K \cap G' = 1$,
and $\mathrm{acd}_k(G) \le 3$, then $\mathrm{acd}_k(G / K) \le \mathrm{acd}_k(G)$. -/
theorem acdSubfield_quotient_le_of_isAtom_disjoint_commutator {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (k : Subfield ℂ) (K : Subgroup G) [K.Normal]
    (hK_ne : K ≠ ⊥) (hK_min : ∀ M : Subgroup G, M.Normal → M ≤ K → M = ⊥ ∨ M = K)
    (hK_disj : Disjoint K (commutator G)) (havg : acdSubfield k G ≤ 3) :
    acdSubfield k (G ⧸ K) ≤ acdSubfield k G := by
  obtain ⟨r, hr_ge, hr_prime⟩ := Nat.exists_infinite_primes (Nat.card G + 1)
  have hr_ndvd_G : ¬ r ∣ Nat.card G :=
    Nat.not_dvd_of_pos_of_lt Nat.card_pos (by omega)
  have hr_ndvd_Q : ¬ r ∣ Nat.card (G ⧸ K) := by
    intro hdvd
    exact hr_ndvd_G (hdvd.trans (K.index_eq_card ▸ Subgroup.index_dvd_card K))
  have heq_G : acdSubfieldPPrime k r G = acdSubfield k G := by
    have hset : irrSubfieldPPrime k r G = irrSubfield k G := by
      ext χ
      rw [mem_irrSubfieldPPrime_iff, mem_irrSubfield_iff]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun hdvd ↦ hr_ndvd_G ?_⟩⟩
      exact hdvd.trans (charDeg_dvd_card h.1)
    simp only [acdSubfieldPPrime_def, acdSubfield_def, hset]
  have heq_Q : acdSubfieldPPrime k r (G ⧸ K) = acdSubfield k (G ⧸ K) := by
    have hset : irrSubfieldPPrime k r (G ⧸ K) = irrSubfield k (G ⧸ K) := by
      ext χ
      rw [mem_irrSubfieldPPrime_iff, mem_irrSubfield_iff]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun hdvd ↦ hr_ndvd_Q ?_⟩⟩
      exact hdvd.trans (charDeg_dvd_card h.1)
    simp only [acdSubfieldPPrime_def, acdSubfield_def, hset]
  rw [← heq_Q, ← heq_G]
  exact acdSubfieldPPrime_quotient_le_of_isAtom_disjoint_commutator hodd k hr_prime K
    hK_ne hK_min (disjoint_iff.mp hK_disj.symm) (by rwa [heq_G])

/-- Every nontrivial normal subgroup $H$ of a finite group $G$ contains a minimal normal subgroup
of $G$. -/
theorem exists_minimal_normal_le {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] (hH : H ≠ ⊥) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≤ H ∧
      ∀ M : Subgroup G, M.Normal → M < N → M = ⊥ := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S := Finset.univ.filter fun M : Subgroup G ↦ M.Normal ∧ M ≠ ⊥ ∧ M ≤ H
  have hS_ne : S.Nonempty :=
    ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, inferInstance, hH, le_rfl⟩⟩
  obtain ⟨N, hN_mem, hN_min⟩ := Finset.exists_min_image S (fun M : Subgroup G ↦ Nat.card M) hS_ne
  obtain ⟨-, hN_norm, hN_ne, hN_le⟩ := Finset.mem_filter.mp hN_mem
  refine ⟨N, hN_norm, hN_ne, hN_le, fun M hM_norm hMN ↦ ?_⟩
  by_contra hM_ne
  have hM_mem : M ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ M, hM_norm, hM_ne, le_trans (le_of_lt hMN) hN_le⟩
  have hcard_le := hN_min M hM_mem
  have hcard_lt := Subgroup.card_lt_of_lt hMN
  omega

/-- Every minimal normal subgroup of a finite solvable group is an elementary abelian $q$-group
for some prime $q$. -/
theorem isElemAbelianPGroup_of_minimal_normal_of_solvable {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (N : Subgroup G) [N.Normal] (hN_ne : N ≠ ⊥)
    (hN_min : ∀ M : Subgroup G, M.Normal → M < N → M = ⊥) :
    ∃ q : ℕ, q.Prime ∧ IsElemAbelianPGroup q N := by
  have hN_nt : Nontrivial N := by
    obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN_ne
    exact ⟨⟨1, x, hx1.symm⟩⟩
  have hN_solv : Group.IsSolvable N := inferInstance
  have hcomm_ne_top : commutator N ≠ ⊤ := by
    intro htop
    have hall : ∀ m : ℕ, Subgroup.derivedSeries N m = ⊤ := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Subgroup.derivedSeries_succ, ih]
        exact htop
    obtain ⟨m, hm⟩ := hN_solv.solvable
    rw [hall m] at hm
    exact top_ne_bot hm
  let C : Subgroup G := (commutator N).map N.subtype
  have hC_norm : C.Normal :=
    { conj_mem := fun c hc g ↦ by
        rcases Subgroup.mem_map.mp hc with ⟨y, hy, rfl⟩
        let φg : N ≃* N :=
          { toFun := fun x ↦ ⟨g * (x : G) * g⁻¹, ‹N.Normal›.conj_mem _ x.2 g⟩
            invFun := fun x ↦ ⟨g⁻¹ * (x : G) * g, by
              have hrw : g⁻¹ * (x : G) * g = g⁻¹ * (x : G) * (g⁻¹)⁻¹ := by simp
              rw [hrw]
              exact ‹N.Normal›.conj_mem _ x.2 g⁻¹⟩
            left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
            right_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
            map_mul' := fun a b ↦ Subtype.ext (by simp [mul_assoc]) }
        have hy' : φg y ∈ commutator N := by
          rw [commutator_eq_closure] at hy ⊢
          refine Subgroup.closure_induction
            (fun z hz ↦ by
              rcases hz with ⟨a, b, rfl⟩
              rw [map_commutatorElement]
              exact Subgroup.subset_closure ⟨φg a, φg b, rfl⟩)
            (by simp)
            (fun u v _ _ hu hv ↦ by
              rw [map_mul]
              exact Subgroup.mul_mem _ hu hv)
            (fun u _ hu ↦ by
              rw [map_inv]
              exact Subgroup.inv_mem _ hu)
            hy
        exact Subgroup.mem_map.mpr ⟨φg y, hy', rfl⟩ }
  have hC_le : C ≤ N := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hC_lt : C < N := by
    refine lt_of_le_of_ne hC_le fun heq ↦ hcomm_ne_top ?_
    rw [eq_top_iff]
    intro y _
    have hyC : (y : G) ∈ C := by
      rw [heq]
      exact y.2
    rcases Subgroup.mem_map.mp hyC with ⟨z, hz, hz_eq⟩
    rw [← Subtype.ext hz_eq]
    exact hz
  have hC_bot : C = ⊥ := hN_min C hC_norm hC_lt
  have hN_comm : IsMulCommutative N :=
    ⟨⟨fun a b ↦ by
      have hmem : (a * b * a⁻¹ * b⁻¹ : N) ∈ commutator N :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      have hmemC : ((a * b * a⁻¹ * b⁻¹ : N) : G) ∈ C :=
        Subgroup.mem_map.mpr ⟨_, hmem, rfl⟩
      rw [hC_bot, Subgroup.mem_bot] at hmemC
      have h1 : a * b * a⁻¹ * b⁻¹ = 1 := Subtype.ext hmemC
      calc
        a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
        _ = 1 * (b * a) := by rw [h1]
        _ = b * a := one_mul _⟩⟩
  have hN_gt1 : 1 < Nat.card N := Finite.one_lt_card_iff_nontrivial.mpr hN_nt
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hN_gt1.ne'
  let T : Subgroup N :=
    { carrier := {x : N | x ^ q = 1}
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ q = 1
        rw [(Commute.all a b).mul_pow, ha, hb, one_mul]
      one_mem' := one_pow q
      inv_mem' := fun {a} ha ↦ by
        change a⁻¹ ^ q = 1
        rw [inv_pow, ha, inv_one] }
  let M : Subgroup G := T.map N.subtype
  have hM_norm : M.Normal :=
    { conj_mem := fun m hm g ↦ by
        rcases Subgroup.mem_map.mp hm with ⟨y, hy, rfl⟩
        let y' : N := ⟨g * (y : G) * g⁻¹, ‹N.Normal›.conj_mem _ y.2 g⟩
        have hy' : y' ∈ T := by
          apply Subtype.ext
          change (g * (y : G) * g⁻¹) ^ q = 1
          have hconj_pow : ∀ k : ℕ, (g * (y : G) * g⁻¹) ^ k = g * (y : G) ^ k * g⁻¹ := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, pow_succ, ih]
              group
          rw [hconj_pow, ← Subgroup.coe_pow, hy, Subgroup.coe_one, mul_one, mul_inv_cancel]
        exact Subgroup.mem_map.mpr ⟨y', hy', rfl⟩ }
  have hM_ne_bot : M ≠ ⊥ := by
    let _ : Fintype N := Fintype.ofFinite N
    have : Fact q.Prime := ⟨hq_prime⟩
    have hq_dvd' : q ∣ Fintype.card N := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card q hq_dvd'
    have hx₀_T : x₀ ∈ T := by
      change x₀ ^ q = 1
      rw [← hx₀, pow_orderOf_eq_one]
    have hx₀_ne1 : (x₀ : G) ≠ 1 := by
      intro h1
      have hord1 : orderOf x₀ = 1 := orderOf_eq_one_iff.mpr (Subtype.ext h1)
      have hordq : orderOf x₀ = q := hx₀
      have hq2 := hq_prime.two_le
      omega
    intro hbot
    have hm : (x₀ : G) ∈ M := Subgroup.mem_map.mpr ⟨x₀, hx₀_T, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hm
    exact hx₀_ne1 hm
  have hM_le : M ≤ N := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hM_eq_N : M = N := by
    by_contra hne
    exact hM_ne_bot (hN_min M hM_norm (lt_of_le_of_ne hM_le hne))
  refine ⟨q, hq_prime, hN_nt, hN_comm, fun x ↦ ?_⟩
  have hxM : (x : G) ∈ M := by
    rw [hM_eq_N]
    exact x.2
  rcases Subgroup.mem_map.mp hxM with ⟨y, hy, hy_eq⟩
  rw [← Subtype.ext hy_eq]
  exact hy

/-- Every finite group whose order is not divisible by $p$ has a normal $p$-complement ($\top$). -/
theorem hasNormalPComplement_of_not_dvd_card {p : ℕ} {G : Type*} [Group G] [Finite G]
    (hndvd : ¬ p ∣ Nat.card G) :
    HasNormalPComplement p G := by
  refine ⟨⊤, inferInstance, ?_⟩
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  refine ⟨?_, fun r hr _ hr_dvd ↦ ?_⟩
  · rw [isPiGroup_iff_prime_dvd_card]
    intro r _ hr_dvd
    rw [Subgroup.card_top] at hr_dvd
    intro rfl
    exact hndvd hr_dvd
  · rw [Subgroup.index_top] at hr_dvd
    exact absurd hr_dvd (Nat.not_dvd_of_pos_of_lt (by norm_num) hr.one_lt)

private lemma prime_pow_dvd_finset_lcm {S : Finset ℕ} {r e : ℕ} (hr : r.Prime) (he : 1 ≤ e)
    (hdvd : r ^ e ∣ S.lcm id) :
    ∃ d ∈ S, r ^ e ∣ d := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.dvd_one] at hdvd
    have hre : r ≤ r ^ e := Nat.le_self_pow (by omega) r
    rw [hdvd] at hre
    have hr2 := hr.two_le
    omega
  | @insert a S haS ih =>
    rw [Finset.lcm_insert] at hdvd
    change r ^ e ∣ Nat.lcm a (S.lcm id) at hdvd
    have hprime_pow : r ^ e ∣ a ∨ r ^ e ∣ S.lcm id := by
      by_cases ha0 : a = 0
      · left; simp [ha0]
      · by_cases hs0 : S.lcm id = 0
        · right; simp [hs0]
        · have hlcm_ne0 : Nat.lcm a (S.lcm id) ≠ 0 := Nat.lcm_ne_zero ha0 hs0
          rw [hr.pow_dvd_iff_le_factorization hlcm_ne0, Nat.factorization_lcm ha0 hs0,
            Finsupp.sup_apply, le_sup_iff] at hdvd
          rcases hdvd with h1 | h2
          · left; exact (hr.pow_dvd_iff_le_factorization ha0).mpr h1
          · right; exact (hr.pow_dvd_iff_le_factorization hs0).mpr h2
    rcases hprime_pow with ha | hs
    · exact ⟨a, Finset.mem_insert_self a S, ha⟩
    · obtain ⟨d, hd, hdd⟩ := ih hs
      exact ⟨d, Finset.mem_insert_of_mem hd, hdd⟩

private lemma isPrimitiveRoot_mul_of_coprime {x y : ℂ} {a b : ℕ}
    (hx : IsPrimitiveRoot x a) (hy : IsPrimitiveRoot y b) (hcop : Nat.Coprime a b) :
    IsPrimitiveRoot (x * y) (a * b) := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [mul_pow, pow_mul, hx.pow_eq_one, one_pow, one_mul, mul_comm a b, pow_mul,
      hy.pow_eq_one, one_pow]
  · have h1 : ((x * y) ^ l) ^ b = 1 := by rw [hl, one_pow]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm l b, pow_mul y b l,
      hy.pow_eq_one, one_pow, mul_one] at h1
    have ha_dvd : a ∣ l := hcop.dvd_of_dvd_mul_left (hx.dvd_of_pow_eq_one (b * l) h1)
    have h2 : ((x * y) ^ l) ^ a = 1 := by rw [hl, one_pow]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm l a, pow_mul x a l,
      hx.pow_eq_one, one_pow, one_mul] at h2
    have hb_dvd : b ∣ l := hcop.symm.dvd_of_dvd_mul_left (hy.dvd_of_pow_eq_one (a * l) h2)
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd

/-- If $r$ is prime and $k \le \mathbb{C}$ contains no primitive $r$-th root of unity, then
$r \nmid \mathrm{rootOrderLcm}(k, m)$. -/
theorem not_dvd_rootOrderLcm_of_not_exists_isPrimitiveRoot {k : Subfield ℂ} {m r : ℕ}
    (hr_prime : r.Prime) (hno : ¬ ∃ ζ : ℂ, IsPrimitiveRoot ζ r ∧ ζ ∈ k) :
    ¬ r ∣ rootOrderLcm k m := by
  classical
  intro hdvd
  rw [rootOrderLcm_def] at hdvd
  have hdvd1 : r ^ 1 ∣ ((Finset.Icc 1 m).filter
      fun d ↦ d ∣ m ∧ ∃ ζ : k, IsPrimitiveRoot (ζ : ℂ) d).lcm id := by
    simpa using hdvd
  obtain ⟨d, hd_mem, hr_dvd_d⟩ := prime_pow_dvd_finset_lcm hr_prime (le_refl 1) hdvd1
  rw [pow_one] at hr_dvd_d
  rw [Finset.mem_filter, Finset.mem_Icc] at hd_mem
  obtain ⟨⟨hd1, _⟩, -, ζ, hζ⟩ := hd_mem
  obtain ⟨q, hq⟩ := hr_dvd_d
  have hq_pos : 0 < q := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    rw [hq, h0, mul_zero] at hd1
    omega
  refine hno ⟨(ζ : ℂ) ^ q, ?_, k.pow_mem ζ.2 q⟩
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (q * r) := by
    rwa [hq, mul_comm] at hζ
  exact hζ'.pow (mul_pos hq_pos hr_prime.pos) rfl

/-- `rootOrderLcm k m` divides `m` whenever `1 ≤ m`. -/
theorem rootOrderLcm_dvd_right (k : Subfield ℂ) {m : ℕ} (_hm : 1 ≤ m) :
    rootOrderLcm k m ∣ m := by
  classical
  rw [rootOrderLcm_def]
  refine Finset.lcm_dvd fun d hd ↦ ?_
  rw [Finset.mem_filter] at hd
  exact hd.2.1

/-- If $H$ is a finite cyclic group and $m \ge 1$ divides $[H : A^k(H)]$, then $k$ contains a
primitive $m$-th root of unity. -/
theorem exists_isPrimitiveRoot_of_dvd_index_charKernelSubfield {H : Type*} [Group H] [Finite H]
    [IsCyclic H] (k : Subfield ℂ) {m : ℕ} (_hm : 1 ≤ m)
    (hdvd : m ∣ (charKernelSubfield k H).index) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ m ∧ ζ ∈ k := by
  have hdvd_lcm : m ∣ rootOrderLcm k (Nat.card H) := by
    have hg := index_charKernelSubfield_eq_gcd_of_isCyclic (H := H) k
    rw [hg] at hdvd
    exact hdvd.trans (Nat.gcd_dvd_left _ _)
  rw [rootOrderLcm_def] at hdvd_lcm
  classical
  let P := m.primeFactors
  have hex_r : ∀ r ∈ P, ∃ ζr : ℂ, IsPrimitiveRoot ζr (r ^ multiplicity r m) ∧ ζr ∈ k := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have : Fact r.Prime := ⟨hr_prime⟩
    have hr_dvd_m : r ∣ m := Nat.dvd_of_mem_primeFactors hr
    set e := multiplicity r m
    have he_pos : 1 ≤ e := one_le_multiplicity_of_dvd (by omega) hr_dvd_m
    have hre_dvd_m : r ^ e ∣ m := pow_multiplicity_dvd r m
    have hre_dvd_lcm : r ^ e ∣
        ((Finset.Icc 1 (Nat.card H)).filter
          fun d ↦ d ∣ Nat.card H ∧ ∃ ζ : k, IsPrimitiveRoot (ζ : ℂ) d).lcm id :=
      hre_dvd_m.trans hdvd_lcm
    obtain ⟨d, hd_mem, hre_dvd_d⟩ := prime_pow_dvd_finset_lcm hr_prime he_pos hre_dvd_lcm
    rw [Finset.mem_filter, Finset.mem_Icc] at hd_mem
    obtain ⟨⟨hd1, _⟩, -, ζ, hζ⟩ := hd_mem
    obtain ⟨q, hq⟩ := hre_dvd_d
    have hq_pos : 0 < q := by
      by_contra h0
      rw [Nat.not_lt, Nat.le_zero] at h0
      rw [hq, h0, mul_zero] at hd1
      omega
    have hζ' : IsPrimitiveRoot (ζ : ℂ) (q * r ^ e) := by
      rwa [hq, mul_comm] at hζ
    exact ⟨(ζ : ℂ) ^ q, hζ'.pow (mul_pos hq_pos (pow_pos hr_prime.pos e)) rfl, k.pow_mem ζ.2 q⟩
  choose ζr hζr_prim hζr_k using hex_r
  have hex_sub : ∀ S : Finset ℕ, S ⊆ P →
      ∃ ζS : ℂ, IsPrimitiveRoot ζS (∏ r ∈ S, r ^ multiplicity r m) ∧ ζS ∈ k := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, by simp, k.one_mem⟩
    | @insert r S hrS ih =>
      intro hsub
      have hrP : r ∈ P := hsub (Finset.mem_insert_self r S)
      have hSP : S ⊆ P := fun s hs ↦ hsub (Finset.mem_insert_of_mem hs)
      obtain ⟨ζS, hζS_prim, hζS_k⟩ := ih hSP
      rw [Finset.prod_insert hrS]
      have hcop : Nat.Coprime (r ^ multiplicity r m) (∏ s ∈ S, s ^ multiplicity s m) := by
        refine Nat.Coprime.prod_right fun s hs ↦ Nat.Coprime.pow _ _ ?_
        have hr_p := Nat.prime_of_mem_primeFactors hrP
        have hs_p := Nat.prime_of_mem_primeFactors (hSP hs)
        exact (Nat.coprime_primes hr_p hs_p).mpr fun h ↦ hrS (h ▸ hs)
      exact ⟨ζr r hrP * ζS,
        isPrimitiveRoot_mul_of_coprime (hζr_prim r hrP) hζS_prim hcop,
        k.mul_mem (hζr_k r hrP) hζS_k⟩
  obtain ⟨ζm, hζm_prim, hζm_k⟩ := hex_sub P (Finset.Subset.refl P)
  have hm_eq : ∏ r ∈ P, r ^ multiplicity r m = m := by
    have hfac : ∀ r ∈ P, r ^ multiplicity r m = r ^ m.factorization r := fun r hr ↦ by
      rw [Nat.factorization_def m (Nat.prime_of_mem_primeFactors hr)]
    rw [Finset.prod_congr rfl hfac]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  exact ⟨ζm, hm_eq ▸ hζm_prim, hζm_k⟩

end MainTheoremHelpers

end Papers.arxiv_2203_12704

end
