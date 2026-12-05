module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Laskowski, Douglas S. Ulrich, "A
   proof of the Borel completeness of torsion free abelian groups", arXiv:2202.07452,
   https://arxiv.org/abs/2202.07452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07452.ShelahUlrichHelpers

/-!
# Section 2: Shelah–Ulrich Reductions from Tagged Abelian Groups to $\mathrm{TFAB}$
(`arXiv:2202.07452`)

This module formalizes Section 2 (, `main.tex:253-280`) of Michael C. Laskowski and
Douglas S. Ulrich, *A proof of the Borel completeness of torsion free abelian groups*
(`arXiv:2202.07452v1`), including the $p^\infty$-divisible torsion-free abelian group reduction
(Lemma 19 of `[ShU]`, `main.tex:277-278`) and **Theorem 2.1 [Shelah–Ulrich]** (`main.tex:257-259`).
-/

public section

namespace Papers.arxiv_2202_07452

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language Function MeasureTheory Set
  TopologicalSpace

/-! ### 1. The torsion-free abelian group $G(T)$ and its $p^\infty$-divisible subgroups
(Lemma 19 of `[ShU]`, `main.tex:277-278`) -/

/-- The torsion-free abelian group $G(T) \le \mathbb{N} \to_0 (\mathbb{N} \to_0 \mathbb{Q})$
associated to a tagged abelian group $T$ on $\bigoplus_\omega \mathbb{Z}$ (Lemma 19 of `[ShU]`,
`main.tex:277-278`). -/
noncomputable def tfabSubgroup (T : TaggedAbelianGroup (ℕ →₀ ℤ)) :
    AddSubgroup (ℕ →₀ (ℕ →₀ ℚ)) where
  carrier := {w : ℕ →₀ (ℕ →₀ ℚ) |
    ∃ (a₀ a₁ c : ℕ →₀ ℚ) (b d : ℕ →₀ (ℕ →₀ ℚ)),
      a₀ ∈ zInvPSubgroup primeP0 ⊤ ∧
      a₁ ∈ zInvPSubgroup primeP1 ⊤ ∧
      c ∈ zInvPSubgroup primeP2 ⊤ ∧
      (∀ n : ℕ, b n ∈ zInvPSubgroup (primeQ n) (T.subgroups n)) ∧
      (∀ n : ℕ, d n ∈ zInvPSubgroup (primeR n) (T.subgroups n)) ∧
      w 0 = a₀ + c + finsuppTotalSum d ∧
      w 1 = a₁ + c ∧
      ∀ n : ℕ, w (n + 2) = b n + d n}
  zero_mem' := ⟨0, 0, 0, 0, 0,
    (zInvPSubgroup primeP0 ⊤).zero_mem,
    (zInvPSubgroup primeP1 ⊤).zero_mem,
    (zInvPSubgroup primeP2 ⊤).zero_mem,
    fun n ↦ (zInvPSubgroup (primeQ n) (T.subgroups n)).zero_mem,
    fun n ↦ (zInvPSubgroup (primeR n) (T.subgroups n)).zero_mem,
    by simp, by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro w₁ w₂ ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hw₁0, hw₁1, hw₁n⟩
      ⟨a₀', a₁', c', b', d', ha₀', ha₁', hc', hb', hd', hw₂0, hw₂1, hw₂n⟩
    refine ⟨a₀ + a₀', a₁ + a₁', c + c', b + b', d + d',
      (zInvPSubgroup primeP0 ⊤).add_mem ha₀ ha₀',
      (zInvPSubgroup primeP1 ⊤).add_mem ha₁ ha₁',
      (zInvPSubgroup primeP2 ⊤).add_mem hc hc',
      fun n ↦ (zInvPSubgroup (primeQ n) (T.subgroups n)).add_mem (hb n) (hb' n),
      fun n ↦ (zInvPSubgroup (primeR n) (T.subgroups n)).add_mem (hd n) (hd' n),
      ?_, ?_, fun n ↦ ?_⟩
    · simp only [Finsupp.add_apply, hw₁0, hw₂0, map_add]
      abel
    · simp only [Finsupp.add_apply, hw₁1, hw₂1]
      abel
    · simp only [Finsupp.add_apply, hw₁n n, hw₂n n]
      abel
  neg_mem' := by
    rintro w ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hw0, hw1, hwn⟩
    refine ⟨-a₀, -a₁, -c, -b, -d,
      (zInvPSubgroup primeP0 ⊤).neg_mem ha₀,
      (zInvPSubgroup primeP1 ⊤).neg_mem ha₁,
      (zInvPSubgroup primeP2 ⊤).neg_mem hc,
      fun n ↦ (zInvPSubgroup (primeQ n) (T.subgroups n)).neg_mem (hb n),
      fun n ↦ (zInvPSubgroup (primeR n) (T.subgroups n)).neg_mem (hd n),
      ?_, ?_, fun n ↦ ?_⟩
    · simp only [Finsupp.neg_apply, hw0, map_neg]
      abel
    · simp only [Finsupp.neg_apply, hw1]
      abel
    · simp only [Finsupp.neg_apply, hwn n]
      abel

@[simp]
theorem mem_tfabSubgroup_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (w : ℕ →₀ (ℕ →₀ ℚ)) :
    w ∈ tfabSubgroup T ↔
      ∃ (a₀ a₁ c : ℕ →₀ ℚ) (b d : ℕ →₀ (ℕ →₀ ℚ)),
        a₀ ∈ zInvPSubgroup primeP0 ⊤ ∧
        a₁ ∈ zInvPSubgroup primeP1 ⊤ ∧
        c ∈ zInvPSubgroup primeP2 ⊤ ∧
        (∀ n : ℕ, b n ∈ zInvPSubgroup (primeQ n) (T.subgroups n)) ∧
        (∀ n : ℕ, d n ∈ zInvPSubgroup (primeR n) (T.subgroups n)) ∧
        w 0 = a₀ + c + finsuppTotalSum d ∧
        w 1 = a₁ + c ∧
        ∀ n : ℕ, w (n + 2) = b n + d n := Iff.rfl

theorem single_zero_mem_tfabSubgroup (T : TaggedAbelianGroup (ℕ →₀ ℤ)) {a₀ : ℕ →₀ ℚ}
    (ha₀ : a₀ ∈ zInvPSubgroup primeP0 ⊤) :
    Finsupp.single 0 a₀ ∈ tfabSubgroup T :=
  ⟨a₀, 0, 0, 0, 0, ha₀,
    (zInvPSubgroup primeP1 ⊤).zero_mem,
    (zInvPSubgroup primeP2 ⊤).zero_mem,
    fun n ↦ (zInvPSubgroup (primeQ n) (T.subgroups n)).zero_mem,
    fun n ↦ (zInvPSubgroup (primeR n) (T.subgroups n)).zero_mem,
    by simp, by simp, fun _ ↦ by simp⟩

theorem single_one_mem_tfabSubgroup (T : TaggedAbelianGroup (ℕ →₀ ℤ)) {a₁ : ℕ →₀ ℚ}
    (ha₁ : a₁ ∈ zInvPSubgroup primeP1 ⊤) :
    Finsupp.single 1 a₁ ∈ tfabSubgroup T :=
  ⟨0, a₁, 0, 0, 0,
    (zInvPSubgroup primeP0 ⊤).zero_mem, ha₁,
    (zInvPSubgroup primeP2 ⊤).zero_mem,
    fun n ↦ (zInvPSubgroup (primeQ n) (T.subgroups n)).zero_mem,
    fun n ↦ (zInvPSubgroup (primeR n) (T.subgroups n)).zero_mem,
    by simp, by simp, fun _ ↦ by simp⟩

theorem pair_zero_one_mem_tfabSubgroup (T : TaggedAbelianGroup (ℕ →₀ ℤ)) {c : ℕ →₀ ℚ}
    (hc : c ∈ zInvPSubgroup primeP2 ⊤) :
    Finsupp.single 0 c + Finsupp.single 1 c ∈ tfabSubgroup T :=
  ⟨0, 0, c, 0, 0,
    (zInvPSubgroup primeP0 ⊤).zero_mem,
    (zInvPSubgroup primeP1 ⊤).zero_mem, hc,
    fun n ↦ (zInvPSubgroup (primeQ n) (T.subgroups n)).zero_mem,
    fun n ↦ (zInvPSubgroup (primeR n) (T.subgroups n)).zero_mem,
    by simp, by simp, fun _ ↦ by simp⟩

theorem single_add_two_mem_tfabSubgroup (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ) {bn : ℕ →₀ ℚ}
    (hbn : bn ∈ zInvPSubgroup (primeQ n) (T.subgroups n)) :
    Finsupp.single (n + 2) bn ∈ tfabSubgroup T := by
  refine ⟨0, 0, 0, Finsupp.single n bn, 0,
    (zInvPSubgroup primeP0 ⊤).zero_mem,
    (zInvPSubgroup primeP1 ⊤).zero_mem,
    (zInvPSubgroup primeP2 ⊤).zero_mem,
    fun k ↦ ?_,
    fun k ↦ (zInvPSubgroup (primeR k) (T.subgroups k)).zero_mem,
    by simp, by simp, fun k ↦ ?_⟩
  · by_cases hnk : n = k
    · subst hnk; simpa using hbn
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hnk h).elim]
      exact (zInvPSubgroup (primeQ k) (T.subgroups k)).zero_mem
  · by_cases hnk : n = k
    · subst hnk; simp
    · have hne : n + 2 ≠ k + 2 := by omega
      rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hnk h).elim]
      simp

theorem pair_zero_add_two_mem_tfabSubgroup (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ) {dn : ℕ →₀ ℚ}
    (hdn : dn ∈ zInvPSubgroup (primeR n) (T.subgroups n)) :
    Finsupp.single 0 dn + Finsupp.single (n + 2) dn ∈ tfabSubgroup T := by
  refine ⟨0, 0, 0, 0, Finsupp.single n dn,
    (zInvPSubgroup primeP0 ⊤).zero_mem,
    (zInvPSubgroup primeP1 ⊤).zero_mem,
    (zInvPSubgroup primeP2 ⊤).zero_mem,
    fun k ↦ (zInvPSubgroup (primeQ k) (T.subgroups k)).zero_mem,
    fun k ↦ ?_,
    by simp, by simp, fun k ↦ ?_⟩
  · by_cases hnk : n = k
    · subst hnk; simpa using hdn
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hnk h).elim]
      exact (zInvPSubgroup (primeR k) (T.subgroups k)).zero_mem
  · by_cases hnk : n = k
    · subst hnk; simp
    · have hne : n + 2 ≠ k + 2 := by omega
      rw [Finsupp.add_apply, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun h ↦ by omega,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hnk h).elim]
      simp

/-- Every element of $\mathbb{Z}[1/p] U$ ($p \neq 0$) is $p^m$-divisible inside
$\mathbb{Z}[1/p] U$. -/
theorem exists_pow_nsmul_mem_zInvPSubgroup {p : ℕ} (hp : p ≠ 0) {U : AddSubgroup (ℕ →₀ ℤ)}
    {v : ℕ →₀ ℚ} (hv : v ∈ zInvPSubgroup p U) (m : ℕ) :
    ∃ w ∈ zInvPSubgroup p U, (p ^ m : ℕ) • w = v := by
  obtain ⟨k, u, hu, hku⟩ := mem_zInvPSubgroup_iff.1 hv
  let w : ℕ →₀ ℚ := ((p ^ m : ℚ)⁻¹) • v
  have hpm : (p ^ m : ℚ) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.2 hp)
  have hmul : (p ^ m : ℕ) • w = v := by
    ext i
    simp [w, nsmul_eq_mul, hpm]
  refine ⟨w, mem_zInvPSubgroup_iff.2 ⟨k + m, u, hu, ?_⟩, hmul⟩
  rw [pow_add, mul_nsmul', hmul, hku]

/-- $p^\infty$-divisibility predicate on an additive abelian group $A$: $a \in p^\infty A \iff
\forall m \in \mathbb{N},\; \exists b \in A,\; p^m \cdot b = a$. -/
def IsPInfDivisible {A : Type*} [AddCommGroup A] (p : ℕ) (a : A) : Prop :=
  ∀ m : ℕ, ∃ b : A, (p ^ m : ℕ) • b = a

theorem isPInfDivisible_map_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (Φ : A ≃+ B) (p : ℕ) (a : A) :
    IsPInfDivisible p (Φ a) ↔ IsPInfDivisible p a := by
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · obtain ⟨b, hb⟩ := h m
    exact ⟨Φ.symm b, by rw [← map_nsmul Φ.symm, hb, Φ.symm_apply_apply]⟩
  · obtain ⟨b, hb⟩ := h m
    exact ⟨Φ b, by rw [← map_nsmul Φ, hb]⟩

private theorem finsupp_eq_single_zero {w : ℕ →₀ (ℕ →₀ ℚ)} (h1 : w 1 = 0)
    (hn : ∀ n : ℕ, w (n + 2) = 0) : w = Finsupp.single 0 (w 0) := by
  refine Finsupp.ext fun m ↦ ?_
  rcases m with _ | _ | n
  · simp
  · rw [h1, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
  · rw [hn n, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega]

private theorem finsupp_eq_single_one {w : ℕ →₀ (ℕ →₀ ℚ)} (h0 : w 0 = 0)
    (hn : ∀ n : ℕ, w (n + 2) = 0) : w = Finsupp.single 1 (w 1) := by
  refine Finsupp.ext fun m ↦ ?_
  rcases m with _ | _ | n
  · rw [h0, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
  · simp
  · rw [hn n, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega]

private theorem finsupp_eq_pair_zero_one {w : ℕ →₀ (ℕ →₀ ℚ)} (h01 : w 0 = w 1)
    (hn : ∀ n : ℕ, w (n + 2) = 0) :
    w = Finsupp.single 0 (w 0) + Finsupp.single 1 (w 0) := by
  refine Finsupp.ext fun m ↦ ?_
  rcases m with _ | _ | n
  · simp
  · rw [← h01, Finsupp.add_apply,
      Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega,
      Finsupp.single_eq_same, zero_add]
  · rw [hn n, Finsupp.add_apply,
      Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega,
      Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]

private theorem finsupp_eq_single_add_two {w : ℕ →₀ (ℕ →₀ ℚ)} (n : ℕ) (h0 : w 0 = 0)
    (h1 : w 1 = 0) (hn : ∀ k : ℕ, k ≠ n → w (k + 2) = 0) :
    w = Finsupp.single (n + 2) (w (n + 2)) := by
  refine Finsupp.ext fun m ↦ ?_
  rcases m with _ | _ | k
  · rw [h0, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
  · rw [h1, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega]
  · by_cases hkn : k = n
    · subst hkn; simp
    · rw [hn k hkn, Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega]

private theorem finsupp_eq_pair_zero_add_two {w : ℕ →₀ (ℕ →₀ ℚ)} (n : ℕ)
    (h0n : w 0 = w (n + 2)) (h1 : w 1 = 0) (hn : ∀ k : ℕ, k ≠ n → w (k + 2) = 0) :
    w = Finsupp.single 0 (w 0) + Finsupp.single (n + 2) (w 0) := by
  refine Finsupp.ext fun m ↦ ?_
  rcases m with _ | _ | k
  · rw [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
  · rw [h1, Finsupp.add_apply,
      Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega,
      Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
  · by_cases hkn : k = n
    · subst hkn
      rw [← h0n, Finsupp.add_apply,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega,
        Finsupp.single_eq_same, zero_add]
    · rw [hn k hkn, Finsupp.add_apply,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]

private theorem apply_one_eq_zero_of_isPInfDivisible {T : TaggedAbelianGroup (ℕ →₀ ℤ)}
    {j : ℕ} (hj1 : 1 ≠ j) (hj2 : 2 ≠ j) {g : tfabSubgroup T}
    (hdiv : IsPInfDivisible (nthPrime j) g) : g.1 1 = 0 := by
  refine eq_zero_of_forall_pow_nsmul_isCoprimeCleared (nthPrime_one_lt j) fun m ↦ ?_
  obtain ⟨h, hhm⟩ := hdiv m
  obtain ⟨a₀, a₁, c, b, d, -, ha₁, hc, -, -, -, hh1, -⟩ := h.2
  refine ⟨h.1 1, by simpa using DFunLike.congr_fun (congrArg Subtype.val hhm) 1, ?_⟩
  rw [hh1]
  exact (isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne hj1) ha₁).add
    (isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne hj2) hc)

private theorem apply_add_two_eq_zero_of_isPInfDivisible {T : TaggedAbelianGroup (ℕ →₀ ℤ)}
    {j k : ℕ} (hjq : 2 * k + 3 ≠ j) (hjr : 2 * k + 4 ≠ j) {g : tfabSubgroup T}
    (hdiv : IsPInfDivisible (nthPrime j) g) : g.1 (k + 2) = 0 := by
  refine eq_zero_of_forall_pow_nsmul_isCoprimeCleared (nthPrime_one_lt j) fun m ↦ ?_
  obtain ⟨h, hhm⟩ := hdiv m
  obtain ⟨a₀, a₁, c, b, d, -, -, -, hb, hd, -, -, hhn⟩ := h.2
  refine ⟨h.1 (k + 2),
    by simpa using DFunLike.congr_fun (congrArg Subtype.val hhm) (k + 2), ?_⟩
  rw [hhn k]
  exact (isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne hjq) (hb k)).add
    (isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne hjr) (hd k))

private theorem apply_zero_eq_zero_of_isPInfDivisible {T : TaggedAbelianGroup (ℕ →₀ ℤ)}
    {j : ℕ} (hj0 : 0 ≠ j) (hj2 : 2 ≠ j) (hjr : ∀ k : ℕ, 2 * k + 4 ≠ j)
    {g : tfabSubgroup T} (hdiv : IsPInfDivisible (nthPrime j) g) : g.1 0 = 0 := by
  refine eq_zero_of_forall_pow_nsmul_isCoprimeCleared (nthPrime_one_lt j) fun m ↦ ?_
  obtain ⟨h, hhm⟩ := hdiv m
  obtain ⟨a₀, a₁, c, b, d, ha₀, -, hc, -, hd, hh0, -, -⟩ := h.2
  refine ⟨h.1 0, by simpa using DFunLike.congr_fun (congrArg Subtype.val hhm) 0, ?_⟩
  rw [hh0]
  exact ((isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne hj0) ha₀).add
    (isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne hj2) hc)).add
    (isCoprimeCleared_finsuppTotalSum fun k ↦
      isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne (hjr k)) (hd k))

private theorem c_mem_intLatticeSubgroup_of_add_eq_zero {a₁ c : ℕ →₀ ℚ}
    (ha₁ : a₁ ∈ zInvPSubgroup primeP1 ⊤) (hc : c ∈ zInvPSubgroup primeP2 ⊤)
    (h0 : a₁ + c = 0) : c ∈ intLatticeSubgroup := by
  have hc_neg : c = -a₁ := eq_neg_of_add_eq_zero_right h0
  exact mem_intLatticeSubgroup_of_zInvPSubgroup_coprime (coprime_nthPrime_of_ne (by omega))
    hc (hc_neg ▸ (zInvPSubgroup primeP1 ⊤).neg_mem ha₁)

private theorem finsuppTotalSum_mem_intLatticeSubgroup_of_add_eq_zero
    (T : TaggedAbelianGroup (ℕ →₀ ℤ)) {b d : ℕ →₀ (ℕ →₀ ℚ)}
    (hb : ∀ k : ℕ, b k ∈ zInvPSubgroup (primeQ k) (T.subgroups k))
    (hd : ∀ k : ℕ, d k ∈ zInvPSubgroup (primeR k) (T.subgroups k))
    (h0 : ∀ k : ℕ, b k + d k = 0) : finsuppTotalSum d ∈ intLatticeSubgroup := by
  refine finsuppTotalSum_mem_intLatticeSubgroup fun k ↦ ?_
  have hdk_neg : d k = -b k := eq_neg_of_add_eq_zero_right (h0 k)
  exact mem_intLatticeSubgroup_of_zInvPSubgroup_coprime (coprime_nthPrime_of_ne (by omega))
    (hd k) (hdk_neg ▸ (zInvPSubgroup (primeQ k) (T.subgroups k)).neg_mem (hb k))

private theorem finsuppTotalSum_erase_mem_intLatticeSubgroup_of_add_eq_zero
    (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (n : ℕ) {b d : ℕ →₀ (ℕ →₀ ℚ)}
    (hb : ∀ k : ℕ, b k ∈ zInvPSubgroup (primeQ k) (T.subgroups k))
    (hd : ∀ k : ℕ, d k ∈ zInvPSubgroup (primeR k) (T.subgroups k))
    (h0 : ∀ k : ℕ, k ≠ n → b k + d k = 0) :
    finsuppTotalSum (d.erase n) ∈ intLatticeSubgroup := by
  refine finsuppTotalSum_mem_intLatticeSubgroup fun k ↦ ?_
  by_cases hkn : k = n
  · subst hkn
    rw [Finsupp.erase_same]
    exact intLatticeSubgroup.zero_mem
  · rw [Finsupp.erase_ne hkn]
    have hdk_neg : d k = -b k := eq_neg_of_add_eq_zero_right (h0 k hkn)
    exact mem_intLatticeSubgroup_of_zInvPSubgroup_coprime (coprime_nthPrime_of_ne (by omega))
      (hd k) (hdk_neg ▸ (zInvPSubgroup (primeQ k) (T.subgroups k)).neg_mem (hb k))

/-- Characterization of $p_0^\infty G(T)$:
$p_0^\infty G(T) = \{\mathrm{single}\; 0\; x : x \in \mathbb{Z}[1/p_0] F\}$. -/
theorem isPInfDivisible_primeP0_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (g : tfabSubgroup T) :
    IsPInfDivisible primeP0 g ↔
      ∃ x ∈ zInvPSubgroup primeP0 ⊤, g.1 = Finsupp.single 0 x := by
  constructor
  · intro hdiv
    have hg1 : g.1 1 = 0 :=
      apply_one_eq_zero_of_isPInfDivisible (by omega) (by omega) hdiv
    have hgn (k : ℕ) : g.1 (k + 2) = 0 :=
      apply_add_two_eq_zero_of_isPInfDivisible (by omega) (by omega) hdiv
    obtain ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hg0_eq, hg1_eq, hgn_eq⟩ := g.2
    have hc_int : c ∈ intLatticeSubgroup :=
      c_mem_intLatticeSubgroup_of_add_eq_zero ha₁ hc (hg1_eq.symm.trans hg1)
    have hd_int : finsuppTotalSum d ∈ intLatticeSubgroup :=
      finsuppTotalSum_mem_intLatticeSubgroup_of_add_eq_zero T hb hd
        fun k ↦ (hgn_eq k).symm.trans (hgn k)
    have hg0_mem : g.1 0 ∈ zInvPSubgroup primeP0 ⊤ := by
      rw [hg0_eq]
      exact (zInvPSubgroup primeP0 ⊤).add_mem
        ((zInvPSubgroup primeP0 ⊤).add_mem ha₀ (intLatticeSubgroup_le_zInvPSubgroup primeP0 hc_int))
        (intLatticeSubgroup_le_zInvPSubgroup primeP0 hd_int)
    exact ⟨g.1 0, hg0_mem, finsupp_eq_single_zero hg1 hgn⟩
  · rintro ⟨x, hx, hgx⟩ m
    obtain ⟨w, hw, hmw⟩ := exists_pow_nsmul_mem_zInvPSubgroup (nthPrime_ne_zero 0) hx m
    refine ⟨⟨Finsupp.single 0 w, single_zero_mem_tfabSubgroup T hw⟩, ?_⟩
    apply Subtype.ext
    change (primeP0 ^ m : ℕ) • Finsupp.single 0 w = g.1
    rw [Finsupp.smul_single, hmw, hgx]

/-- Characterization of $p_1^\infty G(T)$:
$p_1^\infty G(T) = \{\mathrm{single}\; 1\; y : y \in \mathbb{Z}[1/p_1] F\}$. -/
theorem isPInfDivisible_primeP1_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (g : tfabSubgroup T) :
    IsPInfDivisible primeP1 g ↔
      ∃ y ∈ zInvPSubgroup primeP1 ⊤, g.1 = Finsupp.single 1 y := by
  constructor
  · intro hdiv
    have hg0 : g.1 0 = 0 :=
      apply_zero_eq_zero_of_isPInfDivisible (by omega) (by omega) (fun _ ↦ by omega) hdiv
    have hgn (k : ℕ) : g.1 (k + 2) = 0 :=
      apply_add_two_eq_zero_of_isPInfDivisible (by omega) (by omega) hdiv
    obtain ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hg0_eq, hg1_eq, hgn_eq⟩ := g.2
    have hd_int : finsuppTotalSum d ∈ intLatticeSubgroup :=
      finsuppTotalSum_mem_intLatticeSubgroup_of_add_eq_zero T hb hd
        fun k ↦ (hgn_eq k).symm.trans (hgn k)
    have hc_p0 : c ∈ zInvPSubgroup primeP0 ⊤ := by
      have hc_eq : c = -(a₀ + finsuppTotalSum d) := by
        apply eq_neg_of_add_eq_zero_right
        calc a₀ + finsuppTotalSum d + c = a₀ + c + finsuppTotalSum d := by abel
          _ = 0 := hg0_eq.symm.trans hg0
      rw [hc_eq]
      exact (zInvPSubgroup primeP0 ⊤).neg_mem
        ((zInvPSubgroup primeP0 ⊤).add_mem ha₀
          (intLatticeSubgroup_le_zInvPSubgroup primeP0 hd_int))
    have hc_int : c ∈ intLatticeSubgroup :=
      mem_intLatticeSubgroup_of_zInvPSubgroup_coprime (coprime_nthPrime_of_ne (by omega)) hc hc_p0
    have hg1_mem : g.1 1 ∈ zInvPSubgroup primeP1 ⊤ := by
      rw [hg1_eq]
      exact (zInvPSubgroup primeP1 ⊤).add_mem ha₁
        (intLatticeSubgroup_le_zInvPSubgroup primeP1 hc_int)
    exact ⟨g.1 1, hg1_mem, finsupp_eq_single_one hg0 hgn⟩
  · rintro ⟨y, hy, hgy⟩ m
    obtain ⟨w, hw, hmw⟩ := exists_pow_nsmul_mem_zInvPSubgroup (nthPrime_ne_zero 1) hy m
    refine ⟨⟨Finsupp.single 1 w, single_one_mem_tfabSubgroup T hw⟩, ?_⟩
    apply Subtype.ext
    change (primeP1 ^ m : ℕ) • Finsupp.single 1 w = g.1
    rw [Finsupp.smul_single, hmw, hgy]

/-- Characterization of $p_2^\infty G(T)$:
$p_2^\infty G(T) = \{\mathrm{single}\; 0\; c + \mathrm{single}\; 1\; c : c \in
\mathbb{Z}[1/p_2] F\}$. -/
theorem isPInfDivisible_primeP2_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (g : tfabSubgroup T) :
    IsPInfDivisible primeP2 g ↔
      ∃ c ∈ zInvPSubgroup primeP2 ⊤, g.1 = Finsupp.single 0 c + Finsupp.single 1 c := by
  constructor
  · intro hdiv
    have hgn (k : ℕ) : g.1 (k + 2) = 0 :=
      apply_add_two_eq_zero_of_isPInfDivisible (by omega) (by omega) hdiv
    have hg01 : g.1 0 = g.1 1 := by
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_pow_nsmul_isCoprimeCleared (nthPrime_one_lt 2) fun m ↦ ?_
      obtain ⟨h, hhm⟩ := hdiv m
      obtain ⟨a₀, a₁, c, b, d, ha₀, ha₁, -, -, hd, hh0, hh1, -⟩ := h.2
      have hm0 : (primeP2 ^ m : ℕ) • h.1 0 = g.1 0 :=
        by simpa using DFunLike.congr_fun (congrArg Subtype.val hhm) 0
      have hm1 : (primeP2 ^ m : ℕ) • h.1 1 = g.1 1 :=
        by simpa using DFunLike.congr_fun (congrArg Subtype.val hhm) 1
      refine ⟨h.1 0 - h.1 1, by rw [nsmul_sub, hm0, hm1], ?_⟩
      have hsub : h.1 0 - h.1 1 = a₀ - a₁ + finsuppTotalSum d := by
        rw [hh0, hh1]; abel
      rw [hsub]
      exact ((isCoprimeCleared_of_mem_zInvPSubgroup
        (coprime_nthPrime_of_ne (by omega)) ha₀).sub
        (isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne (by omega)) ha₁)).add
        (isCoprimeCleared_finsuppTotalSum fun k ↦
          isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne (by omega)) (hd k))
    obtain ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hg0_eq, hg1_eq, hgn_eq⟩ := g.2
    have hd_int : finsuppTotalSum d ∈ intLatticeSubgroup :=
      finsuppTotalSum_mem_intLatticeSubgroup_of_add_eq_zero T hb hd
        fun k ↦ (hgn_eq k).symm.trans (hgn k)
    have ha_eq : a₀ + finsuppTotalSum d = a₁ := by
      have h1 : a₀ + c + finsuppTotalSum d = a₁ + c := hg0_eq.symm.trans (hg01.trans hg1_eq)
      calc a₀ + finsuppTotalSum d = (a₀ + c + finsuppTotalSum d) - c := by abel
        _ = (a₁ + c) - c := by rw [h1]
        _ = a₁ := by abel
    have ha₁_p0 : a₁ ∈ zInvPSubgroup primeP0 ⊤ := by
      rw [← ha_eq]
      exact (zInvPSubgroup primeP0 ⊤).add_mem ha₀
        (intLatticeSubgroup_le_zInvPSubgroup primeP0 hd_int)
    have ha₁_int : a₁ ∈ intLatticeSubgroup :=
      mem_intLatticeSubgroup_of_zInvPSubgroup_coprime (coprime_nthPrime_of_ne (by omega)) ha₁ ha₁_p0
    have hg0_mem : g.1 0 ∈ zInvPSubgroup primeP2 ⊤ := by
      rw [hg01, hg1_eq]
      exact (zInvPSubgroup primeP2 ⊤).add_mem
        (intLatticeSubgroup_le_zInvPSubgroup primeP2 ha₁_int) hc
    exact ⟨g.1 0, hg0_mem, finsupp_eq_pair_zero_one hg01 hgn⟩
  · rintro ⟨c, hc, hgc⟩ m
    obtain ⟨w, hw, hmw⟩ := exists_pow_nsmul_mem_zInvPSubgroup (nthPrime_ne_zero 2) hc m
    refine ⟨⟨Finsupp.single 0 w + Finsupp.single 1 w, pair_zero_one_mem_tfabSubgroup T hw⟩, ?_⟩
    apply Subtype.ext
    change (primeP2 ^ m : ℕ) • (Finsupp.single 0 w + Finsupp.single 1 w) = g.1
    rw [nsmul_add, Finsupp.smul_single, Finsupp.smul_single, hmw, hgc]

/-- Characterization of $q_n^\infty G(T)$ when each $U_k$ is a pure subgroup of $F$:
$q_n^\infty G(T) = \{\mathrm{single}\; (n + 2)\; y : y \in \mathbb{Z}[1/q_n] U_n\}$. -/
theorem isPInfDivisible_primeQ_iff {T : TaggedAbelianGroup (ℕ →₀ ℤ)}
    (hpure : ∀ k : ℕ, IsPureSubgroup (T.subgroups k)) (n : ℕ) (g : tfabSubgroup T) :
    IsPInfDivisible (primeQ n) g ↔
      ∃ y ∈ zInvPSubgroup (primeQ n) (T.subgroups n), g.1 = Finsupp.single (n + 2) y := by
  constructor
  · intro hdiv
    have hg0 : g.1 0 = 0 :=
      apply_zero_eq_zero_of_isPInfDivisible (by omega) (by omega) (fun _ ↦ by omega) hdiv
    have hg1 : g.1 1 = 0 :=
      apply_one_eq_zero_of_isPInfDivisible (by omega) (by omega) hdiv
    have hgn (k : ℕ) (hkn : k ≠ n) : g.1 (k + 2) = 0 :=
      apply_add_two_eq_zero_of_isPInfDivisible (by omega) (by omega) hdiv
    obtain ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hg0_eq, hg1_eq, hgn_eq⟩ := g.2
    have hc_int : c ∈ intLatticeSubgroup :=
      c_mem_intLatticeSubgroup_of_add_eq_zero ha₁ hc (hg1_eq.symm.trans hg1)
    have hd_erase_int : finsuppTotalSum (d.erase n) ∈ intLatticeSubgroup :=
      finsuppTotalSum_erase_mem_intLatticeSubgroup_of_add_eq_zero T n hb hd
        fun k hkn ↦ (hgn_eq k).symm.trans (hgn k hkn)
    have hdn_p0 : d n ∈ zInvPSubgroup primeP0 ⊤ := by
      have hdn_eq : d n = -(a₀ + c + finsuppTotalSum (d.erase n)) := by
        apply eq_neg_of_add_eq_zero_right
        have hsum := finsuppTotalSum_eq_add_erase d n
        calc a₀ + c + finsuppTotalSum (d.erase n) + d n
            = a₀ + c + (d n + finsuppTotalSum (d.erase n)) := by abel
          _ = a₀ + c + finsuppTotalSum d := by rw [← hsum]
          _ = 0 := hg0_eq.symm.trans hg0
      rw [hdn_eq]
      exact (zInvPSubgroup primeP0 ⊤).neg_mem
        ((zInvPSubgroup primeP0 ⊤).add_mem
          ((zInvPSubgroup primeP0 ⊤).add_mem ha₀
            (intLatticeSubgroup_le_zInvPSubgroup primeP0 hc_int))
          (intLatticeSubgroup_le_zInvPSubgroup primeP0 hd_erase_int))
    obtain ⟨u, hu, hdu⟩ := mem_image_of_mem_zInvPSubgroup_coprime (nthPrime_ne_zero _)
      (coprime_nthPrime_of_ne (by omega)) (hpure n) hdn_p0 (hd n)
    have hgn_mem : g.1 (n + 2) ∈ zInvPSubgroup (primeQ n) (T.subgroups n) := by
      rw [hgn_eq n, ← hdu]
      exact (zInvPSubgroup (primeQ n) (T.subgroups n)).add_mem (hb n)
        (intToRatFinsupp_mem_zInvPSubgroup (primeQ n) hu)
    exact ⟨g.1 (n + 2), hgn_mem, finsupp_eq_single_add_two n hg0 hg1 hgn⟩
  · rintro ⟨y, hy, hgy⟩ m
    obtain ⟨w, hw, hmw⟩ := exists_pow_nsmul_mem_zInvPSubgroup (nthPrime_ne_zero _) hy m
    refine ⟨⟨Finsupp.single (n + 2) w, single_add_two_mem_tfabSubgroup T n hw⟩, ?_⟩
    apply Subtype.ext
    change (primeQ n ^ m : ℕ) • Finsupp.single (n + 2) w = g.1
    rw [Finsupp.smul_single, hmw, hgy]

/-- Characterization of $r_n^\infty G(T)$ when each $U_k$ is a pure subgroup of $F$:
$r_n^\infty G(T) = \{\mathrm{single}\; 0\; z + \mathrm{single}\; (n + 2)\; z : z \in
\mathbb{Z}[1/r_n] U_n\}$. -/
theorem isPInfDivisible_primeR_iff {T : TaggedAbelianGroup (ℕ →₀ ℤ)}
    (hpure : ∀ k : ℕ, IsPureSubgroup (T.subgroups k)) (n : ℕ) (g : tfabSubgroup T) :
    IsPInfDivisible (primeR n) g ↔
      ∃ z ∈ zInvPSubgroup (primeR n) (T.subgroups n),
        g.1 = Finsupp.single 0 z + Finsupp.single (n + 2) z := by
  constructor
  · intro hdiv
    have hg1 : g.1 1 = 0 :=
      apply_one_eq_zero_of_isPInfDivisible (by omega) (by omega) hdiv
    have hgn (k : ℕ) (hkn : k ≠ n) : g.1 (k + 2) = 0 :=
      apply_add_two_eq_zero_of_isPInfDivisible (by omega) (by omega) hdiv
    have hg0n : g.1 0 = g.1 (n + 2) := by
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_pow_nsmul_isCoprimeCleared (nthPrime_one_lt (2 * n + 4)) fun m ↦ ?_
      obtain ⟨h, hhm⟩ := hdiv m
      obtain ⟨a₀, a₁, c, b, d, ha₀, -, hc, hb, hd, hh0, -, hhn⟩ := h.2
      have hm0 : (primeR n ^ m : ℕ) • h.1 0 = g.1 0 :=
        by simpa using DFunLike.congr_fun (congrArg Subtype.val hhm) 0
      have hmn : (primeR n ^ m : ℕ) • h.1 (n + 2) = g.1 (n + 2) :=
        by simpa using DFunLike.congr_fun (congrArg Subtype.val hhm) (n + 2)
      refine ⟨h.1 0 - h.1 (n + 2), by rw [nsmul_sub, hm0, hmn], ?_⟩
      have hsub : h.1 0 - h.1 (n + 2) = a₀ + c - b n + finsuppTotalSum (d.erase n) := by
        rw [hh0, hhn n, finsuppTotalSum_eq_add_erase d n]; abel
      rw [hsub]
      refine (((isCoprimeCleared_of_mem_zInvPSubgroup
        (coprime_nthPrime_of_ne (by omega)) ha₀).add
        (isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne (by omega)) hc)).sub
        (isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne (by omega)) (hb n))).add
        (isCoprimeCleared_finsuppTotalSum fun k ↦ ?_)
      by_cases hkn : k = n
      · subst hkn
        rw [Finsupp.erase_same]
        exact isCoprimeCleared_zero (primeR k)
      · rw [Finsupp.erase_ne hkn]
        exact isCoprimeCleared_of_mem_zInvPSubgroup (coprime_nthPrime_of_ne (by omega)) (hd k)
    obtain ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hg0_eq, hg1_eq, hgn_eq⟩ := g.2
    have hc_int : c ∈ intLatticeSubgroup :=
      c_mem_intLatticeSubgroup_of_add_eq_zero ha₁ hc (hg1_eq.symm.trans hg1)
    have hd_erase_int : finsuppTotalSum (d.erase n) ∈ intLatticeSubgroup :=
      finsuppTotalSum_erase_mem_intLatticeSubgroup_of_add_eq_zero T n hb hd
        fun k hkn ↦ (hgn_eq k).symm.trans (hgn k hkn)
    have hbn_eq : b n = a₀ + c + finsuppTotalSum (d.erase n) := by
      have h1 : a₀ + c + finsuppTotalSum d = b n + d n :=
        hg0_eq.symm.trans (hg0n.trans (hgn_eq n))
      rw [finsuppTotalSum_eq_add_erase d n] at h1
      calc b n = (b n + d n) - d n := by abel
        _ = (a₀ + c + (d n + finsuppTotalSum (d.erase n))) - d n := by rw [← h1]
        _ = a₀ + c + finsuppTotalSum (d.erase n) := by abel
    have hbn_p0 : b n ∈ zInvPSubgroup primeP0 ⊤ := by
      rw [hbn_eq]
      exact (zInvPSubgroup primeP0 ⊤).add_mem
        ((zInvPSubgroup primeP0 ⊤).add_mem ha₀
          (intLatticeSubgroup_le_zInvPSubgroup primeP0 hc_int))
        (intLatticeSubgroup_le_zInvPSubgroup primeP0 hd_erase_int)
    obtain ⟨u, hu, hbu⟩ := mem_image_of_mem_zInvPSubgroup_coprime (nthPrime_ne_zero _)
      (coprime_nthPrime_of_ne (by omega)) (hpure n) hbn_p0 (hb n)
    have hg0_mem : g.1 0 ∈ zInvPSubgroup (primeR n) (T.subgroups n) := by
      rw [hg0n, hgn_eq n, ← hbu]
      exact (zInvPSubgroup (primeR n) (T.subgroups n)).add_mem
        (intToRatFinsupp_mem_zInvPSubgroup (primeR n) hu) (hd n)
    exact ⟨g.1 0, hg0_mem, finsupp_eq_pair_zero_add_two n hg0n hg1 hgn⟩
  · rintro ⟨z, hz, hgz⟩ m
    obtain ⟨w, hw, hmw⟩ := exists_pow_nsmul_mem_zInvPSubgroup (nthPrime_ne_zero _) hz m
    refine ⟨⟨Finsupp.single 0 w + Finsupp.single (n + 2) w,
      pair_zero_add_two_mem_tfabSubgroup T n hw⟩, ?_⟩
    apply Subtype.ext
    change (primeR n ^ m : ℕ) • (Finsupp.single 0 w + Finsupp.single (n + 2) w) = g.1
    rw [nsmul_add, Finsupp.smul_single, Finsupp.smul_single, hmw, hgz]

/-- Recovery of the integer lattice $F$ inside $G(T)$:
$p_0^\infty G(T) \cap (p_1^\infty G(T) + p_2^\infty G(T)) = \{\mathrm{single}\; 0\; (\iota(u)) :
u \in F\}$. -/
theorem isPInfDivisible_lattice_iff (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (g : tfabSubgroup T) :
    (IsPInfDivisible primeP0 g ∧
      ∃ g₁ g₂ : tfabSubgroup T,
        IsPInfDivisible primeP1 g₁ ∧ IsPInfDivisible primeP2 g₂ ∧ g = g₁ + g₂) ↔
      ∃ u : ℕ →₀ ℤ, g.1 = Finsupp.single 0 (intToRatFinsupp u) := by
  constructor
  · rintro ⟨h0, g₁, g₂, h1, h2, hsum⟩
    obtain ⟨x, hx, hgx⟩ := (isPInfDivisible_primeP0_iff T g).1 h0
    obtain ⟨y, -, hg₁y⟩ := (isPInfDivisible_primeP1_iff T g₁).1 h1
    obtain ⟨c, hc, hg₂c⟩ := (isPInfDivisible_primeP2_iff T g₂).1 h2
    have hxc : x = c := by
      have h0_eq := DFunLike.congr_fun (congrArg Subtype.val hsum) 0
      simpa [hgx, hg₁y, hg₂c] using h0_eq
    have hx_int : x ∈ intLatticeSubgroup :=
      mem_intLatticeSubgroup_of_zInvPSubgroup_coprime (coprime_nthPrime_of_ne (by omega))
        hx (hxc.symm ▸ hc)
    obtain ⟨u, rfl⟩ := mem_intLatticeSubgroup_iff.1 hx_int
    exact ⟨u, hgx⟩
  · rintro ⟨u, hgu⟩
    have hu_p0 : intToRatFinsupp u ∈ zInvPSubgroup primeP0 ⊤ :=
      intToRatFinsupp_mem_zInvPSubgroup primeP0 trivial
    have hu_p1 : -intToRatFinsupp u ∈ zInvPSubgroup primeP1 ⊤ :=
      (zInvPSubgroup primeP1 ⊤).neg_mem (intToRatFinsupp_mem_zInvPSubgroup primeP1 trivial)
    have hu_p2 : intToRatFinsupp u ∈ zInvPSubgroup primeP2 ⊤ :=
      intToRatFinsupp_mem_zInvPSubgroup primeP2 trivial
    refine ⟨(isPInfDivisible_primeP0_iff T g).2 ⟨intToRatFinsupp u, hu_p0, hgu⟩,
      ⟨Finsupp.single 1 (-intToRatFinsupp u), single_one_mem_tfabSubgroup T hu_p1⟩,
      ⟨Finsupp.single 0 (intToRatFinsupp u) + Finsupp.single 1 (intToRatFinsupp u),
        pair_zero_one_mem_tfabSubgroup T hu_p2⟩,
      (isPInfDivisible_primeP1_iff T _).2 ⟨-intToRatFinsupp u, hu_p1, rfl⟩,
      (isPInfDivisible_primeP2_iff T _).2 ⟨intToRatFinsupp u, hu_p2, rfl⟩, ?_⟩
    apply Subtype.ext
    change g.1 = Finsupp.single 1 (-intToRatFinsupp u) +
      (Finsupp.single 0 (intToRatFinsupp u) + Finsupp.single 1 (intToRatFinsupp u))
    rw [hgu]
    ext m
    simp

/-- Recovery of the $n$-th pure subgroup $U_n$ inside $G(T)$:
$p_0^\infty G(T) \cap (q_n^\infty G(T) + r_n^\infty G(T)) = \{\mathrm{single}\; 0\; (\iota(u)) :
u \in U_n\}$. -/
theorem isPInfDivisible_subgroup_iff {T : TaggedAbelianGroup (ℕ →₀ ℤ)}
    (hpure : ∀ k : ℕ, IsPureSubgroup (T.subgroups k)) (n : ℕ) (g : tfabSubgroup T) :
    (IsPInfDivisible primeP0 g ∧
      ∃ g₁ g₂ : tfabSubgroup T,
        IsPInfDivisible (primeQ n) g₁ ∧ IsPInfDivisible (primeR n) g₂ ∧ g = g₁ + g₂) ↔
      ∃ u ∈ T.subgroups n, g.1 = Finsupp.single 0 (intToRatFinsupp u) := by
  constructor
  · rintro ⟨h0, g₁, g₂, h1, h2, hsum⟩
    obtain ⟨x, hx, hgx⟩ := (isPInfDivisible_primeP0_iff T g).1 h0
    obtain ⟨y, -, hg₁y⟩ := (isPInfDivisible_primeQ_iff hpure n g₁).1 h1
    obtain ⟨z, hz, hg₂z⟩ := (isPInfDivisible_primeR_iff hpure n g₂).1 h2
    have hxz : x = z := by
      have h0_eq := DFunLike.congr_fun (congrArg Subtype.val hsum) 0
      have hne : n + 2 ≠ 0 := by omega
      have h10 : (Finsupp.single (n + 2) y : ℕ →₀ (ℕ →₀ ℚ)) 0 = 0 := by
        rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
      simpa [hgx, hg₁y, hg₂z, h10] using h0_eq
    obtain ⟨u, hu, rfl⟩ := mem_image_of_mem_zInvPSubgroup_coprime (nthPrime_ne_zero _)
      (coprime_nthPrime_of_ne (by omega)) (hpure n) hx (hxz.symm ▸ hz)
    exact ⟨u, hu, hgx⟩
  · rintro ⟨u, hu, hgu⟩
    have hu_p0 : intToRatFinsupp u ∈ zInvPSubgroup primeP0 ⊤ :=
      intToRatFinsupp_mem_zInvPSubgroup primeP0 trivial
    have hu_qn : -intToRatFinsupp u ∈ zInvPSubgroup (primeQ n) (T.subgroups n) :=
      (zInvPSubgroup (primeQ n) (T.subgroups n)).neg_mem
        (intToRatFinsupp_mem_zInvPSubgroup (primeQ n) hu)
    have hu_rn : intToRatFinsupp u ∈ zInvPSubgroup (primeR n) (T.subgroups n) :=
      intToRatFinsupp_mem_zInvPSubgroup (primeR n) hu
    refine ⟨(isPInfDivisible_primeP0_iff T g).2 ⟨intToRatFinsupp u, hu_p0, hgu⟩,
      ⟨Finsupp.single (n + 2) (-intToRatFinsupp u),
        single_add_two_mem_tfabSubgroup T n hu_qn⟩,
      ⟨Finsupp.single 0 (intToRatFinsupp u) + Finsupp.single (n + 2) (intToRatFinsupp u),
        pair_zero_add_two_mem_tfabSubgroup T n hu_rn⟩,
      (isPInfDivisible_primeQ_iff hpure n _).2 ⟨-intToRatFinsupp u, hu_qn, rfl⟩,
      (isPInfDivisible_primeR_iff hpure n _).2 ⟨intToRatFinsupp u, hu_rn, rfl⟩, ?_⟩
    apply Subtype.ext
    change g.1 = Finsupp.single (n + 2) (-intToRatFinsupp u) +
      (Finsupp.single 0 (intToRatFinsupp u) + Finsupp.single (n + 2) (intToRatFinsupp u))
    rw [hgu]
    ext m
    simp

/-! ### 2. Extension of $\bigoplus_\omega \mathbb{Z}$ automorphisms to $\bigoplus_\omega \mathbb{Q}$
and the Lemma 19 isomorphism equivalence -/

private noncomputable def ratSmulHom (w : ℕ →₀ ℚ) : ℚ →+ (ℕ →₀ ℚ) where
  toFun q := q • w
  map_zero' := zero_smul ℚ w
  map_add' q₁ q₂ := add_smul q₁ q₂ w

private noncomputable def extendRatHom (f : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ)) :
    (ℕ →₀ ℚ) →+ (ℕ →₀ ℚ) :=
  Finsupp.liftAddHom fun i : ℕ ↦ ratSmulHom (intToRatFinsupp (f (Finsupp.single i 1)))

private theorem extendRatHom_single (f : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ)) (i : ℕ) (q : ℚ) :
    extendRatHom f (Finsupp.single i q) = q • intToRatFinsupp (f (Finsupp.single i 1)) := by
  simp [extendRatHom, ratSmulHom]

private theorem extendRatHom_smul (f : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ)) (q : ℚ) (v : ℕ →₀ ℚ) :
    extendRatHom f (q • v) = q • extendRatHom f v := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add i r w _ _ ih =>
    rw [smul_add, map_add, map_add, smul_add, ih, Finsupp.smul_single,
      extendRatHom_single, extendRatHom_single, smul_eq_mul, mul_smul]

private theorem extendRatHom_intToRatFinsupp (f : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ)) (u : ℕ →₀ ℤ) :
    extendRatHom f (intToRatFinsupp u) = intToRatFinsupp (f u) := by
  have hhom : (extendRatHom f).comp intToRatFinsupp = intToRatFinsupp.comp f := by
    refine Finsupp.addHom_ext' fun i ↦ AddMonoidHom.ext_int ?_
    simp [extendRatHom_single]
  exact DFunLike.congr_fun hhom u

private theorem extendRatHom_comp (g f : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ)) (v : ℕ →₀ ℚ) :
    extendRatHom g (extendRatHom f v) = extendRatHom (g.comp f) v := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add i q w _ _ ih =>
    rw [map_add, map_add, map_add, ih, extendRatHom_single, extendRatHom_smul,
      extendRatHom_intToRatFinsupp, extendRatHom_single, AddMonoidHom.comp_apply]

private theorem extendRatHom_id (v : ℕ →₀ ℚ) :
    extendRatHom (AddMonoidHom.id (ℕ →₀ ℤ)) v = v := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add i q w _ _ ih =>
    rw [map_add, ih, extendRatHom_single, AddMonoidHom.id_apply, intToRatFinsupp_single,
      Finsupp.smul_single, Int.cast_one, smul_eq_mul, mul_one]

private theorem extendRatHom_mem_zInvPSubgroup (f : (ℕ →₀ ℤ) →+ (ℕ →₀ ℤ))
    (p : ℕ) {U₁ U₂ : AddSubgroup (ℕ →₀ ℤ)} (hU : ∀ u : ℕ →₀ ℤ, f u ∈ U₂ ↔ u ∈ U₁)
    {v : ℕ →₀ ℚ} (hv : v ∈ zInvPSubgroup p U₁) :
    extendRatHom f v ∈ zInvPSubgroup p U₂ := by
  obtain ⟨k, u, hu, hku⟩ := mem_zInvPSubgroup_iff.1 hv
  refine mem_zInvPSubgroup_iff.2 ⟨k, f u, (hU u).2 hu, ?_⟩
  rw [← map_nsmul, hku, extendRatHom_intToRatFinsupp]

private theorem finsuppTotalSum_mapRange (φ : (ℕ →₀ ℚ) →+ (ℕ →₀ ℚ))
    (d : ℕ →₀ (ℕ →₀ ℚ)) :
    finsuppTotalSum (Finsupp.mapRange.addMonoidHom φ d) = φ (finsuppTotalSum d) := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add k v w _ _ ih =>
    rw [map_add, map_add, map_add, ih, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange_single, finsuppTotalSum_single, finsuppTotalSum_single, ← map_add]

private noncomputable def mapTfabSubgroupHom {T₁ T₂ : TaggedAbelianGroup (ℕ →₀ ℤ)}
    (α : T₁.Iso T₂) : tfabSubgroup T₁ →+ tfabSubgroup T₂ where
  toFun g := ⟨Finsupp.mapRange.addMonoidHom (extendRatHom α.toAddEquiv.toAddMonoidHom) g.1, by
    obtain ⟨a₀, a₁, c, b, d, ha₀, ha₁, hc, hb, hd, hg0, hg1, hgn⟩ := g.2
    let φ : (ℕ →₀ ℚ) →+ (ℕ →₀ ℚ) := extendRatHom α.toAddEquiv.toAddMonoidHom
    let ψ : (ℕ →₀ (ℕ →₀ ℚ)) →+ (ℕ →₀ (ℕ →₀ ℚ)) := Finsupp.mapRange.addMonoidHom φ
    refine ⟨φ a₀, φ a₁, φ c, ψ b, ψ d,
      extendRatHom_mem_zInvPSubgroup α.toAddEquiv.toAddMonoidHom primeP0 (fun _ ↦ Iff.rfl) ha₀,
      extendRatHom_mem_zInvPSubgroup α.toAddEquiv.toAddMonoidHom primeP1 (fun _ ↦ Iff.rfl) ha₁,
      extendRatHom_mem_zInvPSubgroup α.toAddEquiv.toAddMonoidHom primeP2 (fun _ ↦ Iff.rfl) hc,
      fun n ↦ extendRatHom_mem_zInvPSubgroup α.toAddEquiv.toAddMonoidHom (primeQ n)
        (α.map_mem_iff n) (hb n),
      fun n ↦ extendRatHom_mem_zInvPSubgroup α.toAddEquiv.toAddMonoidHom (primeR n)
        (α.map_mem_iff n) (hd n),
      ?_, ?_, fun n ↦ ?_⟩
    · change φ (g.1 0) = φ a₀ + φ c + finsuppTotalSum (ψ d)
      rw [hg0, map_add, map_add, finsuppTotalSum_mapRange]
    · change φ (g.1 1) = φ a₁ + φ c
      rw [hg1, map_add]
    · change φ (g.1 (n + 2)) = φ (b n) + φ (d n)
      rw [hgn n, map_add]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' g₁ g₂ := Subtype.ext (map_add _ g₁.1 g₂.1)

/-- Canonical embedding
$u \mapsto \mathrm{single}\; 0\; (\iota(u))$ of $\bigoplus_\omega \mathbb{Z}$ into $G(T)$. -/
noncomputable def embedLatticeTfab (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (u : ℕ →₀ ℤ) :
    tfabSubgroup T :=
  ⟨Finsupp.single 0 (intToRatFinsupp u),
    single_zero_mem_tfabSubgroup T (intToRatFinsupp_mem_zInvPSubgroup primeP0 trivial)⟩

@[simp]
theorem embedLatticeTfab_zero (T : TaggedAbelianGroup (ℕ →₀ ℤ)) :
    embedLatticeTfab T 0 = 0 := by
  apply Subtype.ext
  change Finsupp.single 0 (intToRatFinsupp 0) = 0
  simp

@[simp]
theorem embedLatticeTfab_add (T : TaggedAbelianGroup (ℕ →₀ ℤ)) (u v : ℕ →₀ ℤ) :
    embedLatticeTfab T (u + v) = embedLatticeTfab T u + embedLatticeTfab T v := by
  apply Subtype.ext
  change Finsupp.single 0 (intToRatFinsupp (u + v)) =
    Finsupp.single 0 (intToRatFinsupp u) + Finsupp.single 0 (intToRatFinsupp v)
  rw [map_add, Finsupp.single_add]

theorem embedLatticeTfab_injective (T : TaggedAbelianGroup (ℕ →₀ ℤ)) :
    Function.Injective (embedLatticeTfab T) := by
  intro u v h
  have h0 := DFunLike.congr_fun (congrArg Subtype.val h) 0
  simp only [embedLatticeTfab, Finsupp.single_eq_same] at h0
  exact intToRatFinsupp_injective h0

/-- **Lemma 19 of `[ShU]` (Algebraic Isomorphism Equivalence, `main.tex:277-278`)**: For any two
tagged abelian groups $T_1, T_2$ on $\bigoplus_\omega \mathbb{Z}$ whose distinguished subgroups are
pure, $G(T_1) \simeq_+ G(T_2)$ as abelian groups iff $T_1 \simeq T_2$ as tagged abelian groups. -/
theorem nonempty_addEquiv_tfabSubgroup_iff {T₁ T₂ : TaggedAbelianGroup (ℕ →₀ ℤ)}
    (hpure₁ : ∀ n : ℕ, IsPureSubgroup (T₁.subgroups n))
    (hpure₂ : ∀ n : ℕ, IsPureSubgroup (T₂.subgroups n)) :
    Nonempty (tfabSubgroup T₁ ≃+ tfabSubgroup T₂) ↔ Nonempty (T₁.Iso T₂) := by
  constructor
  · rintro ⟨Φ⟩
    have hlat₁ (u : ℕ →₀ ℤ) :
        ∃ v : ℕ →₀ ℤ, (Φ (embedLatticeTfab T₁ u)).1 = Finsupp.single 0 (intToRatFinsupp v) := by
      rw [← isPInfDivisible_lattice_iff T₂]
      have hu : IsPInfDivisible primeP0 (embedLatticeTfab T₁ u) ∧
          ∃ g₁ g₂ : tfabSubgroup T₁,
            IsPInfDivisible primeP1 g₁ ∧ IsPInfDivisible primeP2 g₂ ∧
              embedLatticeTfab T₁ u = g₁ + g₂ :=
        (isPInfDivisible_lattice_iff T₁ (embedLatticeTfab T₁ u)).2 ⟨u, rfl⟩
      rcases hu with ⟨h0, g₁, g₂, h1, h2, hsum⟩
      refine ⟨(isPInfDivisible_map_iff Φ primeP0 _).2 h0, Φ g₁, Φ g₂,
        (isPInfDivisible_map_iff Φ primeP1 _).2 h1,
        (isPInfDivisible_map_iff Φ primeP2 _).2 h2, ?_⟩
      rw [← Φ.map_add, hsum]
    have hlat₂ (v : ℕ →₀ ℤ) :
        ∃ u : ℕ →₀ ℤ,
          (Φ.symm (embedLatticeTfab T₂ v)).1 = Finsupp.single 0 (intToRatFinsupp u) := by
      rw [← isPInfDivisible_lattice_iff T₁]
      have hv : IsPInfDivisible primeP0 (embedLatticeTfab T₂ v) ∧
          ∃ g₁ g₂ : tfabSubgroup T₂,
            IsPInfDivisible primeP1 g₁ ∧ IsPInfDivisible primeP2 g₂ ∧
              embedLatticeTfab T₂ v = g₁ + g₂ :=
        (isPInfDivisible_lattice_iff T₂ (embedLatticeTfab T₂ v)).2 ⟨v, rfl⟩
      rcases hv with ⟨h0, g₁, g₂, h1, h2, hsum⟩
      refine ⟨(isPInfDivisible_map_iff Φ.symm primeP0 _).2 h0, Φ.symm g₁, Φ.symm g₂,
        (isPInfDivisible_map_iff Φ.symm primeP1 _).2 h1,
        (isPInfDivisible_map_iff Φ.symm primeP2 _).2 h2, ?_⟩
      rw [← Φ.symm.map_add, hsum]
    let toFun : (ℕ →₀ ℤ) → (ℕ →₀ ℤ) := fun u ↦ Classical.choose (hlat₁ u)
    let invFun : (ℕ →₀ ℤ) → (ℕ →₀ ℤ) := fun v ↦ Classical.choose (hlat₂ v)
    have hto (u : ℕ →₀ ℤ) :
        Φ (embedLatticeTfab T₁ u) = embedLatticeTfab T₂ (toFun u) :=
      Subtype.ext (Classical.choose_spec (hlat₁ u))
    have hinv (v : ℕ →₀ ℤ) :
        Φ.symm (embedLatticeTfab T₂ v) = embedLatticeTfab T₁ (invFun v) :=
      Subtype.ext (Classical.choose_spec (hlat₂ v))
    refine ⟨{
      toAddEquiv := {
        toFun := toFun
        invFun := invFun
        left_inv := fun u ↦ by
          apply embedLatticeTfab_injective T₁
          rw [← hinv, ← hto, Φ.symm_apply_apply]
        right_inv := fun v ↦ by
          apply embedLatticeTfab_injective T₂
          rw [← hto, ← hinv, Φ.apply_symm_apply]
        map_add' := fun u₁ u₂ ↦ by
          apply embedLatticeTfab_injective T₂
          rw [← hto, embedLatticeTfab_add, Φ.map_add, hto, hto, embedLatticeTfab_add] }
      map_mem_iff' := fun n u ↦ by
        change toFun u ∈ T₂.subgroups n ↔ u ∈ T₁.subgroups n
        have hmem₁ : u ∈ T₁.subgroups n ↔
            (IsPInfDivisible primeP0 (embedLatticeTfab T₁ u) ∧
              ∃ g₁ g₂ : tfabSubgroup T₁,
                IsPInfDivisible (primeQ n) g₁ ∧ IsPInfDivisible (primeR n) g₂ ∧
                  embedLatticeTfab T₁ u = g₁ + g₂) := by
          rw [isPInfDivisible_subgroup_iff hpure₁ n]
          refine ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨u', hu', heq⟩ ↦ ?_⟩
          have h0 : embedLatticeTfab T₁ u = embedLatticeTfab T₁ u' := Subtype.ext heq
          rwa [embedLatticeTfab_injective T₁ h0]
        have hmem₂ : toFun u ∈ T₂.subgroups n ↔
            (IsPInfDivisible primeP0 (embedLatticeTfab T₂ (toFun u)) ∧
              ∃ g₁ g₂ : tfabSubgroup T₂,
                IsPInfDivisible (primeQ n) g₁ ∧ IsPInfDivisible (primeR n) g₂ ∧
                  embedLatticeTfab T₂ (toFun u) = g₁ + g₂) := by
          rw [isPInfDivisible_subgroup_iff hpure₂ n]
          refine ⟨fun hu ↦ ⟨toFun u, hu, rfl⟩, fun ⟨u', hu', heq⟩ ↦ ?_⟩
          have h0 : embedLatticeTfab T₂ (toFun u) = embedLatticeTfab T₂ u' := Subtype.ext heq
          rwa [embedLatticeTfab_injective T₂ h0]
        rw [hmem₁, hmem₂, ← hto]
        constructor
        · rintro ⟨h0, g₁, g₂, h1, h2, hsum⟩
          refine ⟨(isPInfDivisible_map_iff Φ primeP0 _).1 h0, Φ.symm g₁, Φ.symm g₂,
            (isPInfDivisible_map_iff Φ.symm (primeQ n) _).2 h1,
            (isPInfDivisible_map_iff Φ.symm (primeR n) _).2 h2, ?_⟩
          rw [← Φ.symm.map_add, ← hsum, Φ.symm_apply_apply]
        · rintro ⟨h0, g₁, g₂, h1, h2, hsum⟩
          refine ⟨(isPInfDivisible_map_iff Φ primeP0 _).2 h0, Φ g₁, Φ g₂,
            (isPInfDivisible_map_iff Φ (primeQ n) _).2 h1,
            (isPInfDivisible_map_iff Φ (primeR n) _).2 h2, ?_⟩
          rw [← Φ.map_add, hsum] }⟩
  · rintro ⟨α⟩
    refine ⟨{
      toFun := mapTfabSubgroupHom α
      invFun := mapTfabSubgroupHom α.symm
      left_inv := fun g ↦ by
        apply Subtype.ext
        refine Finsupp.ext fun k ↦ ?_
        change extendRatHom α.symm.toAddEquiv.toAddMonoidHom
          (extendRatHom α.toAddEquiv.toAddMonoidHom (g.1 k)) = g.1 k
        rw [extendRatHom_comp]
        have hid : α.symm.toAddEquiv.toAddMonoidHom.comp α.toAddEquiv.toAddMonoidHom =
            AddMonoidHom.id (ℕ →₀ ℤ) :=
          AddMonoidHom.ext fun x ↦ α.symm_apply_apply x
        rw [hid, extendRatHom_id]
      right_inv := fun g ↦ by
        apply Subtype.ext
        refine Finsupp.ext fun k ↦ ?_
        change extendRatHom α.toAddEquiv.toAddMonoidHom
          (extendRatHom α.symm.toAddEquiv.toAddMonoidHom (g.1 k)) = g.1 k
        rw [extendRatHom_comp]
        have hid : α.toAddEquiv.toAddMonoidHom.comp α.symm.toAddEquiv.toAddMonoidHom =
            AddMonoidHom.id (ℕ →₀ ℤ) :=
          AddMonoidHom.ext fun x ↦ α.apply_symm_apply x
        rw [hid, extendRatHom_id]
      map_add' := map_add (mapTfabSubgroupHom α) }⟩

/-! ### 3. Composed Shelah–Ulrich Reductions and Theorem 2.1 (`main.tex:257-280`) -/

/-- Full algebraic Shelah–Ulrich chain (`main.tex:275-278`): any two countable tagged abelian groups
$(M, (U_n)_n)$ and $(N, (V_n)_n)$ (with enumerations $e_1 : M \simeq \mathbb{N}$ and $e_2 : N \simeq
\mathbb{N}$) are isomorphic as tagged abelian groups iff their associated torsion-free abelian
groups $G(\mathrm{pureCover}(\mathrm{freeCover}(T_1)))$ and
$G(\mathrm{pureCover}(\mathrm{freeCover}(T_2)))$ are isomorphic as abelian groups. -/
theorem shelah_ulrich_algebraic_reduction_iff {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (T₁ : TaggedAbelianGroup M) (e₁ : M ≃ ℕ) (T₂ : TaggedAbelianGroup N) (e₂ : N ≃ ℕ) :
    Nonempty (tfabSubgroup (pureCoverTaggedGroup (freeCoverTaggedGroup T₁ e₁)) ≃+
      tfabSubgroup (pureCoverTaggedGroup (freeCoverTaggedGroup T₂ e₂))) ↔
      Nonempty (T₁.Iso T₂) := by
  rw [nonempty_addEquiv_tfabSubgroup_iff
      (isPureSubgroup_pureCoverTaggedGroup (freeCoverTaggedGroup T₁ e₁))
      (isPureSubgroup_pureCoverTaggedGroup (freeCoverTaggedGroup T₂ e₂)),
    nonempty_iso_pureCoverTaggedGroup_iff,
    nonempty_iso_freeCoverTaggedGroup_iff]

/-- Inclusion of `countableTFABSet` into `countableAbelianGroupSet`. -/
def countableTFABToAbelianGroup (x : countableTFABSet) : countableAbelianGroupSet :=
  ⟨x.1, mem_countableAbelianGroupSet_iff.2 (mem_countableTFABSet_iff.1 x.2).1⟩

theorem continuous_countableTFABToAbelianGroup : Continuous countableTFABToAbelianGroup :=
  Continuous.subtype_mk continuous_subtype_val _

/-- The class $\mathrm{TFAB}$ of countable torsion-free abelian groups is Borel reducible to the
class of countable abelian groups via subtype inclusion. -/
theorem borelReducible_countableTFABSet_countableAbelianGroupSet :
    (classIsoSetoid countableTFABSet).BorelReducible
      (classIsoSetoid countableAbelianGroupSet) :=
  Setoid.borelReducible_iff.2
    ⟨countableTFABToAbelianGroup, continuous_countableTFABToAbelianGroup.measurable,
      fun _ _ ↦ by rw [classIsoSetoid_rel_iff, classIsoSetoid_rel_iff]; rfl⟩

/-- If `countableTFABSet` is a Borel-complete class, then `countableAbelianGroupSet` is also a
Borel-complete class and their isomorphism relations are Borel bireducible. -/
theorem isBorelCompleteClass_countableAbelianGroupSet_of_countableTFABSet
    (hTFAB : IsBorelCompleteClass countableTFABSet) :
    IsBorelCompleteClass countableAbelianGroupSet ∧
      (classIsoSetoid countableTFABSet).BorelBireducible
        (classIsoSetoid countableAbelianGroupSet) := by
  have hAb : IsBorelCompleteClass countableAbelianGroupSet :=
    hTFAB.of_borelReducible measurableSet_countableAbelianGroupSet
      isIsoInvariantSet_countableAbelianGroupSet
      borelReducible_countableTFABSet_countableAbelianGroupSet
  exact ⟨hAb, hTFAB.borelBireducible hAb⟩

end Papers.arxiv_2202_07452
