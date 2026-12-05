module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Aracena, Florian Bridoux, Luis Gómez,
   Lilian Salinas, "Complexity of limit cycles with block-sequential update schedules in
   conjunctive networks", arXiv:2203.11361, https://arxiv.org/abs/2203.11361. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11361.ParallelDynamics
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Limit-Cycle Existence, Landau's Function, and Prime-Power Characterization

Continuation of Section 3 of `arXiv:2203.11361`:

## Main results

* `Papers.arxiv_2203_11361.walkLen_pigeonhole_ntscc`: every walk of length `L ≥ |V|` passes
  through a non-trivial SCC within distance `|V|` of its endpoint.
* `Papers.arxiv_2203_11361.exists_limitCycle_of_dvd_cyclicity_ntscc`: general construction of
  a limit cycle of length `k` whenever `k ∣ c(H)` for some non-trivial SCC `H`.
* `Papers.arxiv_2203_11361.lemma_plce_unique_ntscc`, `Papers.arxiv_2203_11361.lemma_plce`:
  Lemma `lem:plce` (`Φ_k(f) ≠ ∅ ↔ k ∣ c(H)`).
* `Papers.arxiv_2203_11361.cor_prime`, `Papers.arxiv_2203_11361.cor_landau`: Corollaries
  `cor:prime` and `cor:landau` (no prime divisor `> n`; maximum limit-cycle length is `L(n)`).
* `Papers.arxiv_2203_11361.prop_power_of_prime`, `Papers.arxiv_2203_11361.prop_primes`:
  Propositions `prop:power_of_prime` and `prop:primes`.
-/

public section

namespace Papers.arxiv_2203_11361

/-! ### Construction of limit cycles from a divisor of `c(H)` -/

/-- Extract the vertices of a walk of length `m` as a list of length `m + 1`. -/
private theorem walkLen_to_list {V : Type*} {R : V → V → Prop} {a b : V} {m : ℕ}
    (hw : WalkLen R a b m) :
    ∃ (l : List V) (hlen : l.length = m + 1), l[0]'(by omega) = a ∧
      l[m]'(by omega) = b ∧
      (∀ i : ℕ, (hi : i + 1 < l.length) → R l[i] l[i + 1]) := by
  induction hw with
  | nil u =>
    exact ⟨[u], rfl, rfl, rfl, fun _ hi => by simp at hi⟩
  | @cons x y z n hxy hyz ih =>
    obtain ⟨l, hlen, h0, hlast, hadj⟩ := ih
    refine ⟨x :: l, by simp [hlen], rfl, by simpa using hlast, ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      rw [h0]; exact hxy
    | succ i' =>
      simp only [List.getElem_cons_succ]
      exact hadj i' (by simp only [List.length_cons] at hi; omega)

private theorem walkLen_sublist {V : Type*} {R : V → V → Prop} {l : List V}
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → R l[i] l[i + 1]) :
    ∀ {i j : ℕ} (hi : i ≤ j) (hj : j < l.length),
      WalkLen R (l[i]'(by omega)) (l[j]'hj) (j - i) := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp only [add_zero, tsub_self]; exact .nil _
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hstep := hadj (i + d) (by omega)
    simpa [Nat.add_assoc] using hprev.snoc hstep

private theorem walkLen_split {V : Type*} {R : V → V → Prop} {a b : V} {p q : ℕ}
    (hw : WalkLen R a b (p + q)) :
    ∃ z : V, WalkLen R a z p ∧ WalkLen R z b q := by
  induction p generalizing a with
  | zero => simp only [Nat.zero_add] at hw; exact ⟨a, .nil a, hw⟩
  | succ p ih =>
    rw [Nat.succ_add] at hw
    cases hw with
    | cons h1 h2 =>
      obtain ⟨z, hz1, hz2⟩ := ih h2
      exact ⟨z, .cons h1 hz1, hz2⟩

/-- Pigeonhole split: in any finite digraph with `n` vertices, every walk of length `L ≥ n`
passes through a vertex `h` belonging to a non-trivial SCC at distance `d ≤ n` from the endpoint. -/
theorem walkLen_pigeonhole_ntscc {V : Type*} [Fintype V] {D : Digraph V} {w u : V} {L : ℕ}
    (hL : Fintype.card V ≤ L) (hw : WalkLen D.Adj w u L) :
    ∃ h : V, Relation.TransGen D.Adj h h ∧ ∃ d ≤ Fintype.card V,
      WalkLen D.Adj w h (L - d) ∧ WalkLen D.Adj h u d := by
  set n := Fintype.card V
  have hsplit_eq : L = (L - n) + n := (Nat.sub_add_cancel hL).symm
  obtain ⟨mid, hpre, hsuf⟩ := walkLen_split (hsplit_eq ▸ hw)
  obtain ⟨l, hlen, hl0, hln, hadj⟩ := walkLen_to_list hsuf
  have hnotinj : ¬Function.Injective (fun i : Fin (n + 1) => l[i.val]'(by omega)) := fun hinj => by
    have := Fintype.card_le_of_injective _ hinj
    simp [n] at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  have hab : ∃ (a b : ℕ) (_ : a < b) (hb : b < n + 1),
      l[a]'(by omega) = l[b]'(by omega) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨i.val, j.val, h, j.isLt, hij⟩
    · exact ⟨j.val, i.val, h, i.isLt, hij.symm⟩
  obtain ⟨a, b, hlt', hb, hlab⟩ := hab
  have hcycle_walk : WalkLen D.Adj (l[b]'(by omega)) (l[b]'(by omega)) (b - a) := by
    have h1 := walkLen_sublist hadj (le_of_lt hlt') (by omega)
    rwa [hlab] at h1
  have htrans : Relation.TransGen D.Adj (l[b]'(by omega)) (l[b]'(by omega)) :=
    transGen_iff_exists_walkLen_pos.mpr ⟨b - a, by omega, hcycle_walk⟩
  have hmid_b : WalkLen D.Adj mid (l[b]'(by omega)) b := by
    simpa [hl0] using walkLen_sublist hadj (Nat.zero_le b) (by omega)
  have hb_u : WalkLen D.Adj (l[b]'(by omega)) u (n - b) := by
    have := walkLen_sublist hadj (show b ≤ n by omega) (by omega)
    simpa [hln] using this
  have hLsub : L - (n - b) = L - n + b := by omega
  refine ⟨l[b]'(by omega), htrans, n - b, Nat.sub_le n b, ?_, hb_u⟩
  rw [hLsub]
  exact hpre.trans hmid_b

/-- **General construction**: for ANY digraph `D`, ANY non-trivial SCC `H` of `D`, and ANY
positive divisor `k` of `c(H)`, there exists a configuration in `Φ_k(conjunctiveFun D)`. -/
theorem exists_limitCycle_of_dvd_cyclicity_ntscc {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] {H : Set V} (hH : IsNonTrivialSCC D H) {k : ℕ} (hk : 0 < k)
    (hdvd : k ∣ cyclicity D H) :
    (limitCycleSet (conjunctiveFun D) k).Nonempty := by
  classical
  let f := conjunctiveFun D
  obtain ⟨h₀, hh₀, htr, hHeq⟩ := hH
  have hH' : IsNonTrivialSCC D H := ⟨h₀, hh₀, htr, hHeq⟩
  obtain ⟨P, hPsurj, hParc⟩ := isCyclicallyPartite_of_dvd_cyclicity hH' hk hdvd
  let U : Set V := {v | ¬Relation.ReflTransGen D.Adj h₀ v}
  let x₀ : V → Bool := fun v =>
    if v ∈ H then decide ((P v).val = 0)
    else if v ∈ U then true
    else false
  have hU_true : ∀ t : ℕ, ∀ v ∈ U, (f^[t] x₀) v = true := by
    intro t
    induction t with
    | zero =>
      intro v hv
      have hvH : v ∉ H := fun h => hv (by rw [hHeq] at h; exact h.1)
      simp [x₀, hvH, hv]
    | succ t ih =>
      intro v hv
      rw [Function.iterate_succ_apply', conjunctiveFun_eq_true]
      intro w hwv
      exact ih w (fun hw => hv (hw.tail hwv))
  have hH_rot : ∀ t : ℕ, ∀ v ∈ H, (f^[t] x₀) v = decide ((P v).val = t % k) := by
    intro t
    induction t with
    | zero =>
      intro v hv
      simp only [Function.iterate_zero, id_eq, x₀, hv, ↓reduceIte, Nat.zero_mod]
      rfl
    | succ t ih =>
      intro v hv
      rw [Function.iterate_succ_apply']
      have hpred := ntscc_exists_pred hH' hv
      have hiff : (∀ w : V, D.Adj w v → (f^[t] x₀) w = true) ↔ (P v).val = (t + 1) % k := by
        constructor
        · intro hall
          obtain ⟨w, hwH, hwv⟩ := hpred
          have hwt := hall w hwv
          rw [ih w hwH, decide_eq_true_eq] at hwt
          rw [hParc w hwH v hv hwv, hwt, Nat.mod_add_mod]
        · intro hPv w hwv
          by_cases hwH : w ∈ H
          · rw [ih w hwH, decide_eq_true_eq]
            have heq := hParc w hwH v hv hwv
            rw [hPv] at heq
            have h1 : ((P w).val + 1) % k = (t % k + 1) % k := by
              rw [← heq, Nat.mod_add_mod]
            have hlt1 : (P w).val < k := (P w).isLt
            have hlt2 : t % k < k := Nat.mod_lt t hk
            by_cases ha : (P w).val + 1 < k <;> by_cases hb : t % k + 1 < k
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
            · rw [Nat.mod_eq_of_lt ha, show t % k + 1 = k by omega, Nat.mod_self] at h1; omega
            · rw [Nat.mod_eq_of_lt hb, show (P w).val + 1 = k by omega, Nat.mod_self] at h1; omega
            · omega
          · have hwU : w ∈ U := fun hreach => hwH (by
              rw [hHeq] at hv ⊢; exact ⟨hreach, (Relation.ReflTransGen.single hwv).trans hv.2⟩)
            exact hU_true t w hwU
      cases hval : decide ((P v).val = (t + 1) % k) with
      | true => rw [conjunctiveFun_eq_true]; exact hiff.mpr (of_decide_eq_true hval)
      | false =>
        rw [conjunctiveFun_eq_false]
        have hnot : ¬(∀ w : V, D.Adj w v → (f^[t] x₀) w = true) :=
          fun hall => absurd (hiff.mp hall) (of_decide_eq_false hval)
        push Not at hnot
        obtain ⟨w, hwv, hfw⟩ := hnot
        exact ⟨w, hwv, Bool.eq_false_iff.mpr hfw⟩
  have hR_false : ∀ t : ℕ, ∀ v : V, Relation.TransGen D.Adj v v → v ∉ H → v ∉ U →
      (f^[t] x₀) v = false := by
    intro t
    induction t with
    | zero => intro v _ hvH hvU; simp [x₀, hvH, hvU]
    | succ t ih =>
      intro v hvv hvH hvU
      rw [Function.iterate_succ_apply', conjunctiveFun_eq_false]
      have hpred : ∃ w : V, Relation.TransGen D.Adj w w ∧ SameSCC D v w ∧ D.Adj w v := by
        cases hvv with
        | single h => exact ⟨v, .single h, ⟨.refl, .refl⟩, h⟩
        | @tail w _ h1 h2 =>
          exact ⟨w, Relation.TransGen.head h2 h1, ⟨h1.to_reflTransGen, .single h2⟩, h2⟩
      obtain ⟨w, hww, hvw, hwv⟩ := hpred
      have hwH : w ∉ H := fun h => hvH (by
        rw [hHeq] at h ⊢; exact ⟨h.1.trans hvw.2, hvw.1.trans h.2⟩)
      have hwU : w ∉ U := fun h => hvU (fun hr => h (hr.trans hvw.1))
      exact ⟨w, hwv, ih w hww hwH hwU⟩
  set n := Fintype.card V
  let y := f^[n * k] x₀
  have hnk_ge : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  have hntscc_per : ∀ (h : V) (d : ℕ), Relation.TransGen D.Adj h h → d ≤ n →
      (f^[n * k + k - d] x₀) h = (f^[n * k - d] x₀) h := by
    intro h d hhh hd
    by_cases hhH : h ∈ H
    · rw [hH_rot _ h hhH, hH_rot _ h hhH]
      congr 1
      rw [show n * k + k - d = (n * k - d) + k by omega, Nat.add_mod_right]
    · by_cases hhU : h ∈ U
      · rw [hU_true _ h hhU, hU_true _ h hhU]
      · rw [hR_false _ h hhh hhH hhU, hR_false _ h hhh hhH hhU]
  have hfy : f^[k] y = y := by
    funext u
    have hiff_false : (f^[n * k + k] x₀) u = false ↔ (f^[n * k] x₀) u = false := by
      have hgen : ∀ L : ℕ, n ≤ L → ((f^[L] x₀) u = false ↔
          ∃ h : V, Relation.TransGen D.Adj h h ∧ ∃ d ≤ n, WalkLen D.Adj h u d ∧
            (f^[L - d] x₀) h = false) := by
        intro L hL
        rw [conjunctiveFun_iterate_eq_false]
        constructor
        · rintro ⟨w, hwu, hxw⟩
          obtain ⟨h, hhh, d, hd, hwh, hhu⟩ := walkLen_pigeonhole_ntscc hL hwu
          exact ⟨h, hhh, d, hd, hhu,
            (conjunctiveFun_iterate_eq_false D x₀ (L - d) h).mpr ⟨w, hwh, hxw⟩⟩
        · rintro ⟨h, -, d, hd, hhu, hfh⟩
          obtain ⟨w, hwh, hxw⟩ := (conjunctiveFun_iterate_eq_false D x₀ (L - d) h).mp hfh
          have hwu := hwh.trans hhu
          rw [Nat.sub_add_cancel (hd.trans hL)] at hwu
          exact ⟨w, hwu, hxw⟩
      rw [hgen (n * k + k) (by omega), hgen (n * k) hnk_ge]
      refine exists_congr fun h => and_congr_right fun hhh =>
        exists_congr fun d => and_congr_right fun hd => and_congr_right fun _ => ?_
      rw [hntscc_per h d hhh hd]
    have hstep : f^[k] y u = (f^[n * k + k] x₀) u := by
      simp only [y, ← Function.iterate_add_apply, Nat.add_comm]
    rw [hstep]
    change (f^[n * k + k] x₀) u = (f^[n * k] x₀) u
    cases h1 : (f^[n * k + k] x₀) u <;> cases h2 : (f^[n * k] x₀) u <;> simp_all
  refine ⟨y, mem_limitCycleSet_iff.mpr ⟨hk, hfy, fun r hr hrl => ?_⟩⟩
  intro hfr
  obtain ⟨v, hvH, hPv⟩ := hPsurj ⟨0, hk⟩
  have h1 : (f^[r] y) v = y v := congrFun hfr v
  have hy_v : y v = true := by
    simp only [y, hH_rot _ v hvH, hPv, Nat.mul_mod_left, decide_true]
  have hfry_v : (f^[r] y) v = false := by
    have : f^[r] y = f^[n * k + r] x₀ := by
      simp only [y, ← Function.iterate_add_apply, Nat.add_comm]
    rw [this, hH_rot _ v hvH, hPv]
    have hmod : (n * k + r) % k = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrl]
    rw [hmod]
    exact decide_eq_false (by omega : ¬((0 : ℕ) = r))
  simp [hy_v, hfry_v] at h1

/-- **Lemma (`lem:plce`, unique non-trivial SCC form)**: if `D` has a unique non-trivial SCC `H`
with cyclicity `ℓ`, then for every `k > 0`, `Φ_k(conjunctiveFun D) ≠ ∅ ↔ k ∣ ℓ`. -/
theorem lemma_plce_unique_ntscc {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {H : Set V} (hH : IsNonTrivialSCC D H)
    (huniq : ∀ u : V, Relation.TransGen D.Adj u u → u ∈ H) {k : ℕ} (hk : 0 < k) :
    (limitCycleSet (conjunctiveFun D) k).Nonempty ↔ k ∣ cyclicity D H := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have hloc := lemma_local_period D hx
    obtain ⟨u₀, hu₀, htr, hHeq⟩ := hH
    have hH' : IsNonTrivialSCC D H := ⟨u₀, hu₀, htr, hHeq⟩
    have hsub : ∀ u : V, Relation.TransGen D.Adj u u → {v | SameSCC D u v} = H := by
      intro u hu
      have hsu : SameSCC D u₀ u := by
        have huH := huniq u hu
        rwa [hHeq] at huH
      ext v
      rw [hHeq]
      exact ⟨fun h => ⟨hsu.1.trans h.1, h.2.trans hsu.2⟩,
        fun h => ⟨hsu.2.trans h.1, h.2.trans hsu.1⟩⟩
    have hlcm_eq : (Finset.univ.filter (fun u : V => Relation.TransGen D.Adj u u)).lcm
        (fun u => subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x) =
        subsetMinimalPeriod (conjunctiveFun D) H x := by
      refine Nat.dvd_antisymm ?_ ?_
      · refine Finset.lcm_dvd fun u hu => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rw [hsub u hu]
      · have hu₀_mem : u₀ ∈ Finset.univ.filter (fun u : V => Relation.TransGen D.Adj u u) := by
          simp [htr]
        have := Finset.dvd_lcm (f := fun u =>
          subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x) hu₀_mem
        rwa [hsub u₀ htr] at this
    rw [hloc, hlcm_eq]
    exact (prop_ntscc_en9 hH' (mem_periodicSet_of_mem_limitCycleSet hx)).1
  · exact exists_limitCycle_of_dvd_cyclicity_ntscc D hH hk

/-- **Lemma (`lem:plce`, strongly connected form)**: for any strongly connected non-trivial
digraph `D`, `(limitCycleSet (conjunctiveFun D) k).Nonempty ↔ k ∣ cyclicity D Set.univ`
for every `k > 0`. -/
theorem lemma_plce {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (hSC : IsStronglyConnected D) (hNT : IsNonTrivial D) {k : ℕ} (hk : 0 < k) :
    (limitCycleSet (conjunctiveFun D) k).Nonempty ↔ k ∣ cyclicity D Set.univ := by
  obtain ⟨u, v, huv⟩ := hNT
  have hH : IsNonTrivialSCC D Set.univ :=
    ⟨u, Set.mem_univ u, Relation.TransGen.head' huv (hSC v u),
      Set.ext fun w => ⟨fun _ => ⟨hSC u w, hSC w u⟩, fun _ => trivial⟩⟩
  exact lemma_plce_unique_ntscc D hH (fun _ _ => Set.mem_univ _) hk

/-! ### Corollaries `cor:prime`, `cor:landau`, and prime-power propositions -/

/-- **Corollary (`cor:prime`)**: for any conjunctive network on `n` vertices and any prime `p > n`,
no multiple `q` of `p` can be a limit-cycle length (`Φ_q(f) = ∅`). -/
theorem cor_prime {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {p q : ℕ} (hp : Nat.Prime p) (hpn : Fintype.card V < p) (hpq : p ∣ q) :
    limitCycleSet (conjunctiveFun D) q = ∅ := by
  classical
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hloc := lemma_local_period D hx
  have hp_dvd : p ∣ (Finset.univ.filter (fun u : V => Relation.TransGen D.Adj u u)).lcm
      (fun u => subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x) :=
    hloc ▸ hpq
  have hex : ∃ u ∈ Finset.univ.filter (fun u : V => Relation.TransGen D.Adj u u),
      p ∣ subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x := by
    revert hp_dvd
    refine Finset.induction_on (Finset.univ.filter (fun u : V => Relation.TransGen D.Adj u u))
      ?_ ?_
    · intro h
      simp only [Finset.lcm_empty] at h
      exact absurd (Nat.le_of_dvd Nat.one_pos h) (by have := hp.two_le; omega)
    · intro a s ha ih h
      rw [Finset.lcm_insert] at h
      rcases hp.dvd_mul.mp (dvd_trans h (Nat.lcm_dvd_mul _ _)) with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨u, hu, hpu⟩ := ih h2
        exact ⟨u, Finset.mem_insert_of_mem hu, hpu⟩
  obtain ⟨u, hu, hpu⟩ := hex
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have hH : IsNonTrivialSCC D {v | SameSCC D u v} := ⟨u, ⟨.refl, .refl⟩, hu, rfl⟩
  obtain ⟨-, htpos, htc, hcg, hgH, hHV⟩ :=
    prop_ntscc_en9 hH (mem_periodicSet_of_mem_limitCycleSet hx)
  have hp_le : p ≤ subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x :=
    Nat.le_of_dvd htpos hpu
  omega

/-- Helper for `cor:landau`: for any list of positive part lengths `L`, there exists a conjunctive
network on `Fin L.sum` with a limit cycle of exact length `L.foldr Nat.lcm 1`. -/
private theorem exists_conjunctive_limitCycle_of_list (L : List ℕ) (hL : ∀ m ∈ L, 0 < m) :
    ∃ (D : Digraph (Fin L.sum)) (_ : DecidableRel D.Adj),
      (limitCycleSet (conjunctiveFun D) (L.foldr Nat.lcm 1)).Nonempty := by
  classical
  induction L with
  | nil =>
    let D : Digraph (Fin 0) := ⟨fun i => Fin.elim0 i⟩
    refine ⟨D, inferInstance, fun i => Fin.elim0 i, mem_limitCycleSet_iff.mpr ?_⟩
    exact ⟨by simp, funext fun i => Fin.elim0 i, fun r hr hrl => by simp at hrl; omega⟩
  | cons m L ih =>
    have hm : 0 < m := hL m (List.mem_cons_self ..)
    obtain ⟨D₂, _, x₂, hx₂⟩ := ih (fun a ha => hL a (List.mem_cons_of_mem m ha))
    obtain ⟨hL2_pos, hfx₂, _⟩ := mem_limitCycleSet_iff.mp hx₂
    let D₁ : Digraph (Fin m) := ⟨fun i j => j.val = (i.val + 1) % m⟩
    let x₁ : Fin m → Bool := fun i => decide (i.val = 0)
    have hD₁_iter : ∀ t (i : Fin m), ((conjunctiveFun D₁)^[t] x₁) i = decide (i.val = t % m) := by
      intro t
      induction t with
      | zero => intro i; simp only [Function.iterate_zero, id_eq, x₁, Nat.zero_mod]; rfl
      | succ t ih₁ =>
        intro i
        rw [Function.iterate_succ_apply']
        have hadj_iff : ∀ u : Fin m, D₁.Adj u i ↔ u.val = (i.val + m - 1) % m := by
          intro u
          simp only [D₁]
          constructor
          · intro h
            have hlt1 : u.val < m := u.isLt
            by_cases hu1 : u.val + 1 < m
            · rw [Nat.mod_eq_of_lt hu1] at h
              rw [show i.val + m - 1 = u.val + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hlt1]
            · rw [show u.val + 1 = m by omega, Nat.mod_self] at h
              rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · intro h
            rw [h, Nat.mod_add_mod, show i.val + m - 1 + 1 = i.val + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        have hiff : (∀ u : Fin m, D₁.Adj u i → ((conjunctiveFun D₁)^[t] x₁) u = true) ↔
            i.val = (t + 1) % m := by
          constructor
          · intro hall
            let u₀ : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩
            have hu₀ := hall u₀ ((hadj_iff u₀).mpr rfl)
            rw [ih₁ u₀, decide_eq_true_eq] at hu₀
            have hi_eq : i.val = (u₀.val + 1) % m := by
              simp only [u₀, Nat.mod_add_mod]
              rw [show i.val + m - 1 + 1 = i.val + m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt i.isLt]
            rw [hi_eq, hu₀, Nat.mod_add_mod]
          · intro hi_eq u hu
            rw [ih₁ u, decide_eq_true_eq]
            rw [(hadj_iff u).mp hu, hi_eq, ← Nat.mod_add_mod]
            have hlt : t % m < m := Nat.mod_lt _ hm
            by_cases ht1 : t % m + 1 < m
            · rw [Nat.mod_eq_of_lt ht1, show t % m + 1 + m - 1 = t % m + m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
            · rw [show t % m + 1 = m by omega, Nat.mod_self, Nat.zero_add,
                Nat.mod_eq_of_lt (by omega)]; omega
        cases hval : decide (i.val = (t + 1) % m) with
        | true => rw [conjunctiveFun_eq_true]; exact hiff.mpr (of_decide_eq_true hval)
        | false =>
          rw [conjunctiveFun_eq_false]
          have hnot : ¬(∀ u : Fin m, D₁.Adj u i → ((conjunctiveFun D₁)^[t] x₁) u = true) :=
            fun hall => absurd (hiff.mp hall) (of_decide_eq_false hval)
          push Not at hnot
          obtain ⟨u, hu, hfu⟩ := hnot
          exact ⟨u, hu, Bool.eq_false_iff.mpr hfu⟩
    let e := finSumFinEquiv (m := m) (n := L.sum)
    let D : Digraph (Fin (m + L.sum)) :=
      ⟨fun u v => match e.symm u, e.symm v with
        | Sum.inl i, Sum.inl j => D₁.Adj i j
        | Sum.inr i, Sum.inr j => D₂.Adj i j
        | _, _ => False⟩
    let x : Fin (m + L.sum) → Bool := fun u =>
      match e.symm u with
      | Sum.inl i => x₁ i
      | Sum.inr j => x₂ j
    have hD_iter : ∀ t (u : Fin (m + L.sum)),
        ((conjunctiveFun D)^[t] x) u =
          match e.symm u with
          | Sum.inl i => ((conjunctiveFun D₁)^[t] x₁) i
          | Sum.inr j => ((conjunctiveFun D₂)^[t] x₂) j := by
      intro t
      induction t with
      | zero => intro u; rfl
      | succ t ih_t =>
        intro u
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply']
        cases hu : e.symm u with
        | inl i =>
          dsimp only
          have hiff : (∀ w, D.Adj w u → ((conjunctiveFun D)^[t] x) w = true) ↔
              (∀ w₁, D₁.Adj w₁ i → ((conjunctiveFun D₁)^[t] x₁) w₁ = true) := by
            constructor
            · intro h w₁ hw₁
              have := h (e (Sum.inl w₁)) (by simp [D, hu, hw₁])
              simpa [ih_t] using this
            · intro h w hw
              simp only [D, hu] at hw
              cases hwe : e.symm w with
              | inl w₁ => rw [hwe] at hw; simpa [ih_t, hwe] using h w₁ hw
              | inr w₂ => rw [hwe] at hw; exact False.elim hw
          cases hval : conjunctiveFun D₁ ((conjunctiveFun D₁)^[t] x₁) i with
          | true =>
            rw [conjunctiveFun_eq_true]
            exact hiff.mpr ((conjunctiveFun_eq_true D₁ _ i).mp hval)
          | false =>
            rw [conjunctiveFun_eq_false]
            obtain ⟨w₁, hw₁, hfw₁⟩ := (conjunctiveFun_eq_false D₁ _ i).mp hval
            exact ⟨e (Sum.inl w₁), by simp [D, hu, hw₁], by simpa [ih_t] using hfw₁⟩
        | inr j =>
          dsimp only
          have hiff : (∀ w, D.Adj w u → ((conjunctiveFun D)^[t] x) w = true) ↔
              (∀ w₂, D₂.Adj w₂ j → ((conjunctiveFun D₂)^[t] x₂) w₂ = true) := by
            constructor
            · intro h w₂ hw₂
              have := h (e (Sum.inr w₂)) (by simp [D, hu, hw₂])
              simpa [ih_t] using this
            · intro h w hw
              simp only [D, hu] at hw
              cases hwe : e.symm w with
              | inl w₁ => rw [hwe] at hw; exact False.elim hw
              | inr w₂ => rw [hwe] at hw; simpa [ih_t, hwe] using h w₂ hw
          cases hval : conjunctiveFun D₂ ((conjunctiveFun D₂)^[t] x₂) j with
          | true =>
            rw [conjunctiveFun_eq_true]
            exact hiff.mpr ((conjunctiveFun_eq_true D₂ _ j).mp hval)
          | false =>
            rw [conjunctiveFun_eq_false]
            obtain ⟨w₂, hw₂, hfw₂⟩ := (conjunctiveFun_eq_false D₂ _ j).mp hval
            exact ⟨e (Sum.inr w₂), by simp [D, hu, hw₂], by simpa [ih_t] using hfw₂⟩
    let K := Nat.lcm m (L.foldr Nat.lcm 1)
    have hK_pos : 0 < K := Nat.lcm_pos hm hL2_pos
    have hper_iff : ∀ r : ℕ, (conjunctiveFun D)^[r] x = x ↔ K ∣ r := by
      intro r
      constructor
      · intro hr
        have h1 : m ∣ r := by
          have h0 := congrFun hr (e (Sum.inl ⟨0, hm⟩))
          rw [hD_iter] at h0
          simp only [Equiv.symm_apply_apply, hD₁_iter, x, x₁, decide_true] at h0
          exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true h0).symm
        have h2 : L.foldr Nat.lcm 1 ∣ r := by
          have hfx₂_r : (conjunctiveFun D₂)^[r] x₂ = x₂ := by
            funext j
            have := congrFun hr (e (Sum.inr j))
            rw [hD_iter] at this
            simpa [x] using this
          have hmp : Function.minimalPeriod (conjunctiveFun D₂) x₂ = L.foldr Nat.lcm 1 := hx₂.2
          rw [← hmp]
          exact Function.IsPeriodicPt.minimalPeriod_dvd hfx₂_r
        exact Nat.lcm_dvd h1 h2
      · intro hKr
        funext u
        rw [hD_iter]
        cases hu : e.symm u with
        | inl i =>
          simp only [x, hu, hD₁_iter, x₁]
          rw [Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_lcm_left _ _) hKr)]
        | inr j =>
          simp only [x, hu]
          obtain ⟨q, rfl⟩ := dvd_trans (Nat.dvd_lcm_right _ _) hKr
          rw [Nat.mul_comm, iterate_mul_of_iterate_eq hfx₂]
    refine ⟨D, inferInstance, x, mem_limitCycleSet_iff.mpr
      ⟨hK_pos, (hper_iff K).mpr dvd_rfl, fun r hr hrl hfr => ?_⟩⟩
    have hK_le : K ≤ r := Nat.le_of_dvd hr ((hper_iff r).mp hfr)
    simp only [List.foldr_cons] at hrl
    omega

/-- **Corollary (`cor:landau`)**: for every `n`, the maximum length of a limit cycle of a
conjunctive network on `n` vertices equals Landau's function `landau n`. -/
theorem cor_landau (n : ℕ) :
    (∀ (D : Digraph (Fin n)) [DecidableRel D.Adj] (k : ℕ),
      (limitCycleSet (conjunctiveFun D) k).Nonempty → k ≤ landau n) ∧
    (∃ (D : Digraph (Fin n)) (_ : DecidableRel D.Adj),
      (limitCycleSet (conjunctiveFun D) (landau n)).Nonempty) := by
  classical
  constructor
  · intro D _ k ⟨x, hx⟩
    have hloc := lemma_local_period D hx
    let S := Finset.univ.filter (fun u : Fin n => Relation.TransGen D.Adj u u)
    let Q := S.image (fun u => Finset.univ.filter (fun v : Fin n => SameSCC D u v))
    let tFn : Finset (Fin n) → ℕ :=
      fun H => subsetMinimalPeriod (conjunctiveFun D) (H : Set (Fin n)) x
    have hQ_pos : ∀ H ∈ Q, 0 < tFn H := by
      intro H hHQ
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hHQ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hH : IsNonTrivialSCC D {v | SameSCC D u v} := ⟨u, ⟨.refl, .refl⟩, hu, rfl⟩
      have hset : (Finset.univ.filter (fun v : Fin n => SameSCC D u v) : Set (Fin n)) =
          {v | SameSCC D u v} := by ext v; simp
      dsimp only [tFn]; rw [hset]
      exact (prop_ntscc_en3 hH (mem_periodicSet_of_mem_limitCycleSet hx)).1
    have hQ_le_card : ∀ H ∈ Q, tFn H ≤ H.card := by
      intro H hHQ
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hHQ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hH : IsNonTrivialSCC D {v | SameSCC D u v} := ⟨u, ⟨.refl, .refl⟩, hu, rfl⟩
      have hset : (Finset.univ.filter (fun v : Fin n => SameSCC D u v) : Set (Fin n)) =
          {v | SameSCC D u v} := by ext v; simp
      obtain ⟨-, -, htc, hcg, hgH, -⟩ :=
        prop_ntscc_en9 hH (mem_periodicSet_of_mem_limitCycleSet hx)
      dsimp only [tFn]; rw [hset]
      have hcard_eq : (Finset.univ.filter (fun v : Fin n => v ∈ {w | SameSCC D u w})).card =
          (Finset.univ.filter (fun v : Fin n => SameSCC D u v)).card := rfl
      omega
    have hQ_disj : (Q : Set (Finset (Fin n))).PairwiseDisjoint id := by
      intro H₁ hH₁ H₂ hH₂ hne
      obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hH₁
      obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp hH₂
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [id_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      apply hne
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨(hv₂.1.trans hv₁.2).trans h.1, h.2.trans (hv₁.1.trans hv₂.2)⟩,
        fun h => ⟨(hv₁.1.trans hv₂.2).trans h.1, h.2.trans (hv₂.1.trans hv₁.2)⟩⟩
    have hsum_le : ∑ H ∈ Q, tFn H ≤ n := by
      calc ∑ H ∈ Q, tFn H
          ≤ ∑ H ∈ Q, H.card := Finset.sum_le_sum hQ_le_card
        _ = (Q.biUnion id).card := (Finset.card_biUnion hQ_disj).symm
        _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    let r := n - ∑ H ∈ Q, tFn H
    let parts : Multiset ℕ := Q.val.map tFn + Multiset.replicate r 1
    let p : Nat.Partition n :=
      { parts := parts
        parts_pos := by
          intro a ha
          simp only [parts, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at ha
          rcases ha with ⟨H, hH, rfl⟩ | ⟨-, rfl⟩
          · exact hQ_pos H hH
          · exact Nat.one_pos
        parts_sum := by
          simp only [parts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
          change (∑ H ∈ Q, tFn H) + r = n
          omega }
    have hk_eq_lcm : k = p.parts.toFinset.lcm id := by
      have hlcm_eq : p.parts.toFinset.lcm id = Q.lcm tFn := by
        refine Nat.dvd_antisymm ?_ ?_
        · refine Finset.lcm_dvd fun a ha => ?_
          rw [Multiset.mem_toFinset] at ha
          simp only [p, parts, Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate] at ha
          rcases ha with ⟨H, hH, rfl⟩ | ⟨-, rfl⟩
          · exact Finset.dvd_lcm hH
          · exact one_dvd _
        · refine Finset.lcm_dvd fun H hH => ?_
          have hmem : tFn H ∈ p.parts.toFinset := by
            rw [Multiset.mem_toFinset]
            exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨H, hH, rfl⟩))
          exact Finset.dvd_lcm (f := id) hmem
      rw [hlcm_eq, hloc]
      refine Nat.dvd_antisymm ?_ ?_
      · refine Finset.lcm_dvd fun u hu => ?_
        have hmem : Finset.univ.filter (fun v : Fin n => SameSCC D u v) ∈ Q :=
          Finset.mem_image_of_mem _ hu
        have hset : (Finset.univ.filter (fun v : Fin n => SameSCC D u v) : Set (Fin n)) =
            {v | SameSCC D u v} := by ext v; simp
        have hdvd := Finset.dvd_lcm (f := tFn) hmem
        dsimp only [tFn] at hdvd; rwa [hset] at hdvd
      · refine Finset.lcm_dvd fun H hHQ => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hHQ
        have hset : (Finset.univ.filter (fun v : Fin n => SameSCC D u v) : Set (Fin n)) =
            {v | SameSCC D u v} := by ext v; simp
        dsimp only [tFn]; rw [hset]
        exact Finset.dvd_lcm hu
    rw [hk_eq_lcm]
    exact Finset.le_sup (f := fun p : Nat.Partition n => p.parts.toFinset.lcm id)
      (Finset.mem_univ p)
  · have hne : (Finset.univ : Finset (Nat.Partition n)).Nonempty :=
      ⟨Nat.Partition.indiscrete n, Finset.mem_univ _⟩
    obtain ⟨p, -, hp_max⟩ :=
      Finset.exists_max_image Finset.univ (fun p : Nat.Partition n => p.parts.toFinset.lcm id) hne
    have hlandau_eq : landau n = p.parts.toFinset.lcm id :=
      le_antisymm (Finset.sup_le fun q _ => hp_max q (Finset.mem_univ q))
        (Finset.le_sup (f := fun q : Nat.Partition n => q.parts.toFinset.lcm id)
          (Finset.mem_univ p))
    let L : List ℕ := p.parts.toList
    have hL_sum : L.sum = n := by rw [Multiset.sum_toList]; exact p.parts_sum
    have hL_pos : ∀ m ∈ L, 0 < m := fun m hm => p.parts_pos (Multiset.mem_toList.mp hm)
    have hL_lcm : L.foldr Nat.lcm 1 = p.parts.toFinset.lcm id := by
      have : ∀ (l : List ℕ), l.foldr Nat.lcm 1 = l.toFinset.lcm id := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.foldr_cons, ih, List.toFinset_cons, Finset.lcm_insert]
          rfl
      rw [this L]
      congr 1; ext a; simp [L]
    obtain ⟨D₀, _, x₀, hx₀⟩ := exists_conjunctive_limitCycle_of_list L hL_pos
    rw [hL_lcm, ← hlandau_eq] at hx₀
    let e : Fin L.sum ≃ Fin n := finCongr hL_sum
    let D : Digraph (Fin n) := ⟨fun u v => D₀.Adj (e.symm u) (e.symm v)⟩
    let x : Fin n → Bool := fun u => x₀ (e.symm u)
    have hiter : ∀ t (u : Fin n), ((conjunctiveFun D)^[t] x) u =
        ((conjunctiveFun D₀)^[t] x₀) (e.symm u) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro u
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hiff : (∀ w : Fin n, D.Adj w u → ((conjunctiveFun D)^[t] x) w = true) ↔
            (∀ w₀ : Fin L.sum, D₀.Adj w₀ (e.symm u) → ((conjunctiveFun D₀)^[t] x₀) w₀ = true) := by
          constructor
          · intro h w₀ hw₀
            have := h (e w₀) (by simp [D, hw₀])
            simpa [ih] using this
          · intro h w hw; simpa [ih] using h (e.symm w) hw
        cases hval : conjunctiveFun D₀ ((conjunctiveFun D₀)^[t] x₀) (e.symm u) with
        | true =>
          rw [conjunctiveFun_eq_true]
          exact hiff.mpr ((conjunctiveFun_eq_true D₀ _ _).mp hval)
        | false =>
          rw [conjunctiveFun_eq_false]
          obtain ⟨w₀, hw₀, hfw₀⟩ := (conjunctiveFun_eq_false D₀ _ _).mp hval
          exact ⟨e w₀, by simp [D, hw₀], by simpa [ih] using hfw₀⟩
    obtain ⟨hpos, hfk, hmin⟩ := mem_limitCycleSet_iff.mp hx₀
    refine ⟨D, inferInstance, x, mem_limitCycleSet_iff.mpr ⟨hpos, ?_, fun r hr hrl hfr => ?_⟩⟩
    · funext u; rw [hiter, hfk]
    · apply hmin r hr hrl
      funext w₀
      have := congrFun hfr (e w₀)
      rw [hiter] at this
      simpa [x] using this

/-- **Proposition (`prop:power_of_prime`)**: for any prime power `k` (`IsPrimePow k`), a
conjunctive network `f = conjunctiveFun D` has a limit cycle of length `k` if and only if some
non-trivial SCC `H` of `D` has `k ∣ c(H)`. -/
theorem prop_power_of_prime {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {k : ℕ} (hk : IsPrimePow k) :
    (limitCycleSet (conjunctiveFun D) k).Nonempty ↔
      ∃ H : Set V, IsNonTrivialSCC D H ∧ k ∣ cyclicity D H := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    rw [isPrimePow_nat_iff] at hk
    obtain ⟨p, a, hp, ha, rfl⟩ := hk
    have hloc := lemma_local_period D hx
    let S := Finset.univ.filter (fun u : V => Relation.TransGen D.Adj u u)
    let g : V → ℕ := fun u => subsetMinimalPeriod (conjunctiveFun D) {v | SameSCC D u v} x
    have hex : ∃ u ∈ S, p ^ a ∣ g u := by
      by_contra hall
      push Not at hall
      have hdvd_prev : ∀ u ∈ S, g u ∣ p ^ (a - 1) := by
        intro u hu
        have hgu_dvd : g u ∣ p ^ a := by
          rw [hloc]; exact Finset.dvd_lcm (f := g) hu
        obtain ⟨b, hb_le, hgu_eq⟩ := (Nat.dvd_prime_pow hp).mp hgu_dvd
        have hne : b ≠ a := fun h => hall u hu (by rw [hgu_eq, h])
        rw [hgu_eq]
        exact Nat.pow_dvd_pow p (by omega)
      have hlcm_dvd : p ^ a ∣ p ^ (a - 1) := by
        rw [hloc]; exact Finset.lcm_dvd (f := g) hdvd_prev
      have hle : p ^ a ≤ p ^ (a - 1) := Nat.le_of_dvd (Nat.pow_pos hp.pos) hlcm_dvd
      have hlt : p ^ (a - 1) < p ^ a := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    obtain ⟨u, hu, hpa⟩ := hex
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hH : IsNonTrivialSCC D {v | SameSCC D u v} := ⟨u, ⟨.refl, .refl⟩, hu, rfl⟩
    exact ⟨{v | SameSCC D u v}, hH,
      dvd_trans hpa (prop_ntscc_en9 hH (mem_periodicSet_of_mem_limitCycleSet hx)).1⟩
  · rintro ⟨H, hH, hdvd⟩
    exact exists_limitCycle_of_dvd_cyclicity_ntscc D hH hk.pos hdvd

/-- **Proposition (`prop:primes`)**: if `H₁` and `H₂` are non-trivial strongly connected components
of `D` with a directed path from `H₁` to `H₂`, and `x ∈ periodicSet (conjunctiveFun D)`, then
either `t_{H₁} = 1`, `t_{H₂} = 1`, or `Nat.gcd t_{H₁} t_{H₂} ≠ 1`. -/
theorem prop_primes {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {H₁ H₂ : Set V} {x : V → Bool}
    (hH₁ : IsNonTrivialSCC D H₁) (hH₂ : IsNonTrivialSCC D H₂)
    (hpath : ∃ u ∈ H₁, ∃ v ∈ H₂, Relation.ReflTransGen D.Adj u v)
    (hx : x ∈ periodicSet (conjunctiveFun D)) :
    let t₁ := subsetMinimalPeriod (conjunctiveFun D) H₁ x
    let t₂ := subsetMinimalPeriod (conjunctiveFun D) H₂ x
    t₁ = 1 ∨ t₂ = 1 ∨ Nat.gcd t₁ t₂ ≠ 1 := by
  intro t₁ t₂
  by_contra h
  push Not at h
  obtain ⟨ht₁_ne, ht₂_ne, hgcd⟩ := h
  obtain ⟨ht₁_pos, ht₁_per, -⟩ := prop_ntscc_en3 hH₁ hx
  obtain ⟨ht₂_pos, ht₂_per, -⟩ := prop_ntscc_en3 hH₂ hx
  obtain ⟨P₁, hP₁_surj, -, -, hP₁_tf⟩ := prop_ntscc_en5_en6_en7 hH₁ hx
  obtain ⟨P₂, hP₂_surj, -, -, hP₂_tf⟩ := prop_ntscc_en5_en6_en7 hH₂ hx
  obtain ⟨⟨i₁, hi₁⟩, -⟩ := hP₁_tf ht₁_ne
  obtain ⟨u, huH₁, huP⟩ := hP₁_surj i₁
  have hxu : x u = false := hi₁ u huH₁ huP
  obtain ⟨-, ⟨j₂, hj₂⟩⟩ := hP₂_tf ht₂_ne
  obtain ⟨v, hvH₂, hvP⟩ := hP₂_surj j₂
  have hxv : x v = true := hj₂ v hvH₂ hvP
  obtain ⟨u₀, hu₀H₁, v₀, hv₀H₂, huv₀⟩ := hpath
  have hsc₁ : Relation.ReflTransGen D.Adj u u₀ := by
    obtain ⟨w, -, -, hw⟩ := hH₁
    rw [hw] at huH₁ hu₀H₁
    exact huH₁.2.trans hu₀H₁.1
  have hsc₂ : Relation.ReflTransGen D.Adj v₀ v := by
    obtain ⟨w, -, -, hw⟩ := hH₂
    rw [hw] at hv₀H₂ hvH₂
    exact hv₀H₂.2.trans hvH₂.1
  obtain ⟨ℓ, hwalk⟩ := reflTransGen_iff_exists_walkLen.mp ((hsc₁.trans huv₀).trans hsc₂)
  have hmul₁ : ∀ k : ℕ, ((conjunctiveFun D)^[k * t₁] x) u = false := by
    intro k
    induction k with
    | zero => simpa using hxu
    | succ k ih =>
      rw [Nat.succ_mul, ht₁_per (k * t₁) u huH₁, ih]
  have hmul₂ : ∀ k' : ℕ, ((conjunctiveFun D)^[k' * t₂] x) v = true := by
    intro k'
    induction k' with
    | zero => simpa using hxv
    | succ k' ih =>
      rw [Nat.succ_mul, ht₂_per (k' * t₂) v hvH₂, ih]
  have hbez : (t₁ : ℤ) * Nat.gcdA t₁ t₂ + (t₂ : ℤ) * Nat.gcdB t₁ t₂ = 1 := by
    have := Nat.gcd_eq_gcd_ab t₁ t₂
    rw [hgcd, Nat.cast_one] at this
    exact this.symm
  let M : ℤ := (ℓ : ℤ) * (|Nat.gcdA t₁ t₂| + |Nat.gcdB t₁ t₂|) + 1
  let kZ : ℤ := -(ℓ : ℤ) * Nat.gcdA t₁ t₂ + M * (t₂ : ℤ)
  let k'Z : ℤ := (ℓ : ℤ) * Nat.gcdB t₁ t₂ + M * (t₁ : ℤ)
  have hkZ : 0 ≤ kZ := by
    have h1 : -(ℓ : ℤ) * Nat.gcdA t₁ t₂ ≥ -(ℓ : ℤ) * |Nat.gcdA t₁ t₂| := by
      nlinarith [le_abs_self (Nat.gcdA t₁ t₂), neg_le_abs (Nat.gcdA t₁ t₂)]
    have h2 : M * (t₂ : ℤ) ≥ M := by
      have : (1 : ℤ) ≤ (t₂ : ℤ) := by exact_mod_cast ht₂_pos
      have hM : 0 ≤ M := by positivity
      nlinarith
    have h3 : 0 ≤ (ℓ : ℤ) * |Nat.gcdB t₁ t₂| := by positivity
    linarith
  have hk'Z : 0 ≤ k'Z := by
    have h1 : (ℓ : ℤ) * Nat.gcdB t₁ t₂ ≥ -(ℓ : ℤ) * |Nat.gcdB t₁ t₂| := by
      nlinarith [neg_le_abs (Nat.gcdB t₁ t₂)]
    have h2 : M * (t₁ : ℤ) ≥ M := by
      have : (1 : ℤ) ≤ (t₁ : ℤ) := by exact_mod_cast ht₁_pos
      have hM : 0 ≤ M := by positivity
      nlinarith
    have h3 : 0 ≤ (ℓ : ℤ) * |Nat.gcdA t₁ t₂| := by positivity
    linarith
  have heqZ : kZ * (t₁ : ℤ) + (ℓ : ℤ) = k'Z * (t₂ : ℤ) := by
    dsimp only [kZ, k'Z]
    linear_combination -(ℓ : ℤ) * hbez
  have heq : kZ.toNat * t₁ + ℓ = k'Z.toNat * t₂ := by
    zify
    rw [Int.toNat_of_nonneg hkZ, Int.toNat_of_nonneg hk'Z]
    exact heqZ
  have hfalse : ((conjunctiveFun D)^[kZ.toNat * t₁ + ℓ] x) v = false := by
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact (conjunctiveFun_iterate_eq_false D _ ℓ v).mpr ⟨u, hwalk, hmul₁ kZ.toNat⟩
  have htrue : ((conjunctiveFun D)^[kZ.toNat * t₁ + ℓ] x) v = true := by
    rw [heq]; exact hmul₂ k'Z.toNat
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

end Papers.arxiv_2203_11361
