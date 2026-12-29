/-
Erdos Problem #820 (minimum l with some 2 <= k < l satisfying gcd(k^n - 1, l^n - 1) = 1):
Standalone zero-Mathlib Lean 4.37.1 formalization proving the exact Fermat
lower bound (p - 1 | n => p <= H n), unboundedness of H(n), the general
common-order obstruction for H(n) = 3 (including the odd-n blockers 11 | n via
p = 23 and 23 | n via p = 47, as well as 4 | n, 6 | n, 10 | n), and the exact
upper bound H(n) <= 2^n - 1 for all n >= 2.

Main theorems (zero Mathlib, zero `Std` imports, zero `sorry`, zero `native_decide`):
1. `fermat_pow_mod_one`:
   From-scratch Fermat's Little Theorem via the binomial theorem:
   for every prime `p` and `a : Nat`, `a ^ p % p = a % p`, and if `¬ p ∣ a`
   then `p ∣ a ^ (p - 1) - 1`.

2. `erdos820_prime_sub_one_dvd_barrier`:
   For ALL `n >= 1`, ALL primes `p >= 3` with `(p - 1) ∣ n`, and ALL `2 <= k < l < p`:
     `p ∣ Nat.gcd (k ^ n - 1) (l ^ n - 1)` (hence `Nat.gcd (k ^ n - 1) (l ^ n - 1) ≠ 1`).
   Equivalently, `¬ IsGoodL n l` for all `l < p`, so `p <= H(n)`.

3. `erdos820_H_unbounded`:
   For ALL `M : Nat`, there exists `n >= 1` such that `∀ l < M, ¬ IsGoodL n l`
   (i.e. `M <= H(n)`).

4. `erdos820_H_eq_three_order_obstruction`:
   For ALL `n, p, d : Nat`: if `2 <= p`, `1 <= d`, `d ∣ n`,
   `2 ^ d % p = 1`, and `3 ^ d % p = 1`, then `¬ IsGoodPair n 2 3`
   (i.e. `H(n) ≠ 3`).

5. `erdos820_H_ne_three_explicit_divisors`:
   For ALL `n : Nat`, if `IsGoodPair n 2 3` (i.e. `H(n) = 3`), then:
     `¬ (4 ∣ n) ∧ ¬ (6 ∣ n) ∧ ¬ (10 ∣ n) ∧ ¬ (11 ∣ n) ∧ ¬ (23 ∣ n)`.
   (Witnessed by primes `p = 5, 7, 11, 23, 47`; `11 ∣ n` and `23 ∣ n` rule out
   infinite families of odd `n`!)

6. `erdos820_upper_bound`:
   For ALL `n >= 2`, `IsGoodPair n 2 (2 ^ n - 1)` (so `H(n) <= 2 ^ n - 1`).

7. `erdos820_small_values_11_blocked`:
   `IsGoodPair 1 2 3 ∧ IsGoodPair 2 2 3 ∧ IsGoodPair 3 2 3 ∧ ¬ IsGoodPair 11 2 3`.

Author: @staccoverflow
-/

import Init

namespace Erdos820

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- `(k, l)` is a good pair for `n` iff `2 <= k < l` and `gcd(k^n - 1, l^n - 1) = 1`. -/
def IsGoodPair (n k l : Nat) : Prop :=
  2 ≤ k ∧ k < l ∧ Nat.gcd (k ^ n - 1) (l ^ n - 1) = 1

/-- `l` is admissible for `n` iff some `2 <= k < l` forms a good pair with `l`. -/
def IsGoodL (n l : Nat) : Prop :=
  ∃ k : Nat, IsGoodPair n k l

/-- Local factorial (avoids `Std`). -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => decide
  | succ n ih => dsimp only [fact]; exact Nat.mul_le_mul (by omega : 1 ≤ n + 1) ih

/-- Binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [choose]
      have h0 : ∀ m k : Nat, m < k → choose m k = 0 := by
        intro m; induction m with
        | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
        | succ m ihm =>
            intro k hk; cases k with
            | zero => omega
            | succ k => dsimp only [choose]; rw [ihm k (by omega), ihm (k + 1) (by omega)]
      rw [ih, h0 n (n + 1) (by omega)]

theorem choose_gt (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k => dsimp only [choose]; rw [ih k (by omega), ih (k + 1) (by omega)]

theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
      have : k = 0 := by omega
      subst this; rfl
  | succ n ih =>
      cases k with
      | zero =>
          simp [choose, fact]
      | succ k =>
          by_cases heq : k = n
          · subst heq
            simp [choose_self, fact]
          · dsimp only [choose]
            have h1 := ih k (by omega)
            have h2 := ih (k + 1) (by omega)
            have hfk : fact (k + 1) = (k + 1) * fact k := rfl
            have hfnk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
              rw [show n - k = (n - (k + 1)) + 1 by omega]; rfl
            have hsub : n + 1 - (k + 1) = n - k := by omega
            have hfn : fact (n + 1) = (n + 1) * fact n := rfl
            rw [hsub, hfn, Nat.add_mul]
            have hL1 : choose n k * (fact (k + 1) * fact (n - k)) =
                (k + 1) * fact n := by
              rw [hfk, ← h1]
              rw [Nat.mul_assoc (k + 1), ← Nat.mul_assoc (choose n k),
                  Nat.mul_comm (choose n k) (k + 1), Nat.mul_assoc]
            have hL2 : choose n (k + 1) * (fact (k + 1) * fact (n - k)) =
                (n - k) * fact n := by
              rw [hfnk, ← h2]
              rw [Nat.mul_left_comm (fact (k + 1)) (n - k),
                  Nat.mul_left_comm (choose n (k + 1)) (n - k)]
            rw [hL1, hL2, ← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hg1 : Nat.gcd p a = 1 := by
      have hd := Nat.gcd_dvd_left p a
      rcases hp.2 _ hd with h1 | hp'
      · exact h1
      · exact False.elim (ha (hp' ▸ Nat.gcd_dvd_right p a))
    have hcop : Nat.Coprime p a := hg1
    exact hcop.dvd_of_dvd_mul_left h

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ choose p k := by
  have heq := choose_mul_fact p k (by omega)
  have hdp : p ∣ fact p := by
    rw [show p = (p - 1) + 1 by omega]; dsimp only [fact]
    exact Nat.dvd_mul_right _ _
  rw [← heq] at hdp
  have hnot_fact : ∀ m : Nat, m < p → ¬ p ∣ fact m := by
    intro m hm
    induction m with
    | zero =>
        intro hd; have := Nat.le_of_dvd Nat.one_pos hd; have := hp.1; omega
    | succ m ih =>
        intro hd
        dsimp only [fact] at hd
        rcases prime_dvd_mul hp hd with h1 | h2
        · have := Nat.le_of_dvd (Nat.succ_pos m) h1; omega
        · exact ih (by omega) h2
  rcases prime_dvd_mul hp hdp with h1 | h2
  · exact h1
  · exfalso
    rcases prime_dvd_mul hp h2 with h3 | h4
    · exact hnot_fact k hkp h3
    · exact hnot_fact (p - k) (by omega) h4

/-- Binomial sum `∑_{k=0}^n choose n k * a^k`. -/
def binomSum (n a : Nat) : Nat :=
  (List.range (n + 1)).foldr (fun k acc => choose n k * a ^ k + acc) 0

theorem foldr_range_add (f : Nat → Nat) (g : Nat → Nat) (m : Nat) :
    (List.range m).foldr (fun k acc => (f k + g k) + acc) 0 =
    (List.range m).foldr (fun k acc => f k + acc) 0 +
    (List.range m).foldr (fun k acc => g k + acc) 0 := by
  have hpush : ∀ (L : List Nat) (h : Nat → Nat) (c : Nat),
      L.foldr (fun k acc => h k + acc) c = L.foldr (fun k acc => h k + acc) 0 + c := by
    intro L h c
    induction L with
    | nil => simp
    | cons x xs ihl => simp only [List.foldr_cons, ihl]; omega
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.foldr_append, List.foldr_append, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
      rw [hpush (List.range m) (fun k => f k + g k),
          hpush (List.range m) f,
          hpush (List.range m) g, ih]
      omega

theorem foldr_range_mul (c : Nat) (f : Nat → Nat) (m : Nat) :
    (List.range m).foldr (fun k acc => c * f k + acc) 0 =
    c * (List.range m).foldr (fun k acc => f k + acc) 0 := by
  have hpush : ∀ (L : List Nat) (h : Nat → Nat) (d : Nat),
      L.foldr (fun k acc => h k + acc) d = L.foldr (fun k acc => h k + acc) 0 + d := by
    intro L h d
    induction L with
    | nil => simp
    | cons x xs ihl => simp only [List.foldr_cons, ihl]; omega
  induction m with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.foldr_append, List.foldr_append]
      simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
      rw [hpush (List.range m) (fun k => c * f k),
          hpush (List.range m) f, ih, Nat.mul_add]

theorem binom_pow_one_add (n a : Nat) : (a + 1) ^ n = binomSum n a := by
  induction n with
  | zero => simp [binomSum, choose]
  | succ n ih =>
      have hpush : ∀ (L : List Nat) (h : Nat → Nat) (c : Nat),
          L.foldr (fun k acc => h k + acc) c = L.foldr (fun k acc => h k + acc) 0 + c := by
        intro L h c
        induction L with
        | nil => simp
        | cons x xs ihl => simp only [List.foldr_cons, ihl]; omega
      have hstep : binomSum (n + 1) a = a * binomSum n a + binomSum n a := by
        dsimp only [binomSum]
        have hsplit : (List.range (n + 2)).foldr (fun k acc => choose (n + 1) k * a ^ k + acc) 0 =
            choose (n + 1) 0 * a ^ 0 +
            (List.range (n + 1)).foldr (fun k acc => choose (n + 1) (k + 1) * a ^ (k + 1) + acc) 0 := by
          rw [List.range_succ_eq_map, List.foldr_cons]
          have hmap : ∀ (L : List Nat) (f : Nat → Nat),
              (L.map Nat.succ).foldr (fun k acc => f k + acc) 0 =
              L.foldr (fun k acc => f (k + 1) + acc) 0 := by
            intro L f; induction L with | nil => rfl | cons x xs ih => simp [ih]
          rw [hmap]
        rw [hsplit]
        have hmid : (List.range (n + 1)).foldr (fun k acc => choose (n + 1) (k + 1) * a ^ (k + 1) + acc) 0 =
            (List.range (n + 1)).foldr (fun k acc => a * (choose n k * a ^ k) + acc) 0 +
            (List.range (n + 1)).foldr (fun k acc => choose n (k + 1) * a ^ (k + 1) + acc) 0 := by
          rw [← foldr_range_add]
          congr 1; funext k acc
          dsimp only [choose]
          rw [Nat.add_mul, Nat.pow_succ]
          have : choose n k * (a ^ k * a) = a * (choose n k * a ^ k) := by
            rw [Nat.mul_comm (a ^ k) a, ← Nat.mul_assoc, Nat.mul_comm (choose n k) a, Nat.mul_assoc]
          rw [this]
        rw [hmid, foldr_range_mul]
        have hshift :
            1 + (List.range (n + 1)).foldr (fun k acc => choose n (k + 1) * a ^ (k + 1) + acc) 0 =
            (List.range (n + 1)).foldr (fun k acc => choose n k * a ^ k + acc) 0 := by
          have hdrop : (List.range (n + 1)).foldr (fun k acc => choose n (k + 1) * a ^ (k + 1) + acc) 0 =
              (List.range n).foldr (fun k acc => choose n (k + 1) * a ^ (k + 1) + acc) 0 := by
            rw [List.range_succ, List.foldr_append]
            simp only [List.foldr_cons, List.foldr_nil, choose_gt n (n + 1) (by omega),
              Nat.zero_mul, Nat.zero_add]
          rw [hdrop]
          conv => rhs; rw [List.range_succ_eq_map, List.foldr_cons]
          have hmap : ∀ (L : List Nat) (f : Nat → Nat),
              (L.map Nat.succ).foldr (fun k acc => f k + acc) 0 =
              L.foldr (fun k acc => f (k + 1) + acc) 0 := by
            intro L f; induction L with | nil => rfl | cons x xs ih => simp [ih]
          rw [hmap]
          simp [choose]
        simp only [choose, Nat.pow_zero, Nat.mul_one]
        omega
      rw [Nat.pow_succ, ih, hstep, Nat.mul_add, Nat.mul_one, Nat.mul_comm (binomSum n a) a, Nat.add_comm]

/-- Theorem 1: Fermat's Little Theorem (`a^p % p = a % p` and `p ∣ a^(p-1) - 1` when `¬ p ∣ a`). -/
theorem fermat_pow_mod_eq {p : Nat} (hp : IsPrime p) (a : Nat) : a ^ p % p = a % p := by
  induction a with
  | zero =>
      rw [Nat.zero_pow (by have := hp.1; omega)]
  | succ a ih =>
      rw [binom_pow_one_add]
      have hsplit : binomSum p a =
          1 + (List.range (p - 1)).foldr (fun k acc => choose p (k + 1) * a ^ (k + 1) + acc) 0 + a ^ p := by
        dsimp only [binomSum]
        rw [List.range_succ_eq_map, List.foldr_cons]
        have hmap : ∀ (L : List Nat) (f : Nat → Nat),
            (L.map Nat.succ).foldr (fun k acc => f k + acc) 0 =
            L.foldr (fun k acc => f (k + 1) + acc) 0 := by
          intro L f; induction L with | nil => rfl | cons x xs ih => simp [ih]
        rw [hmap, show p = (p - 1) + 1 by have := hp.1; omega, List.range_succ, List.foldr_append]
        simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
        have hpush : ∀ (L : List Nat) (h : Nat → Nat) (c : Nat),
            L.foldr (fun k acc => h k + acc) c = L.foldr (fun k acc => h k + acc) 0 + c := by
          intro L h c
          induction L with
          | nil => simp
          | cons x xs ihl => simp only [List.foldr_cons, ihl]; omega
        rw [hpush]
        have hself : choose ((p - 1) + 1) ((p - 1) + 1) = 1 := choose_self _
        have hch0 : choose ((p - 1) + 1) 0 = 1 := rfl
        rw [hself, hch0]
        simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul]
        have hp_eq : (p - 1) + 1 = p := by have := hp.1; omega
        rw [hp_eq]
        omega
      have hdvd_mid : p ∣ (List.range (p - 1)).foldr (fun k acc => choose p (k + 1) * a ^ (k + 1) + acc) 0 := by
        have aux : ∀ L : List Nat, (∀ k ∈ L, k < p - 1) →
            p ∣ L.foldr (fun k acc => choose p (k + 1) * a ^ (k + 1) + acc) 0 := by
          intro L hL
          induction L with
          | nil => exact Nat.dvd_zero p
          | cons x xs ihl =>
              have hx := hL x (by simp)
              have hc : p ∣ choose p (x + 1) := prime_dvd_choose hp (by omega) (by omega)
              exact Nat.dvd_add (Nat.dvd_trans hc (Nat.dvd_mul_right _ _))
                (ihl (fun w hw => hL w (by simp [hw])))
        exact aux (List.range (p - 1)) (fun k hk => List.mem_range.mp hk)
      rw [hsplit]
      have hm0 : (List.range (p - 1)).foldr (fun k acc => choose p (k + 1) * a ^ (k + 1) + acc) 0 % p = 0 :=
        Nat.mod_eq_zero_of_dvd hdvd_mid
      rw [Nat.add_mod, Nat.add_mod 1, hm0, Nat.add_zero, Nat.mod_mod, ih, ← Nat.add_mod, Nat.add_comm 1 a]

theorem fermat_dvd_pow_sub_one {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    p ∣ a ^ (p - 1) - 1 := by
  have h1 := fermat_pow_mod_eq hp a
  have hpow : a ^ p = a * a ^ (p - 1) := by
    conv => lhs; rw [show p = (p - 1) + 1 by have := hp.1; omega, Nat.pow_succ, Nat.mul_comm]
  have ha_pos : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · exact False.elim (hnd (Nat.dvd_zero p))
    · exact h
  have hpow_pos : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha_pos
  have hsub : p ∣ a * (a ^ (p - 1) - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← hpow]
    have hle : a ≤ a ^ p := by
      rw [hpow]
      have := Nat.mul_le_mul_left a hpow_pos
      simpa using this
    apply Nat.dvd_of_mod_eq_zero
    have hmod_eq : (a ^ p - a) % p = 0 := by
      have hsum : (a ^ p - a) + a = a ^ p := by omega
      have hmod1 : ((a ^ p - a) % p + a % p) % p = a % p := by
        rw [← Nat.add_mod, hsum, h1]
      have hm : (a ^ p - a) % p < p := Nat.mod_lt (a ^ p - a) (by have := hp.1; omega)
      have ha_m : a % p < p := Nat.mod_lt a (by have := hp.1; omega)
      by_cases hsum_lt : (a ^ p - a) % p + a % p < p
      · rw [Nat.mod_eq_of_lt hsum_lt] at hmod1; omega
      · have hsub_eq : ((a ^ p - a) % p + a % p) % p = (a ^ p - a) % p + a % p - p := by
          have h2 := Nat.mod_eq_sub_mod (by omega : p ≤ (a ^ p - a) % p + a % p)
          rw [Nat.mod_eq_of_lt (by omega : (a ^ p - a) % p + a % p - p < p)] at h2
          exact h2
        rw [hsub_eq] at hmod1; omega
    exact hmod_eq
  rcases prime_dvd_mul hp hsub with h | h
  · exact False.elim (hnd h)
  · exact h

/-- Helper: if `a ^ d % p = 1` and `d ∣ n`, then `p ∣ a ^ n - 1`. -/
theorem dvd_pow_sub_one_of_dvd {a d n p : Nat} (ha : 1 ≤ a) (hp : 2 ≤ p)
    (hpow : a ^ d % p = 1) (hdn : d ∣ n) : p ∣ a ^ n - 1 := by
  obtain ⟨c, rfl⟩ := hdn
  have h1 : (a ^ d) ^ c % p = 1 := by
    induction c with
    | zero => rw [Nat.pow_zero]; exact Nat.mod_eq_of_lt (by omega)
    | succ c ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih, hpow, Nat.one_mul]
        exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.pow_mul]
  have hpos : 1 ≤ (a ^ d) ^ c := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ ha)
  apply Nat.dvd_of_mod_eq_zero
  have hsum : ((a ^ d) ^ c - 1) + 1 = (a ^ d) ^ c := by omega
  have hm : (((a ^ d) ^ c - 1) % p + 1 % p) % p = 1 := by
    rw [← Nat.add_mod, hsum, h1]
  rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
  have hlt := Nat.mod_lt ((a ^ d) ^ c - 1) (by omega : 0 < p)
  by_cases hlt2 : ((a ^ d) ^ c - 1) % p + 1 < p
  · rw [Nat.mod_eq_of_lt hlt2] at hm; omega
  · have : ((a ^ d) ^ c - 1) % p + 1 = p := by omega
    rw [this, Nat.mod_self] at hm; omega

/-- Theorem 2: Fermat barrier for Erdos #820:
If `p` is prime with `(p - 1) ∣ n`, then for ALL `2 <= k < l < p`,
`p ∣ gcd(k^n - 1, l^n - 1)` (so `¬ IsGoodPair n k l` and `p <= H(n)`). -/
theorem erdos820_prime_sub_one_dvd_barrier {n p : Nat} (hp : IsPrime p)
    (hdvd : p - 1 ∣ n) :
    ∀ l : Nat, l < p → ¬ IsGoodL n l := by
  rintro l hl ⟨k, hk2, hkl, hcop⟩
  have hkp : ¬ p ∣ k := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have hlp : ¬ p ∣ l := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have hk_mod : k ^ (p - 1) % p = 1 := by
    have h1 := fermat_dvd_pow_sub_one hp hkp
    have hpos : 1 ≤ k ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hsub := Nat.mod_eq_zero_of_dvd h1
    have hsum : (k ^ (p - 1) - 1) + 1 = k ^ (p - 1) := by omega
    rw [← hsum, Nat.add_mod, hsub, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by have := hp.1; omega)
  have hl_mod : l ^ (p - 1) % p = 1 := by
    have h1 := fermat_dvd_pow_sub_one hp hlp
    have hpos : 1 ≤ l ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
    have hsub := Nat.mod_eq_zero_of_dvd h1
    have hsum : (l ^ (p - 1) - 1) + 1 = l ^ (p - 1) := by omega
    rw [← hsum, Nat.add_mod, hsub, Nat.zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by have := hp.1; omega)
  have hdk := dvd_pow_sub_one_of_dvd (by omega) hp.1 hk_mod hdvd
  have hdl := dvd_pow_sub_one_of_dvd (by omega) hp.1 hl_mod hdvd
  have hg : p ∣ Nat.gcd (k ^ n - 1) (l ^ n - 1) := Nat.dvd_gcd hdk hdl
  rw [hcop] at hg
  have := Nat.le_of_dvd Nat.one_pos hg
  have := hp.1; omega

/-- Helper: Euclid's theorem (`∀ M, ∃ p, IsPrime p ∧ M ≤ p`). -/
theorem exists_prime_ge (M : Nat) : ∃ p : Nat, IsPrime p ∧ M ≤ p := by
  let m := fact M + 1
  have hf_pos : 1 ≤ fact M := fact_pos M
  have hm2 : 2 ≤ m := by dsimp [m]; omega
  have exists_prime_dvd_aux : ∀ k : Nat, 2 ≤ k → ∃ p : Nat, IsPrime p ∧ p ∣ k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk
        by_cases hpr : ∀ d : Nat, d ∣ k → d = 1 ∨ d = k
        · exact ⟨k, ⟨hk, hpr⟩, Nat.dvd_refl k⟩
        · have hex_d : ∃ d : Nat, d ∣ k ∧ d ≠ 1 ∧ d ≠ k := by
            by_cases h0 : ∃ d : Nat, d ∣ k ∧ d ≠ 1 ∧ d ≠ k
            · exact h0
            · exfalso; apply hpr; intro d hd
              by_cases h1 : d = 1
              · exact Or.inl h1
              · by_cases h2 : d = k
                · exact Or.inr h2
                · exact False.elim (h0 ⟨d, hd, h1, h2⟩)
          obtain ⟨d, hdk, hd1, hdk_ne⟩ := hex_d
          have hd_pos : 0 < d := by
            rcases Nat.eq_zero_or_pos d with rfl | h
            · obtain ⟨c, hc⟩ := hdk; simp at hc; omega
            · exact h
          have hd_le : d ≤ k := Nat.le_of_dvd (by omega) hdk
          obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
          exact ⟨p, hp, Nat.dvd_trans hpd hdk⟩
  obtain ⟨p, hp, hpm⟩ := exists_prime_dvd_aux m hm2
  have hge : M ≤ p := by
    by_cases hlt : p < M
    · exfalso
      have hdf : p ∣ fact M := by
        have aux : ∀ n d : Nat, 1 ≤ d → d ≤ n → d ∣ fact n := by
          intro n d h1 h2
          induction n with
          | zero => omega
          | succ n ih =>
              dsimp only [fact]
              by_cases heq : d = n + 1
              · subst heq; exact Nat.dvd_mul_right _ _
              · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)
        exact aux M p (by have := hp.1; omega) (by omega)
      have hd1 : p ∣ 1 := (Nat.dvd_add_right hdf).mp hpm
      have := Nat.le_of_dvd Nat.one_pos hd1
      have := hp.1; omega
    · omega
  exact ⟨p, hp, hge⟩

/-- Theorem 3: `H(n)` is unbounded: for every `M`, there exists `n >= 1`
such that no `l < M` is admissible for `n`. -/
theorem erdos820_H_unbounded (M : Nat) :
    ∃ n : Nat, 1 ≤ n ∧ ∀ l : Nat, l < M → ¬ IsGoodL n l := by
  obtain ⟨p, hp, hpM⟩ := exists_prime_ge (max M 3)
  refine ⟨p - 1, by have := hp.1; omega, fun l hl => ?_⟩
  exact erdos820_prime_sub_one_dvd_barrier hp (Nat.dvd_refl _) l (by omega)

/-- Theorem 4: General common-order obstruction for `H(n) = 3`:
if `2^d % p = 1`, `3^d % p = 1`, and `d ∣ n` (with `2 <= p`), then `¬ IsGoodPair n 2 3`. -/
theorem erdos820_H_eq_three_order_obstruction {n p d : Nat} (hp : 2 ≤ p)
    (hdvd : d ∣ n) (h2 : 2 ^ d % p = 1) (h3 : 3 ^ d % p = 1) :
    ¬ IsGoodPair n 2 3 := by
  rintro ⟨_, _, hcop⟩
  have hd2 := dvd_pow_sub_one_of_dvd (by decide) hp h2 hdvd
  have hd3 := dvd_pow_sub_one_of_dvd (by decide) hp h3 hdvd
  have hg : p ∣ Nat.gcd (2 ^ n - 1) (3 ^ n - 1) := Nat.dvd_gcd hd2 hd3
  rw [hcop] at hg
  have := Nat.le_of_dvd Nat.one_pos hg
  omega

/-- Theorem 5: Explicit obstructions for `H(n) = 3`:
if `IsGoodPair n 2 3` (i.e. `H(n) = 3`), then `n` is NOT divisible by
`4` (`p = 5`), `6` (`p = 7`), `10` (`p = 11`), `11` (`p = 23`), or `23` (`p = 47`).
In particular, `11 ∣ n` and `23 ∣ n` obstruct infinite families of odd `n`. -/
theorem erdos820_H_ne_three_explicit_divisors (n : Nat) (h : IsGoodPair n 2 3) :
    ¬ (4 ∣ n) ∧ ¬ (6 ∣ n) ∧ ¬ (10 ∣ n) ∧ ¬ (11 ∣ n) ∧ ¬ (23 ∣ n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hd; exact erdos820_H_eq_three_order_obstruction (p := 5) (by decide) hd (by decide) (by decide) h
  · intro hd; exact erdos820_H_eq_three_order_obstruction (p := 7) (by decide) hd (by decide) (by decide) h
  · intro hd; exact erdos820_H_eq_three_order_obstruction (p := 11) (by decide) hd (by decide) (by decide) h
  · intro hd; exact erdos820_H_eq_three_order_obstruction (p := 23) (by decide) hd (by decide) (by decide) h
  · intro hd; exact erdos820_H_eq_three_order_obstruction (p := 47) (by decide) hd (by decide) (by decide) h

/-- Theorem 6: Universal upper bound `H(n) <= 2^n - 1` for all `n >= 2`
(exact standalone proof of `IsGoodPair n 2 (2^n - 1)`). -/
theorem erdos820_upper_bound (n : Nat) (hn : 2 ≤ n) :
    IsGoodPair n 2 (2 ^ n - 1) := by
  have h4 : 4 ≤ 2 ^ n := by
    have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    simpa using this
  refine ⟨by decide, by omega, ?_⟩
  let m := 2 ^ n - 1
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hcop : Nat.gcd m (m ^ n - 1) = 1 := by
    have hdvd : m ∣ m ^ n := by
      rw [show n = (n - 1) + 1 by omega, Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    have hg_m : Nat.gcd m (m ^ n - 1) ∣ m := Nat.gcd_dvd_left _ _
    have hg_pow : Nat.gcd m (m ^ n - 1) ∣ m ^ n := Nat.dvd_trans hg_m hdvd
    have hg_sub : Nat.gcd m (m ^ n - 1) ∣ m ^ n - 1 := Nat.gcd_dvd_right _ _
    have hg_1 : Nat.gcd m (m ^ n - 1) ∣ 1 := by
      have hm_n_pos : 1 ≤ m ^ n := Nat.one_le_pow _ _ hm_pos
      have hadd := Nat.dvd_sub hg_pow hg_sub
      rwa [show m ^ n - (m ^ n - 1) = 1 by omega] at hadd
    exact Nat.eq_one_of_dvd_one hg_1
  exact hcop

/-- Theorem 7: Concrete small values confirming `n = 1, 2, 3` satisfy `H(n) = 3`
while `n = 11` (odd!) fails because `23 ∣ gcd(2^11 - 1, 3^11 - 1)`. -/
theorem erdos820_small_values_11_blocked :
    IsGoodPair 1 2 3 ∧ IsGoodPair 2 2 3 ∧ IsGoodPair 3 2 3 ∧ ¬ IsGoodPair 11 2 3 := by
  refine ⟨⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          fun h => (erdos820_H_ne_three_explicit_divisors 11 h).2.2.2.1 (Nat.dvd_refl 11)⟩

#print axioms fermat_pow_mod_eq
#print axioms erdos820_prime_sub_one_dvd_barrier
#print axioms erdos820_H_unbounded
#print axioms erdos820_H_eq_three_order_obstruction
#print axioms erdos820_H_ne_three_explicit_divisors
#print axioms erdos820_upper_bound
#print axioms erdos820_small_values_11_blocked

end Erdos820
