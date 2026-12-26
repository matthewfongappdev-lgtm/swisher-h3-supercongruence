import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Polynomial

namespace P068

section Evaluation
variable {K : Type*} [Field K] [CharZero K]

def term (h : ℕ) (x : K) : ℕ → K
  | 0 => 1
  | k + 1 => term h x k * ((k : K) - h) * (h + (k : K) + 1) *
      (k + (1 : K) / 2) / (((k : K) + 1) * (((k : K) + 1)^2 - x))

lemma term_stop (h : ℕ) (x : K) (k : ℕ) (hk : h < k) : term h x k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hl
    · simp [term]
    · simp [term, ih hl]

lemma term_shift (h k : ℕ) (x : K) :
    term h x k * (h + (k : K) + 2) * (h + (k : K) + 1) =
    term (h+2) x k * ((h : K) + 2 - k) * ((h : K) + 1 - k) := by
  induction k with
  | zero => simp [term]
  | succ k ih =>
    rw [term, term]
    push_cast
    linear_combination
      (((k : K) - h) * (h + (k : K) + 3) * (k + (1 : K)/2) *
        (((k : K) + 1) * (((k : K) + 1)^2 - x))⁻¹) * ih

lemma certificate_identity (h k x : K) :
    (h^2-x)*(h+k)*(h+k-1) - ((h-1)^2-x)*(h-k)*(h-k-1) =
      2*(2*h-1)*((h-k)*(k+1/2)*(h+k-1)+k*(k^2-x)) := by
  ring

def flux (h : ℕ) (x : K) (k : ℕ) : K :=
  -2*(2*(h : K)-1)*k*((k : K)^2-x)*term h x k /
    (((h : K)+k)*(h+(k : K)-1))

lemma flux_step (h k : ℕ) (x : K) (hx : ((k : K)+1)^2-x ≠ 0) :
    flux (h+2) x (k+1) =
      2*(2*((h : K)+2)-1)*(h+2-(k : K))*(k+(1 : K)/2)*term (h+2) x k /
        (h+(k : K)+2) := by
  unfold flux
  rw [term]
  push_cast
  rw [show (h : K)+2+(k+1)-1 = h+k+2 by ring]
  have ha : (k : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hb : (h : K)+k+2 ≠ 0 := by exact_mod_cast (show h+k+2 ≠ 0 by omega)
  have hc : (h : K)+2+(k+1) ≠ 0 := by exact_mod_cast (show h+2+(k+1) ≠ 0 by omega)
  field_simp
  ring

lemma telescope (h k : ℕ) (x : K) (hx : ((k : K)+1)^2-x ≠ 0) :
    (((h : K)+2)^2-x)*term (h+2) x k - (((h : K)+1)^2-x)*term h x k =
    flux (h+2) x (k+1) - flux (h+2) x k := by
  rw [flux_step h k x hx]
  unfold flux
  push_cast
  rw [show (h : K)+2+k-1 = h+k+1 by ring, show (h : K)+2+k = h+k+2 by ring]
  have hb : (h : K)+k+2 ≠ 0 := by exact_mod_cast (show h+k+2 ≠ 0 by omega)
  have hc : (h : K)+k+1 ≠ 0 := by exact_mod_cast (show h+k+1 ≠ 0 by omega)
  field_simp
  linear_combination -(((h : K)+1)^2-x) * term_shift h k x

def evalSum (h : ℕ) (x : K) := ∑ k ∈ Finset.range (h+1), term h x k

lemma eval_recurrence (h : ℕ) (x : K) (hx : ∀ k : ℕ, ((k : K)+1)^2-x ≠ 0) :
    (((h : K)+2)^2-x)*evalSum (h+2) x = (((h : K)+1)^2-x)*evalSum h x := by
  have hs := Finset.sum_congr (s₁ := Finset.range (h+2+1)) rfl
    (fun k _ => telescope h k x (hx k))
  rw [Finset.sum_range_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at hs
  have he : (∑ k ∈ Finset.range (h+2+1), term h x k) = evalSum h x := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, term_stop h x (h+2) (by omega),
        term_stop h x (h+1) (by omega), add_zero, add_zero]
    rfl
  rw [he] at hs
  have hz : flux (h+2) x (h+2+1) - flux (h+2) x 0 = 0 := by
    simp only [flux, term_stop (h+2) x (h+2+1) (by omega), Nat.cast_zero,
      mul_zero, zero_mul, zero_div, sub_zero]
  exact sub_eq_zero.mp (hs.trans hz)

lemma eval_even (a : ℕ) (x : K) (hx : ∀ k : ℕ, ((k : K)+1)^2-x ≠ 0) :
    evalSum (2*a) x = ∏ i ∈ Finset.range a,
      (((2 : K)*i+1)^2-x) / ((2*i+2)^2-x) := by
  induction a with
  | zero => simp [evalSum, term]
  | succ a ih =>
    rw [Nat.mul_succ, Finset.prod_range_succ, ← ih]
    have hs := eval_recurrence (2*a) x hx
    have hn := hx (2*a+1)
    push_cast at hs hn
    rw [show (2 : K)*a+1+1 = 2*a+2 by ring] at hn
    rw [← mul_div_assoc, eq_div_iff hn, mul_comm, hs, mul_comm]

lemma no_pole_zero (k : ℕ) : ((k : K)+1)^2-(0 : K) ≠ 0 := by
  rw [sub_zero]
  exact pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero k)

lemma eval_odd_zero (a : ℕ) : evalSum (2*a+1) (0 : K) = 0 := by
  induction a with
  | zero =>
    norm_num [evalSum, Finset.sum_range_succ, term]
  | succ a ih =>
    have hs := eval_recurrence (2*a+1) (0 : K) no_pole_zero
    rw [ih, mul_zero] at hs
    rw [show 2*(a+1)+1 = 2*a+1+2 by omega]
    apply (mul_eq_zero.mp hs).resolve_left
    rw [sub_zero]
    exact pow_ne_zero _ (by exact_mod_cast (show 2*a+1+2 ≠ 0 by omega))

def A (k : ℕ) : K :=
  ∏ i ∈ Finset.range k, (2*(i : K)+1)/(2*i+2)

def B (k : ℕ) (w : K) :=
  ∏ i ∈ Finset.range k, (1-w/(2*(i : K)+1)^2)

def C (k : ℕ) (w : K) :=
  ∏ i ∈ Finset.range k, (1-w/(2*(i : K)+2)^2)

lemma factor_bridge (h k : ℕ) (x : K) (hx : ((k : K)+1)^2-x ≠ 0) :
    (((2*(k : K)+1)/(2*k+2))^3 * (1-(2*h+1 : K)^2/(2*k+1)^2)) /
      (1-4*x/(2*k+2)^2) =
    ((k : K)-h)*(h+(k : K)+1)*(k+(1 : K)/2) /
      (((k : K)+1)*(((k : K)+1)^2-x)) := by
  have ho : 2*(k : K)+1 ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
  have he : 2*(k : K)+2 ≠ 0 := by exact_mod_cast (show 2*k+2 ≠ 0 by omega)
  have hk : (k : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hd : 1-4*x/(2*(k : K)+2)^2 ≠ 0 := by
    rw [← mul_div_cancel_right₀ (1 : K) (pow_ne_zero 2 he), one_mul, ← sub_div,
      show (2*(k : K)+2)^2-4*x = 4*(((k : K)+1)^2-x) by ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hx) (pow_ne_zero 2 he)
  rw [div_eq_iff hd]
  field_simp
  ring

lemma term_product (h k : ℕ) (x : K) (hx : ∀ i : ℕ, ((i : K)+1)^2-x ≠ 0) :
    term h x k = (A k : K)^3 * B k ((2*h+1 : K)^2) / C k (4*x) := by
  induction k with
  | zero => simp [term, A, B, C]
  | succ k ih =>
    rw [term, ih, show A (k+1) = (A k : K)*((2*k+1)/(2*k+2)) by
          rw [A, Finset.prod_range_succ, A]]
    unfold B C
    conv_rhs =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_pow,
        mul_mul_mul_comm, mul_div_mul_comm, factor_bridge h k x (hx k)]
    ring

def D (h : ℕ) (w : K) :=
  ∑ k ∈ Finset.range (h+1), (A k : K)^3 * B k ((2*h+1 : K)^2) / C k w

lemma D_even (a : ℕ) (w : K) (hw : ∀ i : ℕ, ((i : K)+1)^2-w/4 ≠ 0) :
    D (2*a) w = ∏ i ∈ Finset.range a,
      (((2 : K)*i+1)^2-w/4) / ((2*i+2)^2-w/4) := by
  rw [← eval_even a (w/4) hw]
  unfold D evalSum
  apply Finset.sum_congr rfl
  intro k _
  rw [term_product _ _ _ hw, mul_div_cancel₀ w (by norm_num : (4 : K) ≠ 0)]

def F (b : ℕ) (w : K) :=
  ∑ k ∈ Finset.range (b+1), (A k : K)^3 * B k w

lemma F_node (h b : ℕ) (hb : h ≤ b) :
    F b ((2*h+1 : K)^2) = evalSum h (0 : K) := by
  have ht (k : ℕ) : (A k : K)^3 * B k ((2*h+1 : K)^2) = term h (0 : K) k := by
    simpa [C] using (term_product h k (0 : K) no_pole_zero).symm
  unfold F evalSum
  simp only [ht]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hb))
  intro k _ hk
  simp only [Finset.mem_range] at hk
  exact term_stop h 0 k (by omega)

lemma F_even (a b : ℕ) (hb : 2*a ≤ b) :
    F b ((2*(↑(2*a : ℕ) : K)+1)^2) = (A a : K)^2 := by
  rw [F_node _ _ hb, eval_even a 0 no_pole_zero, A, ← Finset.prod_pow]
  simp only [sub_zero, div_pow]

lemma F_odd (a b : ℕ) (hb : 2*a+1 ≤ b) :
    F b ((2*(↑(2*a+1 : ℕ) : K)+1)^2) = 0 := by
  rw [F_node _ _ hb, eval_odd_zero]

lemma normalized_pair (u v x : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : u^2-x ≠ 0) :
    (u^2-x)/(v^2-x) =
      (u/v)^2 * (1-x/u^2)^2 / ((1-x/u^2)*(1-x/v^2)) := by
  rw [show 1-x/u^2 = (u^2-x)/u^2 by field_simp,
      show 1-x/v^2 = (v^2-x)/v^2 by field_simp]
  by_cases hy : v^2-x = 0
  · simp [hy]
  field_simp

lemma C_double (a : ℕ) (w : K) :
    C (2*a) w = B a (w/4) * C a (w/4) := by
  induction a with
  | zero => simp [C, B]
  | succ a ih =>
    unfold C B at *
    rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast
    rw [show (2 : K)*(2*a)+2 = 2*(2*a+1) by ring,
        show (2 : K)*(2*a+1)+2 = 2*(2*a+2) by ring,
        mul_pow, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

lemma D_normalized (a : ℕ) (w : K) (hw : ∀ i : ℕ, ((i : K)+1)^2-w/4 ≠ 0) :
    D (2*a) w = (A a : K)^2 * B a (w/4)^2 / C (2*a) w := by
  rw [D_even a w hw, C_double]
  unfold A B C
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply normalized_pair
  · exact_mod_cast (show 2*i+1 ≠ 0 by omega)
  · exact_mod_cast (show 2*i+2 ≠ 0 by omega)
  · simpa using hw (2*i)

lemma A_choose (k : ℕ) : (A k : K) = (Nat.choose (2*k) k : K) / 4^k := by
  induction k with
  | zero => simp [A]
  | succ k ih =>
    have hs := congrArg (Nat.cast : ℕ → K) (Nat.succ_mul_centralBinom_succ k)
    simp only [Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat] at hs
    rw [A, Finset.prod_range_succ, ← A, ih, pow_succ,
      show 2*(k : K)+2 = 2*(k+1) by ring]
    have hk : (k : K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [show (Nat.choose (2*(k+1)) (k+1) : K) =
        2*(2*k+1)*(Nat.choose (2*k) k : K)/((k : K)+1) from
      (eq_div_iff hk).mpr ((mul_comm _ _).trans hs)]
    field_simp
    ring

def binomSum {R : Type*} [CommRing R] (b : ℕ) (u : R) :=
  ∑ k ∈ Finset.range (b+1), (Nat.choose (2*k) k : R)^3 * u^k

lemma F_zero (b : ℕ) : F b (0 : K) = binomSum b (64 : K)⁻¹ := by
  unfold F binomSum
  apply Finset.sum_congr rfl
  intro k _
  rw [A_choose, div_pow, ← pow_mul, mul_comm k 3, pow_mul]
  norm_num [B, div_eq_mul_inv]
  left
  rw [one_div, inv_pow]

lemma map_binomSum {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : ℕ) (u : R) :
    f (binomSum b u) = binomSum b (f u) := by
  simp [binomSum, map_sum]

lemma F_square (t b : ℕ) (ht : t % 2 = 1) (hb : t ≤ 2*b+1) :
    F b ((t : K)^2) = if t % 4 = 1 then (A (t/4) : K)^2 else 0 := by
  split
  · have he : (t : K) = 2*(↑(2*(t/4) : ℕ) : K)+1 := by
      exact_mod_cast (show t = 2*(2*(t/4))+1 by omega)
    rw [he, F_even _ _ (by omega)]
  · have he : (t : K) = 2*(↑(2*(t/4)+1 : ℕ) : K)+1 := by
      exact_mod_cast (show t = 2*(2*(t/4)+1)+1 by omega)
    rw [he, F_odd _ _ (by omega)]

lemma A_nonzero (k : ℕ) : (A k : K) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply div_ne_zero
  · exact_mod_cast (show 2*i+1 ≠ 0 by omega)
  · exact_mod_cast (show 2*i+2 ≠ 0 by omega)

def E (p M : ℕ) (G : K → K) (z : K) :=
  F ((p*M-1)/2) ((p : K)^2*z) - G z * F ((M-1)/2) z

lemma E_node (p M t : ℕ) (G : K → K) (hp : p % 4 = 1)
    (ht : t % 2 = 1) (hle : t ≤ M)
    (hg : t % 4 = 1 → G ((t : K)^2) = ((A (p*t/4) : K)/A (t/4))^2) :
    E p M G ((t : K)^2) = 0 := by
  have hm : p*t % 4 = t % 4 := by rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod]
  have hl := Nat.mul_le_mul_left p hle
  unfold E
  rw [← mul_pow, ← Nat.cast_mul, F_square (p*t) _ (by omega) (by omega),
    F_square t _ ht (by omega), hm]
  by_cases h : t % 4 = 1
  · rw [if_pos h, if_pos h, hg h, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (A_nonzero _)),
      sub_self]
  · simp [h]

lemma B_last (M : ℕ) : B ((M-1)/2) ((M : K)^2) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [Finset.mem_range] at hi
  have hn : 2*(i : K)+1 ≠ 0 := by exact_mod_cast (show 2*i+1 ≠ 0 by omega)
  intro h
  have he := (div_eq_iff (pow_ne_zero 2 hn)).mp (sub_eq_zero.mp h).symm
  rw [one_mul] at he
  have hx : M^2 = (2*i+1)^2 := by exact_mod_cast he
  exact (ne_of_gt (Nat.pow_lt_pow_left (show 2*i+1 < M by omega)
    (by decide : 2 ≠ 0))) hx

lemma quotient_last (p M : ℕ) (G Q : K → K) (hp : p % 4 = 1)
    (hm : M % 4 = 1)
    (hg : G ((M : K)^2) = ((A (p*M/4) : K)/A (M/4))^2)
    (hq : ∀ z, E p M G z = B ((M-1)/2) z * Q z) :
    Q ((M : K)^2) = 0 := by
  have h := E_node p M M G hp (by omega) le_rfl (fun _ => hg)
  rw [hq] at h
  exact (mul_eq_zero.mp h).resolve_left (B_last M)

lemma quotient_zero {R : Type*} [CommRing R] (f : R →+* K)
    (p M : ℕ) (G Q : K → K) (u g : R) (hu : 64*u = 1)
    (hg : G 0 = -(f g)^4) (hq : ∀ z, E p M G z = B ((M-1)/2) z * Q z) :
    Q 0 = f (binomSum ((p*M-1)/2) u - -(g^4) * binomSum ((M-1)/2) u) := by
  have hi : f u = (64 : K)⁻¹ := by
    have h := congrArg f hu
    rw [map_mul, map_ofNat, map_one] at h
    exact (inv_eq_of_mul_eq_one_right h).symm
  have h := hq 0
  rw [E, mul_zero, F_zero, F_zero, hg, show B ((M-1)/2) (0 : K) = 1 by simp [B],
    one_mul] at h
  rw [← h, map_sub, map_mul, map_neg, map_pow, map_binomSum, map_binomSum, hi]

end Evaluation

/-- The inclusive sum through (p^r - 1)/2, reduced modulo q. -/
def halfSum (p r q : ℕ) : ZMod q :=
  ∑ k ∈ Finset.range ((p ^ r - 1) / 2 + 1),
    ((Nat.choose (2 * k) k : ZMod q) ^ 3) * ((64 : ZMod q)⁻¹) ^ k

/-- For q a positive power of an odd prime p, Lemma 2a of proof.md
identifies this product with Morita's Γ_p(1/4) modulo q.
The least residue n of the inverse of 4 is then positive. -/
def gammaQuarter (p q : ℕ) : ZMod q :=
  let n := ((4 : ZMod q)⁻¹).val
  (-1 : ZMod q) ^ n *
    ∏ j ∈ (Finset.Ico 1 n).filter (fun j => ¬ p ∣ j), (j : ZMod q)

lemma reduce_halfSum {R : Type*} [CommRing R] (p r q : ℕ)
    (f : R →+* ZMod q) (u : R) (hu : (64 : R)*u = 1) :
    f (binomSum ((p^r-1)/2) u) = halfSum p r q := by
  have h : (64 : ZMod q) * f u = 1 := by
    have hx := congrArg f hu
    rw [map_mul, map_ofNat, map_one] at hx
    exact hx
  have he := (ZMod.inv_eq_of_mul_eq_one q 64 (f u) h).symm
  rw [map_binomSum, he]
  rfl

lemma reduce_descent {R : Type*} [CommRing R] (p r : ℕ)
    (f : R →+* ZMod (p^(3*r))) (u g : R) (hu : (64 : R)*u = 1)
    (hg : f g = gammaQuarter p (p^(3*r)))
    (hd : (p : R)^(3*r) ∣ binomSum ((p^r-1)/2) u -
      -(g^4) * binomSum ((p^(r-1)-1)/2) u) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q := by
  obtain ⟨v, hv⟩ := hd
  have h := congrArg f hv
  rw [map_sub, map_mul, map_neg, map_pow, hg, reduce_halfSum p r _ f u hu,
    reduce_halfSum p (r-1) _ f u hu, map_mul, map_pow, map_natCast,
    ← Nat.cast_pow, ZMod.natCast_self, zero_mul] at h
  exact sub_eq_zero.mp h

section UnitSums

/-- The degree-one step of Lemma 2: the sum of the inverse squares of all
units of a finite commutative ring vanishes as soon as `2` and `3` are units.
Multiplication by `2` permutes the units, which multiplies the sum by `1/4`,
and `1 - 1/4` is a unit. -/
lemma sum_inv_sq_units_eq_zero {R : Type*} [CommRing R] [Fintype Rˣ]
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    ∑ u : Rˣ, ((u⁻¹ : Rˣ) : R)^2 = 0 := by
  set S := ∑ u : Rˣ, ((u⁻¹ : Rˣ) : R)^2 with hS
  obtain ⟨v, hv⟩ := h2
  have hperm : ∑ u : Rˣ, (((v*u)⁻¹ : Rˣ) : R)^2 = S :=
    Equiv.sum_comp (Equiv.mulLeft v) (fun u : Rˣ => ((u⁻¹ : Rˣ) : R)^2)
  have hfac : ∀ u : Rˣ, (((v*u)⁻¹ : Rˣ) : R)^2
      = ((v⁻¹ : Rˣ) : R)^2 * ((u⁻¹ : Rˣ) : R)^2 := by
    intro u
    rw [mul_inv, Units.val_mul, mul_pow]
  rw [Finset.sum_congr rfl (fun u _ => hfac u), ← Finset.mul_sum] at hperm
  have hvv : ((v : R)) * ((v⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h4 : (4 : R) * S = S := by
    calc (4 : R) * S = (v : R)^2 * S := by rw [hv]; norm_num
      _ = (v : R)^2 * (((v⁻¹ : Rˣ) : R)^2 * S) := by rw [hperm]
      _ = S := by rw [← mul_assoc, ← mul_pow, hvv, one_pow, one_mul]
  have h3S : (3 : R) * S = 0 := by linear_combination h4
  obtain ⟨w, hw⟩ := h3
  have hww : ((w⁻¹ : Rˣ) : R) * (3 : R) = 1 := by
    rw [← hw, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc S = ((w⁻¹ : Rˣ) : R) * ((3 : R) * S) := by rw [← mul_assoc, hww, one_mul]
    _ = 0 := by rw [h3S, mul_zero]

/-- Lemma 2, degree one, over `ZMod (p ^ s)`: the inverse squares of the units
in any block of `p ^ s` consecutive integers sum to a multiple of `p ^ s`. -/
lemma sum_inv_sq_units_prime_pow {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) {s : ℕ}
    (hs : 0 < s) [NeZero (p^s)] :
    ∑ u : (ZMod (p^s))ˣ, ((u⁻¹ : (ZMod (p^s))ˣ) : ZMod (p^s))^2 = 0 := by
  apply sum_inv_sq_units_eq_zero
  · have h := (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp hs).mpr
      (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    simpa using h
  · have h := (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 3) hp hs).mpr
      (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)
    simpa using h

/-- Modulo an odd prime power the only square roots of one are `±1`. -/
lemma sq_eq_one_iff_prime_pow {p s : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    [NeZero (p^s)] {x : ZMod (p^s)} (hx : x * x = 1) : x = 1 ∨ x = -1 := by
  have hpz : Prime ((p : ℤ)) := Nat.prime_iff_prime_int.mp hp
  set n : ℕ := x.val with hn
  have hxn' : ((n : ℕ) : ZMod (p^s)) = x := ZMod.natCast_zmod_val x
  have hxn : ((n : ℤ) : ZMod (p^s)) = x := by push_cast; exact hxn'
  have h0 : ((((n : ℤ) - 1) * ((n : ℤ) + 1) : ℤ) : ZMod (p^s)) = 0 := by
    push_cast [hxn']
    linear_combination hx
  have hdvd : ((p : ℤ))^s ∣ ((n : ℤ) - 1) * ((n : ℤ) + 1) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^s)).mp h0
    exact_mod_cast h
  have hnot : ¬ ((p : ℤ) ∣ ((n : ℤ) - 1) ∧ (p : ℤ) ∣ ((n : ℤ) + 1)) := by
    rintro ⟨h1, h2⟩
    have h2' : (p : ℤ) ∣ 2 := by
      have := dvd_sub h2 h1
      simpa using this
    have := Int.le_of_dvd (by norm_num) h2'
    have hp2 : p ≤ 2 := by exact_mod_cast this
    have := hp.two_le
    omega
  have hcase : ((p : ℤ))^s ∣ ((n : ℤ) - 1) ∨ ((p : ℤ))^s ∣ ((n : ℤ) + 1) := by
    by_cases h2 : (p : ℤ) ∣ ((n : ℤ) + 1)
    · exact Or.inr (hpz.pow_dvd_of_dvd_mul_left s (fun h1 => hnot ⟨h1, h2⟩) hdvd)
    · exact Or.inl (hpz.pow_dvd_of_dvd_mul_right s h2 hdvd)
  rcases hcase with h | h
  · left
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) - 1) (p^s)).mpr (by exact_mod_cast h)
    rw [Int.cast_sub, Int.cast_one, hxn, sub_eq_zero] at this
    exact this
  · right
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((n : ℤ) + 1) (p^s)).mpr (by exact_mod_cast h)
    rw [Int.cast_add, Int.cast_one, hxn] at this
    exact eq_neg_of_add_eq_zero_left this

/-- Wilson's theorem for odd prime powers: pairing each unit with its inverse
leaves only `1` and `-1`. This is the product computation behind Lemma 2a. -/
lemma prod_units_prime_pow {p s : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    [NeZero (p^s)] : ∏ x : (ZMod (p^s))ˣ, x = (-1 : (ZMod (p^s))ˣ) := by
  classical
  have hself : ∀ a : (ZMod (p^s))ˣ, a⁻¹ = a → a = 1 ∨ a = -1 := by
    intro a ha
    have hu : a * a = 1 := by nth_rewrite 1 [← ha]; exact inv_mul_cancel a
    have hsq : (a : ZMod (p^s)) * (a : ZMod (p^s)) = 1 := by
      rw [← Units.val_mul, hu, Units.val_one]
    rcases sq_eq_one_iff_prime_pow hp hodd hsq with h | h
    · exact Or.inl (Units.ext (by simpa using h))
    · exact Or.inr (Units.ext (by simpa using h))
  have hker : (∏ x ∈ (Finset.univ : Finset (ZMod (p^s))ˣ).erase (-1), x) = 1 := by
    refine Finset.prod_involution (fun x _ => x⁻¹) (fun a _ => mul_inv_cancel a)
      (fun a ha hne hfix => ?_) (fun a ha => ?_) (fun a _ => inv_inv a)
    · rcases hself a hfix with h | h
      · exact hne h
      · exact (Finset.mem_erase.mp ha).1 h
    · refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
      exact (Finset.mem_erase.mp ha).1 (by simpa using congrArg (fun y => y⁻¹) h)
  rw [← Finset.insert_erase (Finset.mem_univ (-1 : (ZMod (p^s))ˣ)),
    Finset.prod_insert (Finset.notMem_erase _ _), hker, mul_one]

/-- The units of `ZMod (p ^ s)` are represented exactly once by the integers
in `[0, p ^ s)` prime to `p`, so their product is `-1`. -/
lemma prod_natCast_coprime_range {p s : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hs : 0 < s)
    [NeZero (p^s)] :
    ∏ j ∈ (Finset.range (p^s)).filter (fun j => ¬ p ∣ j), (j : ZMod (p^s)) = -1 := by
  have hunits : ∏ x : (ZMod (p^s))ˣ, ((x : ZMod (p^s))) = -1 := by
    simp_rw [← Units.coeHom_apply, ← map_prod (Units.coeHom (ZMod (p^s))),
      prod_units_prime_pow hp hodd, Units.coeHom_apply, Units.val_neg, Units.val_one]
  rw [← hunits]
  symm
  refine Finset.prod_bij (fun a _ => ((a : ZMod (p^s)).val)) ?_ ?_ ?_ ?_
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [← ZMod.isUnit_natCast_iff_not_dvd_pow hp hs, ZMod.natCast_val, ZMod.cast_id]
    exact a.isUnit
  · intro a _ b _ h
    exact Units.ext (ZMod.val_injective _ h)
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    have hcop : Nat.Coprime b (p^s) :=
      Nat.Coprime.pow_right s ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb2).symm
    refine ⟨ZMod.unitOfCoprime b hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt (Finset.mem_range.mp hb1)]
  · intro a _
    rw [ZMod.natCast_val, ZMod.cast_id]

/-- Lemma 2a, product step: the integers prime to `p` in **any** block of
`p ^ s` consecutive integers represent each unit of `ZMod (p ^ s)` once, so
their product is `-1`. -/
lemma prod_natCast_coprime_block {p s : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hs : 0 < s)
    [NeZero (p^s)] (a : ℕ) :
    ∏ j ∈ (Finset.Ico a (a + p^s)).filter (fun j => ¬ p ∣ j), (j : ZMod (p^s)) = -1 := by
  classical
  set g : ℕ → ZMod (p^s) := fun j => if ¬ p ∣ j then (j : ZMod (p^s)) else 1 with hg
  have hfil : ∀ b c : ℕ,
      ∏ j ∈ (Finset.Ico b c).filter (fun j => ¬ p ∣ j), (j : ZMod (p^s))
        = ∏ j ∈ Finset.Ico b c, g j := fun b c => Finset.prod_filter _ _
  have hshift : ∀ b : ℕ, g (b + p^s) = g b := by
    intro b
    have hdvd : p ∣ b + p^s ↔ p ∣ b := by
      constructor
      · intro h
        exact (Nat.dvd_add_right (dvd_pow_self p hs.ne')).mp (by rwa [Nat.add_comm] at h)
      · intro h
        exact Nat.dvd_add h (dvd_pow_self p hs.ne')
    have hcast : ((b + p^s : ℕ) : ZMod (p^s)) = (b : ZMod (p^s)) := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    simp only [hg, hdvd, hcast]
  have hunit : ∀ b : ℕ, IsUnit (g b) := by
    intro b
    by_cases h : p ∣ b
    · simp [hg, h]
    · simp only [hg, h, not_false_eq_true, if_pos]
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).mpr h
  have hstep : ∀ b : ℕ, (∏ j ∈ Finset.Ico (b+1) (b+1+p^s), g j)
      = ∏ j ∈ Finset.Ico b (b+p^s), g j := by
    intro b
    have h1 : (∏ j ∈ Finset.Ico b (b+p^s+1), g j)
        = (∏ j ∈ Finset.Ico b (b+p^s), g j) * g (b+p^s) :=
      Finset.prod_Ico_succ_top (by omega) _
    have h2 : (∏ j ∈ Finset.Ico b (b+p^s+1), g j)
        = g b * ∏ j ∈ Finset.Ico (b+1) (b+p^s+1), g j :=
      Finset.prod_eq_prod_Ico_succ_bot (by omega) _
    have h3 : g b * (∏ j ∈ Finset.Ico (b+1) (b+1+p^s), g j)
        = g b * ∏ j ∈ Finset.Ico b (b+p^s), g j := by
      rw [show b+1+p^s = b+p^s+1 by omega, ← h2, h1, hshift b, mul_comm]
    exact ((hunit b).mul_right_inj).mp h3
  induction a with
  | zero =>
    simpa using prod_natCast_coprime_range hp hodd hs
  | succ a ih =>
    rw [hfil, hstep a, ← hfil]
    exact ih

/-- Lemma 2, degree one, over a full residue block `[0, p ^ s)`. -/
lemma sum_inv_sq_coprime_range {p s : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hs : 0 < s)
    [NeZero (p^s)] :
    ∑ j ∈ (Finset.range (p^s)).filter (fun j => ¬ p ∣ j), ((j : ZMod (p^s))⁻¹)^2 = 0 := by
  rw [← sum_inv_sq_units_prime_pow hp hp3 hs]
  symm
  refine Finset.sum_bij (fun a _ => ((a : ZMod (p^s)).val)) ?_ ?_ ?_ ?_
  · intro a _
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [← ZMod.isUnit_natCast_iff_not_dvd_pow hp hs, ZMod.natCast_val, ZMod.cast_id]
    exact a.isUnit
  · intro a _ b _ h
    exact Units.ext (ZMod.val_injective _ h)
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    have hcop : Nat.Coprime b (p^s) :=
      Nat.Coprime.pow_right s ((Nat.Prime.coprime_iff_not_dvd hp).mpr hb2).symm
    refine ⟨ZMod.unitOfCoprime b hcop, Finset.mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt (Finset.mem_range.mp hb1)]
  · intro a _
    rw [ZMod.natCast_val, ZMod.cast_id, ZMod.inv_coe_unit]

/-- Lemma 2, degree one, over **any** block of `p ^ s` consecutive integers:
the inverse squares of the units in the block sum to zero modulo `p ^ s`. -/
lemma sum_inv_sq_coprime_block {p s : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hs : 0 < s)
    [NeZero (p^s)] (a : ℕ) :
    ∑ j ∈ (Finset.Ico a (a + p^s)).filter (fun j => ¬ p ∣ j),
      ((j : ZMod (p^s))⁻¹)^2 = 0 := by
  classical
  set h : ℕ → ZMod (p^s) :=
    fun j => if ¬ p ∣ j then ((j : ZMod (p^s))⁻¹)^2 else 0 with hh
  have hfil : ∀ b c : ℕ,
      ∑ j ∈ (Finset.Ico b c).filter (fun j => ¬ p ∣ j), ((j : ZMod (p^s))⁻¹)^2
        = ∑ j ∈ Finset.Ico b c, h j := fun b c => Finset.sum_filter _ _
  have hshift : ∀ b : ℕ, h (b + p^s) = h b := by
    intro b
    have hdvd : p ∣ b + p^s ↔ p ∣ b := by
      constructor
      · intro hd
        exact (Nat.dvd_add_right (dvd_pow_self p hs.ne')).mp (by rwa [Nat.add_comm] at hd)
      · intro hd
        exact Nat.dvd_add hd (dvd_pow_self p hs.ne')
    have hcast : ((b + p^s : ℕ) : ZMod (p^s)) = (b : ZMod (p^s)) := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    simp only [hh, hdvd, hcast]
  have hstep : ∀ b : ℕ, (∑ j ∈ Finset.Ico (b+1) (b+1+p^s), h j)
      = ∑ j ∈ Finset.Ico b (b+p^s), h j := by
    intro b
    have h1 : (∑ j ∈ Finset.Ico b (b+p^s+1), h j)
        = (∑ j ∈ Finset.Ico b (b+p^s), h j) + h (b+p^s) :=
      Finset.sum_Ico_succ_top (by omega) _
    have h2 : (∑ j ∈ Finset.Ico b (b+p^s+1), h j)
        = h b + ∑ j ∈ Finset.Ico (b+1) (b+p^s+1), h j :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have h3 : h b + (∑ j ∈ Finset.Ico (b+1) (b+1+p^s), h j)
        = h b + ∑ j ∈ Finset.Ico b (b+p^s), h j := by
      rw [show b+1+p^s = b+p^s+1 by omega, ← h2, h1, hshift b, add_comm]
    exact add_left_cancel h3
  induction a with
  | zero =>
    simpa using sum_inv_sq_coprime_range hp hp3 hs
  | succ a ih =>
    rw [hfil, hstep a, ← hfil]
    exact ih

/-- Morita's finite model: the value at a nonnegative integer `n` of the
`p`-adic gamma function, read modulo `q`. -/
def morita (p q n : ℕ) : ZMod q :=
  (-1 : ZMod q) ^ n *
    ∏ j ∈ (Finset.Ico 1 n).filter (fun j => ¬ p ∣ j), (j : ZMod q)

lemma gammaQuarter_eq_morita (p q : ℕ) :
    gammaQuarter p q = morita p q ((4 : ZMod q)⁻¹).val := rfl

lemma morita_zero (p q : ℕ) : morita p q 0 = 1 := by simp [morita]

/-- Lemma 2a: `Γ_p` is constant on residues modulo `p ^ s`.  This is the
periodicity of the finite model `morita`, whose only input is the block
product of units. -/
lemma morita_shift {p s : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hs : 0 < s)
    [NeZero (p^s)] (n : ℕ) :
    morita p (p^s) (n + p^s) = morita p (p^s) n := by
  classical
  have hoddpow : Odd (p^s) := (hp.odd_of_ne_two hodd).pow
  have hsign : (-1 : ZMod (p^s))^(p^s) = -1 := hoddpow.neg_one_pow
  have hsq : (-1 : ZMod (p^s)) * (-1) = 1 := by ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hset : (Finset.range (p^s)).filter (fun j => ¬ p ∣ j)
        = (Finset.Ico 1 (p^s)).filter (fun j => ¬ p ∣ j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact h2 (dvd_zero p)), h1⟩, h2⟩
      · rintro ⟨⟨_, h1⟩, h2⟩
        exact ⟨h1, h2⟩
    have hrange : ∏ j ∈ (Finset.Ico 1 (p^s)).filter (fun j => ¬ p ∣ j),
        (j : ZMod (p^s)) = -1 := by
      rw [← hset]
      exact prod_natCast_coprime_range hp hodd hs
    rw [morita_zero, morita, Nat.zero_add, hsign, hrange, hsq]
  · have hsplit : (∏ j ∈ (Finset.Ico 1 n).filter (fun j => ¬ p ∣ j), (j : ZMod (p^s))) *
        (∏ j ∈ (Finset.Ico n (n + p^s)).filter (fun j => ¬ p ∣ j), (j : ZMod (p^s)))
        = ∏ j ∈ (Finset.Ico 1 (n + p^s)).filter (fun j => ¬ p ∣ j), (j : ZMod (p^s)) := by
      rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter]
      exact Finset.prod_Ico_consecutive _ hn (by omega)
    rw [morita, morita, ← hsplit, prod_natCast_coprime_block hp hodd hs n, pow_add, hsign]
    ring

/-- The Morita recurrence: `Γ_p(n+1) = -n·Γ_p(n)` on units and
`Γ_p(n+1) = -Γ_p(n)` at multiples of `p`. -/
lemma morita_succ {p q : ℕ} (n : ℕ) :
    morita p q (n+1) = -(if p ∣ n then 1 else (n : ZMod q)) * morita p q n := by
  classical
  have hprod : ∏ j ∈ (Finset.Ico 1 (n+1)).filter (fun j => ¬ p ∣ j), (j : ZMod q)
      = (∏ j ∈ (Finset.Ico 1 n).filter (fun j => ¬ p ∣ j), (j : ZMod q)) *
        (if p ∣ n then 1 else (n : ZMod q)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.prod_filter, Finset.prod_filter,
        Finset.prod_Ico_succ_top hn (fun j => if ¬ p ∣ j then (j : ZMod q) else 1)]
      by_cases h : p ∣ n <;> simp [h]
  rw [morita, morita, hprod, pow_succ]
  by_cases h : p ∣ n
  · simp only [h, if_pos]
    ring
  · simp only [h, if_neg, if_false]
    ring

lemma morita_add_mul {p s : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hs : 0 < s)
    [NeZero (p^s)] (n t : ℕ) :
    morita p (p^s) (n + t*p^s) = morita p (p^s) n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n + (t+1)*p^s = (n + t*p^s) + p^s by ring,
      morita_shift hp hodd hs, ih]

lemma morita_mod {p s : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hs : 0 < s)
    [NeZero (p^s)] (n : ℕ) :
    morita p (p^s) n = morita p (p^s) (n % p^s) := by
  conv_lhs => rw [← Nat.mod_add_div n (p^s)]
  rw [mul_comm (p^s) (n / p^s)]
  exact morita_add_mul hp hodd hs _ _

/-- Lemma 2a: congruent arguments give congruent values. -/
lemma morita_congr {p s : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hs : 0 < s)
    [NeZero (p^s)] {m n : ℕ} (h : m ≡ n [MOD p^s]) :
    morita p (p^s) m = morita p (p^s) n := by
  rw [morita_mod hp hodd hs m, morita_mod hp hodd hs n, h]

/-- Lemma 2a: the values of `Γ_p` are units. -/
lemma morita_isUnit {p s : ℕ} (hp : p.Prime) (hs : 0 < s) [NeZero (p^s)] (n : ℕ) :
    IsUnit (morita p (p^s) n) := by
  classical
  refine IsUnit.mul ((isUnit_one.neg).pow n) ?_
  refine Finset.prod_induction _ (fun x => IsUnit x) (fun a b => IsUnit.mul) isUnit_one ?_
  intro j hj
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).mpr (Finset.mem_filter.mp hj).2

end UnitSums

section OddEvenBlocks

/-- The factor of the block products of Lemmas 2 and 3: the class of `j` modulo
`q` when `p ∤ j`, and `1` otherwise.  Writing the partial products of `A_k` with
these factors removes the multiples of `p`, which cancel between `A_n` and
`A_m`. -/
def blockFactor (p q j : ℕ) : ZMod q := if ¬ p ∣ j then (j : ZMod q) else 1

lemma blockFactor_of_dvd {p q j : ℕ} (h : p ∣ j) : blockFactor p q j = 1 := by
  simp [blockFactor, h]

lemma blockFactor_of_not_dvd {p q j : ℕ} (h : ¬ p ∣ j) :
    blockFactor p q j = (j : ZMod q) := by
  simp [blockFactor, h]

/-- The number of factors of a block product: the integers of `S` prime to `p`. -/
def unitCard (p : ℕ) (S : Finset ℕ) : ℕ := (S.filter (fun j => ¬ p ∣ j)).card

lemma prod_blockFactor_eq_filter (p q : ℕ) (S : Finset ℕ) :
    ∏ j ∈ S, blockFactor p q j
      = ∏ j ∈ S.filter (fun j => ¬ p ∣ j), (j : ZMod q) :=
  (Finset.prod_filter _ _).symm

/-- Negating every factor of a block product contributes `(-1)` once for each
index prime to `p`. -/
lemma prod_neg_blockFactor (p q : ℕ) (S : Finset ℕ) :
    (∏ j ∈ S, if ¬ p ∣ j then -(j : ZMod q) else 1)
      = (-1)^(unitCard p S) * ∏ j ∈ S, blockFactor p q j := by
  rw [← Finset.prod_filter, prod_blockFactor_eq_filter, unitCard]
  calc ∏ j ∈ S.filter (fun j => ¬ p ∣ j), -(j : ZMod q)
      = ∏ j ∈ S.filter (fun j => ¬ p ∣ j), (-1) * (j : ZMod q) :=
        Finset.prod_congr rfl fun j _ => by ring
    _ = (-1)^((S.filter (fun j => ¬ p ∣ j)).card) *
          ∏ j ∈ S.filter (fun j => ¬ p ∣ j), (j : ZMod q) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- **Reflection in a block.**  Modulo `q` the factor at `q - i` is minus the
factor at `i`, since `q ≡ 0` and `p ∣ q`. -/
lemma blockFactor_reflect {p q i : ℕ} (hpq : p ∣ q) (hi : i ≤ q) :
    blockFactor p q (q - i) = if ¬ p ∣ i then -(i : ZMod q) else 1 := by
  have hdvd : p ∣ q - i ↔ p ∣ i := by
    constructor
    · intro h
      have h2 := Nat.dvd_sub hpq h
      rwa [Nat.sub_sub_self hi] at h2
    · intro h
      exact Nat.dvd_sub hpq h
  by_cases h : p ∣ i
  · simp [blockFactor, hdvd.mpr h, h]
  · have hc : ((q - i : ℕ) : ZMod q) = -(i : ZMod q) := by
      rw [Nat.cast_sub hi, ZMod.natCast_self, zero_sub]
    have h2 : ¬ p ∣ q - i := fun hc' => h (hdvd.mp hc')
    simp [blockFactor, h2, h, hc]

/-- The upper half of a block is the reflection of its lower half: for
`q = 2n+1` with `p ∣ q`, the product over `[n+1, q)` is `(-1)^c` times the
product over `[1, n+1)`. -/
lemma prod_blockFactor_upper {p q n : ℕ} (hpq : p ∣ q) (hq : q = 2*n+1) :
    ∏ j ∈ Finset.Ico (n+1) q, blockFactor p q j
      = (-1)^(unitCard p (Finset.Ico 1 (n+1))) *
          ∏ j ∈ Finset.Ico 1 (n+1), blockFactor p q j := by
  have hrefl := Finset.prod_Ico_reflect (fun j => blockFactor p q j) 1
    (show n+1 ≤ (2*n+1)+1 by omega)
  rw [show (2*n+1)+1-(n+1) = n+1 from by omega,
    show (2*n+1)+1-1 = 2*n+1 from by omega, ← hq] at hrefl
  rw [← hrefl, ← prod_neg_blockFactor]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_Ico] at hi
  exact blockFactor_reflect hpq (by omega)

/-- Wilson's theorem in the present notation: the block product over a full
period `[1, p^s)` is `-1`. -/
lemma prod_blockFactor_full {p s : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hs : 0 < s)
    [NeZero (p^s)] :
    ∏ j ∈ Finset.Ico 1 (p^s), blockFactor p (p^s) j = -1 := by
  have h := prod_natCast_coprime_range hp hodd hs
  rw [← prod_blockFactor_eq_filter, Finset.range_eq_Ico,
    Finset.prod_eq_prod_Ico_succ_bot
      (show 0 < p^s from Nat.pos_of_ne_zero (NeZero.ne _))] at h
  rwa [blockFactor_of_dvd (dvd_zero p), one_mul] at h

/-- Pairing the odd and even indices: the product of `f(2i+1) f(2i+2)` over
`i < n` is the product of `f` over `[1, 2n]`. -/
lemma prod_pair_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∏ i ∈ Finset.range n, (f (2*i+1) * f (2*i+2)))
      = ∏ j ∈ Finset.Ico 1 (2*n+1), f j := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ih, show 2*(k+1)+1 = ((2*k+1)+1)+1 from by ring,
        Finset.prod_Ico_succ_top (by omega : 1 ≤ (2*k+1)+1),
        Finset.prod_Ico_succ_top (by omega : 1 ≤ 2*k+1),
        show (2*k+1)+1 = 2*k+2 from by ring]
      rw [mul_assoc]

/-- The same pairing indexed as in `A_k = ∏_{i=1}^k (2i-1)/(2i)`. -/
lemma prod_pair_Ico {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∏ i ∈ Finset.Ico 1 (n+1), (f (2*i-1) * f (2*i)))
      = ∏ j ∈ Finset.Ico 1 (2*n+1), f j := by
  rw [Finset.prod_Ico_eq_prod_range, show n+1-1 = n from rfl, ← prod_pair_range f n]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show 2*(1+i)-1 = 2*i+1 from by omega, show 2*(1+i) = 2*i+2 from by omega]

/-- The even half of a block: each even index contributes an extra factor `2`
for every index prime to `p`. -/
lemma prod_blockFactor_two_mul {p q : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (S : Finset ℕ) :
    ∏ i ∈ S, blockFactor p q (2*i)
      = (2 : ZMod q)^(unitCard p S) * ∏ i ∈ S, blockFactor p q i := by
  have hp2 : ¬ p ∣ 2 := by
    intro h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hd : ∀ i : ℕ, p ∣ 2*i ↔ p ∣ i := by
    intro i
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul hp).mp h with h2 | hi
      · exact absurd h2 hp2
      · exact hi
    · exact fun h => Dvd.dvd.mul_left h 2
  have hstep : ∀ i : ℕ,
      blockFactor p q (2*i) = if ¬ p ∣ i then (2 : ZMod q) * (i : ZMod q) else 1 := by
    intro i
    by_cases h : p ∣ i
    · simp [blockFactor, (hd i).mpr h, h]
    · have h2 : ¬ p ∣ 2*i := fun hc => h ((hd i).mp hc)
      simp [blockFactor, h2, h, Nat.cast_mul]
  simp_rw [hstep]
  rw [← Finset.prod_filter, prod_blockFactor_eq_filter, unitCard,
    Finset.prod_mul_distrib, Finset.prod_const]

/-- The number of indices prime to `p` in `[1, n]`. -/
lemma unitCard_Ico_one (p n : ℕ) : unitCard p (Finset.Ico 1 (n+1)) = n - n/p := by
  classical
  have hset : Finset.Ico 1 (n+1) = Finset.Ioc 0 n := by
    ext x; simp; omega
  have hdvd : ((Finset.Ioc 0 n).filter (fun x => p ∣ x)).card = n / p :=
    Nat.Ioc_filter_dvd_card_eq_div n p
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.Ioc 0 n) (p := fun x => p ∣ x)
  rw [hdvd, Nat.card_Ioc] at hsplit
  rw [unitCard, hset]
  omega

/-- **Lemma 3, the ratio `A_n/A_m`.**  For a prime `p ≡ 1 mod 4` the product of
the odd integers below `p^r` prime to `p` agrees modulo `p^r` with the product
of the even ones.  Since the multiples of `p` in the two products of
`A_k = ∏_{i=1}^k (2i-1)/(2i)` contribute exactly `A_m`, this is the congruence
`A_n ≡ A_m mod p^r` of Lemma 3.  It is the one place where `p ≡ 1 mod 4` is
used: the two products differ by `(-4)^{-c}` with `2c = φ(p^r)`, which is `1`
exactly when `4 ∣ p - 1`; for `p ≡ 3 mod 4` the ratio is `-1`. -/
lemma prod_odd_eq_prod_even {p r n : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hmod : p % 4 = 1) (hr : 0 < r) (hn : p^r = 2*n+1) :
    (∏ i ∈ Finset.Ico 1 (n+1), blockFactor p (p^r) (2*i-1))
      = ∏ i ∈ Finset.Ico 1 (n+1), blockFactor p (p^r) (2*i) := by
  classical
  haveI : NeZero (p^r) := ⟨pow_ne_zero r hp.pos.ne'⟩
  have hodd : p ≠ 2 := by omega
  set c := unitCard p (Finset.Ico 1 (n+1)) with hc
  set P := ∏ i ∈ Finset.Ico 1 (n+1), blockFactor p (p^r) i with hP
  set O := ∏ i ∈ Finset.Ico 1 (n+1), blockFactor p (p^r) (2*i-1) with hO
  set E := ∏ i ∈ Finset.Ico 1 (n+1), blockFactor p (p^r) (2*i) with hE
  -- (1) Wilson: the odd and even halves multiply to the full block product
  have h1 : O * E = -1 := by
    rw [hO, hE, ← Finset.prod_mul_distrib, prod_pair_Ico, ← hn]
    exact prod_blockFactor_full hp hodd hr
  -- (2) reflection: the full block product is `(-1)^c P^2`
  have h2 : (-1 : ZMod (p^r))^c * P^2 = -1 := by
    have hsplit := Finset.prod_Ico_consecutive (fun j => blockFactor p (p^r) j)
      (show 1 ≤ n+1 by omega) (show n+1 ≤ p^r by omega)
    rw [prod_blockFactor_upper (dvd_pow_self p hr.ne') hn,
      prod_blockFactor_full hp hodd hr] at hsplit
    rw [hP, hc]
    linear_combination hsplit
  -- (3) the even half carries one factor `2` per index prime to `p`
  have h3 : E = (2 : ZMod (p^r))^c * P := by
    rw [hE, hP, hc]
    exact prod_blockFactor_two_mul hp hodd _
  -- (4) counting: `2c = φ(p^r)`, and `c` is even because `4 ∣ p - 1`
  obtain ⟨m, hm⟩ : ∃ m, p^(r-1) = 2*m+1 := by
    have hodd' : p^(r-1) % 2 = 1 :=
      Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr (by omega)))
    exact ⟨p^(r-1)/2, by omega⟩
  have hpow : p^r = p^(r-1) * p := by
    conv_lhs => rw [show r = (r-1) + 1 from by omega]
    rw [pow_succ]
  obtain ⟨k, hk⟩ : ∃ k, p = 2*k+1 := ⟨p/2, by omega⟩
  have hnm : n = p*m + k := by
    have ha : 2*n+1 = p^(r-1) * p := by rw [← hpow, hn]
    have hb : p^(r-1) * p = (2*m+1) * p := by rw [hm]
    have hcc : (2*m+1) * p = 2*(p*m) + p := by ring
    omega
  have hmn : m ≤ n := by
    have : m ≤ p*m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hdiv : n / p = m := by
    rw [hnm, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : k < p),
      Nat.add_zero]
  have hcval : c = n - m := by rw [hc, unitCard_Ico_one, hdiv]
  have hc2 : 2*c + p^(r-1) = p^r := by omega
  have hphi : Nat.totient (p^r) + p^(r-1) = p^r := by
    rw [Nat.totient_prime_pow hp hr]
    have hstep : p^(r-1) * (p-1) + p^(r-1) = p^(r-1) * p := by
      calc p^(r-1) * (p-1) + p^(r-1) = p^(r-1) * ((p-1) + 1) := by ring
        _ = p^(r-1) * p := by rw [show (p-1) + 1 = p from by omega]
    rw [hstep, ← hpow]
  have htot : 2*c = Nat.totient (p^r) := by omega
  have h2c : 2*c = p^(r-1) * (p-1) := by rw [htot, Nat.totient_prime_pow hp hr]
  have hcEven : Even c := by
    obtain ⟨j, hj⟩ : 4 ∣ (p-1) := by omega
    have hdouble : 2*c = 2*((p^(r-1) * j) + (p^(r-1) * j)) := by
      rw [h2c, hj]; ring
    exact ⟨p^(r-1) * j, by omega⟩
  -- (5) Euler's theorem for the unit `2`
  have hunit : IsUnit (2 : ZMod (p^r)) := by
    have h := (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp hr).mpr
      (by intro hdd; have := Nat.le_of_dvd (by norm_num) hdd; omega)
    simpa using h
  have heuler : (2 : ZMod (p^r))^(Nat.totient (p^r)) = 1 := by
    obtain ⟨u, hu⟩ := hunit
    have hpc : u ^ Nat.totient (p^r) = 1 := by
      rw [← ZMod.card_units_eq_totient]
      exact pow_card_eq_one
    have hval := congrArg (fun x : (ZMod (p^r))ˣ => (x : ZMod (p^r))) hpc
    simpa [hu] using hval
  have h44 : (2 : ZMod (p^r))^c * (2 : ZMod (p^r))^c = 1 := by
    rw [← pow_add, show c + c = 2*c from by omega, htot, heuler]
  have hneg : (-1 : ZMod (p^r))^c = 1 := hcEven.neg_one_pow
  -- (6) assembling: `E^2 = -1 = O * E`, and `E` is invertible
  have hE2 : E^2 = -1 := by
    rw [h3]
    calc ((2 : ZMod (p^r))^c * P)^2
        = ((2 : ZMod (p^r))^c * (2 : ZMod (p^r))^c) * P^2 := by ring
      _ = P^2 := by rw [h44, one_mul]
      _ = (-1 : ZMod (p^r))^c * P^2 := by rw [hneg, one_mul]
      _ = -1 := h2
  linear_combination (-E) * h1 + O * hE2

end OddEvenBlocks

section IndexBounds

private lemma pow_25_ge (q : ℕ) (hq : 1 ≤ q) : 2*q + 2 ≤ 25^q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.eq_or_lt_of_le hq with h | h
    · simp [← h]
    · have hq' : 1 ≤ q := by omega
      have h1 := ih hq'
      calc 2*(q+1) + 2 ≤ 25*(2*q+2) := by omega
        _ ≤ 25*25^q := Nat.mul_le_mul_left 25 h1
        _ = 25^(q+1) := by ring

/-- The index bound of Lemma 4: with `e = ⌊log_p (2l)⌋` and `q = ⌊l/p⌋`,
either the `q` negative-power factors already supply the `e` powers of `p`
lost in the scalar comparison, or `l < p ≤ 2l`, where instead `v_p(A_l) = 1`. -/
lemma index_bound {p l : ℕ} (hp : 5 ≤ p) (hl : 0 < l) :
    Nat.log p (2*l) ≤ 2*(l/p) ∨ (Nat.log p (2*l) ≤ 1 ∧ l < p) := by
  by_cases hlp : l < p
  · refine Or.inr ⟨?_, hlp⟩
    have h2 : 2*l < p^2 := by nlinarith
    have := Nat.log_lt_of_lt_pow (show 2*l ≠ 0 by omega) h2
    omega
  · left
    push_neg at hlp
    set q := l / p with hq
    have hq1 : 1 ≤ q := Nat.one_le_div_iff (by omega) |>.mpr hlp
    by_contra hcon
    push_neg at hcon
    have hpe : p ^ Nat.log p (2*l) ≤ 2*l :=
      Nat.pow_log_le_self p (by omega)
    have hstep : p^(2*q+1) ≤ p ^ Nat.log p (2*l) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : l < p * (q + 1) := by
      have hmod := Nat.div_add_mod l p
      have hm : l % p < p := Nat.mod_lt _ (by omega)
      calc l = p*q + l % p := by rw [hq]; omega
        _ < p*q + p := by omega
        _ = p * (q+1) := by ring
    have hbig : 2 * p * (q+1) ≤ p^(2*q+1) := by
      have h25 : 25^q ≤ p^(2*q) := by
        calc 25^q = (5^2)^q := by norm_num
          _ ≤ (p^2)^q := Nat.pow_le_pow_left (Nat.pow_le_pow_left hp 2) q
          _ = p^(2*q) := by rw [← pow_mul, Nat.mul_comm]
      calc 2*p*(q+1) = p * (2*q+2) := by ring
        _ ≤ p * 25^q := Nat.mul_le_mul_left p (pow_25_ge q hq1)
        _ ≤ p * p^(2*q) := Nat.mul_le_mul_left p h25
        _ = p^(2*q+1) := by rw [← pow_succ']
    have hfin : 2 * (p*(q+1)) ≤ 2*l := by
      calc 2*(p*(q+1)) = 2*p*(q+1) := by ring
        _ ≤ p^(2*q+1) := hbig
        _ ≤ p ^ Nat.log p (2*l) := hstep
        _ ≤ 2*l := hpe
    set X := p*(q+1) with hX
    omega

/-- If `l < p ≤ 2l` then `p` divides the central binomial coefficient:
`p` divides `(2l)!` but not `l!`. -/
lemma prime_dvd_centralBinom {p l : ℕ} (hp : p.Prime) (h1 : l < p) (h2 : p ≤ 2*l) :
    p ∣ Nat.choose (2*l) l := by
  have hfac : Nat.choose (2*l) l * Nat.factorial l * Nat.factorial (2*l - l)
      = Nat.factorial (2*l) :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [show 2*l - l = l by omega] at hfac
  have hd : p ∣ Nat.factorial (2*l) := Nat.dvd_factorial hp.pos h2
  rw [← hfac] at hd
  have hnl : ¬ p ∣ Nat.factorial l := fun h => absurd ((Nat.Prime.dvd_factorial hp).mp h) (by omega)
  rcases (hp.dvd_mul.mp hd) with h | h
  · exact (hp.dvd_mul.mp h).resolve_right hnl
  · exact absurd h hnl

/-- The valuation inequality behind Lemma 4: the `⌊l/p⌋` negative-power
factors together with the three copies of `v_p(A_l)` always cover the
`⌊log_p (2l)⌋` powers of `p` lost when the scalars are compared. -/
lemma lemma4_power_bound {p l : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hl : 0 < l) :
    Nat.log p (2*l) ≤ 2*(l/p) + 3 * (Nat.choose (2*l) l).factorization p := by
  rcases index_bound hp5 hl with h | ⟨h1, h2⟩
  · omega
  · rcases Nat.eq_zero_or_pos (Nat.log p (2*l)) with h0 | h0
    · omega
    · have hple : p ≤ 2*l := by
        have := Nat.pow_log_le_self p (show 2*l ≠ 0 by omega)
        calc p = p^1 := (pow_one p).symm
          _ ≤ p ^ Nat.log p (2*l) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ 2*l := this
      have hv : 0 < (Nat.choose (2*l) l).factorization p :=
        hp.factorization_pos_of_dvd (Nat.choose_pos (by omega)).ne'
          (prime_dvd_centralBinom hp h2 hple)
      omega

end IndexBounds

section Descent
variable {p : ℕ} [Fact p.Prime]

lemma inverse64 (hp3 : 3 < p) : ∃ u : ℤ_[p], 64*u = 1 := by
  have ht : IsUnit (2 : ℤ_[p]) := by
    by_contra h
    have hd := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
    obtain ⟨v, hv⟩ := hd
    have hz := congrArg PadicInt.toZMod hv
    rw [map_ofNat, map_mul, map_natCast, ZMod.natCast_self, zero_mul] at hz
    have hh : (↑(2 : ℕ) : ZMod p) = 0 := by simpa using hz
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    omega
  have hs : IsUnit (64 : ℤ_[p]) := by
    rw [show (64 : ℤ_[p]) = 2^6 by norm_num]
    exact ht.pow _
  obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mp hs
  exact ⟨u, hu.symm⟩

/-- Every residue modulo `p ^ n` lifts to a `p`-adic integer. -/
lemma exists_toZModPow_eq (n : ℕ) (x : ZMod (p ^ n)) :
    ∃ g : ℤ_[p], PadicInt.toZModPow n g = x := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Nat.Prime.ne_zero (Fact.out (p := p.Prime)))⟩
  refine ⟨(x.val : ℤ_[p]), ?_⟩
  rw [map_natCast]
  exact ZMod.natCast_zmod_val x

/-- The lift required by `descent_of_quotient` for Lemma 2a always exists;
the arithmetic content of Lemma 2a is instead the identification of
`gammaQuarter` with Morita's `Γ_p (1/4)`, used through `hc`. -/
lemma exists_gamma_lift (r : ℕ) :
    ∃ g : ℤ_[p], PadicInt.toZModPow (3*r) g = gammaQuarter p (p ^ (3*r)) :=
  exists_toZModPow_eq _ _

/-- Bridge from the field-level quotient of Lemmas 3 and 5 to the integral
constant term `c 0` required by `descent_of_quotient`: evaluate at `z = 0`
over `ℚ_[p]` and use injectivity of `ℤ_[p] → ℚ_[p]`. -/
lemma hc_bridge {r : ℕ} (hr : 0 < r) (G Q : ℚ_[p] → ℚ_[p]) (u g : ℤ_[p])
    (c : ℕ → ℤ_[p]) (hu : (64 : ℤ_[p])*u = 1)
    (hg : G 0 = -((g : ℚ_[p]))^4)
    (hq : ∀ z, E p (p^(r-1)) G z = B ((p^(r-1)-1)/2) z * Q z)
    (hc0 : ((c 0 : ℤ_[p]) : ℚ_[p]) = Q 0) :
    c 0 = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u := by
  have hmap := quotient_zero (PadicInt.Coe.ringHom (p := p)) p (p^(r-1)) G Q u g hu hg hq
  rw [show p*p^(r-1) = p^r by
    rw [← pow_succ']; congr 1; omega] at hmap
  rw [← PadicInt.coe_inj, hc0, hmap]
  rfl

lemma dvd_hasSum {n : ℕ} {a : ℕ → ℤ_[p]} {s : ℤ_[p]}
    (hs : HasSum a s) (ha : ∀ i, (p : ℤ_[p])^n ∣ a i) :
    (p : ℤ_[p])^n ∣ s := by
  have bound (x : ℤ_[p]) := PadicInt.norm_le_pow_iff_mem_span_pow x n
  simp only [Ideal.mem_span_singleton] at bound
  apply (bound s).mp
  exact le_of_tendsto hs.norm (Filter.Eventually.of_forall fun t =>
    (bound _).mpr (Finset.dvd_sum fun i _ => ha i))

lemma descent_term {R : Type*} [CommRing R] (x : R) {r d : ℕ}
    (hr : 0 < r) (hd : 2 ≤ d) {c : R} (hc : x^(2*d) ∣ c) :
    x^(3*r) ∣ c * (x^(r-1))^(2*d) := by
  apply dvd_trans _ (mul_dvd_mul hc (dvd_refl _))
  rw [← pow_mul, ← pow_add]
  apply pow_dvd_pow
  rw [show 2*d+(r-1)*(2*d) = r*(2*d) by
    rw [← one_add_mul, show 1+(r-1) = r by omega], mul_comm 3 r]
  exact Nat.mul_le_mul_left r (by omega)

lemma descent_series {r : ℕ} (hr : 0 < r) (c : ℕ → ℤ_[p])
    (hlin : (p : ℤ_[p])^(r+2) ∣ c 1)
    (hdeg : ∀ d, 2 ≤ d → (p : ℤ_[p])^(2*d) ∣ c d)
    (hs : HasSum (fun i : ℕ => c (i+1) * ((p : ℤ_[p])^(r-1))^(2*(i+1))) (-c 0)) :
    (p : ℤ_[p])^(3*r) ∣ c 0 := by
  apply dvd_neg.mp
  apply dvd_hasSum hs
  intro i
  cases i with
  | zero =>
    apply dvd_trans _ (mul_dvd_mul hlin (dvd_refl _))
    rw [← pow_mul, ← pow_add, show r+2+(r-1)*(2*(0+1)) = 3*r by omega]
  | succ i => exact descent_term _ hr (by omega) (hdeg _ (by omega))

lemma descent_of_quotient {r : ℕ} (hr : 0 < r) (u g : ℤ_[p])
    (hu : 64*u = 1)
    (hg : PadicInt.toZModPow (3*r) g = gammaQuarter p (p^(3*r)))
    (c : ℕ → ℤ_[p])
    (hc : c 0 = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u)
    (hlin : (p : ℤ_[p])^(r+2) ∣ c 1)
    (hdeg : ∀ d, 2 ≤ d → (p : ℤ_[p])^(2*d) ∣ c d)
    (hroot : HasSum (fun d : ℕ => c d * ((p : ℤ_[p])^(r-1))^(2*d)) 0) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q := by
  apply reduce_descent p r (PadicInt.toZModPow (3*r)) u g hu hg
  rw [← hc]
  apply descent_series hr c hlin hdeg
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hroot
  simpa only [mul_zero, pow_zero, mul_one, zero_sub] using hroot

/-- Full assembly of the descent from the field-level data of Lemmas 3–5:
an interpolation factor `G`, the quotient `Q = E / B_m`, and the integral
coefficient sequence `c` of `Q`.  Everything after this is Lemmas 2–5. -/
lemma main_of_field_data {r : ℕ} (hr : 0 < r) (hp3 : 3 < p)
    (G Q : ℚ_[p] → ℚ_[p]) (g : ℤ_[p]) (c : ℕ → ℤ_[p])
    (hg : G 0 = -((g : ℚ_[p]))^4)
    (hgred : PadicInt.toZModPow (3*r) g = gammaQuarter p (p^(3*r)))
    (hq : ∀ z, E p (p^(r-1)) G z = B ((p^(r-1)-1)/2) z * Q z)
    (hc0 : ((c 0 : ℤ_[p]) : ℚ_[p]) = Q 0)
    (hlin : (p : ℤ_[p])^(r+2) ∣ c 1)
    (hdeg : ∀ d, 2 ≤ d → (p : ℤ_[p])^(2*d) ∣ c d)
    (hroot : HasSum (fun d : ℕ => c d * ((p : ℤ_[p])^(r-1))^(2*d)) 0) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q := by
  obtain ⟨u, hu⟩ := inverse64 hp3
  exact descent_of_quotient hr u g hu hgred c
    (hc_bridge hr G Q u g c hu hg hq hc0) hlin hdeg hroot

end Descent

section GoodSeries
variable {p : ℕ} [Fact p.Prime]

/-- The degreewise divisibility used throughout Lemmas 2–5: the coefficient of
`z^d` is divisible by `p^(2d)`.  The series `G`, `U` and `V` of Lemma 3 all
have this shape, and Lemma 5 asserts it for the quotient `Q`. -/
def IsGood (f : ℕ → ℤ_[p]) : Prop := ∀ d, (p : ℤ_[p])^(2*d) ∣ f d

lemma isGood_zero : IsGood (fun _ : ℕ => (0 : ℤ_[p])) := fun _ => dvd_zero _

lemma isGood_add {f g : ℕ → ℤ_[p]} (hf : IsGood f) (hg : IsGood g) :
    IsGood (fun d => f d + g d) := fun d => dvd_add (hf d) (hg d)

lemma isGood_neg {f : ℕ → ℤ_[p]} (hf : IsGood f) : IsGood (fun d => -f d) :=
  fun d => dvd_neg.mpr (hf d)

lemma isGood_sub {f g : ℕ → ℤ_[p]} (hf : IsGood f) (hg : IsGood g) :
    IsGood (fun d => f d - g d) := fun d => dvd_sub (hf d) (hg d)

lemma isGood_scalar (a : ℤ_[p]) {f : ℕ → ℤ_[p]} (hf : IsGood f) :
    IsGood (fun d => a * f d) := fun d => (hf d).mul_left a

/-- The Cauchy product of two coefficient sequences, the multiplication of the
series ring of Lemma 4a restricted to nonnegative degrees. -/
noncomputable def conv (f g : ℕ → ℤ_[p]) : ℕ → ℤ_[p] :=
  fun n => ∑ i ∈ Finset.range (n+1), f i * g (n - i)

lemma isGood_conv {f g : ℕ → ℤ_[p]} (hf : IsGood f) (hg : IsGood g) :
    IsGood (conv f g) := by
  intro d
  refine Finset.dvd_sum ?_
  intro i hi
  rw [Finset.mem_range] at hi
  have h := mul_dvd_mul (hf i) (hg (d - i))
  rwa [← pow_add, show 2*i + 2*(d-i) = 2*d by omega] at h

/-- Lemma 3's "formal geometric expansion": the inverse of a good series with
constant term one is again good. -/
lemma isGood_of_conv_eq_one {f g : ℕ → ℤ_[p]} (hf : IsGood f) (h0 : f 0 = 1)
    (hfg : ∀ n, conv f g n = if n = 0 then 1 else 0) : IsGood g := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simpa using one_dvd (g 0)
    · have hsplit : conv f g d
          = f 0 * g (d - 0) + ∑ i ∈ Finset.Ico 1 (d+1), f i * g (d - i) := by
        rw [conv, Finset.range_eq_Ico]
        exact Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have hz : conv f g d = 0 := by rw [hfg d, if_neg (by omega)]
      have hgd : g d = -∑ i ∈ Finset.Ico 1 (d+1), f i * g (d - i) := by
        rw [hz, h0, one_mul, Nat.sub_zero] at hsplit
        linear_combination -hsplit
      rw [hgd]
      refine dvd_neg.mpr (Finset.dvd_sum ?_)
      intro i hi
      rw [Finset.mem_Ico] at hi
      have h := mul_dvd_mul (hf i) (ih (d - i) (by omega))
      rwa [← pow_add, show 2*i + 2*(d-i) = 2*d by omega] at h

lemma conv_zero (f g : ℕ → ℤ_[p]) : conv f g 0 = f 0 * g 0 := by
  simp [conv]

lemma norm_le_of_dvd {n : ℕ} {x : ℤ_[p]} (h : (p : ℤ_[p])^n ∣ x) :
    ‖x‖ ≤ ((p : ℝ)⁻¹)^n := by
  have hb := (PadicInt.norm_le_pow_iff_mem_span_pow x n).mpr
    (Ideal.mem_span_singleton.mpr h)
  rwa [zpow_neg, zpow_natCast, ← inv_pow] at hb

/-- A sequence whose `j`-th entry is divisible by `p^j` has summable norms. -/
lemma summable_norm_of_dvd_pow {g : ℕ → ℤ_[p]} (hg : ∀ j, (p : ℤ_[p])^j ∣ g j) :
    Summable (fun j => ‖g j‖) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgeo : Summable (fun j : ℕ => ((p : ℝ)⁻¹)^j) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  exact Summable.of_nonneg_of_le (fun j => norm_nonneg _)
    (fun j => norm_le_of_dvd (hg j)) hgeo

/-- A sequence whose `j`-th entry is divisible by `p^j` is summable in `ℤ_[p]`. -/
lemma summable_of_dvd_pow {g : ℕ → ℤ_[p]} (hg : ∀ j, (p : ℤ_[p])^j ∣ g j) :
    Summable g := (summable_norm_of_dvd_pow hg).of_norm

/-- Lemma 5a, division at an integral root: a good series vanishing at `a` in
`ℤ_[p]` equals `(z - a)` times another good series supported in nonnegative
degrees. -/
lemma good_div_root {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℤ_[p])
    (hroot : HasSum (fun j => f j * a^j) 0) :
    ∃ h : ℕ → ℤ_[p], IsGood h ∧ f 0 = -(a * h 0) ∧
      ∀ k, f (k+1) = h k - a * h (k+1) := by
  classical
  have hdvd : ∀ k j : ℕ, (p : ℤ_[p])^j ∣ f (k+j) * a^j := by
    intro k j
    exact dvd_trans (pow_dvd_pow _ (by omega : j ≤ 2*(k+j))) ((hf (k+j)).mul_right _)
  have hsum : ∀ k : ℕ, Summable (fun j : ℕ => f (k+j) * a^j) :=
    fun k => summable_of_dvd_pow (hdvd k)
  set s : ℕ → ℤ_[p] := fun k => ∑' j : ℕ, f (k+j) * a^j with hsdef
  have hS : ∀ k, HasSum (fun j : ℕ => f (k+j) * a^j) (s k) := fun k => (hsum k).hasSum
  have hstep : ∀ k, s k = f k + a * s (k+1) := by
    intro k
    have h1 : HasSum (fun j : ℕ => a * (f (k+1+j) * a^j)) (a * s (k+1)) :=
      (hS (k+1)).mul_left a
    have h3 : HasSum (fun j : ℕ => f (k+(j+1)) * a^(j+1)) (a * s (k+1)) := by
      refine h1.congr_fun fun j => ?_
      rw [show k+(j+1) = k+1+j by omega]
      ring
    have h5 : HasSum (fun j : ℕ => f (k+j) * a^j) (a * s (k+1) + f k) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [Finset.sum_range_one] using h3
    rw [(hS k).unique h5]
    ring
  refine ⟨fun k => s (k+1), ?_, ?_, ?_⟩
  · intro k
    refine dvd_hasSum (hS (k+1)) ?_
    intro j
    exact dvd_trans (pow_dvd_pow _ (by omega : 2*k ≤ 2*(k+1+j)))
      ((hf (k+1+j)).mul_right _)
  · have h0 : s 0 = 0 := (hS 0).unique (by simpa using hroot)
    have := hstep 0
    rw [h0] at this
    linear_combination -this
  · intro k
    have := hstep (k+1)
    linear_combination -this

/-- Each term of a good series evaluated at an integral point is divisible by
`p^d`, so the series converges. -/
lemma dvd_pow_evalTerm {f : ℕ → ℤ_[p]} (hf : IsGood f) (z : ℤ_[p]) (d : ℕ) :
    (p : ℤ_[p])^d ∣ f d * z^d :=
  dvd_trans (pow_dvd_pow _ (by omega : d ≤ 2*d)) ((hf d).mul_right _)

/-- The evaluation of a good series at an integral point. -/
noncomputable def evalG (f : ℕ → ℤ_[p]) (z : ℤ_[p]) : ℤ_[p] := ∑' d : ℕ, f d * z^d

lemma hasSum_evalG {f : ℕ → ℤ_[p]} (hf : IsGood f) (z : ℤ_[p]) :
    HasSum (fun d => f d * z^d) (evalG f z) :=
  (summable_of_dvd_pow (fun d => dvd_pow_evalTerm hf z d)).hasSum

/-- Lemma 4a: evaluation is multiplicative for the Cauchy product. -/
lemma evalG_conv {f g : ℕ → ℤ_[p]} (hf : IsGood f) (hg : IsGood g) (z : ℤ_[p]) :
    evalG (conv f g) z = evalG f z * evalG g z := by
  have h := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_of_dvd_pow (fun d => dvd_pow_evalTerm hf z d))
    (summable_norm_of_dvd_pow (fun d => dvd_pow_evalTerm hg z d))
  have h2 : HasSum (fun n => conv f g n * z^n) (evalG f z * evalG g z) := by
    refine h.congr_fun fun n => ?_
    rw [conv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show z^n = z^k * z^(n-k) by rw [← pow_add]; congr 1; omega]
    ring
  exact (hasSum_evalG (isGood_conv hf hg) z).unique h2

/-- Lemma 5a at the level of evaluations: a good series vanishing at an
integral point `a` is `(z - a)` times a good series. -/
lemma evalG_div_root {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℤ_[p])
    (hroot : evalG f a = 0) :
    ∃ h : ℕ → ℤ_[p], IsGood h ∧ ∀ w : ℤ_[p], evalG f w = (w - a) * evalG h w := by
  obtain ⟨h, hh, hf0, hrel⟩ := good_div_root hf a (hroot ▸ hasSum_evalG hf a)
  refine ⟨h, hh, fun w => ?_⟩
  have hH := hasSum_evalG hh w
  have h1 : HasSum (fun k : ℕ => w * (h k * w^k)) (w * evalG h w) := hH.mul_left w
  have h2 : HasSum (fun n : ℕ => h (n+1) * w^(n+1)) (evalG h w - h 0) := by
    have hx := (hasSum_nat_add_iff' (f := fun d : ℕ => h d * w^d) 1).mpr hH
    simpa [Finset.sum_range_one] using hx
  have h3 : HasSum (fun k : ℕ => f (k+1) * w^(k+1))
      (w * evalG h w - a * (evalG h w - h 0)) := by
    refine (h1.sub (h2.mul_left a)).congr_fun fun k => ?_
    rw [hrel k]
    ring
  have h4 : HasSum (fun d : ℕ => f d * w^d)
      ((w * evalG h w - a * (evalG h w - h 0)) + f 0) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using h3
  have h5 := (hasSum_evalG hf w).unique h4
  rw [h5, hf0]
  ring

end GoodSeries

section RootDivision
variable {p : ℕ} [Fact p.Prime]

/-- Evaluation of a good series at `0` returns its constant coefficient. -/
lemma evalG_at_zero {f : ℕ → ℤ_[p]} (hf : IsGood f) :
    evalG f (0 : ℤ_[p]) = f 0 := by
  have h := hasSum_evalG hf (0 : ℤ_[p])
  have h2 : HasSum (fun d : ℕ => f d * (0 : ℤ_[p])^d) (f 0) := by
    have hfun : (fun d : ℕ => f d * (0 : ℤ_[p])^d)
        = fun d : ℕ => if d = 0 then f 0 else 0 := by
      funext d
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · rw [if_neg (by omega : ¬ d = 0), zero_pow (by omega : d ≠ 0), mul_zero]
    rw [hfun]
    simpa using hasSum_ite_eq (0 : ℕ) (f 0)
  exact h.unique h2

/-- Scalars pull out of the evaluation of a good series. -/
lemma evalG_scalar (k : ℤ_[p]) {f : ℕ → ℤ_[p]} (hf : IsGood f) (w : ℤ_[p]) :
    evalG (fun d => k * f d) w = k * evalG f w := by
  have h := (hasSum_evalG hf w).mul_left k
  refine (hasSum_evalG (isGood_scalar k hf) w).unique ?_
  exact h.congr_fun fun d => by ring

/-- Reversing the sign inside a product of differences. -/
lemma prod_sub_eq_neg_one_pow {R : Type*} [CommRing R] (S : Finset R) (w : R) :
    ∏ a ∈ S, (a - w) = (-1)^S.card * ∏ a ∈ S, (w - a) := by
  calc ∏ a ∈ S, (a - w) = ∏ a ∈ S, (-1) * (w - a) :=
        Finset.prod_congr rfl fun a _ => by ring
    _ = (-1)^S.card * ∏ a ∈ S, (w - a) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- The product of the differences `0 - a` over a finite set. -/
lemma prod_zero_sub {R : Type*} [CommRing R] (S : Finset R) :
    ∏ a ∈ S, ((0 : R) - a) = (-1)^S.card * ∏ a ∈ S, a := by
  calc ∏ a ∈ S, ((0 : R) - a) = ∏ a ∈ S, (-1) * a :=
        Finset.prod_congr rfl fun a _ => by ring
    _ = (-1)^S.card * ∏ a ∈ S, a := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]

/-- **Lemma 5a, iterated over all the nodes.**  A good series vanishing at every
point of a finite set `S` is `∏_{a ∈ S} (z - a)` times a good series.  This is
the successive application of `evalG_div_root` in Lemma 5, using that dividing
by one root preserves the vanishing at every other root. -/
lemma good_div_roots (S : Finset ℤ_[p]) :
    ∀ {f : ℕ → ℤ_[p]}, IsGood f → (∀ a ∈ S, evalG f a = 0) →
      ∃ h : ℕ → ℤ_[p], IsGood h ∧
        ∀ w : ℤ_[p], evalG f w = (∏ a ∈ S, (w - a)) * evalG h w := by
  classical
  induction S using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, by simp⟩
  | @insert a S ha ih =>
      intro f hf hroot
      obtain ⟨h₁, hh₁, hfac⟩ :=
        evalG_div_root hf a (hroot a (Finset.mem_insert_self a S))
      have hz : ∀ b ∈ S, evalG h₁ b = 0 := by
        intro b hb
        have hne : b - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact ha hb)
        have hb0 := hfac b
        rw [hroot b (Finset.mem_insert_of_mem hb)] at hb0
        exact (mul_eq_zero.mp hb0.symm).resolve_left hne
      obtain ⟨h₂, hh₂, hfac₂⟩ := ih hh₁ hz
      refine ⟨h₂, hh₂, fun w => ?_⟩
      rw [hfac w, hfac₂ w, Finset.prod_insert ha, mul_assoc]

/-- **Lemma 5, the quotient `Q = E/B_m`.**  Let `f` be the good series `E` of
Lemma 3, vanishing at the nodes `S` (the roots of `B_m`, none of them `0`) and
at the last node `z₀ = M^2`, which is not a root of `B_m` (`B_last`).  Then
there is a good coefficient sequence `c` — the quotient `Q` — with the same
constant term as `E` (because `B_m(0) = 1`), vanishing at `z₀`, and satisfying
the identity `E = B_m · Q` in the denominator-free form
`(∏ a) E(w) = (∏ (a - w)) Q(w)`. -/
lemma quotient_of_nodes {f : ℕ → ℤ_[p]} (hf : IsGood f) (S : Finset ℤ_[p])
    (hroot : ∀ a ∈ S, evalG f a = 0)
    {z₀ : ℤ_[p]} (hz₀ : z₀ ∉ S) (hfz : evalG f z₀ = 0) :
    ∃ c : ℕ → ℤ_[p], IsGood c ∧ c 0 = f 0 ∧ evalG c z₀ = 0 ∧
      ∀ w : ℤ_[p], (∏ a ∈ S, a) * evalG f w
        = (∏ a ∈ S, (a - w)) * evalG c w := by
  classical
  obtain ⟨h, hh, hfac⟩ := good_div_roots S hf hroot
  set k : ℤ_[p] := (-1)^S.card * ∏ a ∈ S, a with hk
  refine ⟨fun d => k * h d, isGood_scalar k hh, ?_, ?_, ?_⟩
  · -- the constant terms agree, since `B_m(0) = 1`
    have h0 := hfac 0
    rw [evalG_at_zero hf, evalG_at_zero hh] at h0
    show k * h 0 = f 0
    rw [h0, prod_zero_sub, hk]
  · -- the quotient still vanishes at the last node
    have hne : (∏ a ∈ S, (z₀ - a)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun a haS => sub_ne_zero.mpr ?_
      rintro rfl
      exact hz₀ haS
    have hz : evalG h z₀ = 0 := by
      have hzz := hfac z₀
      rw [hfz] at hzz
      exact (mul_eq_zero.mp hzz.symm).resolve_left hne
    rw [evalG_scalar k hh, hz, mul_zero]
  · intro w
    rw [evalG_scalar k hh, hfac w, prod_sub_eq_neg_one_pow S w, hk]
    have hsq : ((-1 : ℤ_[p])^S.card) * ((-1 : ℤ_[p])^S.card) = 1 := by
      rw [← mul_pow]
      norm_num
    calc (∏ a ∈ S, a) * ((∏ a ∈ S, (w - a)) * evalG h w)
        = ((-1 : ℤ_[p])^S.card * ((-1 : ℤ_[p])^S.card)) *
            ((∏ a ∈ S, a) * ((∏ a ∈ S, (w - a)) * evalG h w)) := by
          rw [hsq, one_mul]
      _ = (-1 : ℤ_[p])^S.card * (∏ a ∈ S, (w - a)) *
            ((-1 : ℤ_[p])^S.card * (∏ a ∈ S, a) * evalG h w) := by ring

end RootDivision

section CoeffDescent
variable {p : ℕ} [Fact p.Prime]

/-- The descent of Lemma 6 from purely coefficientwise data: a good sequence
`c` (Lemma 5's degree bound) whose linear coefficient carries `r+2` powers of
`p` (Lemma 5's cancellation) and which vanishes at `z = M^2 = p^(2(r-1))`
(Lemma 3's last node) gives the congruence of `main_theorem`. -/
lemma main_of_coeff_data {r : ℕ} (hr : 0 < r) (hp3 : 3 < p) (g : ℤ_[p])
    (c : ℕ → ℤ_[p])
    (hgred : PadicInt.toZModPow (3*r) g = gammaQuarter p (p^(3*r)))
    (hgood : IsGood c)
    (hlin : (p : ℤ_[p])^(r+2) ∣ c 1)
    (hroot : evalG c ((p : ℤ_[p])^(2*(r-1))) = 0)
    (hc0 : ∀ u : ℤ_[p], 64*u = 1 →
      c 0 = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q := by
  obtain ⟨u, hu⟩ := inverse64 hp3
  refine descent_of_quotient hr u g hu hgred c (hc0 u hu) hlin
    (fun d _ => hgood d) ?_
  have h := hasSum_evalG hgood ((p : ℤ_[p])^(2*(r-1)))
  rw [hroot] at h
  refine h.congr_fun fun d => ?_
  rw [← pow_mul, ← pow_mul, show (r-1)*(2*d) = 2*(r-1)*d by ring]

/-- **The descent from the interpolation series `E` itself.**  Here the quotient
`Q` no longer has to be supplied: given the good series `E` of Lemma 3 vanishing
at the nodes `S` (the roots of `B_m`) and at the last node `M^2 = p^(2(r-1))`,
with the constant term computed by `F_zero`, `quotient_of_nodes` constructs the
quotient and `main_of_coeff_data` runs the descent.  The only remaining input is
Lemmas 4–5: the linear coefficient of every quotient of `E` by `B_m` is
divisible by `p^(r+2)`. -/
lemma main_of_nodes {r : ℕ} (hr : 0 < r) (hp3 : 3 < p) (g : ℤ_[p])
    (f : ℕ → ℤ_[p]) (hf : IsGood f) (S : Finset ℤ_[p])
    (hgred : PadicInt.toZModPow (3*r) g = gammaQuarter p (p^(3*r)))
    (hroot : ∀ a ∈ S, evalG f a = 0)
    (hz₀ : (p : ℤ_[p])^(2*(r-1)) ∉ S)
    (hfz : evalG f ((p : ℤ_[p])^(2*(r-1))) = 0)
    (hf0 : ∀ u : ℤ_[p], 64*u = 1 →
      f 0 = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u)
    (hlin : ∀ c : ℕ → ℤ_[p], IsGood c → c 0 = f 0 →
      (∀ w : ℤ_[p], (∏ a ∈ S, a) * evalG f w
        = (∏ a ∈ S, (a - w)) * evalG c w) →
      (p : ℤ_[p])^(r+2) ∣ c 1) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q := by
  obtain ⟨c, hc, hc0, hcz, hid⟩ := quotient_of_nodes hf S hroot hz₀ hfz
  exact main_of_coeff_data hr hp3 g c hgred hc (hlin c hc hc0 hid) hcz
    (fun u hu => by rw [hc0]; exact hf0 u hu)

end CoeffDescent

section ProductError

/-- The telescoping identity behind Lemma 4's product error calculation:
replacing each factor `X i` by `Y i` one at a time.  Stated over any commutative
ring, with the factors indexed by `range l`. -/
lemma prod_sub_prod_telescope {R : Type*} [CommRing R] (X Y : ℕ → R) (l : ℕ) :
    (∏ i ∈ Finset.range l, X i) - (∏ i ∈ Finset.range l, Y i)
      = ∑ i ∈ Finset.range l, (∏ j ∈ Finset.range i, Y j) * (X i - Y i) *
          (∏ j ∈ Finset.Ico (i+1) l, X j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hsplit : ∀ i ∈ Finset.range l,
        (∏ j ∈ Finset.range i, Y j) * (X i - Y i) *
            (∏ j ∈ Finset.Ico (i+1) (l+1), X j)
          = ((∏ j ∈ Finset.range i, Y j) * (X i - Y i) *
              (∏ j ∈ Finset.Ico (i+1) l, X j)) * X l := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.prod_Ico_succ_top (by omega : i+1 ≤ l)]
      ring
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl hsplit, ← Finset.sum_mul, ← ih]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    ring

/-- Lemma 4's error bound in its algebraic form: if the scalars and each of the
factors agree modulo `x`, then so do the two scalar multiples of the products.
Every summand of the telescope gains one factor `x`, either from the scalar
difference or from a changed factor. -/
lemma dvd_scalar_prod_sub {R : Type*} [CommRing R] {x s s' : R} (X Y : ℕ → R)
    (l : ℕ) (hs : x ∣ s - s') (hXY : ∀ i, x ∣ X i - Y i) :
    x ∣ s * (∏ i ∈ Finset.range l, X i) - s' * (∏ i ∈ Finset.range l, Y i) := by
  have key : s * (∏ i ∈ Finset.range l, X i) - s' * (∏ i ∈ Finset.range l, Y i)
      = (s - s') * (∏ i ∈ Finset.range l, X i)
        + s' * ((∏ i ∈ Finset.range l, X i) - (∏ i ∈ Finset.range l, Y i)) := by
    ring
  rw [key, prod_sub_prod_telescope]
  refine dvd_add (hs.mul_right _) (Dvd.dvd.mul_left (Finset.dvd_sum ?_) s')
  intro i _
  exact Dvd.dvd.mul_right ((hXY i).mul_left _) _

end ProductError

section LinearCoefficient
variable {p : ℕ} [Fact p.Prime]

/-- A good series evaluated at a point divisible by `p^k` differs from its
constant term by a multiple of `p^(k+2)`: every positive degree `d` contributes
`p^(2d)` from the coefficient and `p^(kd)` from the point.  This is the estimate
"`G(M^2) ≡ G(0)` because degree `d ≥ 1` contributes a multiple of
`p^(2d)M^(2d)`" used in Lemma 5. -/
lemma dvd_evalG_sub_const {f : ℕ → ℤ_[p]} (hf : IsGood f) {k : ℕ} {z : ℤ_[p]}
    (hz : (p : ℤ_[p])^k ∣ z) :
    (p : ℤ_[p])^(k+2) ∣ evalG f z - f 0 := by
  have h := hasSum_evalG hf z
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  simp only [pow_zero, mul_one] at h
  refine dvd_hasSum h fun i => ?_
  have h1 : (p : ℤ_[p])^(k*(i+1)) ∣ z^(i+1) := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hz _
  have h2 := mul_dvd_mul (hf (i+1)) h1
  rw [← pow_add] at h2
  exact dvd_trans (pow_dvd_pow _ (by nlinarith : k+2 ≤ 2*(i+1) + k*(i+1))) h2

/-- The special case `z = M^2 = p^(2(r-1))` of the previous lemma:
`G(M^2) ≡ G(0) mod p^(2r)`. -/
lemma dvd_evalG_node_sub_const {f : ℕ → ℤ_[p]} (hf : IsGood f) {r : ℕ}
    (hr : 0 < r) :
    (p : ℤ_[p])^(2*r) ∣ evalG f ((p : ℤ_[p])^(2*(r-1))) - f 0 := by
  have h := dvd_evalG_sub_const hf (k := 2*(r-1)) (z := (p : ℤ_[p])^(2*(r-1)))
    dvd_rfl
  rwa [show 2*(r-1)+2 = 2*r by omega] at h

/-- Lemma 5's scalar: with `an ≡ am mod p^r` (the ratio `A_n/A_m ≡ 1` of
Lemma 3) and `gM ≡ g0 mod p^r` (the previous lemma), the quantity
`s = an^3 gM / g0 - am^3` is divisible by `p^r`.  The division by the unit `g0`
is recorded as the hypothesis `hs`. -/
lemma dvd_scalar_of_cong {r : ℕ} {an am gM g0 s : ℤ_[p]}
    (hA : (p : ℤ_[p])^r ∣ an - am) (hG : (p : ℤ_[p])^r ∣ gM - g0)
    (hu : IsUnit g0) (hs : g0 * s = an^3 * gM - am^3 * g0) :
    (p : ℤ_[p])^r ∣ s := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hsplit : an^3 * gM - am^3 * g0
      = (an - am) * (an^2 + an*am + am^2) * gM + am^3 * (gM - g0) := by ring
  have hdvd : (p : ℤ_[p])^r ∣ g0 * s := by
    rw [hs, hsplit]
    exact dvd_add (Dvd.dvd.mul_right (hA.mul_right _) _) (hG.mul_left _)
  have hsv : s = (g0 * s) * v := by linear_combination (-s) * hv
  rw [hsv]
  exact hdvd.mul_right v

/-- Lemma 5, the cancellation of the linear coefficient.  Granting the
comparison of Lemma 4 in the form `herr` (the linear coefficient of the quotient
agrees modulo `p^(r+2)` with `s` times the linear coefficient of the
interpolation factor), the hypothesis `hlin` of `main_of_field_data` follows
from the congruence `A_n ≡ A_m mod p^r` alone. -/
lemma dvd_linear_coeff {r : ℕ} (hr : 0 < r) {Gc c : ℕ → ℤ_[p]} {an am s : ℤ_[p]}
    (hG : IsGood Gc) (hu : IsUnit (Gc 0))
    (hA : (p : ℤ_[p])^r ∣ an - am)
    (hs : Gc 0 * s = an^3 * evalG Gc ((p : ℤ_[p])^(2*(r-1))) - am^3 * Gc 0)
    (herr : (p : ℤ_[p])^(r+2) ∣ c 1 - s * Gc 1) :
    (p : ℤ_[p])^(r+2) ∣ c 1 := by
  have hGr : (p : ℤ_[p])^r ∣ evalG Gc ((p : ℤ_[p])^(2*(r-1))) - Gc 0 :=
    dvd_trans (pow_dvd_pow _ (by omega : r ≤ 2*r)) (dvd_evalG_node_sub_const hG hr)
  have hsr : (p : ℤ_[p])^r ∣ s := dvd_scalar_of_cong hA hGr hu hs
  have h1 : (p : ℤ_[p])^(r+2) ∣ s * Gc 1 := by
    have := mul_dvd_mul hsr (hG 1)
    rwa [← pow_add, show r + 2*1 = r+2 by omega] at this
  have := dvd_add herr h1
  simpa using this

/-- The pairing that extracts the coefficient of `z^d` in the product of a good
series `f = ∑_{j≥0} f_j z^j` with an integral series `b = ∑_{j≥0} b_j z^(-j)`
supported in nonpositive degrees.  This is the convolution of Lemma 4a in the
only mixed case occurring in Lemmas 4 and 5, where `b` is the Laurent expansion
of `D_M`. -/
noncomputable def tailPair (f b : ℕ → ℤ_[p]) (d : ℕ) : ℤ_[p] :=
  ∑' j : ℕ, f (d+j) * b j

lemma hasSum_tailPair {f : ℕ → ℤ_[p]} (hf : IsGood f) (b : ℕ → ℤ_[p]) (d : ℕ) :
    HasSum (fun j : ℕ => f (d+j) * b j) (tailPair f b d) := by
  refine (summable_of_dvd_pow (g := fun j : ℕ => f (d+j) * b j) ?_).hasSum
  intro j
  exact dvd_trans (pow_dvd_pow _ (by omega : j ≤ 2*(d+j))) ((hf (d+j)).mul_right _)

/-- The mixed convolution of Lemma 4 keeps the degree bound: its coefficient of
`z^d` is divisible by `p^(2d)`, because reaching degree `d` costs at least
`d` positive degrees of `f`. -/
lemma dvd_tailPair {f : ℕ → ℤ_[p]} (hf : IsGood f) (b : ℕ → ℤ_[p]) (d : ℕ) :
    (p : ℤ_[p])^(2*d) ∣ tailPair f b d := by
  refine dvd_hasSum (hasSum_tailPair hf b d) fun j => ?_
  exact dvd_trans (pow_dvd_pow _ (by omega : 2*d ≤ 2*(d+j))) ((hf (d+j)).mul_right _)

/-- The error form of the same bound: if every coefficient of `f` carries `k`
extra powers of `p` (the gain `r-e` of Lemma 4), so does the mixed
convolution. -/
lemma dvd_tailPair_shift {f : ℕ → ℤ_[p]} {k : ℕ}
    (hf : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ f d) (b : ℕ → ℤ_[p]) (d : ℕ) :
    (p : ℤ_[p])^(k+2*d) ∣ tailPair f b d := by
  have hgood : IsGood f := fun d =>
    dvd_trans (pow_dvd_pow _ (by omega : 2*d ≤ k+2*d)) (hf d)
  refine dvd_hasSum (hasSum_tailPair hgood b d) fun j => ?_
  exact dvd_trans (pow_dvd_pow _ (by omega : k+2*d ≤ k+2*(d+j)))
    ((hf (d+j)).mul_right _)

/-- Lemma 5's conclusion for the main term, with the Laurent expansion of `D_M`
supplied as the nonpositive-degree series `b`: the coefficient of `z` in
`s · G(z) · D_M(z)` is divisible by `p^(r+2)` as soon as `p^r ∣ s`, because
reaching degree one costs a positive degree of `G`, worth two further powers. -/
lemma dvd_linear_tailPair {r : ℕ} {Gc : ℕ → ℤ_[p]} (b : ℕ → ℤ_[p]) {s : ℤ_[p]}
    (hG : IsGood Gc) (hs : (p : ℤ_[p])^r ∣ s) :
    (p : ℤ_[p])^(r+2) ∣ tailPair (fun d => s * Gc d) b 1 := by
  have h : ∀ d, (p : ℤ_[p])^(r+2*d) ∣ s * Gc d := by
    intro d
    have := mul_dvd_mul hs (hG d)
    rwa [← pow_add] at this
  have h2 := dvd_tailPair_shift h b 1
  rwa [show r + 2*1 = r+2 by omega] at h2

/-- A ratio of two elements congruent modulo `p^k`, the second a unit, is `1`
modulo `p^k`. -/
lemma dvd_mul_inv_sub_one {k : ℕ} {x y : ℤ_[p]} (hy : ‖y‖ = 1)
    (h : (p : ℤ_[p])^k ∣ x - y) : (p : ℤ_[p])^k ∣ x * y.inv - 1 := by
  have hmul : y * y.inv = 1 := PadicInt.mul_inv hy
  have hrw : x * y.inv - 1 = (x - y) * y.inv := by linear_combination hmul
  rw [hrw]
  exact h.mul_right _

/-- The individual factor of Lemma 4's normalized scalar: replacing `a` by
`a - N` with `p^k ∣ N` changes a unit by a factor `1 mod p^k`.  With
`a = 2i-1` or `a = 2i` prime to `p` and `N = p^r`, this is the comparison
"`1 - N/(2i-1)` against `1`" used in the reversal. -/
lemma dvd_ratio_factor_sub_one {k : ℕ} {a N : ℤ_[p]} (ha : ‖a‖ = 1)
    (hN : (p : ℤ_[p])^k ∣ N) : (p : ℤ_[p])^k ∣ (a - N) * a.inv - 1 := by
  refine dvd_mul_inv_sub_one ha ?_
  have : a - N - a = -N := by ring
  rw [this]
  exact hN.neg_right

/-- **Lemma 4a's inverse expansion in nonpositive degrees.**  For `a ∈ ℤ_p` the
series `(1 - z/a^2)^{-1} = -∑_{j≥1} a^{2j} z^{-j}` has *integral* coefficients,
even where `a` is a multiple of `p` and the positive expansion would not.  This
is the expansion the Laurent form of `D_M` is built from: every denominator
factor `1 - z/(2i)^2` of `D_M` contributes one copy. -/
noncomputable def negInv (a : ℤ_[p]) : ℕ → ℤ_[p] :=
  fun j => if j = 0 then 0 else -(a^2)^j

@[simp] lemma negInv_zero (a : ℤ_[p]) : negInv a 0 = 0 := by
  rw [negInv, if_pos rfl]

lemma negInv_succ (a : ℤ_[p]) (j : ℕ) : negInv a (j+1) = -(a^2)^(j+1) := by
  rw [negInv, if_neg (by omega)]

/-- The tail paired against the geometric series `∑_{j≥0} a^{2j} z^{-j}`, from
which `tailPair f (negInv a)` differs by the factor `-a^2`. -/
noncomputable def negTail (f : ℕ → ℤ_[p]) (a : ℤ_[p]) (d : ℕ) : ℤ_[p] :=
  ∑' j : ℕ, f (d+1+j) * (a^2)^j

lemma hasSum_negTail {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℤ_[p]) (d : ℕ) :
    HasSum (fun j : ℕ => f (d+1+j) * (a^2)^j) (negTail f a d) := by
  refine (summable_of_dvd_pow (g := fun j : ℕ => f (d+1+j) * (a^2)^j) ?_).hasSum
  intro j
  exact dvd_trans (pow_dvd_pow _ (by omega : j ≤ 2*(d+1+j)))
    ((hf (d+1+j)).mul_right _)

/-- The geometric recursion of the tail: `S_d = f_{d+1} + a^2 S_{d+1}`. -/
lemma negTail_succ {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℤ_[p]) (d : ℕ) :
    negTail f a d = f (d+1) + a^2 * negTail f a (d+1) := by
  have h := hasSum_negTail hf a d
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  simp only [pow_zero, mul_one] at h
  have h2 : HasSum (fun i : ℕ => f (d+1+(i+1)) * (a^2)^(i+1))
      (a^2 * negTail f a (d+1)) := by
    refine ((hasSum_negTail hf a (d+1)).mul_left (a^2)).congr_fun fun i => ?_
    rw [show d+1+(i+1) = d+1+1+i from by omega]
    ring
  have h3 := h.unique h2
  linear_combination h3

/-- `tailPair f (negInv a) = -a^2 · negTail f a`. -/
lemma tailPair_negInv {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℤ_[p]) (d : ℕ) :
    tailPair f (negInv a) d = -(a^2) * negTail f a d := by
  have h := hasSum_tailPair hf (negInv a) d
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  simp only [negInv_zero, mul_zero, sub_zero] at h
  have h2 : HasSum (fun i : ℕ => f (d+(i+1)) * negInv a (i+1))
      (-(a^2) * negTail f a d) := by
    refine ((hasSum_negTail hf a d).mul_left (-(a^2))).congr_fun fun i => ?_
    rw [negInv_succ, show d+(i+1) = d+1+i from by omega, pow_succ]
    ring
  exact h.unique h2

/-- **The defining relation of the inverse expansion, in the mixed convolution.**
With `T = f · (1 - z/a^2)^{-1}` computed by `tailPair`, the coefficient of
`z^(d+1)` in `(1 - z/a^2)·T` is the coefficient of `z^(d+1)` in `f`:
`T_(d+1) - a^{-2} T_d = f_(d+1)`.  This is Lemma 4a's assertion that the
displayed nonpositive expansion really inverts the factor, in the only form the
proof uses — against a good series in `z`, where the mixed product converges. -/
theorem tailPair_negInv_rec {f : ℕ → ℤ_[p]} (hf : IsGood f) {a : ℤ_[p]}
    (ha : ‖a‖ = 1) (d : ℕ) :
    tailPair f (negInv a) (d+1) - (a.inv)^2 * tailPair f (negInv a) d = f (d+1) := by
  have hinv : a * a.inv = 1 := PadicInt.mul_inv ha
  rw [tailPair_negInv hf, tailPair_negInv hf, negTail_succ hf a d]
  linear_combination
    ((f (d+1) + a^2 * negTail f a (d+1)) * (a * a.inv + 1)) * hinv

/-- **The Laurent form of one term of `D_M`, acting on a good series.**
`pairProd f a l` is `f` paired successively against the nonpositive expansions of
`(1 - z/a_0^2)^{-1}, …, (1 - z/a_{l-1}^2)^{-1}`; for `a_i = 2i+2` this is the
coefficient sequence of `f(z)·∏_{i<l}(1 - z/(2i+2)^2)^{-1}`, the `l`-th term of
`D_M` with its prefactor.  Iterating `tailPair` avoids any bilateral convolution:
each stage is a convergent mixed product of a good series in `z` with an
integral series in `1/z`. -/
noncomputable def pairProd (f : ℕ → ℤ_[p]) (a : ℕ → ℤ_[p]) : ℕ → ℕ → ℤ_[p]
  | 0 => f
  | (l+1) => tailPair (pairProd f a l) (negInv (a l))

@[simp] lemma pairProd_zero (f a : ℕ → ℤ_[p]) : pairProd f a 0 = f := rfl

lemma pairProd_succ (f a : ℕ → ℤ_[p]) (l : ℕ) :
    pairProd f a (l+1) = tailPair (pairProd f a l) (negInv (a l)) := rfl

/-- The degree bound survives every inverse factor: reaching degree `d` still
costs `d` positive degrees of the good series, worth `p^(2d)`. -/
lemma isGood_pairProd {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℕ → ℤ_[p]) (l : ℕ) :
    IsGood (pairProd f a l) := by
  induction l with
  | zero => exact hf
  | succ l ih => exact fun d => dvd_tailPair ih _ d

/-- The same with `k` extra powers of `p` carried by every coefficient — the
gain `r - e` of Lemma 4, which the inverse factors do not consume. -/
lemma dvd_pairProd_shift {f : ℕ → ℤ_[p]} {k : ℕ}
    (hf : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ f d) (a : ℕ → ℤ_[p]) (l : ℕ) :
    ∀ d, (p : ℤ_[p])^(k+2*d) ∣ pairProd f a l d := by
  induction l with
  | zero => exact hf
  | succ l ih => exact fun d => dvd_tailPair_shift ih _ d

/-- Each inverse factor really inverts: applying `1 - z/a_l^2` to the `l+1`-fold
product returns the `l`-fold one, coefficientwise in every positive degree. -/
lemma pairProd_succ_rec {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℕ → ℤ_[p]) (l : ℕ)
    (ha : ‖a l‖ = 1) (d : ℕ) :
    pairProd f a (l+1) (d+1) - ((a l).inv)^2 * pairProd f a (l+1) d
      = pairProd f a l (d+1) :=
  tailPair_negInv_rec (isGood_pairProd hf a l) ha d

/-- **Lemma 5's main-term estimate for one term of `D_M`.**  The coefficient of
`z` in `s·G(z)·∏_{i<l}(1 - z/a_i^2)^{-1}` is divisible by `p^(r+2)` as soon as
`p^r ∣ s`: reaching degree one costs a positive degree of `G`, worth two further
powers, and the inverse factors contribute only nonpositive degrees with
integral coefficients. -/
lemma dvd_linear_pairProd {r : ℕ} {Gc : ℕ → ℤ_[p]} {s : ℤ_[p]} (a : ℕ → ℤ_[p])
    (hG : IsGood Gc) (hs : (p : ℤ_[p])^r ∣ s) (l : ℕ) :
    (p : ℤ_[p])^(r+2) ∣ pairProd (fun d => s * Gc d) a l 1 := by
  have h : ∀ d, (p : ℤ_[p])^(r+2*d) ∣ s * Gc d := by
    intro d
    have := mul_dvd_mul hs (hG d)
    rwa [← pow_add] at this
  have h2 := dvd_pairProd_shift h a l 1
  rwa [show r + 2*1 = r+2 by omega] at h2

/-- **Lemma 5's main term, summed over `D_M`.**  `D_M(z) = ∑_{l≤m} A_l^3
B_l(M^2) ∏_{i<l}(1 - z/(2i+2)^2)^{-1}` is a *finite* sum, so the coefficient of
`z` in `s·G(z)·D_M(z)` is divisible by `p^(r+2)` whenever `p^r ∣ s`, for any
integral scalars `κ_l = A_l^3 B_l(M^2)` and any integral nodes `a`.  This is the
estimate "the Laurent expansion of `D_M` has only nonpositive integral degrees,
therefore only positive degrees of the parenthesis matter" of Lemma 5, now with
`D_M` an actual product expansion rather than an abstract nonpositive series. -/
theorem dvd_linear_coeff_DM {r m : ℕ} {Gc : ℕ → ℤ_[p]} {s : ℤ_[p]}
    (a κ : ℕ → ℤ_[p]) (hG : IsGood Gc) (hs : (p : ℤ_[p])^r ∣ s) :
    (p : ℤ_[p])^(r+2) ∣
      ∑ l ∈ Finset.range (m+1), κ l * pairProd (fun d => s * Gc d) a l 1 :=
  Finset.dvd_sum fun l _ => (dvd_linear_pairProd a hG hs l).mul_left _

/-- The mixed product is additive in its good factor. -/
lemma tailPair_sub {f f' : ℕ → ℤ_[p]} (hf : IsGood f) (hf' : IsGood f')
    (b : ℕ → ℤ_[p]) (d : ℕ) :
    tailPair f b d - tailPair f' b d = tailPair (fun e => f e - f' e) b d := by
  have hs := (hasSum_tailPair hf b d).sub (hasSum_tailPair hf' b d)
  have h2 : HasSum (fun j : ℕ => (f (d+j) - f' (d+j)) * b j)
      (tailPair f b d - tailPair f' b d) := hs.congr_fun fun j => by ring
  exact h2.unique (hasSum_tailPair (isGood_sub hf hf') b d)

/-- Hence so is the iterated product. -/
lemma pairProd_sub {f f' : ℕ → ℤ_[p]} (hf : IsGood f) (hf' : IsGood f')
    (a : ℕ → ℤ_[p]) (l : ℕ) (d : ℕ) :
    pairProd f a l d - pairProd f' a l d = pairProd (fun e => f e - f' e) a l d := by
  induction l generalizing d with
  | zero => rfl
  | succ l ih =>
      have hfun : (fun e => pairProd f a l e - pairProd f' a l e)
          = pairProd (fun e => f e - f' e) a l := funext fun e => ih e
      rw [pairProd_succ, pairProd_succ, pairProd_succ,
        tailPair_sub (isGood_pairProd hf a l) (isGood_pairProd hf' a l), hfun]

/-- Congruent good factors give congruent mixed products, degree by degree. -/
lemma dvd_tailPair_sub {f f' : ℕ → ℤ_[p]} {k : ℕ} (hf : IsGood f) (hf' : IsGood f')
    (h : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ f d - f' d) (b : ℕ → ℤ_[p]) (d : ℕ) :
    (p : ℤ_[p])^(k+2*d) ∣ tailPair f b d - tailPair f' b d := by
  rw [tailPair_sub hf hf' b d]
  exact dvd_tailPair_shift h b d

/-- Congruent good factors give congruent iterated products. -/
lemma dvd_pairProd_sub {f f' : ℕ → ℤ_[p]} {k : ℕ} (hf : IsGood f) (hf' : IsGood f')
    (h : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ f d - f' d) (a : ℕ → ℤ_[p]) (l d : ℕ) :
    (p : ℤ_[p])^(k+2*d) ∣ pairProd f a l d - pairProd f' a l d := by
  rw [pairProd_sub hf hf' a l d]
  exact dvd_pairProd_shift h a l d

/-- Congruent nonpositive series give congruent mixed products: the good factor
supplies the `p^(2d)` and the congruence of the coefficients the rest. -/
lemma dvd_tailPair_congr_b {f : ℕ → ℤ_[p]} {k : ℕ} (hf : IsGood f)
    {b b' : ℕ → ℤ_[p]} (h : ∀ j, (p : ℤ_[p])^k ∣ b j - b' j) (d : ℕ) :
    (p : ℤ_[p])^(k+2*d) ∣ tailPair f b d - tailPair f b' d := by
  have hs := (hasSum_tailPair hf b d).sub (hasSum_tailPair hf b' d)
  have h2 : HasSum (fun j : ℕ => f (d+j) * (b j - b' j))
      (tailPair f b d - tailPair f b' d) := hs.congr_fun fun j => by ring
  refine dvd_hasSum h2 fun j => ?_
  have hmul := mul_dvd_mul (hf (d+j)) (h j)
  rw [← pow_add] at hmul
  exact dvd_trans (pow_dvd_pow _ (by omega : k+2*d ≤ 2*(d+j)+k)) hmul

/-- **Congruent nodes give congruent inverse expansions.**  Replacing `a` by
`a'` with `p^k ∣ a - a'` changes every coefficient `-a^(2j)` of
`(1 - z/a^2)^{-1}` by a multiple of `p^k`.  With `a = N - (2i+2)` and
`a' = -(2i+2)` this is Lemma 4's comparison of the reversed denominators. -/
lemma dvd_negInv_sub {k : ℕ} {a a' : ℤ_[p]} (h : (p : ℤ_[p])^k ∣ a - a') (j : ℕ) :
    (p : ℤ_[p])^k ∣ negInv a j - negInv a' j := by
  match j with
  | 0 => simpa using dvd_zero _
  | (j+1) =>
    rw [negInv_succ, negInv_succ]
    have hsq : (p : ℤ_[p])^k ∣ a^2 - a'^2 := by
      have e : a^2 - a'^2 = (a - a')*(a + a') := by ring
      rw [e]
      exact h.mul_right _
    have hpow : (p : ℤ_[p])^k ∣ (a^2)^(j+1) - (a'^2)^(j+1) :=
      hsq.trans (sub_dvd_pow_sub_pow (a^2) (a'^2) (j+1))
    have e : -(a^2)^(j+1) - -(a'^2)^(j+1) = -((a^2)^(j+1) - (a'^2)^(j+1)) := by ring
    rw [e]
    exact hpow.neg_right

/-- Congruent nodes give congruent iterated products, degree by degree. -/
lemma dvd_pairProd_nodes_sub {f : ℕ → ℤ_[p]} {k : ℕ} (hf : IsGood f)
    {a a' : ℕ → ℤ_[p]} (h : ∀ i, (p : ℤ_[p])^k ∣ a i - a' i) (l : ℕ) :
    ∀ d, (p : ℤ_[p])^(k+2*d) ∣ pairProd f a l d - pairProd f a' l d := by
  induction l with
  | zero => intro d; simpa using dvd_zero _
  | succ l ih =>
      intro d
      have hgood := isGood_pairProd hf a l
      have hgood' := isGood_pairProd hf a' l
      have h1 := dvd_tailPair_sub hgood hgood' ih (negInv (a l)) d
      have h2 := dvd_tailPair_congr_b hgood' (dvd_negInv_sub (h l)) d
      have e : pairProd f a (l+1) d - pairProd f a' (l+1) d
          = (tailPair (pairProd f a l) (negInv (a l)) d
              - tailPair (pairProd f a' l) (negInv (a l)) d)
            + (tailPair (pairProd f a' l) (negInv (a l)) d
              - tailPair (pairProd f a' l) (negInv (a' l)) d) := by
        rw [pairProd_succ, pairProd_succ]
        ring
      rw [e]
      exact dvd_add h1 h2

/-- **Lemma 4's term-by-term error bound, in the Laurent coefficient setting.**
Comparing the term of index `l` of the reversed sum with the corresponding term
of `A_n^3 U D_N` means comparing `s · f · ∏(1 - z/a_i^2)^{-1}` with
`s' · f' · ∏(1 - z/a'_i^2)^{-1}`, where the scalars `s, s'` are congruent modulo
`p^k` (the normalized cubed products, `dvd_cube_prod_sub_one`), the good factors
`f, f'` are congruent degreewise (the factors prime to `p`), and the nodes
`a, a'` are congruent (replacing `N - (2i+2)` by `-(2i+2)`).  The coefficient of
`z^d` of the difference is then divisible by `p^(k+2d)`: each summand of the
decomposition gains `k` powers from a difference and `2d` from the degrees.
This is the display of Lemma 4 together with its degree count. -/
theorem dvd_term_error {k : ℕ} {f f' : ℕ → ℤ_[p]} {s s' : ℤ_[p]}
    {a a' : ℕ → ℤ_[p]} (hf : IsGood f) (hf' : IsGood f')
    (hs : (p : ℤ_[p])^k ∣ s - s')
    (hff : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ f d - f' d)
    (ha : ∀ i, (p : ℤ_[p])^k ∣ a i - a' i) (l d : ℕ) :
    (p : ℤ_[p])^(k+2*d) ∣
      s * pairProd f a l d - s' * pairProd f' a' l d := by
  have hgood := isGood_pairProd hf a l
  have hmid : (p : ℤ_[p])^(k+2*d) ∣ pairProd f a l d - pairProd f' a' l d := by
    have h1 := dvd_pairProd_sub hf hf' hff a l d
    have h2 := dvd_pairProd_nodes_sub hf' ha l d
    have e : pairProd f a l d - pairProd f' a' l d
        = (pairProd f a l d - pairProd f' a l d)
          + (pairProd f' a l d - pairProd f' a' l d) := by ring
    rw [e]
    exact dvd_add h1 h2
  have hfirst : (p : ℤ_[p])^(k+2*d) ∣ (s - s') * pairProd f a l d := by
    have hmul := mul_dvd_mul hs (hgood d)
    rwa [← pow_add] at hmul
  have e : s * pairProd f a l d - s' * pairProd f' a' l d
      = (s - s') * pairProd f a l d
        + s' * (pairProd f a l d - pairProd f' a' l d) := by ring
  rw [e]
  exact dvd_add hfirst (hmid.mul_left s')

/-- **Each inverse factor costs one positive degree.**  The expansion of
`(1 - z/a^2)^{-1}` in nonpositive degrees has *no* constant term, so pairing a
good series against it raises the required degree by one: this is Lemma 4's
count "there are `q = ⌊l/p⌋` negative-power factors, thus degree `d ≥ 0`
requires total positive degree at least `d + q`". -/
lemma dvd_tailPair_strict {f : ℕ → ℤ_[p]} {k : ℕ}
    (hf : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ f d) {b : ℕ → ℤ_[p]} (hb : b 0 = 0) (d : ℕ) :
    (p : ℤ_[p])^(k+2*(d+1)) ∣ tailPair f b d := by
  have hgood : IsGood f := fun d =>
    dvd_trans (pow_dvd_pow _ (by omega : 2*d ≤ k+2*d)) (hf d)
  refine dvd_hasSum (hasSum_tailPair hgood b d) fun j => ?_
  match j with
  | 0 => simp [hb]
  | (j+1) =>
      exact dvd_trans (pow_dvd_pow _ (by omega : k+2*(d+1) ≤ k+2*(d+(j+1))))
        ((hf (d+(j+1))).mul_right _)

/-- The iterated form: `l` inverse factors cost `l` positive degrees, so the
coefficient of `z^d` of the `l`-fold product carries `p^(k+2(d+l))`. -/
lemma dvd_pairProd_strict {f : ℕ → ℤ_[p]} {k : ℕ}
    (hf : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ f d) (a : ℕ → ℤ_[p]) (l : ℕ) :
    ∀ d, (p : ℤ_[p])^(k+2*(d+l)) ∣ pairProd f a l d := by
  induction l with
  | zero => intro d; simpa using hf d
  | succ l ih =>
      intro d
      have ih' : ∀ e, (p : ℤ_[p])^((k+2*l)+2*e) ∣ pairProd f a l e := by
        intro e
        have h := ih e
        rwa [show k+2*(e+l) = (k+2*l)+2*e from by ring] at h
      have h := dvd_tailPair_strict ih' (negInv_zero (a l)) d
      rw [pairProd_succ]
      rwa [show (k+2*l)+2*(d+1) = k+2*(d+(l+1)) from by ring] at h

/-- The strict form of the comparison in the nonpositive factor: both expansions
have vanishing constant term, so the difference also costs a positive degree. -/
lemma dvd_tailPair_congr_b_strict {f : ℕ → ℤ_[p]} {k₀ k : ℕ}
    (hf : ∀ d, (p : ℤ_[p])^(k₀+2*d) ∣ f d)
    {b b' : ℕ → ℤ_[p]} (hb : b 0 = 0) (hb' : b' 0 = 0)
    (h : ∀ j, (p : ℤ_[p])^k ∣ b j - b' j) (d : ℕ) :
    (p : ℤ_[p])^(k₀+k+2*(d+1)) ∣ tailPair f b d - tailPair f b' d := by
  have hgood : IsGood f := fun d =>
    dvd_trans (pow_dvd_pow _ (by omega : 2*d ≤ k₀+2*d)) (hf d)
  have hs := (hasSum_tailPair hgood b d).sub (hasSum_tailPair hgood b' d)
  have h2 : HasSum (fun j : ℕ => f (d+j) * (b j - b' j))
      (tailPair f b d - tailPair f b' d) := hs.congr_fun fun j => by ring
  refine dvd_hasSum h2 fun j => ?_
  match j with
  | 0 => simp [hb, hb']
  | (j+1) =>
      have hmul := mul_dvd_mul (hf (d+(j+1))) (h (j+1))
      rw [← pow_add] at hmul
      exact dvd_trans
        (pow_dvd_pow _ (by omega : k₀+k+2*(d+1) ≤ k₀+2*(d+(j+1))+k)) hmul

/-- The strict form of the comparison of congruent nodes. -/
lemma dvd_pairProd_nodes_sub_strict {f : ℕ → ℤ_[p]} {k : ℕ} (hf : IsGood f)
    {a a' : ℕ → ℤ_[p]} (h : ∀ i, (p : ℤ_[p])^k ∣ a i - a' i) (l : ℕ) :
    ∀ d, (p : ℤ_[p])^(k+2*(d+l)) ∣ pairProd f a l d - pairProd f a' l d := by
  induction l with
  | zero => intro d; simpa using dvd_zero _
  | succ l ih =>
      intro d
      have hgood := isGood_pairProd hf a l
      have hgood' := isGood_pairProd hf a' l
      have hf0 : ∀ e, (p : ℤ_[p])^(0+2*e) ∣ f e := fun e => by simpa using hf e
      have hstrict' : ∀ e, (p : ℤ_[p])^(2*l+2*e) ∣ pairProd f a' l e := by
        intro e
        have hx := dvd_pairProd_strict hf0 a' l e
        rwa [show 0+2*(e+l) = 2*l+2*e from by ring] at hx
      have ih' : ∀ e,
          (p : ℤ_[p])^((k+2*l)+2*e) ∣ pairProd f a l e - pairProd f a' l e := by
        intro e
        have hx := ih e
        rwa [show k+2*(e+l) = (k+2*l)+2*e from by ring] at hx
      have h1 : (p : ℤ_[p])^(k+2*(d+(l+1))) ∣
          tailPair (pairProd f a l) (negInv (a l)) d
            - tailPair (pairProd f a' l) (negInv (a l)) d := by
        rw [tailPair_sub hgood hgood' (negInv (a l)) d]
        have hx := dvd_tailPair_strict ih' (negInv_zero (a l)) d
        rwa [show (k+2*l)+2*(d+1) = k+2*(d+(l+1)) from by ring] at hx
      have h2 : (p : ℤ_[p])^(k+2*(d+(l+1))) ∣
          tailPair (pairProd f a' l) (negInv (a l)) d
            - tailPair (pairProd f a' l) (negInv (a' l)) d := by
        have hx := dvd_tailPair_congr_b_strict hstrict' (negInv_zero (a l))
          (negInv_zero (a' l)) (dvd_negInv_sub (h l)) d
        rwa [show 2*l+k+2*(d+1) = k+2*(d+(l+1)) from by ring] at hx
      have e : pairProd f a (l+1) d - pairProd f a' (l+1) d
          = (tailPair (pairProd f a l) (negInv (a l)) d
              - tailPair (pairProd f a' l) (negInv (a l)) d)
            + (tailPair (pairProd f a' l) (negInv (a l)) d
              - tailPair (pairProd f a' l) (negInv (a' l)) d) := by
        rw [pairProd_succ, pairProd_succ]
        ring
      rw [e]
      exact dvd_add h1 h2

/-- **Lemma 4's term error with the full degree count.**  The strict form of
`dvd_term_error`: the coefficient of `z^d` of the difference of two `l`-fold
products carries `p^(k+2(d+l))`, the extra `2l` coming from the `l` nonpositive
factors, each of which has no constant term. -/
theorem dvd_term_error_strict {k : ℕ} {f f' : ℕ → ℤ_[p]} {s s' : ℤ_[p]}
    {a a' : ℕ → ℤ_[p]} (hf : IsGood f) (hf' : IsGood f')
    (hs : (p : ℤ_[p])^k ∣ s - s')
    (hff : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ f d - f' d)
    (ha : ∀ i, (p : ℤ_[p])^k ∣ a i - a' i) (l d : ℕ) :
    (p : ℤ_[p])^(k+2*(d+l)) ∣
      s * pairProd f a l d - s' * pairProd f' a' l d := by
  have hf0 : ∀ e, (p : ℤ_[p])^(0+2*e) ∣ f e := fun e => by simpa using hf e
  have hfirst : (p : ℤ_[p])^(k+2*(d+l)) ∣ (s - s') * pairProd f a l d := by
    have hx := dvd_pairProd_strict hf0 a l d
    rw [show (0 : ℕ)+2*(d+l) = 2*(d+l) from by ring] at hx
    have hmul := mul_dvd_mul hs hx
    rwa [← pow_add] at hmul
  have hmid : (p : ℤ_[p])^(k+2*(d+l)) ∣ pairProd f a l d - pairProd f' a' l d := by
    have h1 : (p : ℤ_[p])^(k+2*(d+l)) ∣ pairProd f a l d - pairProd f' a l d := by
      rw [pairProd_sub hf hf' a l d]
      exact dvd_pairProd_strict hff a l d
    have h2 := dvd_pairProd_nodes_sub_strict hf' ha l d
    have e : pairProd f a l d - pairProd f' a' l d
        = (pairProd f a l d - pairProd f' a l d)
          + (pairProd f' a l d - pairProd f' a' l d) := by ring
    rw [e]
    exact dvd_add h1 h2
  have e : s * pairProd f a l d - s' * pairProd f' a' l d
      = (s - s') * pairProd f a l d
        + s' * (pairProd f a l d - pairProd f' a' l d) := by ring
  rw [e]
  exact dvd_add hfirst (hmid.mul_left s')

end LinearCoefficient

section ProductsOfRatios

/-- A product of factors each congruent to `1` modulo `x` is congruent to `1`. -/
lemma dvd_prod_sub_one {R : Type*} [CommRing R] {x : R} (X : ℕ → R) (l : ℕ)
    (h : ∀ i, x ∣ X i - 1) : x ∣ (∏ i ∈ Finset.range l, X i) - 1 := by
  have h2 := dvd_scalar_prod_sub (x := x) (s := (1 : R)) (s' := (1 : R)) X
    (fun _ => (1 : R)) l (by simp) (by simpa using h)
  simpa using h2

/-- Powers of such a product are also congruent to `1`; Lemma 4's scalars are
cubes. -/
lemma dvd_pow_sub_one {R : Type*} [CommRing R] {x u : R} (h : x ∣ u - 1) :
    ∀ n : ℕ, x ∣ u^n - 1
  | 0 => by simpa using dvd_zero x
  | (n+1) => by
      have ih := dvd_pow_sub_one h n
      have hrw : u^(n+1) - 1 = u * (u^n - 1) + (u - 1) := by ring
      rw [hrw]
      exact dvd_add (ih.mul_left u) h

/-- Lemma 4's normalized scalar: the cube of a product of factors that are `1`
modulo `p^k` is `1` modulo `p^k`.  With `k = r - e` this is the statement
`∏ ((1 - N/(2i-1))/(1 - N/(2i)))^3 ≡ 1 mod p^(r-e)`. -/
lemma dvd_cube_prod_sub_one {R : Type*} [CommRing R] {x : R} (X : ℕ → R) (l : ℕ)
    (h : ∀ i, x ∣ X i - 1) : x ∣ (∏ i ∈ Finset.range l, X i)^3 - 1 :=
  dvd_pow_sub_one (dvd_prod_sub_one X l h) 3

end ProductsOfRatios

section Lemma45Assembly
variable {p : ℕ} [Fact p.Prime]

/-- The descent with Lemma 5's cancellation folded in: the linear coefficient of
the quotient no longer has to be assumed divisible by `p^(r+2)`.  It suffices to
have the interpolation factor `Gc` as a good series with unit constant term, the
congruence `A_n ≡ A_m mod p^r` of Lemma 3, the scalar relation
`G(0) s = A_n^3 G(M^2) - A_m^3 G(0)`, and the Lemma 4 comparison `herr` of the
linear coefficients. -/
lemma main_of_lemma45 {r : ℕ} (hr : 0 < r) (hp3 : 3 < p) (g : ℤ_[p])
    (Gc c : ℕ → ℤ_[p]) (an am s : ℤ_[p])
    (hgred : PadicInt.toZModPow (3*r) g = gammaQuarter p (p^(3*r)))
    (hGgood : IsGood Gc) (hu : IsUnit (Gc 0))
    (hA : (p : ℤ_[p])^r ∣ an - am)
    (hs : Gc 0 * s = an^3 * evalG Gc ((p : ℤ_[p])^(2*(r-1))) - am^3 * Gc 0)
    (herr : (p : ℤ_[p])^(r+2) ∣ c 1 - s * Gc 1)
    (hgood : IsGood c)
    (hroot : evalG c ((p : ℤ_[p])^(2*(r-1))) = 0)
    (hc0 : ∀ u : ℤ_[p], 64*u = 1 →
      c 0 = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q :=
  main_of_coeff_data hr hp3 g c hgred hgood
    (dvd_linear_coeff hr hGgood hu hA hs herr) hroot hc0

end Lemma45Assembly

section Lemma4Valuation
variable {p : ℕ} [Fact p.Prime]

/-- Lemma 4's error estimate in p-adic form.  A term of the reversed sum at
index `l > 0` carries the scalar `A_l^3`, worth `3 v_p(A_l)` powers of `p`, and
an error factor worth `2(1 + ⌊l/p⌋)` powers from the positive degrees needed to
reach degree one plus `r - e` powers from the comparison of the scalars, where
`e = ⌊log_p (2l)⌋`.  The index bound makes the total at least `r + 2`. -/
lemma lemma4_error_dvd (hp5 : 5 ≤ p) {r l : ℕ} (hl : 0 < l)
    (he : Nat.log p (2*l) ≤ r) {A err : ℤ_[p]}
    (hA : (p : ℤ_[p])^((Nat.choose (2*l) l).factorization p) ∣ A)
    (herr : (p : ℤ_[p])^(2*(1 + l/p) + (r - Nat.log p (2*l))) ∣ err) :
    (p : ℤ_[p])^(r+2) ∣ A^3 * err := by
  have hbound := lemma4_power_bound (Fact.out : p.Prime) hp5 hl
  have h3 : (p : ℤ_[p])^(3*((Nat.choose (2*l) l).factorization p)) ∣ A^3 := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hA 3
  have hmul := mul_dvd_mul h3 herr
  rw [← pow_add] at hmul
  exact dvd_trans (pow_dvd_pow _ (by omega)) hmul

/-- **Lemma 4's term-by-term comparison, complete.**  Fix an index `l > 0` of the
reversed sum and put `e = ⌊log_p 2l⌋ ≤ r`.  Comparing its term with the
corresponding term of `A_n^3 U D_N` means comparing `s·f·∏_{i<q}(1-z/a_i^2)^{-1}`
with `s'·f'·∏_{i<q}(1-z/a'_i^2)^{-1}`, where `q = ⌊l/p⌋` is the number of
denominator factors divisible by `p` (which expand in nonpositive degrees), the
scalars agree modulo `p^(r-e)` (`dvd_cube_prod_sub_one` applied to the
normalized products), the good factors agree degreewise (the factors prime to
`p`, by `dvd_ratio_factor_sub_one`), and the nodes agree modulo `p^(r-e)`
(replacing `N - (2i+2)` by `-(2i+2)`).

Then the coefficient of `z` of `A_l^3` times the difference is divisible by
`p^(r+2)`.  The three ingredients are the degree count `2(1+q)` of
`dvd_term_error_strict`, the gain `r-e` from the differences, and the valuation
`3 v_p(A_l)` supplied by `lemma4_power_bound` through `lemma4_error_dvd` — which
is where the exceptional range `l < p ≤ 2l` is absorbed. -/
theorem lemma4_term_error (hp5 : 5 ≤ p) {r l : ℕ} (hl : 0 < l)
    (he : Nat.log p (2*l) ≤ r) {Al s s' : ℤ_[p]} {f f' a a' : ℕ → ℤ_[p]}
    (hAl : (p : ℤ_[p])^((Nat.choose (2*l) l).factorization p) ∣ Al)
    (hf : IsGood f) (hf' : IsGood f')
    (hs : (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ s - s')
    (hff : ∀ d, (p : ℤ_[p])^((r - Nat.log p (2*l))+2*d) ∣ f d - f' d)
    (ha : ∀ i, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ a i - a' i) :
    (p : ℤ_[p])^(r+2) ∣
      Al^3 * (s * pairProd f a (l/p) 1 - s' * pairProd f' a' (l/p) 1) := by
  refine lemma4_error_dvd hp5 hl he hAl ?_
  have h := dvd_term_error_strict hf hf' hs hff ha (l/p) 1
  rwa [show (r - Nat.log p (2*l))+2*(1+l/p)
    = 2*(1+l/p)+(r - Nat.log p (2*l)) from by ring] at h

/-- The whole error of Lemma 4 at degree one: a finite sum of the per-term
errors, so divisible by `p^(r+2)` term by term.  The index `l = 0` is excluded
because the two terms there coincide. -/
theorem lemma4_total_error (hp5 : 5 ≤ p) {r n : ℕ}
    {Al s s' : ℕ → ℤ_[p]} {f f' a a' : ℕ → ℕ → ℤ_[p]}
    (hle : ∀ l ∈ Finset.Ico 1 (n+1), Nat.log p (2*l) ≤ r)
    (hAl : ∀ l, (p : ℤ_[p])^((Nat.choose (2*l) l).factorization p) ∣ Al l)
    (hf : ∀ l, IsGood (f l)) (hf' : ∀ l, IsGood (f' l))
    (hs : ∀ l, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ s l - s' l)
    (hff : ∀ l d, (p : ℤ_[p])^((r - Nat.log p (2*l))+2*d) ∣ f l d - f' l d)
    (ha : ∀ l i, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ a l i - a' l i) :
    (p : ℤ_[p])^(r+2) ∣ ∑ l ∈ Finset.Ico 1 (n+1),
      Al l^3 * (s l * pairProd (f l) (a l) (l/p) 1
        - s' l * pairProd (f' l) (a' l) (l/p) 1) := by
  refine Finset.dvd_sum fun l hl => ?_
  have hl0 : 0 < l := (Finset.mem_Ico.mp hl).1
  exact lemma4_term_error hp5 hl0 (hle l hl) (hAl l) (hf l) (hf' l) (hs l)
    (hff l) (ha l)

end Lemma4Valuation

section UnitSumsPadic
variable {p : ℕ} [Fact p.Prime]

lemma dvd_iff_toZModPow_eq_zero (n : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p])^n ∣ x ↔ PadicInt.toZModPow n x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

lemma toZModPow_inv {s : ℕ} {x : ℤ_[p]} (hx : ‖x‖ = 1) :
    PadicInt.toZModPow s x.inv = (PadicInt.toZModPow s x)⁻¹ := by
  have h := congrArg (PadicInt.toZModPow s) (PadicInt.mul_inv hx)
  rw [map_mul, map_one] at h
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ h).symm

/-- Lemma 2, degree one, over `ℤ_[p]`: the inverse squares of the integers
prime to `p` in any block of `p^s` consecutive integers sum to a multiple of
`p^s`.  This is the degree-one coefficient of the block product, divided by
`p^2`. -/
lemma dvd_sum_inv_sq_block {s : ℕ} (hp3 : 3 < p) (hs : 0 < s) (a : ℕ) :
    (p : ℤ_[p])^s ∣ ∑ j ∈ (Finset.Ico a (a + p^s)).filter (fun j => ¬ p ∣ j),
      ((j : ℤ_[p]).inv)^2 := by
  classical
  haveI : NeZero (p^s) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [dvd_iff_toZModPow_eq_zero, map_sum,
    ← sum_inv_sq_coprime_block (p := p) (s := s) Fact.out hp3 hs a]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : ¬ p ∣ j := (Finset.mem_filter.mp hj).2
  have hn : ‖(j : ℤ_[p])‖ = 1 := by
    rw [PadicInt.norm_natCast_eq_one_iff]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hjd
  rw [map_pow, toZModPow_inv hn, map_natCast]

end UnitSumsPadic

section BlockProduct
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

/-- Degreewise divisibility for formal power series, the series form of
`IsGood`. -/
def IsGoodP (f : PowerSeries ℤ_[p]) : Prop := ∀ d, (p : ℤ_[p])^(2*d) ∣ coeff d f

lemma isGood_of_isGoodP {f : PowerSeries ℤ_[p]} (hf : IsGoodP f) :
    IsGood (fun d => coeff d f) := hf

lemma isGoodP_one : IsGoodP (1 : PowerSeries ℤ_[p]) := by
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [coeff_one, if_neg (by omega)]
    exact dvd_zero _

lemma isGoodP_mul {f g : PowerSeries ℤ_[p]} (hf : IsGoodP f) (hg : IsGoodP g) :
    IsGoodP (f * g) := by
  intro d
  rw [coeff_mul]
  refine Finset.dvd_sum ?_
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  have h := mul_dvd_mul (hf i) (hg j)
  rwa [← pow_add, show 2*i+2*j = 2*d by omega] at h

lemma isGoodP_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries ℤ_[p])
    (hf : ∀ i ∈ S, IsGoodP (f i)) : IsGoodP (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using isGoodP_one
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact isGoodP_mul (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

/-- The factor `1 - p^2 c z` appearing in the block products of Lemma 2, with
`c` the inverse square of a unit. -/
noncomputable def linFactor (c : ℤ_[p]) : PowerSeries ℤ_[p] :=
  1 - PowerSeries.C ((p : ℤ_[p])^2 * c) * PowerSeries.X

@[simp] lemma constantCoeff_linFactor (c : ℤ_[p]) :
    constantCoeff (linFactor c) = 1 := by simp [linFactor]

@[simp] lemma coeff_one_linFactor (c : ℤ_[p]) :
    coeff 1 (linFactor c) = -((p : ℤ_[p])^2 * c) := by
  simp [linFactor, coeff_one]

lemma coeff_linFactor_of_two_le (c : ℤ_[p]) {d : ℕ} (hd : 2 ≤ d) :
    coeff d (linFactor c) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 + 1 := ⟨d - 2, by omega⟩
  rw [linFactor, map_sub, coeff_one, if_neg (by omega),
    PowerSeries.coeff_succ_mul_X, coeff_C, if_neg (by omega)]
  simp

lemma isGoodP_linFactor (c : ℤ_[p]) : IsGoodP (linFactor c) := by
  intro d
  match d with
  | 0 => simpa using one_dvd _
  | 1 => simpa using Dvd.dvd.mul_right (dvd_refl ((p : ℤ_[p])^2)) c
  | (n+2) => rw [coeff_linFactor_of_two_le c (by omega)]; exact dvd_zero _

lemma constantCoeff_prod_linFactor {ι : Type*} (S : Finset ι) (f : ι → ℤ_[p]) :
    constantCoeff (∏ i ∈ S, linFactor (f i)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ => constantCoeff_linFactor _

lemma coeff_one_prod_linFactor {ι : Type*} (S : Finset ι) (f : ι → ℤ_[p]) :
    coeff 1 (∏ i ∈ S, linFactor (f i)) = -((p : ℤ_[p])^2 * ∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, coeff_one_mul, ih,
      constantCoeff_prod_linFactor, constantCoeff_linFactor, coeff_one_linFactor]
    ring

/-- Lemma 2 in degree one, over `ℤ_[p]`: the linear coefficient of the block
product `∏ (1 - p^2 z / j^2)`, over the integers prime to `p` in any block of
`p^s` consecutive integers, is divisible by `p^(s+2)`.  This is what makes the
whole block product congruent to `1` modulo `p^(s+2)` in degree one. -/
lemma dvd_coeff_one_blockProduct {s : ℕ} (hp3 : 3 < p) (hs : 0 < s) (a : ℕ) :
    (p : ℤ_[p])^(s+2) ∣ coeff 1
      (∏ j ∈ (Finset.Ico a (a + p^s)).filter (fun j => ¬ p ∣ j),
        linFactor (((j : ℤ_[p]).inv)^2)) := by
  rw [coeff_one_prod_linFactor,
    show (p : ℤ_[p])^(s+2) = (p : ℤ_[p])^2 * (p : ℤ_[p])^s by
      rw [← pow_add, Nat.add_comm]]
  exact dvd_neg.mpr (mul_dvd_mul_left _ (dvd_sum_inv_sq_block hp3 hs a))

lemma dvd_coeff_blockProduct_base {s d : ℕ} (hp3 : 3 < p) (hs : 0 < s)
    (hs2 : s ≤ 2) (a : ℕ) (hd : 0 < d) :
    (p : ℤ_[p])^(s+2) ∣ coeff d
      (∏ j ∈ (Finset.Ico a (a + p^s)).filter (fun j => ¬ p ∣ j),
        linFactor (((j : ℤ_[p]).inv)^2)) := by
  by_cases h : d = 1
  · subst d
    exact dvd_coeff_one_blockProduct hp3 hs a
  · apply dvd_trans (pow_dvd_pow (p : ℤ_[p]) (show s + 2 ≤ 2 * d by omega))
    exact isGoodP_prod _ (fun j : ℕ => linFactor (((j : ℤ_[p]).inv)^2))
      (fun _ _ => isGoodP_linFactor _) d

/-! ### The block product and the induction on `s` of Lemma 2 -/

/-- The factor of the block product attached to an index `j`, trivial at the
multiples of `p`.  Writing the product over a whole interval, rather than over
the filtered interval, is what makes splitting a block into subblocks a plain
application of `Finset.prod_Ico_consecutive`. -/
noncomputable def factorAt (p : ℕ) [Fact p.Prime] (j : ℕ) : PowerSeries ℤ_[p] :=
  if p ∣ j then 1 else linFactor (((j : ℤ_[p]).inv)^2)

/-- The block product `∏ (1 - p^2 z / j^2)` of Lemma 2, over the integers prime
to `p` in the block of `p^s` consecutive integers starting at `a`. -/
noncomputable def blockProd (p : ℕ) [Fact p.Prime] (a s : ℕ) : PowerSeries ℤ_[p] :=
  ∏ j ∈ Finset.Ico a (a + p^s), factorAt p j

lemma blockProd_eq_filter (a s : ℕ) :
    blockProd p a s = ∏ j ∈ (Finset.Ico a (a + p^s)).filter (fun j => ¬ p ∣ j),
      linFactor (((j : ℤ_[p]).inv)^2) := by
  classical
  rw [blockProd, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : p ∣ j <;> simp [factorAt, h]

lemma isGoodP_factorAt (j : ℕ) : IsGoodP (factorAt p j) := by
  by_cases h : p ∣ j
  · simpa [factorAt, h] using isGoodP_one
  · simpa [factorAt, h] using isGoodP_linFactor (((j : ℤ_[p]).inv)^2)

lemma isGoodP_blockProd (a s : ℕ) : IsGoodP (blockProd p a s) :=
  isGoodP_prod _ _ fun _ _ => isGoodP_factorAt _

/-- Two series are congruent with gain `k` when their degree-`d` coefficients
agree modulo `p^(2d+k)`. -/
def CongP (k : ℕ) (f g : PowerSeries ℤ_[p]) : Prop :=
  ∀ d, (p : ℤ_[p])^(2*d+k) ∣ coeff d f - coeff d g

lemma congP_refl (k : ℕ) (f : PowerSeries ℤ_[p]) : CongP k f f := by
  intro d; simp

lemma congP_mul {k : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℤ_[p]}
    (hf₁ : IsGoodP f₁) (hg₂ : IsGoodP g₂)
    (h₁ : CongP k f₁ g₁) (h₂ : CongP k f₂ g₂) : CongP k (f₁ * f₂) (g₁ * g₂) := by
  intro d
  rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum ?_
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  have hsplit : coeff i f₁ * coeff j f₂ - coeff i g₁ * coeff j g₂
      = coeff i f₁ * (coeff j f₂ - coeff j g₂)
        + (coeff i f₁ - coeff i g₁) * coeff j g₂ := by ring
  rw [hsplit]
  refine dvd_add ?_ ?_
  · have h := mul_dvd_mul (hf₁ i) (h₂ j)
    rwa [← pow_add, show 2*i + (2*j+k) = 2*d+k by omega] at h
  · have h := mul_dvd_mul (h₁ i) (hg₂ j)
    rwa [← pow_add, show (2*i+k) + 2*j = 2*d+k by omega] at h

lemma congP_prod {ι : Type*} (S : Finset ι) (k : ℕ) (f g : ι → PowerSeries ℤ_[p])
    (hf : ∀ i ∈ S, IsGoodP (f i)) (hg : ∀ i ∈ S, IsGoodP (g i))
    (h : ∀ i ∈ S, CongP k (f i) (g i)) :
    CongP k (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction with
  | empty => intro d; simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact congP_mul (hf i (by simp))
      (isGoodP_prod _ _ fun j hj => hg j (by simp [hj])) (h i (by simp))
      (ih (fun j hj => hf j (by simp [hj])) (fun j hj => hg j (by simp [hj]))
        (fun j hj => h j (by simp [hj])))

lemma dvd_inv_sub_inv {k : ℕ} {x y : ℤ_[p]} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : (p : ℤ_[p])^k ∣ x - y) : (p : ℤ_[p])^k ∣ x.inv - y.inv := by
  have hxi := PadicInt.mul_inv hx
  have hyi := PadicInt.mul_inv hy
  have key : x.inv - y.inv = x.inv * y.inv * (y - x) := by
    have e : x.inv * y.inv * (y - x) = x.inv * (y * y.inv) - (x * x.inv) * y.inv := by
      ring
    rw [e, hxi, hyi, mul_one, one_mul]
  rw [key]
  exact Dvd.dvd.mul_left (by simpa using dvd_neg.mpr h) _

lemma dvd_inv_sq_sub_inv_sq {k : ℕ} {x y : ℤ_[p]} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : (p : ℤ_[p])^k ∣ x - y) : (p : ℤ_[p])^k ∣ x.inv^2 - y.inv^2 := by
  have h1 := dvd_inv_sub_inv hx hy h
  have key : x.inv^2 - y.inv^2 = (x.inv - y.inv) * (x.inv + y.inv) := by ring
  rw [key]
  exact Dvd.dvd.mul_right h1 _

/-- Congruent parameters give congruent linear factors, with gain equal to the
congruence modulus. -/
lemma congP_linFactor {k : ℕ} {c c' : ℤ_[p]} (h : (p : ℤ_[p])^k ∣ c - c') :
    CongP k (linFactor c) (linFactor c') := by
  intro d
  match d with
  | 0 => simp [coeff_zero_eq_constantCoeff]
  | 1 =>
    rw [coeff_one_linFactor, coeff_one_linFactor]
    have e : -((p : ℤ_[p])^2 * c) - -((p : ℤ_[p])^2 * c')
        = -((p : ℤ_[p])^2 * (c - c')) := by ring
    rw [e, show 2*1 + k = 2 + k by omega, pow_add]
    exact dvd_neg.mpr (mul_dvd_mul_left _ h)
  | (n+2) =>
    rw [coeff_linFactor_of_two_le c (by omega), coeff_linFactor_of_two_le c' (by omega)]
    simp

lemma norm_natCast_eq_one {j : ℕ} (hj : ¬ p ∣ j) : ‖(j : ℤ_[p])‖ = 1 := by
  rw [PadicInt.norm_natCast_eq_one_iff]
  exact ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hj

/-- Shifting an index by a multiple of `p^s` changes its factor only by a
congruence with gain `s`. -/
lemma congP_factorAt_shift {s : ℕ} (hs : 0 < s) (i j : ℕ) :
    CongP s (factorAt p (j + i * p^s)) (factorAt p j) := by
  have hps : p ∣ p^s := dvd_pow_self p hs.ne'
  have hdvd : p ∣ j + i * p^s ↔ p ∣ j := by
    constructor
    · intro h
      simpa using Nat.dvd_sub h (Dvd.dvd.mul_left hps i)
    · intro h
      exact dvd_add h (Dvd.dvd.mul_left hps i)
  by_cases h : p ∣ j
  · simp only [factorAt, if_pos h, if_pos (hdvd.mpr h)]
    exact congP_refl _ _
  · have h' : ¬ p ∣ j + i * p^s := fun hc => h (hdvd.mp hc)
    simp only [factorAt, if_neg h, if_neg h']
    refine congP_linFactor ?_
    refine dvd_inv_sq_sub_inv_sq (norm_natCast_eq_one h') (norm_natCast_eq_one h) ?_
    have e : ((j + i * p^s : ℕ) : ℤ_[p]) - (j : ℤ_[p])
        = (i : ℤ_[p]) * (p : ℤ_[p])^s := by push_cast; ring
    rw [e]
    exact Dvd.dvd.mul_left dvd_rfl _

lemma congP_blockProd_shift {s : ℕ} (hs : 0 < s) (a i : ℕ) :
    CongP s (blockProd p (a + i * p^s) s) (blockProd p a s) := by
  have hre : blockProd p (a + i * p^s) s
      = ∏ j ∈ Finset.Ico a (a + p^s), factorAt p (j + i * p^s) := by
    rw [Finset.prod_Ico_add' (fun j => factorAt p j) a (a + p^s) (i * p^s), blockProd,
      add_right_comm a (i * p^s) (p^s)]
  rw [hre, blockProd]
  exact congP_prod _ _ _ _ (fun _ _ => isGoodP_factorAt _)
    (fun _ _ => isGoodP_factorAt _) (fun j _ => congP_factorAt_shift hs i j)

lemma prod_Ico_blocks {M : Type*} [CommMonoid M] (f : ℕ → M) (a q : ℕ) :
    ∀ t : ℕ, ∏ j ∈ Finset.Ico a (a + t*q), f j
      = ∏ i ∈ Finset.range t, ∏ j ∈ Finset.Ico (a + i*q) (a + i*q + q), f j := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : a + (t+1)*q = (a + t*q) + q := by ring
    rw [h1, ← Finset.prod_Ico_consecutive f (Nat.le_add_right a (t*q))
      (Nat.le_add_right (a + t*q) q), ih, Finset.prod_range_succ]

lemma blockProd_split (a s : ℕ) :
    blockProd p a (s+1) = ∏ i ∈ Finset.range p, blockProd p (a + i * p^s) s := by
  have hpow : p^(s+1) = p * p^s := by ring
  rw [blockProd, hpow, prod_Ico_blocks (fun j => factorAt p j) a (p^s) p]
  exact Finset.prod_congr rfl fun i _ => by rw [blockProd]

lemma coeff_one_of_pos {d : ℕ} (hd : 0 < d) : coeff d (1 : PowerSeries ℤ_[p]) = 0 := by
  rw [coeff_one, if_neg (show ¬ d = 0 by omega)]

/-- Series with constant term `1` whose higher coefficients are divisible by
`p^k`; the block products of Lemma 2 are of this shape. -/
def GoodOne (k : ℕ) (f : PowerSeries ℤ_[p]) : Prop :=
  constantCoeff f = 1 ∧ ∀ d, 0 < d → (p : ℤ_[p])^k ∣ coeff d f

lemma goodOne_mul {k : ℕ} {f g : PowerSeries ℤ_[p]} (hf : GoodOne k f)
    (hg : GoodOne k g) : GoodOne k (f * g) := by
  refine ⟨by rw [map_mul, hf.1, hg.1, one_mul], ?_⟩
  intro d hd
  rw [coeff_mul]
  refine Finset.dvd_sum ?_
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact Dvd.dvd.mul_left (hg.2 j (by omega)) _
  · exact Dvd.dvd.mul_right (hf.2 i hi) _

lemma goodOne_prod {ι : Type*} (S : Finset ι) (k : ℕ) (f : ι → PowerSeries ℤ_[p])
    (hf : ∀ i ∈ S, GoodOne k (f i)) : GoodOne k (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨by simp, fun d hd => by
      rw [Finset.prod_empty, coeff_one_of_pos hd]; exact dvd_zero _⟩
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact goodOne_mul (hf i (by simp)) (ih fun j hj => hf j (by simp [hj]))

/-- Linearisation: modulo `p^(2k)` a product of `GoodOne k` series has the same
positive-degree coefficients as the sum of its factors minus the constants. -/
lemma coeff_prod_sub_sum {ι : Type*} (S : Finset ι) (k : ℕ)
    (f : ι → PowerSeries ℤ_[p]) (hf : ∀ i ∈ S, GoodOne k (f i)) (d : ℕ) (hd : 0 < d) :
    (p : ℤ_[p])^(2*k) ∣ coeff d (∏ i ∈ S, f i) - ∑ i ∈ S, coeff d (f i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, coeff_one_of_pos hd, sub_zero]
    exact dvd_zero _
  | @insert i S hi ih =>
    have hP : GoodOne k (∏ j ∈ S, f j) := goodOne_prod _ _ _ fun j hj => hf j (by simp [hj])
    have hstep : (p : ℤ_[p])^(2*k) ∣
        coeff d (f i * ∏ j ∈ S, f j) - coeff d (f i) - coeff d (∏ j ∈ S, f j) := by
      rw [coeff_mul]
      have hsplit : ∑ x ∈ Finset.antidiagonal d, coeff x.1 (f i) * coeff x.2 (∏ j ∈ S, f j)
          = coeff d (f i) * constantCoeff (∏ j ∈ S, f j)
            + (constantCoeff (f i) * coeff d (∏ j ∈ S, f j)
              + ∑ x ∈ (Finset.antidiagonal d).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0),
                  coeff x.1 (f i) * coeff x.2 (∏ j ∈ S, f j)) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal d)
          (fun x => x.1 = 0 ∨ x.2 = 0)]
        have h1 : ((Finset.antidiagonal d).filter (fun x => x.1 = 0 ∨ x.2 = 0))
            = {(0, d), (d, 0)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hxy, h | h⟩ <;> omega
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
        have h2 : ((Finset.antidiagonal d).filter (fun x => ¬ (x.1 = 0 ∨ x.2 = 0)))
            = (Finset.antidiagonal d).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0) := by
          apply Finset.filter_congr
          intro x _
          simp [not_or]
        rw [h1, h2, Finset.sum_insert (by simp [Prod.ext_iff]; omega),
          Finset.sum_singleton]
        dsimp only
        simp only [coeff_zero_eq_constantCoeff]
        ring
      rw [hsplit, hP.1, (hf i (by simp)).1, mul_one, one_mul]
      have : coeff d (f i) + (coeff d (∏ j ∈ S, f j)
          + ∑ x ∈ (Finset.antidiagonal d).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0),
              coeff x.1 (f i) * coeff x.2 (∏ j ∈ S, f j))
          - coeff d (f i) - coeff d (∏ j ∈ S, f j)
          = ∑ x ∈ (Finset.antidiagonal d).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0),
              coeff x.1 (f i) * coeff x.2 (∏ j ∈ S, f j) := by ring
      rw [this]
      refine Finset.dvd_sum ?_
      rintro ⟨x, y⟩ hxy
      rw [Finset.mem_filter] at hxy
      have hx : 0 < x := Nat.pos_of_ne_zero hxy.2.1
      have hy : 0 < y := Nat.pos_of_ne_zero hxy.2.2
      have h := mul_dvd_mul ((hf i (by simp)).2 x hx) (hP.2 y hy)
      rwa [← pow_add, show k + k = 2*k by omega] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have := dvd_add hstep (ih fun j hj => hf j (by simp [hj]))
    have e : coeff d (f i * ∏ j ∈ S, f j) - coeff d (f i) - coeff d (∏ j ∈ S, f j)
        + (coeff d (∏ j ∈ S, f j) - ∑ j ∈ S, coeff d (f j))
        = coeff d (f i * ∏ j ∈ S, f j) - (coeff d (f i) + ∑ j ∈ S, coeff d (f j)) := by
      ring
    rwa [e] at this

/-- **Lemma 2, all degrees.**  Every positive-degree coefficient of the block
product over `p^s` consecutive integers is divisible by `p^(s+2)`.  Degree one
is the unit-sum computation, valid for every `s`; higher degrees come from the
splitting of a block into `p` subblocks. -/
lemma dvd_coeff_blockProd (hp3 : 3 < p) :
    ∀ s : ℕ, 0 < s → ∀ a d : ℕ, 0 < d →
      (p : ℤ_[p])^(s+2) ∣ coeff d (blockProd p a s) := by
  intro s
  induction s with
  | zero => intro h; exact absurd h (by omega)
  | succ s ih =>
    intro _ a d hd
    rcases Nat.eq_or_lt_of_le hd with h1 | h2
    · rw [← h1, blockProd_eq_filter]
      exact dvd_coeff_one_blockProduct hp3 (by omega) a
    -- now `2 ≤ d`
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [blockProd_eq_filter]
      exact dvd_coeff_blockProduct_base hp3 (by omega) (by omega) a hd
    have hIH : ∀ b : ℕ, GoodOne (s+2) (blockProd p b s) := by
      intro b
      refine ⟨?_, fun e he => ih hs b e he⟩
      rw [blockProd_eq_filter, ← coeff_zero_eq_constantCoeff]
      simpa using constantCoeff_prod_linFactor
        ((Finset.Ico b (b + p^s)).filter (fun j => ¬ p ∣ j))
        (fun j : ℕ => ((j : ℤ_[p]).inv)^2)
    -- linearise the split product
    have hlin : (p : ℤ_[p])^(2*(s+2)) ∣ coeff d (blockProd p a (s+1))
        - ∑ i ∈ Finset.range p, coeff d (blockProd p (a + i * p^s) s) := by
      rw [blockProd_split]
      exact coeff_prod_sub_sum _ _ _ (fun i _ => hIH _) d hd
    -- compare each subblock with the first one
    have hcmp : ∀ i ∈ Finset.range p, (p : ℤ_[p])^(s+3) ∣
        coeff d (blockProd p (a + i * p^s) s) - coeff d (blockProd p a s) := by
      intro i _
      exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (show s + 3 ≤ 2*d + s by omega))
        (congP_blockProd_shift hs a i d)
    have hsum : (p : ℤ_[p])^(s+3) ∣
        (∑ i ∈ Finset.range p, coeff d (blockProd p (a + i * p^s) s))
          - (p : ℤ_[p]) * coeff d (blockProd p a s) := by
      have e : (∑ i ∈ Finset.range p, coeff d (blockProd p (a + i * p^s) s))
          - (p : ℤ_[p]) * coeff d (blockProd p a s)
          = ∑ i ∈ Finset.range p,
              (coeff d (blockProd p (a + i * p^s) s) - coeff d (blockProd p a s)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [e]
      exact Finset.dvd_sum hcmp
    have hfirst : (p : ℤ_[p])^(s+3) ∣ (p : ℤ_[p]) * coeff d (blockProd p a s) := by
      have h := mul_dvd_mul (dvd_refl (p : ℤ_[p])) (ih hs a d hd)
      rwa [← pow_succ', show s + 2 + 1 = s + 3 by omega] at h
    have hbig : (p : ℤ_[p])^(s+3) ∣ coeff d (blockProd p a (s+1))
        - ∑ i ∈ Finset.range p, coeff d (blockProd p (a + i * p^s) s) :=
      dvd_trans (pow_dvd_pow (p : ℤ_[p]) (show s + 3 ≤ 2*(s+2) by omega)) hlin
    have := dvd_add (dvd_add hbig hsum) hfirst
    have e : coeff d (blockProd p a (s+1))
          - ∑ i ∈ Finset.range p, coeff d (blockProd p (a + i * p^s) s)
        + ((∑ i ∈ Finset.range p, coeff d (blockProd p (a + i * p^s) s))
          - (p : ℤ_[p]) * coeff d (blockProd p a s))
        + (p : ℤ_[p]) * coeff d (blockProd p a s)
        = coeff d (blockProd p a (s+1)) := by ring
    rwa [e, show s + 1 + 2 = s + 3 by omega] at this

lemma goodOne_blockProd (hp3 : 3 < p) {s : ℕ} (hs : 0 < s) (a : ℕ) :
    GoodOne (s+2) (blockProd p a s) := by
  classical
  refine ⟨?_, fun d hd => dvd_coeff_blockProd hp3 s hs a d hd⟩
  rw [blockProd_eq_filter, ← coeff_zero_eq_constantCoeff]
  simpa using constantCoeff_prod_linFactor
    ((Finset.Ico a (a + p^s)).filter (fun j => ¬ p ∣ j))
    (fun j : ℕ => ((j : ℤ_[p]).inv)^2)

/-- A run of `t` consecutive blocks is still trivial modulo `p^(s+2)`: this is
the step of Lemma 2 that makes the products at congruent endpoints agree. -/
lemma goodOne_prod_Ico (hp3 : 3 < p) {s : ℕ} (hs : 0 < s) (a t : ℕ) :
    GoodOne (s+2) (∏ j ∈ Finset.Ico a (a + t * p^s), factorAt p j) := by
  rw [prod_Ico_blocks (fun j => factorAt p j) a (p^s) t]
  refine goodOne_prod _ _ _ fun i _ => ?_
  have : blockProd p (a + i * p^s) s
      = ∏ j ∈ Finset.Ico (a + i * p^s) (a + i * p^s + p^s), factorAt p j := rfl
  rw [← this]
  exact goodOne_blockProd hp3 hs _

/-- Multiplying by a series that is `1` modulo `p^k` changes no coefficient
modulo `p^k`. -/
lemma dvd_coeff_mul_goodOne {k : ℕ} {P : PowerSeries ℤ_[p]} (hP : GoodOne k P)
    (f : PowerSeries ℤ_[p]) (d : ℕ) :
    (p : ℤ_[p])^k ∣ coeff d (f * P) - coeff d f := by
  classical
  have hmem : ((d, 0) : ℕ × ℕ) ∈ Finset.antidiagonal d := by simp
  rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem]
  have hc : coeff (0 : ℕ) P = 1 := by rw [coeff_zero_eq_constantCoeff]; exact hP.1
  have e : coeff (d, 0).1 f * coeff (d, 0).2 P
      + ∑ x ∈ (Finset.antidiagonal d).erase (d, 0), coeff x.1 f * coeff x.2 P
      - coeff d f
      = ∑ x ∈ (Finset.antidiagonal d).erase (d, 0), coeff x.1 f * coeff x.2 P := by
    dsimp only
    rw [hc, mul_one]
    ring
  rw [e]
  refine Finset.dvd_sum ?_
  rintro ⟨i, j⟩ hij
  have hne : (i, j) ≠ ((d, 0) : ℕ × ℕ) := Finset.ne_of_mem_erase hij
  have hsum : i + j = d := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hij)
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact absurd (by simp [Prod.ext_iff]; omega) hne
    · exact h
  exact Dvd.dvd.mul_left (hP.2 j hj) _

/-- The partial product `∏_{j < a, p ∤ j} (1 - p^2 z / j^2)` of Lemma 2. -/
noncomputable def unitProd (p : ℕ) [Fact p.Prime] (a : ℕ) : PowerSeries ℤ_[p] :=
  ∏ j ∈ Finset.range a, factorAt p j

lemma unitProd_add (a b : ℕ) :
    unitProd p (a + b) = unitProd p a * ∏ j ∈ Finset.Ico a (a + b), factorAt p j := by
  rw [unitProd, unitProd, Finset.range_eq_Ico, Finset.range_eq_Ico,
    Finset.prod_Ico_consecutive (fun j => factorAt p j) (Nat.zero_le a)
      (Nat.le_add_right a b)]

/-- **Lemma 2, Cauchy property.**  Partial products whose endpoints agree
modulo `p^s` have all coefficients congruent modulo `p^(s+2)`.  This is what
makes the limit series `H_a` well defined. -/
lemma dvd_coeff_unitProd_sub (hp3 : 3 < p) {s : ℕ} (hs : 0 < s) (a t d : ℕ) :
    (p : ℤ_[p])^(s+2) ∣ coeff d (unitProd p (a + t * p^s)) - coeff d (unitProd p a) := by
  rw [unitProd_add]
  exact dvd_coeff_mul_goodOne (goodOne_prod_Ico hp3 hs a t) _ d

/-- The filtered form of `dvd_coeff_blockProd`: Lemma 2 with no restriction on
`s`, superseding `dvd_coeff_blockProduct_base`. -/
lemma dvd_coeff_blockProduct {s d : ℕ} (hp3 : 3 < p) (hs : 0 < s) (a : ℕ)
    (hd : 0 < d) :
    (p : ℤ_[p])^(s+2) ∣ coeff d
      (∏ j ∈ (Finset.Ico a (a + p^s)).filter (fun j => ¬ p ∣ j),
        linFactor (((j : ℤ_[p]).inv)^2)) := by
  rw [← blockProd_eq_filter]
  exact dvd_coeff_blockProd hp3 s hs a d hd

end BlockProduct

section LimitSeries
open PowerSeries Filter
variable {p : ℕ} [Fact p.Prime]

/-- Divisibility by a power of `p` passes to limits. -/
lemma dvd_of_tendsto {n : ℕ} {f : ℕ → ℤ_[p]} {x : ℤ_[p]}
    (hx : Tendsto f atTop (nhds x))
    (hf : ∀ᶠ i in atTop, (p : ℤ_[p])^n ∣ f i) : (p : ℤ_[p])^n ∣ x := by
  have bound (y : ℤ_[p]) := PadicInt.norm_le_pow_iff_mem_span_pow y n
  simp only [Ideal.mem_span_singleton] at bound
  exact (bound x).mp (le_of_tendsto hx.norm (hf.mono fun i hi => (bound _).mpr hi))

lemma natCast_dvd_iff {n k : ℕ} : (p : ℤ_[p])^n ∣ (k : ℤ_[p]) ↔ p^n ∣ k := by
  haveI : NeZero (p^n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [dvd_iff_toZModPow_eq_zero, map_natCast, ZMod.natCast_eq_zero_iff]

/-- Both endpoints of a pair of partial products congruent modulo `p^s` give
coefficients congruent modulo `p^(s+2)`, in either order. -/
lemma dvd_coeff_unitProd_congr (hp3 : 3 < p) {s : ℕ} (hs : 0 < s) (b b' : ℕ)
    (h : (p : ℤ_[p])^s ∣ (b' : ℤ_[p]) - (b : ℤ_[p])) (d : ℕ) :
    (p : ℤ_[p])^(s+2) ∣ coeff d (unitProd p b') - coeff d (unitProd p b) := by
  have key : ∀ c c' : ℕ, c ≤ c' → (p : ℤ_[p])^s ∣ (c' : ℤ_[p]) - (c : ℤ_[p]) →
      (p : ℤ_[p])^(s+2) ∣ coeff d (unitProd p c') - coeff d (unitProd p c) := by
    intro c c' hle hdvd
    have hnat : p^s ∣ c' - c := by
      rw [← natCast_dvd_iff (p := p), Nat.cast_sub hle]
      exact hdvd
    obtain ⟨t, ht⟩ := hnat
    have hc' : c' = c + t * p^s := by
      have h2 := (Nat.sub_eq_iff_eq_add hle).mp ht
      rw [h2]; ring
    rw [hc']
    exact dvd_coeff_unitProd_sub hp3 hs c t d
  rcases le_total b b' with hle | hle
  · exact key b b' hle h
  · have h' : (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - (b' : ℤ_[p]) := by
      simpa using dvd_neg.mpr h
    simpa using dvd_neg.mpr (key b' b hle h')

/-- The coefficientwise limit of the partial products along any sequence of
integer centres converging to `a`: the `d`-th coefficient of `H_a`. -/
lemma exists_coeff_limit (hp3 : 3 < p) (a : ℤ_[p]) (d : ℕ) :
    ∃ x : ℤ_[p], ∀ s : ℕ, 0 < s → ∀ b : ℕ,
      (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - a →
        (p : ℤ_[p])^(s+2) ∣ x - coeff d (unitProd p b) := by
  classical
  set b : ℕ → ℕ := fun n => (PadicInt.toZModPow n a).val with hbdef
  have hba : ∀ n : ℕ, (p : ℤ_[p])^n ∣ ((b n : ℕ) : ℤ_[p]) - a := by
    intro n
    haveI : NeZero (p^n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    rw [dvd_iff_toZModPow_eq_zero, map_sub, map_natCast, sub_eq_zero, hbdef]
    exact ZMod.natCast_zmod_val _
  set f : ℕ → ℤ_[p] := fun n => coeff d (unitProd p (b n)) with hfdef
  -- successive terms are close
  have hstep : ∀ n : ℕ, (p : ℤ_[p])^n ∣ f (n+1) - f n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using one_dvd _
    · have hd1 : (p : ℤ_[p])^n ∣ ((b (n+1) : ℕ) : ℤ_[p]) - ((b n : ℕ) : ℤ_[p]) := by
        have h1 : (p : ℤ_[p])^n ∣ ((b (n+1) : ℕ) : ℤ_[p]) - a :=
          dvd_trans (pow_dvd_pow _ (by omega)) (hba (n+1))
        have h2 := hba n
        have e : ((b (n+1) : ℕ) : ℤ_[p]) - ((b n : ℕ) : ℤ_[p])
            = (((b (n+1) : ℕ) : ℤ_[p]) - a) - (((b n : ℕ) : ℤ_[p]) - a) := by ring
        rw [e]
        exact dvd_sub h1 h2
      exact dvd_trans (pow_dvd_pow _ (by omega))
        (dvd_coeff_unitProd_congr hp3 hn (b n) (b (n+1)) hd1 d)
  have hcauchy : CauchySeq f := by
    have hp1 : (1 : ℝ)/(p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast (Fact.out : p.Prime).pos)]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    refine cauchySeq_of_le_geometric (1/(p : ℝ)) 1 hp1 fun n => ?_
    have hb1 : ‖f (n+1) - f n‖ ≤ (p : ℝ)^(-(n : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow (f (n+1) - f n) n).mpr
        (by rw [Ideal.mem_span_singleton]; exact hstep n)
    calc dist (f n) (f (n+1)) = ‖f (n+1) - f n‖ := by
          rw [dist_eq_norm, norm_sub_rev]
      _ ≤ (p : ℝ)^(-(n : ℤ)) := hb1
      _ = 1 * (1/(p : ℝ))^n := by
          rw [one_mul, one_div, zpow_neg, zpow_natCast, inv_pow]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨x, fun s hs c hc => ?_⟩
  have hev : ∀ᶠ n in atTop, (p : ℤ_[p])^(s+2) ∣ f n - coeff d (unitProd p c) := by
    filter_upwards [eventually_ge_atTop s] with n hn
    have h1 : (p : ℤ_[p])^s ∣ ((b n : ℕ) : ℤ_[p]) - a :=
      dvd_trans (pow_dvd_pow _ hn) (hba n)
    have hd1 : (p : ℤ_[p])^s ∣ ((b n : ℕ) : ℤ_[p]) - (c : ℤ_[p]) := by
      have e : ((b n : ℕ) : ℤ_[p]) - (c : ℤ_[p])
          = (((b n : ℕ) : ℤ_[p]) - a) - ((c : ℤ_[p]) - a) := by ring
      rw [e]
      exact dvd_sub h1 hc
    exact dvd_coeff_unitProd_congr hp3 hs c (b n) hd1 d
  exact dvd_of_tendsto (hx.sub_const _) hev

/-- **Lemma 2, existence of `H_a`.**  For every `p`-adic centre `a` there is a
series whose coefficients are approximated, with gain two, by the partial
products at integer centres congruent to `a`. -/
lemma exists_limitProd (hp3 : 3 < p) (a : ℤ_[p]) :
    ∃ H : PowerSeries ℤ_[p], ∀ s : ℕ, 0 < s → ∀ b : ℕ,
      (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - a →
        ∀ d, (p : ℤ_[p])^(s+2) ∣ coeff d H - coeff d (unitProd p b) := by
  choose x hx using exists_coeff_limit hp3 a
  refine ⟨PowerSeries.mk x, fun s hs b hb d => ?_⟩
  rw [coeff_mk]
  exact hx d s hs b hb

/-- Every `p`-adic integer is approximated to any precision by a natural
number. -/
lemma exists_natCast_approx (a : ℤ_[p]) (s : ℕ) :
    ∃ b : ℕ, (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - a := by
  haveI : NeZero (p^s) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨(PadicInt.toZModPow s a).val, ?_⟩
  rw [dvd_iff_toZModPow_eq_zero, map_sub, map_natCast, sub_eq_zero]
  exact ZMod.natCast_zmod_val _

lemma eq_of_forall_dvd_sub {x y : ℤ_[p]} (h : ∀ n, (p : ℤ_[p])^n ∣ x - y) : x = y := by
  have h0 : x - y = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have := (dvd_iff_toZModPow_eq_zero n (x - y)).mp (h n)
    simpa using this
  exact sub_eq_zero.mp h0

lemma isGoodP_unitProd (a : ℕ) : IsGoodP (unitProd p a) :=
  isGoodP_prod _ _ fun _ _ => isGoodP_factorAt _

lemma constantCoeff_unitProd (a : ℕ) : constantCoeff (unitProd p a) = 1 := by
  rw [unitProd, map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  by_cases h : p ∣ j <;> simp [factorAt, h]

/-- The approximation property that characterises `H_a`. -/
def IsLimitProd (a : ℤ_[p]) (H : PowerSeries ℤ_[p]) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ b : ℕ, (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - a →
    ∀ d, (p : ℤ_[p])^(s+2) ∣ coeff d H - coeff d (unitProd p b)

lemma isLimitProd_unique {a : ℤ_[p]} {H H' : PowerSeries ℤ_[p]}
    (hH : IsLimitProd a H) (hH' : IsLimitProd a H') : H = H' := by
  refine PowerSeries.ext fun d => ?_
  refine eq_of_forall_dvd_sub (p := p) fun n => ?_
  obtain ⟨b, hb⟩ := exists_natCast_approx a (n+1)
  have h1 := hH (n+1) (by omega) b hb d
  have h2 := hH' (n+1) (by omega) b hb d
  have e : coeff d H - coeff d H'
      = (coeff d H - coeff d (unitProd p b)) - (coeff d H' - coeff d (unitProd p b)) := by
    ring
  rw [e]
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) (dvd_sub h1 h2)

/-- At a natural number centre the limit series is the partial product itself. -/
lemma isLimitProd_natCast (hp3 : 3 < p) (a : ℕ) :
    IsLimitProd ((a : ℤ_[p])) (unitProd p a) := by
  intro s hs b hb d
  have hdvd : (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - (a : ℤ_[p]) := hb
  exact dvd_coeff_unitProd_congr hp3 hs b a (by simpa using dvd_neg.mpr hdvd) d

/-- **Lemma 2, the series `H_a`.**  The limit series exists, is unique, has
constant term `1`, and keeps the degreewise divisibility by `p^(2d)`. -/
lemma exists_limitProd_good (hp3 : 3 < p) (a : ℤ_[p]) :
    ∃ H : PowerSeries ℤ_[p], IsLimitProd a H ∧ IsGoodP H ∧ constantCoeff H = 1 := by
  obtain ⟨H, hH⟩ := exists_limitProd hp3 a
  refine ⟨H, hH, ?_, ?_⟩
  · intro d
    obtain ⟨b, hb⟩ := exists_natCast_approx a (2*d+1)
    have h1 := hH (2*d+1) (by omega) b hb d
    have h2 := isGoodP_unitProd (p := p) b d
    have e : coeff d H = (coeff d H - coeff d (unitProd p b)) + coeff d (unitProd p b) := by
      ring
    rw [e]
    exact dvd_add (dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) h1) h2
  · refine eq_of_forall_dvd_sub (p := p) fun n => ?_
    obtain ⟨b, hb⟩ := exists_natCast_approx a (n+1)
    have h1 := hH (n+1) (by omega) b hb 0
    rw [coeff_zero_eq_constantCoeff, constantCoeff_unitProd] at h1
    exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) h1

/-! ### Lemma 2: flat congruences, rescaling and the shift identity -/

/-- Coefficientwise congruence modulo `p ^ k`.  This is the relation written
`≡ mod p^(r+2)` in Lemmas 2 and 3, with no extra gain in high degrees. -/
def CongFlat (k : ℕ) (f g : PowerSeries ℤ_[p]) : Prop :=
  ∀ d, (p : ℤ_[p])^k ∣ coeff d f - coeff d g

lemma congFlat_refl (k : ℕ) (f : PowerSeries ℤ_[p]) : CongFlat k f f := by
  intro d; simp

lemma congFlat_symm {k : ℕ} {f g : PowerSeries ℤ_[p]} (h : CongFlat k f g) :
    CongFlat k g f := by
  intro d
  simpa using dvd_neg.mpr (h d)

lemma congFlat_trans {k : ℕ} {f g h : PowerSeries ℤ_[p]}
    (h₁ : CongFlat k f g) (h₂ : CongFlat k g h) : CongFlat k f h := by
  intro d
  have e : coeff d f - coeff d h
      = (coeff d f - coeff d g) + (coeff d g - coeff d h) := by ring
  rw [e]
  exact dvd_add (h₁ d) (h₂ d)

/-- Flat congruences multiply: every coefficient of `ℤ_[p]⟦X⟧` is integral, so
no good-series hypothesis is needed here. -/
lemma congFlat_mul {k : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℤ_[p]}
    (h₁ : CongFlat k f₁ g₁) (h₂ : CongFlat k f₂ g₂) :
    CongFlat k (f₁ * f₂) (g₁ * g₂) := by
  intro d
  rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum ?_
  rintro ⟨i, j⟩ _
  have hsplit : coeff i f₁ * coeff j f₂ - coeff i g₁ * coeff j g₂
      = coeff i f₁ * (coeff j f₂ - coeff j g₂)
        + (coeff i f₁ - coeff i g₁) * coeff j g₂ := by ring
  rw [hsplit]
  exact dvd_add ((h₂ j).mul_left _) ((h₁ i).mul_right _)

/-- A `CongP k` congruence between series with equal constant terms is a flat
congruence modulo `p^(k+2)`: positive degrees gain the two extra powers from
the factor `p^(2d)`. -/
lemma congFlat_of_congP {k : ℕ} {f g : PowerSeries ℤ_[p]} (h : CongP k f g)
    (h0 : constantCoeff f = constantCoeff g) : CongFlat (k+2) f g := by
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [coeff_zero_eq_constantCoeff, h0, sub_self]
    exact dvd_zero _
  · exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) (h d)

/-- Rescaling the variable, the substitution `z ↦ c z` of Lemmas 2 and 3,
preserves the degreewise divisibility. -/
lemma isGoodP_rescale (c : ℤ_[p]) {f : PowerSeries ℤ_[p]} (hf : IsGoodP f) :
    IsGoodP (rescale c f) := by
  intro d
  rw [coeff_rescale]
  exact (hf d).mul_left _

lemma constantCoeff_rescale_eq (c : ℤ_[p]) (f : PowerSeries ℤ_[p]) :
    constantCoeff (rescale c f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff]

/-- "Substituting `c z` preserves the scaled congruence" (Lemma 2). -/
lemma congFlat_rescale {k : ℕ} (c : ℤ_[p]) {f g : PowerSeries ℤ_[p]}
    (h : CongFlat k f g) : CongFlat k (rescale c f) (rescale c g) := by
  intro d
  rw [coeff_rescale, coeff_rescale, ← mul_sub]
  exact (h d).mul_left _

lemma norm_eq_one_iff_not_dvd (x : ℤ_[p]) : ‖x‖ = 1 ↔ ¬ (p : ℤ_[p]) ∣ x := by
  rw [← PadicInt.norm_lt_one_iff_dvd]
  have hle := x.norm_le_one
  constructor
  · intro he hlt
    rw [he] at hlt
    exact absurd hlt (lt_irrefl 1)
  · intro hne
    exact le_antisymm hle (not_lt.mp hne)

lemma constantCoeff_factorAt (j : ℕ) : constantCoeff (factorAt p j) = 1 := by
  by_cases h : p ∣ j <;> simp [factorAt, h]

open Classical in
/-- The factor `1 - p^2 z / c^2` of Lemma 2 at a `p`-adic centre `c`, trivial
when `c` is not a unit.  At a natural number centre it agrees with
`factorAt`. -/
noncomputable def factorP (c : ℤ_[p]) : PowerSeries ℤ_[p] :=
  if ‖c‖ = 1 then linFactor (c.inv^2) else 1

lemma isGoodP_factorP (c : ℤ_[p]) : IsGoodP (factorP c) := by
  classical
  by_cases h : ‖c‖ = 1
  · simpa [factorP, h] using isGoodP_linFactor (c.inv^2)
  · simpa [factorP, h] using isGoodP_one (p := p)

lemma constantCoeff_factorP (c : ℤ_[p]) : constantCoeff (factorP c) = 1 := by
  classical
  by_cases h : ‖c‖ = 1 <;> simp [factorP, h]

/-- Unit membership and the inverse square are both stable under a congruence
of centres: this is why the finitely many factors of the shift identity pass to
the limit. -/
lemma congP_factorAt_factorP {s : ℕ} (hs : 0 < s) {a : ℤ_[p]} {c : ℕ}
    (h : (p : ℤ_[p])^s ∣ (c : ℤ_[p]) - a) (j : ℕ) :
    CongP s (factorAt p (c + j)) (factorP (a + j)) := by
  classical
  have hd : (p : ℤ_[p])^s ∣ ((c + j : ℕ) : ℤ_[p]) - (a + j) := by
    have e : ((c + j : ℕ) : ℤ_[p]) - (a + j) = (c : ℤ_[p]) - a := by push_cast; ring
    rw [e]; exact h
  have hp1 : (p : ℤ_[p]) ∣ ((c + j : ℕ) : ℤ_[p]) - (a + j) :=
    dvd_trans (dvd_pow_self _ hs.ne') hd
  have hiff : (p : ℤ_[p]) ∣ ((c + j : ℕ) : ℤ_[p]) ↔ (p : ℤ_[p]) ∣ (a + j) := by
    constructor
    · intro hx
      have e : (a + (j : ℤ_[p]))
          = ((c + j : ℕ) : ℤ_[p]) - (((c + j : ℕ) : ℤ_[p]) - (a + j)) := by ring
      rw [e]; exact dvd_sub hx hp1
    · intro hx
      have e : ((c + j : ℕ) : ℤ_[p])
          = (a + (j : ℤ_[p])) + (((c + j : ℕ) : ℤ_[p]) - (a + j)) := by ring
      rw [e]; exact dvd_add hx hp1
  have hnat : (p : ℤ_[p]) ∣ ((c + j : ℕ) : ℤ_[p]) ↔ p ∣ (c + j) := by
    simpa using (natCast_dvd_iff (p := p) (n := 1) (k := c + j))
  by_cases hu : ‖(a + (j : ℤ_[p]))‖ = 1
  · have h1 : ¬ (p : ℤ_[p]) ∣ (a + (j : ℤ_[p])) := (norm_eq_one_iff_not_dvd _).mp hu
    have h2 : ¬ p ∣ (c + j) := fun hc => h1 (hiff.mp (hnat.mpr hc))
    have h3 : ‖((c + j : ℕ) : ℤ_[p])‖ = 1 :=
      (norm_eq_one_iff_not_dvd _).mpr (fun hc => h2 (hnat.mp hc))
    simp only [factorAt, factorP, if_neg h2, if_pos hu]
    exact congP_linFactor (dvd_inv_sq_sub_inv_sq h3 hu hd)
  · have h1 : (p : ℤ_[p]) ∣ (a + (j : ℤ_[p])) := by
      by_contra hc
      exact hu ((norm_eq_one_iff_not_dvd _).mpr hc)
    have h2 : p ∣ (c + j) := hnat.mp (hiff.mpr h1)
    simp only [factorAt, factorP, if_pos h2, if_neg hu]
    exact congP_refl _ _

/-- To verify `IsLimitProd` it suffices to exhibit, for each precision, **one**
approximating integer centre. -/
lemma isLimitProd_of_exists (hp3 : 3 < p) (a : ℤ_[p]) (H : PowerSeries ℤ_[p])
    (h : ∀ s : ℕ, 0 < s → ∃ b : ℕ, (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - a ∧
      ∀ d, (p : ℤ_[p])^(s+2) ∣ coeff d H - coeff d (unitProd p b)) :
    IsLimitProd a H := by
  intro s hs c hc d
  obtain ⟨b, hb, hHb⟩ := h s hs
  have hcb : (p : ℤ_[p])^s ∣ (c : ℤ_[p]) - (b : ℤ_[p]) := by
    have e : (c : ℤ_[p]) - (b : ℤ_[p]) = ((c : ℤ_[p]) - a) - ((b : ℤ_[p]) - a) := by ring
    rw [e]
    exact dvd_sub hc hb
  have h2 := dvd_coeff_unitProd_congr hp3 hs b c hcb d
  have e : coeff d H - coeff d (unitProd p c)
      = (coeff d H - coeff d (unitProd p b))
        - (coeff d (unitProd p c) - coeff d (unitProd p b)) := by ring
  rw [e]
  exact dvd_sub (hHb d) h2

/-- **Lemma 2, the shift identity.**  Moving the centre by a nonnegative
integer `b` multiplies the limit series by the product of the factors at the
centres `a, a+1, …, a+b-1`, the factors at non-units being trivial. -/
lemma isLimitProd_add_natCast (hp3 : 3 < p) {a : ℤ_[p]} {H : PowerSeries ℤ_[p]}
    (hH : IsLimitProd a H) (b : ℕ) :
    IsLimitProd (a + (b : ℤ_[p]))
      (H * ∏ j ∈ Finset.range b, factorP (a + (j : ℤ_[p]))) := by
  classical
  refine isLimitProd_of_exists hp3 _ _ fun s hs => ?_
  obtain ⟨c, hc⟩ := exists_natCast_approx a s
  refine ⟨c + b, ?_, ?_⟩
  · have e : ((c + b : ℕ) : ℤ_[p]) - (a + b) = (c : ℤ_[p]) - a := by push_cast; ring
    rw [e]; exact hc
  · have hsplit : unitProd p (c + b)
        = unitProd p c * ∏ j ∈ Finset.range b, factorAt p (c + j) := by
      rw [unitProd_add, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    have hcp : CongP s (∏ j ∈ Finset.range b, factorP (a + (j : ℤ_[p])))
        (∏ j ∈ Finset.range b, factorAt p (c + j)) := by
      refine congP_prod _ _ _ _ (fun _ _ => isGoodP_factorP _)
        (fun _ _ => isGoodP_factorAt _) (fun j _ => ?_)
      intro d
      simpa using dvd_neg.mpr (congP_factorAt_factorP hs hc j d)
    have hconst : constantCoeff (∏ j ∈ Finset.range b, factorP (a + (j : ℤ_[p])))
        = constantCoeff (∏ j ∈ Finset.range b, factorAt p (c + j)) := by
      simp [map_prod, constantCoeff_factorP, constantCoeff_factorAt]
    have hflat := congFlat_of_congP hcp hconst
    have hmul := congFlat_mul (fun d => hH s hs c hc d) hflat
    rw [← hsplit] at hmul
    exact hmul

/-- `H_0 = 1`: the limit series at the centre `0` is trivial, since the empty
partial product already approximates it. -/
lemma isLimitProd_zero (hp3 : 3 < p) : IsLimitProd (0 : ℤ_[p]) 1 := by
  have h := isLimitProd_natCast (p := p) hp3 0
  simpa [unitProd] using h

/-- **Lemma 2, the congruence.**  Centres congruent modulo `p^s` give limit
series all of whose coefficients agree modulo `p^(s+2)`.  This is the statement
"`H_a(cp^2z) ≡ H_{a'}(cp^2z) mod p^(r+2)`" of Lemma 2, the rescaling being
supplied by `congFlat_rescale`. -/
lemma congFlat_limitProd_congr {s : ℕ} (hs : 0 < s) {a a' : ℤ_[p]}
    {H H' : PowerSeries ℤ_[p]} (hH : IsLimitProd a H) (hH' : IsLimitProd a' H')
    (hcong : (p : ℤ_[p])^s ∣ a - a') : CongFlat (s+2) H H' := by
  intro d
  obtain ⟨b, hb⟩ := exists_natCast_approx a s
  have hb' : (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - a' := by
    have e : (b : ℤ_[p]) - a' = ((b : ℤ_[p]) - a) + (a - a') := by ring
    rw [e]
    exact dvd_add hb hcong
  have h1 := hH s hs b hb d
  have h2 := hH' s hs b hb' d
  have e : coeff d H - coeff d H'
      = (coeff d H - coeff d (unitProd p b)) - (coeff d H' - coeff d (unitProd p b)) := by
    ring
  rw [e]
  exact dvd_sub h1 h2

/-- **Lemma 3, `U ≡ 1`.**  A centre divisible by `p^s` gives a limit series
congruent to `1` modulo `p^(s+2)`.  With `s = r` and the centre `N/2 = p^r/2`
this is the assertion `U ≡ 1 mod p^(r+2)` of Lemma 3. -/
lemma congFlat_one_of_dvd_centre (hp3 : 3 < p) {s : ℕ} (hs : 0 < s) {a : ℤ_[p]}
    {H : PowerSeries ℤ_[p]} (hH : IsLimitProd a H) (ha : (p : ℤ_[p])^s ∣ a) :
    CongFlat (s+2) H 1 :=
  congFlat_limitProd_congr hs hH (isLimitProd_zero hp3) (by simpa using ha)

/-- **Lemma 2, the shift identity, in equational form.**  This is the identity
`H_{a+b}/H_a = ∏_{0 ≤ j < b} (1 - X/(a+j)^2)` of Lemma 2, the factors at
non-units being omitted. -/
lemma eq_mul_prod_factorP (hp3 : 3 < p) {a : ℤ_[p]} {H H' : PowerSeries ℤ_[p]}
    (hH : IsLimitProd a H) (b : ℕ) (hH' : IsLimitProd (a + (b : ℤ_[p])) H') :
    H' = H * ∏ j ∈ Finset.range b, factorP (a + (j : ℤ_[p])) :=
  isLimitProd_unique hH' (isLimitProd_add_natCast hp3 hH b)

/-! ### Units of `ℤ_[p]` and the half-integer centres of Lemma 3 -/

lemma inv_eq_of_mul_eq_one {x y : ℤ_[p]} (hx : ‖x‖ = 1) (h : x * y = 1) :
    x.inv = y := by
  calc x.inv = x.inv * (x * y) := by rw [h, mul_one]
    _ = (x.inv * x) * y := by ring
    _ = y := by rw [PadicInt.inv_mul hx, one_mul]

lemma norm_mul_eq_one {x y : ℤ_[p]} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x * y‖ = 1 := by
  rw [norm_mul, hx, hy, one_mul]

/-- The `p`-adic inverse is multiplicative on units. -/
lemma inv_mul_of_norm_one {x y : ℤ_[p]} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (x * y).inv = x.inv * y.inv := by
  refine inv_eq_of_mul_eq_one (norm_mul_eq_one hx hy) ?_
  calc x * y * (x.inv * y.inv) = (x * x.inv) * (y * y.inv) := by ring
    _ = 1 := by rw [PadicInt.mul_inv hx, PadicInt.mul_inv hy, one_mul]

/-- Rescaling the variable of a linear factor rescales its parameter. -/
lemma rescale_linFactor (t c : ℤ_[p]) :
    rescale t (linFactor c) = linFactor (t * c) := by
  ext d
  match d with
  | 0 =>
    rw [coeff_rescale, pow_zero, one_mul]
    simp
  | 1 =>
    rw [coeff_rescale, coeff_one_linFactor, coeff_one_linFactor]
    ring
  | (n+2) =>
    rw [coeff_rescale, coeff_linFactor_of_two_le _ (by omega),
      coeff_linFactor_of_two_le _ (by omega), mul_zero]

/-- The centre `1/2` of Lemma 3. -/
noncomputable def half (p : ℕ) [Fact p.Prime] : ℤ_[p] := (2 : ℤ_[p]).inv

lemma norm_two_eq_one (hp3 : 3 < p) : ‖(2 : ℤ_[p])‖ = 1 := by
  have h : ¬ p ∣ 2 := fun hd => by
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  simpa using norm_natCast_eq_one (p := p) h

lemma two_mul_half (hp3 : 3 < p) : (2 : ℤ_[p]) * half p = 1 :=
  PadicInt.mul_inv (norm_two_eq_one hp3)

lemma norm_half_eq_one (hp3 : 3 < p) : ‖half p‖ = 1 := by
  have h := two_mul_half (p := p) hp3
  have hn : ‖(2 : ℤ_[p])‖ * ‖half p‖ = 1 := by
    rw [← norm_mul, h, norm_one]
  rw [norm_two_eq_one hp3, one_mul] at hn
  exact hn

lemma inv_half (hp3 : 3 < p) : (half p).inv = 2 :=
  inv_eq_of_mul_eq_one (norm_half_eq_one hp3) (by
    rw [mul_comm]; exact two_mul_half hp3)

/-- **The half-integer centres of Lemma 3.**  The factor at the centre
`1/2 + j` is the factor at the odd integer `2j+1` with the variable rescaled by
`4`: this is the passage from `∏ (1 - p^2 z/(2j+1)^2)` to the shift of the
centre `1/2`, used for `U` and for the numerator of `V`. -/
lemma factorP_half_add (hp3 : 3 < p) (j : ℕ) :
    factorP (half p + (j : ℤ_[p])) = rescale 4 (factorAt p (2*j+1)) := by
  classical
  have hhalf := norm_half_eq_one (p := p) hp3
  have e : ((2*j+1 : ℕ) : ℤ_[p]) * half p = half p + (j : ℤ_[p]) := by
    have h2 := two_mul_half (p := p) hp3
    push_cast
    linear_combination (j : ℤ_[p]) * h2
  by_cases hd : p ∣ (2*j+1)
  · have hlt : ‖((2*j+1 : ℕ) : ℤ_[p])‖ < 1 :=
      (PadicInt.norm_lt_one_iff_dvd _).mpr (by
        simpa using (natCast_dvd_iff (p := p) (n := 1) (k := 2*j+1)).mpr (by simpa using hd))
    have hne : ‖half p + (j : ℤ_[p])‖ ≠ 1 := by
      rw [← e, norm_mul, hhalf, mul_one]
      exact ne_of_lt hlt
    simp only [factorP, factorAt, if_neg hne, if_pos hd, map_one]
  · have hu : ‖((2*j+1 : ℕ) : ℤ_[p])‖ = 1 := norm_natCast_eq_one hd
    have hune : ‖half p + (j : ℤ_[p])‖ = 1 := by
      rw [← e, norm_mul, hhalf, hu, mul_one]
    have hinv : (half p + (j : ℤ_[p])).inv
        = ((2*j+1 : ℕ) : ℤ_[p]).inv * 2 := by
      rw [← e, inv_mul_of_norm_one hu hhalf, inv_half hp3]
    simp only [factorP, factorAt, if_pos hune, if_neg hd, hinv, rescale_linFactor]
    congr 1
    ring

/-! ### `H_{1/2} = 1` by reflection of a block -/

lemma inv_neg {y : ℤ_[p]} (hy : ‖y‖ = 1) : (-y).inv = -(y.inv) :=
  inv_eq_of_mul_eq_one (by rwa [norm_neg]) (by
    have h := PadicInt.mul_inv hy
    calc -y * -y.inv = y * y.inv := by ring
      _ = 1 := h)

lemma congFlat_one_of_goodOne {k : ℕ} {f : PowerSeries ℤ_[p]} (hf : GoodOne k f) :
    CongFlat k f 1 := by
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [coeff_zero_eq_constantCoeff, hf.1, map_one, sub_self]
    exact dvd_zero _
  · rw [coeff_one_of_pos hd, sub_zero]
    exact hf.2 d hd

lemma constantCoeff_of_isLimitProd {a : ℤ_[p]} {H : PowerSeries ℤ_[p]}
    (hH : IsLimitProd a H) : constantCoeff H = 1 := by
  refine eq_of_forall_dvd_sub fun n => ?_
  obtain ⟨b, hb⟩ := exists_natCast_approx a (n+1)
  have h1 := hH (n+1) (by omega) b hb 0
  rw [coeff_zero_eq_constantCoeff, constantCoeff_unitProd] at h1
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) h1

/-- Reflecting an index in the block `[0, p^s)` changes its factor only by a
congruence with gain `s`, because the factor depends on the index only through
its square. -/
lemma congP_factorAt_reflect {s : ℕ} (hs : 0 < s) {j : ℕ} (hj : j ≤ p^s) :
    CongP s (factorAt p (p^s - j)) (factorAt p j) := by
  classical
  have hcast : ((p^s - j : ℕ) : ℤ_[p]) = (p : ℤ_[p])^s - (j : ℤ_[p]) := by
    rw [Nat.cast_sub hj]; push_cast; ring
  have hdvdIff : p ∣ (p^s - j) ↔ p ∣ j := by
    constructor
    · intro hdv
      have h1 : p ∣ p^s := dvd_pow_self p hs.ne'
      have h2 : p ∣ (p^s - (p^s - j)) := Nat.dvd_sub h1 hdv
      rwa [Nat.sub_sub_self hj] at h2
    · intro hdv
      exact Nat.dvd_sub (dvd_pow_self p hs.ne') hdv
  by_cases hd : p ∣ j
  · simp only [factorAt, if_pos hd, if_pos (hdvdIff.mpr hd)]
    exact congP_refl _ _
  · have hd' : ¬ p ∣ (p^s - j) := fun hc => hd (hdvdIff.mp hc)
    have hx : ‖((p^s - j : ℕ) : ℤ_[p])‖ = 1 := norm_natCast_eq_one hd'
    have hy : ‖-((j : ℕ) : ℤ_[p])‖ = 1 := by
      rw [norm_neg]; exact norm_natCast_eq_one hd
    have hsub : (p : ℤ_[p])^s ∣ ((p^s - j : ℕ) : ℤ_[p]) - (-((j : ℕ) : ℤ_[p])) := by
      have e : ((p^s - j : ℕ) : ℤ_[p]) - (-((j : ℕ) : ℤ_[p])) = (p : ℤ_[p])^s := by
        rw [hcast]; ring
      rw [e]
    have hinv : (-((j : ℕ) : ℤ_[p])).inv^2 = ((j : ℕ) : ℤ_[p]).inv^2 := by
      rw [inv_neg (norm_natCast_eq_one hd)]
      ring
    simp only [factorAt, if_neg hd, if_neg hd']
    refine congP_linFactor ?_
    have h := dvd_inv_sq_sub_inv_sq hx hy hsub
    rwa [hinv] at h

/-- **Lemma 2, the reflected block.**  The product over the units in the lower
half `[0, (p^s+1)/2)` of a block squares to `1` modulo `p^(s+2)`: reflection
pairs it with the product over the upper half, and the whole block product is
`1` modulo `p^(s+2)`. -/
lemma congFlat_sq_unitProd_mid (hp3 : 3 < p) {s n : ℕ} (hs : 0 < s)
    (hq : p^s = 2*n+1) :
    CongFlat (s+2) (unitProd p (n+1) * unitProd p (n+1)) 1 := by
  classical
  have hb0 : blockProd p 0 s = unitProd p (p^s) := by
    rw [blockProd, unitProd, Finset.range_eq_Ico, Nat.zero_add]
  have hfull : CongFlat (s+2) (unitProd p (p^s)) 1 := by
    rw [← hb0]
    exact congFlat_one_of_goodOne (goodOne_blockProd hp3 hs 0)
  have h1 : unitProd p (p^s)
      = unitProd p (n+1) * ∏ j ∈ Finset.Ico (n+1) (p^s), factorAt p j := by
    have h := unitProd_add (p := p) (n+1) n
    rw [show (n+1) + n = p^s by omega] at h
    exact h
  have h2 : (∏ j ∈ Finset.Ico (n+1) (p^s), factorAt p j)
      = ∏ k ∈ Finset.range n, factorAt p (n+1+k) := by
    rw [Finset.prod_Ico_eq_prod_range, show p^s - (n+1) = n by omega]
  have h3 : (∏ k ∈ Finset.range n, factorAt p (n+1+k))
      = ∏ k ∈ Finset.range n, factorAt p (p^s - (k+1)) := by
    rw [← Finset.prod_range_reflect (fun k => factorAt p (n+1+k)) n]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    congr 1
    omega
  have h4 : unitProd p (n+1) = ∏ k ∈ Finset.range n, factorAt p (k+1) := by
    rw [unitProd, Finset.prod_range_succ',
      show factorAt p 0 = 1 by simp [factorAt], mul_one]
  have hcp : CongP s (∏ k ∈ Finset.range n, factorAt p (p^s - (k+1)))
      (∏ k ∈ Finset.range n, factorAt p (k+1)) :=
    congP_prod _ _ _ _ (fun _ _ => isGoodP_factorAt _) (fun _ _ => isGoodP_factorAt _)
      (fun k hk => congP_factorAt_reflect hs (by
        rw [Finset.mem_range] at hk; omega))
  have hconst : constantCoeff (∏ k ∈ Finset.range n, factorAt p (p^s - (k+1)))
      = constantCoeff (∏ k ∈ Finset.range n, factorAt p (k+1)) := by
    simp [map_prod, constantCoeff_factorAt]
  have hflat : CongFlat (s+2) (unitProd p (n+1) * ∏ j ∈ Finset.Ico (n+1) (p^s), factorAt p j)
      (unitProd p (n+1) * unitProd p (n+1)) := by
    refine congFlat_mul (congFlat_refl _ _) ?_
    rw [h2, h3, h4]
    exact congFlat_of_congP hcp hconst
  rw [h1] at hfull
  exact congFlat_trans (congFlat_symm hflat) hfull

/-- A series with constant term one whose square is one is itself one: the
higher coefficients vanish by induction, `2` being a unit. -/
lemma eq_one_of_sq_eq_one (hp3 : 3 < p) {f : PowerSeries ℤ_[p]}
    (h0 : constantCoeff f = 1) (h : f * f = 1) : f = 1 := by
  have h00 : coeff 0 f = 1 := by rw [coeff_zero_eq_constantCoeff, h0]
  have hcoeff : ∀ d : ℕ, coeff d f = coeff d (1 : PowerSeries ℤ_[p]) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [h00, coeff_zero_eq_constantCoeff, map_one]
      · have hzero : ∀ i, 0 < i → i < d → coeff i f = 0 := by
          intro i hi1 hi2
          rw [ih i hi2, coeff_one, if_neg (by omega)]
        have hexp : coeff d (f * f)
            = ∑ i ∈ Finset.range (d+1), coeff i f * coeff (d-i) f := by
          rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hmid : ∑ i ∈ Finset.Ico 1 d, coeff i f * coeff (d-i) f = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_Ico] at hi
          rw [hzero i (by omega) (by omega), zero_mul]
        have hsplit : (∑ i ∈ Finset.range (d+1), coeff i f * coeff (d-i) f)
            = 2 * coeff d f := by
          rw [Finset.sum_range_succ, Finset.range_eq_Ico,
            Finset.sum_eq_sum_Ico_succ_bot (show 0 < d by omega)]
          simp only [hmid, Nat.sub_zero, Nat.sub_self, h00, one_mul, mul_one, add_zero]
          ring
        have hone : coeff d (f * f) = 0 := by
          rw [h, coeff_one, if_neg (by omega)]
        rw [hexp, hsplit] at hone
        have hx : coeff d f = 0 := by
          calc coeff d f = (half p * 2) * coeff d f := by
                rw [mul_comm (half p) 2, two_mul_half hp3, one_mul]
            _ = half p * (2 * coeff d f) := by ring
            _ = 0 := by rw [hone, mul_zero]
        rw [hx, coeff_one, if_neg (by omega)]
  exact PowerSeries.ext hcoeff

/-- **Lemma 2, `H_{1/2} = 1`.**  Together with `isLimitProd_zero` (`H_0 = 1`)
this is the normalisation used for `U` and `V` in Lemma 3.  The informal proof
deduces it from the reflection formula for `Γ_p` and Strassmann's theorem; the
proof here is the block reflection of `congFlat_sq_unitProd_mid`, which needs no
analytic input. -/
lemma isLimitProd_half_eq_one (hp3 : 3 < p) {H : PowerSeries ℤ_[p]}
    (hH : IsLimitProd (half p) H) : H = 1 := by
  have hsq : H * H = 1 := by
    refine PowerSeries.ext fun d => ?_
    refine eq_of_forall_dvd_sub fun n => ?_
    obtain ⟨m, hm⟩ : Odd (p^(n+1)) :=
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
    have hhalf : (p : ℤ_[p])^(n+1) ∣ ((m+1 : ℕ) : ℤ_[p]) - half p := by
      refine ⟨half p, ?_⟩
      have h2 := two_mul_half (p := p) hp3
      have hmm : ((m : ℕ) : ℤ_[p]) * 2 + 1 = (p : ℤ_[p])^(n+1) := by
        have hcast : ((p^(n+1) : ℕ) : ℤ_[p]) = (p : ℤ_[p])^(n+1) := by push_cast; ring
        rw [← hcast, hm]; push_cast; ring
      push_cast
      linear_combination (-((m : ℤ_[p]) + 1)) * h2 + (half p) * hmm
    have h3 : CongFlat (n+1+2) (H * H) (unitProd p (m+1) * unitProd p (m+1)) :=
      congFlat_mul (fun e => hH (n+1) (by omega) (m+1) hhalf e)
        (fun e => hH (n+1) (by omega) (m+1) hhalf e)
    have h4 := congFlat_trans h3 (congFlat_sq_unitProd_mid hp3 (show 0 < n+1 by omega) hm)
    exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega)) (h4 d)
  exact eq_one_of_sq_eq_one hp3 (constantCoeff_of_isLimitProd hH) hsq

/-! ### Lemma 3: the series `U` and the comparison of centres for `V` -/

/-- The product `U(z) = ∏_{i odd, i < N, p ∤ i}(1 - p^2 z/i^2)` of Lemma 3,
indexed by `i = 2j+1` with `j < n = (N-1)/2`. -/
noncomputable def oddProd (p : ℕ) [Fact p.Prime] (n : ℕ) : PowerSeries ℤ_[p] :=
  ∏ j ∈ Finset.range n, factorAt p (2*j+1)

/-- **Lemma 3, `U ≡ 1 mod p^(r+2)`.**  The `n = (N-1)/2` odd indices below
`N = p^r` shift the centre from `1/2` to `N/2`, which is divisible by `p^r`
because `2` is a unit; since `H_{1/2} = 1` and `H_0 = 1`, the product itself is
congruent to `1`. -/
lemma congFlat_one_rescale_oddProd (hp3 : 3 < p) {r n : ℕ} (hr : 0 < r)
    (hq : p^r = 2*n+1) : CongFlat (r+2) (rescale 4 (oddProd p n)) 1 := by
  obtain ⟨H, hH, -, -⟩ := exists_limitProd_good hp3 (half p)
  have h1 : H = 1 := isLimitProd_half_eq_one hp3 hH
  have h2 := isLimitProd_add_natCast hp3 hH n
  rw [h1, one_mul] at h2
  have h3 : (∏ j ∈ Finset.range n, factorP (half p + (j : ℤ_[p])))
      = rescale 4 (oddProd p n) := by
    rw [oddProd, map_prod]
    exact Finset.prod_congr rfl fun j _ => factorP_half_add hp3 j
  rw [h3] at h2
  refine congFlat_one_of_dvd_centre hp3 hr h2 ⟨half p, ?_⟩
  have hh2 := two_mul_half (p := p) hp3
  have hmm : ((n : ℕ) : ℤ_[p]) * 2 + 1 = (p : ℤ_[p])^r := by
    have hcast : ((p^r : ℕ) : ℤ_[p]) = (p : ℤ_[p])^r := by push_cast; ring
    rw [← hcast, hq]; push_cast; ring
  linear_combination (-((n : ℕ) : ℤ_[p])) * hh2 + (half p) * hmm

/-- `H_1 = H_0 = 1`: the factor at the centre `0` is trivial, `0` not being a
unit.  This is the normalisation of the denominator in Lemma 3. -/
lemma unitProd_one : unitProd p 1 = 1 := by
  rw [unitProd, Finset.prod_range_one]
  simp [factorAt]

lemma dvd_natCast_succ_sub_half (hp3 : 3 < p) {s n : ℕ} (hq : p^s = 2*n+1) :
    (p : ℤ_[p])^s ∣ ((n+1 : ℕ) : ℤ_[p]) - half p := by
  refine ⟨half p, ?_⟩
  have h2 := two_mul_half (p := p) hp3
  have hmm : ((n : ℕ) : ℤ_[p]) * 2 + 1 = (p : ℤ_[p])^s := by
    have hcast : ((p^s : ℕ) : ℤ_[p]) = (p : ℤ_[p])^s := by push_cast; ring
    rw [← hcast, hq]; push_cast; ring
  push_cast
  linear_combination (-(((n : ℕ) : ℤ_[p]) + 1)) * h2 + (half p) * hmm

/-- **Lemma 3, the denominator of `V`.**  The partial product up to
`(N+1)/2 = n+1` is congruent to `1` modulo `p^(r+2)`, since that endpoint is
congruent to `1/2` modulo `p^r` and `H_{1/2} = 1`. -/
lemma congFlat_one_unitProd_mid (hp3 : 3 < p) {r n : ℕ} (hr : 0 < r)
    (hq : p^r = 2*n+1) : CongFlat (r+2) (unitProd p (n+1)) 1 := by
  obtain ⟨H, hH, -, -⟩ := exists_limitProd_good hp3 (half p)
  have h1 : H = 1 := isLimitProd_half_eq_one hp3 hH
  rw [h1] at hH
  exact congFlat_limitProd_congr hr (isLimitProd_natCast hp3 (n+1)) hH
    (dvd_natCast_succ_sub_half hp3 hq)

/-- The centre `1/4` of Lemma 3. -/
noncomputable def quarter (p : ℕ) [Fact p.Prime] : ℤ_[p] := (4 : ℤ_[p]).inv

lemma norm_four_eq_one (hp3 : 3 < p) : ‖(4 : ℤ_[p])‖ = 1 := by
  have h : ¬ p ∣ 4 := by
    intro hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hp4 : p = 4 := by omega
    have h4 : Nat.Prime 4 := hp4 ▸ (Fact.out : p.Prime)
    exact absurd h4 (by decide)
  simpa using norm_natCast_eq_one (p := p) h

lemma four_mul_quarter (hp3 : 3 < p) : (4 : ℤ_[p]) * quarter p = 1 :=
  PadicInt.mul_inv (norm_four_eq_one hp3)

lemma half_eq_two_mul_quarter (hp3 : 3 < p) : half p = 2 * quarter p := by
  have h2 := two_mul_half (p := p) hp3
  have h4 := four_mul_quarter (p := p) hp3
  calc half p = half p * (4 * quarter p) := by rw [h4, mul_one]
    _ = (2 * half p) * (2 * quarter p) := by ring
    _ = 2 * quarter p := by rw [h2, one_mul]

/-- **Lemma 3, the comparison of the interpolation factors.**  For `N = p^r ≡ 1`
modulo `4` the centre `(N+1)/4 = 1/2 + (N-1)/4` differs from `1/4` by
`N/4`, a multiple of `p^r`; so the numerator of `V` and the series behind `G`
agree modulo `p^(r+2)` coefficientwise. -/
lemma congFlat_quarter_shift (hp3 : 3 < p) {r k : ℕ} (hr : 0 < r)
    (hq : p^r = 4*k+1) {H H' : PowerSeries ℤ_[p]}
    (hH : IsLimitProd (half p + (k : ℤ_[p])) H)
    (hH' : IsLimitProd (quarter p) H') : CongFlat (r+2) H H' := by
  refine congFlat_limitProd_congr hr hH hH' ⟨quarter p, ?_⟩
  have hhq := half_eq_two_mul_quarter (p := p) hp3
  have h4 := four_mul_quarter (p := p) hp3
  have hmm : ((k : ℕ) : ℤ_[p]) * 4 + 1 = (p : ℤ_[p])^r := by
    have hcast : ((p^r : ℕ) : ℤ_[p]) = (p : ℤ_[p])^r := by push_cast; ring
    rw [← hcast, hq]; push_cast; ring
  linear_combination hhq + (-((k : ℕ) : ℤ_[p])) * h4 + (quarter p) * hmm

/-- A series congruent to `1` has an inverse congruent to `1`. -/
lemma congFlat_one_of_mul_eq_one {k : ℕ} {f g : PowerSeries ℤ_[p]}
    (hf : CongFlat k f 1) (hfg : f * g = 1) : CongFlat k g 1 := by
  have h := congFlat_mul (congFlat_refl k g) hf
  rw [mul_comm g f, hfg, mul_one] at h
  exact congFlat_symm h

/-- **Lemma 3, `V ≡ G/G(0) mod p^(r+2)`.**  With `N = p^r = 4k+1` and
`n = (N-1)/2 = 2k`, the quotient
`V = H_{(N+1)/4}(c z)^2 / H_{(N+1)/2}(c z)` agrees coefficientwise, modulo
`p^(r+2)`, with the squared series `H_{1/4}(c z)^2` behind `G`: the numerator
centres differ by `N/4` and the denominator is congruent to `1`. -/
lemma congFlat_quotient_V (hp3 : 3 < p) {r k n : ℕ} (hr : 0 < r)
    (hq : p^r = 4*k+1) (hn : n = 2*k) (c : ℤ_[p])
    {H₁ H₂ W : PowerSeries ℤ_[p]}
    (hH₁ : IsLimitProd (half p + (k : ℤ_[p])) H₁)
    (hH₂ : IsLimitProd (quarter p) H₂)
    (hW : unitProd p (n+1) * W = 1) :
    CongFlat (r+2) (rescale c H₁ * rescale c H₁ * W)
      (rescale c H₂ * rescale c H₂) := by
  have h1 : CongFlat (r+2) (rescale c H₁) (rescale c H₂) :=
    congFlat_rescale c (congFlat_quarter_shift hp3 hr hq hH₁ hH₂)
  have h2 : CongFlat (r+2) W 1 :=
    congFlat_one_of_mul_eq_one (congFlat_one_unitProd_mid hp3 hr (by omega)) hW
  have h3 := congFlat_mul (congFlat_mul h1 h1) h2
  rwa [mul_one] at h3

/-! ### Inverting a good series (Lemma 3's formal geometric expansion) -/

lemma coeff_mul_eq_conv (f g : PowerSeries ℤ_[p]) (n : ℕ) :
    coeff n (f * g) = conv (fun d => coeff d f) (fun d => coeff d g) n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- The inverse of a good series with constant term one is again good. -/
lemma isGoodP_of_mul_eq_one {f g : PowerSeries ℤ_[p]} (hf : IsGoodP f)
    (h0 : constantCoeff f = 1) (hfg : f * g = 1) : IsGoodP g :=
  isGood_of_conv_eq_one (f := fun d => coeff d f) (g := fun d => coeff d g) hf
    (by simpa using h0)
    (fun n => by rw [← coeff_mul_eq_conv, hfg, coeff_one])

/-- **Lemma 3, the denominator.**  The inverse of a good series with constant
term one is again good with constant term one, so the quotient `V` of Lemma 3
keeps the degreewise divisibility.  (Existence of the inverse is the standard
`PowerSeries.invOfUnit`; that file is not imported here, so the inverse is taken
as a hypothesis.) -/
lemma isGoodP_inv_of_mul_eq_one {f g : PowerSeries ℤ_[p]} (hf : IsGoodP f)
    (h0 : constantCoeff f = 1) (hfg : f * g = 1) :
    IsGoodP g ∧ constantCoeff g = 1 := by
  refine ⟨isGoodP_of_mul_eq_one hf h0 hfg, ?_⟩
  have h := congrArg constantCoeff hfg
  rw [map_mul, h0, one_mul, map_one] at h
  exact h

end LimitSeries

section Reversal
variable {K : Type*} [Field K] [CharZero K]

/-- The defining recursion of `A`, cleared of denominators:
`A_{k+1}(2k+2) = A_k(2k+1)`. -/
lemma A_succ_mul (k : ℕ) : (A (k+1) : K) * (2*(k : K)+2) = A k * (2*(k : K)+1) := by
  have he : (2*(k : K)+2) ≠ 0 := by exact_mod_cast (show 2*k+2 ≠ 0 by omega)
  rw [A, Finset.prod_range_succ, ← A]
  field_simp

/-- **Lemma 4's shift for `A`.**  Moving the index from `a` to `a+l` multiplies
`A` by `∏_{a ≤ i < a+l} (2i+1)/(2i+2)`, written without denominators. -/
lemma A_shift (a l : ℕ) :
    (A a : K) * ∏ i ∈ Finset.Ico a (a+l), (2*(i : K)+1)
      = A (a+l) * ∏ i ∈ Finset.Ico a (a+l), (2*(i : K)+2) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hle : a ≤ a + l := Nat.le_add_right a l
    rw [show a+(l+1) = (a+l)+1 from by omega,
      Finset.prod_Ico_succ_top hle, Finset.prod_Ico_succ_top hle]
    calc (A a : K) * ((∏ i ∈ Finset.Ico a (a+l), (2*(i : K)+1)) * (2*((a+l : ℕ) : K)+1))
        = ((A a : K) * ∏ i ∈ Finset.Ico a (a+l), (2*(i : K)+1)) *
            (2*((a+l : ℕ) : K)+1) := by ring
      _ = ((A (a+l) : K) * ∏ i ∈ Finset.Ico a (a+l), (2*(i : K)+2)) *
            (2*((a+l : ℕ) : K)+1) := by rw [ih]
      _ = ((A (a+l+1) : K) * (2*((a+l : ℕ) : K)+2)) *
            ∏ i ∈ Finset.Ico a (a+l), (2*(i : K)+2) := by
            rw [A_succ_mul]; ring
      _ = (A (a+l+1) : K) *
            ((∏ i ∈ Finset.Ico a (a+l), (2*(i : K)+2)) * (2*((a+l : ℕ) : K)+2)) := by ring

/-- **Lemma 4's shift for `B`.**  The interpolation product from `a` to `a+l`
picks up the factors at the odd numbers `2i+1`, `a ≤ i < a+l`. -/
lemma B_shift (a l : ℕ) (w : K) :
    B (a+l) w = B a w * ∏ i ∈ Finset.Ico a (a+l), (1-w/(2*(i : K)+1)^2) := by
  unfold B
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.prod_Ico_consecutive (fun i => 1-w/(2*(i : K)+1)^2)
      (Nat.zero_le a) (Nat.le_add_right a l)]

/-- **Lemma 4, the reversed term.**  The term of index `n-l` of `F_n` is the
term of index `n` times the cubed ratio `∏ (2i+1)/(2i+2)` over `n-l ≤ i < n` and
the inverse of the interpolation factors over the same range — the summand
`(∏ (N-(2i-1))/(N-2i))^3 ∏ (1 - w/(N-2i)^2)^{-1}` of `proof.md`, stated without
denominators. -/
lemma term_reverse (n l : ℕ) (hl : l ≤ n) (w : K) :
    (A (n-l) : K)^3 * B (n-l) w *
      ((∏ i ∈ Finset.Ico (n-l) n, (2*(i : K)+1))^3 *
        ∏ i ∈ Finset.Ico (n-l) n, (1-w/(2*(i : K)+1)^2))
      = (A n : K)^3 * B n w * (∏ i ∈ Finset.Ico (n-l) n, (2*(i : K)+2))^3 := by
  have hn : n - l + l = n := by omega
  have hA := A_shift (K := K) (n-l) l
  have hB := B_shift (K := K) (n-l) l w
  rw [hn] at hA hB
  have hA3 := congrArg (fun x : K => x^3) hA
  simp only [mul_pow] at hA3
  rw [hB]
  linear_combination
    (B (n-l) w * ∏ i ∈ Finset.Ico (n-l) n, (1-w/(2*(i : K)+1)^2)) * hA3

/-- **Lemma 4, the reversal of the terminating sum.**  Reading `F_n` from the
top index downwards. -/
lemma F_reverse (n : ℕ) (w : K) :
    F n w = ∑ l ∈ Finset.range (n+1), (A (n-l) : K)^3 * B (n-l) w := by
  rw [F]
  simpa using (Finset.sum_range_reflect (fun k => (A k : K)^3 * B k w) (n+1)).symm

/-- Reading a product over the top `l` indices from the top downwards. -/
lemma prod_Ico_reflect_shift (n l : ℕ) (hl : l ≤ n) (f : ℕ → K) :
    ∏ i ∈ Finset.Ico (n-l) n, f i = ∏ j ∈ Finset.range l, f (n-1-j) := by
  refine Finset.prod_nbij' (fun i => n-1-i) (fun j => n-1-j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_Ico] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    rw [Finset.mem_range] at hj
    exact Finset.mem_Ico.mpr (by omega)
  · intro i hi
    rw [Finset.mem_Ico] at hi
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    omega
  · intro i hi
    rw [Finset.mem_Ico] at hi
    congr 1
    omega

/-- The odd factors of the reversed term in the form used by Lemma 4:
`2i+1 = N - (2j+2)` for `i = n-1-j` and `N = 2n+1`. -/
lemma prod_Ico_odd_reflect (n l : ℕ) (hl : l ≤ n) :
    ∏ i ∈ Finset.Ico (n-l) n, (2*(i : K)+1)
      = ∏ j ∈ Finset.range l, ((2*(n : K)+1) - (2*(j : K)+2)) := by
  rw [prod_Ico_reflect_shift n l hl (fun i => 2*(i : K)+1)]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show n-1-j = n - (j+1) from by omega, Nat.cast_sub (by omega : j+1 ≤ n)]
  push_cast
  ring

/-- The even factors of the reversed term: `2i+2 = N - (2j+1)`. -/
lemma prod_Ico_even_reflect (n l : ℕ) (hl : l ≤ n) :
    ∏ i ∈ Finset.Ico (n-l) n, (2*(i : K)+2)
      = ∏ j ∈ Finset.range l, ((2*(n : K)+1) - (2*(j : K)+1)) := by
  rw [prod_Ico_reflect_shift n l hl (fun i => 2*(i : K)+2)]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show n-1-j = n - (j+1) from by omega, Nat.cast_sub (by omega : j+1 ≤ n)]
  push_cast
  ring

/-- The interpolation factors of the reversed term, in the `N`-form. -/
lemma prod_Ico_factor_reflect (n l : ℕ) (hl : l ≤ n) (w : K) :
    ∏ i ∈ Finset.Ico (n-l) n, (1 - w/(2*(i : K)+1)^2)
      = ∏ j ∈ Finset.range l, (1 - w/((2*(n : K)+1) - (2*(j : K)+2))^2) := by
  rw [prod_Ico_reflect_shift n l hl (fun i => 1 - w/(2*(i : K)+1)^2)]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show n-1-j = n - (j+1) from by omega, Nat.cast_sub (by omega : j+1 ≤ n)]
  congr 2
  push_cast
  ring

/-- **Lemma 4's reversed summand, in the `N`-form of `proof.md`.**  The term of
index `n-l` of `F_n`, multiplied by the cubed denominators `∏(N-(2j+2))` and the
interpolation factors, is the top term times `∏ (N-(2j+1))` cubed. -/
lemma term_reverse_N (n l : ℕ) (hl : l ≤ n) (w : K) :
    (A (n-l) : K)^3 * B (n-l) w *
      ((∏ j ∈ Finset.range l, ((2*(n : K)+1) - (2*(j : K)+2)))^3 *
        ∏ j ∈ Finset.range l, (1 - w/((2*(n : K)+1) - (2*(j : K)+2))^2))
      = (A n : K)^3 * B n w *
        (∏ j ∈ Finset.range l, ((2*(n : K)+1) - (2*(j : K)+1)))^3 := by
  rw [← prod_Ico_odd_reflect n l hl, ← prod_Ico_even_reflect n l hl,
    ← prod_Ico_factor_reflect n l hl w]
  exact term_reverse n l hl w

/-- **Lemma 4's normalized scalar.**  The reversed ratio
`∏_{j<l} (N-(2j+1))/(N-(2j+2))` equals `A_l` times the normalized product
`∏ (1-N/(2j+1))/(1-N/(2j+2))`, whose factors are `1` modulo the powers of `p`
dividing `N` (`dvd_ratio_factor_sub_one`). -/
lemma revScalar_eq (l : ℕ) (N : K)
    (h1 : ∀ j < l, (2*(j : K)+1) ≠ 0) (h2 : ∀ j < l, (2*(j : K)+2) ≠ 0)
    (h3 : ∀ j < l, (N - (2*(j : K)+2)) ≠ 0) :
    ∏ j ∈ Finset.range l, ((N - (2*(j : K)+1)) / (N - (2*(j : K)+2)))
      = A l * ∏ j ∈ Finset.range l,
          ((1 - N/(2*(j : K)+1)) / (1 - N/(2*(j : K)+2))) := by
  rw [A, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have ho := h1 j hj
  have he := h2 j hj
  have hN := h3 j hj
  rw [show 1 - N/(2*(j : K)+1) = ((2*(j : K)+1) - N)/(2*(j : K)+1) by field_simp,
    show 1 - N/(2*(j : K)+2) = ((2*(j : K)+2) - N)/(2*(j : K)+2) by field_simp]
  have hz2 : (2*(j : K)+2) - N ≠ 0 := fun h => hN (by linear_combination -h)
  rw [show N - (2*(j : K)+1) = -((2*(j : K)+1) - N) by ring,
    show N - (2*(j : K)+2) = -((2*(j : K)+2) - N) by ring, neg_div_neg_eq]
  field_simp

/-- **Lemma 4's reversal in its quotient form.**  Away from the poles, the
reversed sum is `A_n^3 B_n(w)` times the sum over `l` of the normalized scalars
divided by the interpolation factors. -/
lemma F_reverse_div (n : ℕ) (w : K)
    (hw : ∀ i : ℕ, i < n → (1-w/(2*(i : K)+1)^2) ≠ 0) :
    F n w = ∑ l ∈ Finset.range (n+1), (A n : K)^3 * B n w *
      (∏ i ∈ Finset.Ico (n-l) n, (2*(i : K)+2))^3 /
        ((∏ i ∈ Finset.Ico (n-l) n, (2*(i : K)+1))^3 *
          ∏ i ∈ Finset.Ico (n-l) n, (1-w/(2*(i : K)+1)^2)) := by
  rw [F_reverse]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  have hden : ((∏ i ∈ Finset.Ico (n-l) n, (2*(i : K)+1))^3 *
      ∏ i ∈ Finset.Ico (n-l) n, (1-w/(2*(i : K)+1)^2)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_))
      (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
    · exact_mod_cast (show 2*i+1 ≠ 0 by omega)
    · exact hw i (Finset.mem_Ico.mp hi).2
  rw [eq_div_iff hden]
  exact term_reverse n l (by omega) w

end Reversal

section PadicA
variable {p : ℕ} [Fact p.Prime]

/-- `A_k = binom(2k,k)/4^k` as a `p`-adic integer: the scalar of Lemma 4, which
is integral at `p` because `4` is a unit. -/
noncomputable def Apad (p : ℕ) [Fact p.Prime] (k : ℕ) : ℤ_[p] :=
  (Nat.choose (2*k) k : ℤ_[p]) * (quarter p)^k

@[simp] lemma Apad_zero : Apad p 0 = 1 := by simp [Apad]

/-- `Apad` is the field-level `A` of Lemma 1, read through `ℤ_[p] → ℚ_[p]`. -/
lemma coe_Apad (hp3 : 3 < p) (k : ℕ) :
    ((Apad p k : ℤ_[p]) : ℚ_[p]) = A k := by
  have hcast : ((4 : ℤ_[p]) : ℚ_[p]) = (4 : ℚ_[p]) :=
    map_ofNat (PadicInt.Coe.ringHom (p := p)) 4
  have h4 : (4 : ℚ_[p]) * ((quarter p : ℤ_[p]) : ℚ_[p]) = 1 := by
    have h := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (four_mul_quarter (p := p) hp3)
    simp only [PadicInt.coe_mul, PadicInt.coe_one] at h
    rw [← hcast]
    exact h
  have hq : ((quarter p : ℤ_[p]) : ℚ_[p]) = (4 : ℚ_[p])⁻¹ :=
    (inv_eq_of_mul_eq_one_right h4).symm
  rw [A_choose, Apad]
  push_cast
  rw [hq, div_eq_mul_inv, inv_pow]

/-- Lemma 4's valuation input: `A_l` carries `v_p(binom(2l,l))` powers of `p`,
so it satisfies the hypothesis `hA` of `lemma4_error_dvd`. -/
lemma dvd_Apad (l : ℕ) :
    (p : ℤ_[p])^((Nat.choose (2*l) l).factorization p) ∣ Apad p l :=
  Dvd.dvd.mul_right (natCast_dvd_iff.mpr (Nat.ordProj_dvd _ _)) _

/-- The `p`-adic block factor: the integer `j` when `p ∤ j`, and `1` otherwise.
This is the `p`-adic counterpart of `blockFactor`, used to strip the multiples of
`p` from the two halves of `A_n`. -/
noncomputable def padFactor (p : ℕ) [Fact p.Prime] (j : ℕ) : ℤ_[p] :=
  if ¬ p ∣ j then (j : ℤ_[p]) else 1

lemma toZModPow_padFactor (s j : ℕ) :
    PadicInt.toZModPow s (padFactor p j) = blockFactor p (p^s) j := by
  unfold padFactor blockFactor
  by_cases h : p ∣ j
  · simp [h]
  · simp [h]

lemma norm_padFactor_eq_one {j : ℕ} : ‖padFactor p j‖ = 1 := by
  unfold padFactor
  by_cases h : p ∣ j
  · rw [if_neg (not_not_intro h), norm_one]
  · rw [if_pos h]
    exact norm_natCast_eq_one h

lemma norm_prod_padFactor_eq_one (S : Finset ℕ) (f : ℕ → ℕ) :
    ‖∏ i ∈ S, padFactor p (f i)‖ = 1 := by
  refine Finset.prod_induction _ (fun x => ‖x‖ = 1)
    (fun a b ha hb => norm_mul_eq_one ha hb) norm_one ?_
  intro i _
  exact norm_padFactor_eq_one

/-- The part of the numerator of `A_n = ∏_{i=1}^n (2i-1)/(2i)` prime to `p`. -/
noncomputable def oddPartP (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  ∏ i ∈ Finset.Ico 1 (n+1), padFactor p (2*i-1)

/-- The part of the denominator of `A_n` prime to `p`. -/
noncomputable def evenPartP (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  ∏ i ∈ Finset.Ico 1 (n+1), padFactor p (2*i)

lemma norm_oddPartP_eq_one (n : ℕ) : ‖oddPartP p n‖ = 1 :=
  norm_prod_padFactor_eq_one _ _

lemma norm_evenPartP_eq_one (n : ℕ) : ‖evenPartP p n‖ = 1 :=
  norm_prod_padFactor_eq_one _ _

lemma toZModPow_oddPartP (s n : ℕ) :
    PadicInt.toZModPow s (oddPartP p n)
      = ∏ i ∈ Finset.Ico 1 (n+1), blockFactor p (p^s) (2*i-1) := by
  rw [oddPartP, map_prod]
  exact Finset.prod_congr rfl fun i _ => toZModPow_padFactor s _

lemma toZModPow_evenPartP (s n : ℕ) :
    PadicInt.toZModPow s (evenPartP p n)
      = ∏ i ∈ Finset.Ico 1 (n+1), blockFactor p (p^s) (2*i) := by
  rw [evenPartP, map_prod]
  exact Finset.prod_congr rfl fun i _ => toZModPow_padFactor s _

/-- **Lemma 3's comparison of the two halves, over `ℤ_[p]`.**  The transfer of
`prod_odd_eq_prod_even` from `ZMod (p^r)` to `ℤ_[p]`: the `p`-free part of the
numerator of `A_n` is congruent modulo `p^r` to that of its denominator. -/
lemma dvd_oddPartP_sub_evenPartP (hp3 : 3 < p) (hmod : p % 4 = 1) {r n : ℕ}
    (hr : 0 < r) (hn : p^r = 2*n+1) :
    (p : ℤ_[p])^r ∣ oddPartP p n - evenPartP p n := by
  haveI : NeZero (p^r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  rw [dvd_iff_toZModPow_eq_zero, map_sub, toZModPow_oddPartP, toZModPow_evenPartP,
    prod_odd_eq_prod_even (Fact.out : p.Prime) hp3 hmod hr hn, sub_self]

/-- `oddPartP` reindexed over `range`. -/
lemma oddPartP_eq_range (n : ℕ) :
    oddPartP p n = ∏ i ∈ Finset.range n, padFactor p (2*i+1) := by
  rw [oddPartP, Finset.prod_Ico_eq_prod_range]
  refine Finset.prod_congr (by norm_num) fun i _ => ?_
  congr 1
  omega

/-- `evenPartP` reindexed over `range`. -/
lemma evenPartP_eq_range (n : ℕ) :
    evenPartP p n = ∏ i ∈ Finset.range n, padFactor p (2*i+2) := by
  rw [evenPartP, Finset.prod_Ico_eq_prod_range]
  refine Finset.prod_congr (by norm_num) fun i _ => ?_
  congr 1
  omega

/-- An odd number `2i+1` divisible by the odd prime `p = 2k+1` has
`i = p j + k`, i.e. `2i+1 = p(2j+1)`. -/
lemma exists_of_dvd_odd {k : ℕ} (hp : p = 2*k+1) {i : ℕ} (h : p ∣ 2*i+1) :
    ∃ j, i = p*j + k := by
  obtain ⟨c, hc⟩ := h
  rcases Nat.even_or_odd c with ⟨t, ht⟩ | ⟨t, ht⟩
  · exfalso
    have he : p*c = 2*(p*t) := by rw [ht]; ring
    omega
  · refine ⟨t, ?_⟩
    have he : p*c = 2*(p*t) + p := by rw [ht]; ring
    omega

/-- An even number `2i+2` divisible by `p = 2k+1` has `i = p j + 2k`, i.e.
`2i+2 = p(2j+2)`. -/
lemma exists_of_dvd_even {k : ℕ} (hp : p = 2*k+1) {i : ℕ} (h : p ∣ 2*i+2) :
    ∃ j, i = p*j + 2*k := by
  obtain ⟨c, hc⟩ := h
  rcases Nat.even_or_odd c with ⟨t, ht⟩ | ⟨t, ht⟩
  · have he : p*c = 2*(p*t) := by rw [ht]; ring
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [Nat.mul_zero] at he
      omega
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    refine ⟨s, ?_⟩
    have he2 : p*t = p*s + p := by rw [hs]; ring
    omega
  · exfalso
    have he : p*c = 2*(p*t) + p := by rw [ht]; ring
    omega

/-- The division of the numerator of `A_n` by its multiples of `p`: among the
odd numbers `2i+1`, `i < n = pm+k`, those divisible by `p` are exactly the
`p(2j+1)` with `j < m`, so the numerator splits as the `p`-free part times
`p^m` times the numerator of `A_m`. -/
lemma prod_odd_factor_split {k m n : ℕ} (hp : p = 2*k+1) (hn : n = p*m+k) :
    ∏ i ∈ Finset.range n, ((2*i+1 : ℕ) : ℤ_[p])
      = oddPartP p n *
        ((p : ℤ_[p])^m * ∏ j ∈ Finset.range m, ((2*j+1 : ℕ) : ℤ_[p])) := by
  classical
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hdiv : ∀ j : ℕ, (p*j+k)/p = j := by
    intro j
    rw [Nat.mul_add_div hppos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h1 : (∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ (2*i+1)),
      ((2*i+1 : ℕ) : ℤ_[p])) = oddPartP p n := by
    rw [oddPartP_eq_range, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold padFactor
    by_cases h : p ∣ (2*i+1) <;> simp [h]
  have hbij : (∏ j ∈ Finset.range m, ((p : ℤ_[p]) * ((2*j+1 : ℕ) : ℤ_[p])))
      = ∏ i ∈ (Finset.range n).filter (fun i => ¬ ¬ p ∣ (2*i+1)),
          ((2*i+1 : ℕ) : ℤ_[p]) := by
    refine Finset.prod_nbij' (fun j => p*j+k) (fun i => i/p) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      have hle : p*j + p ≤ p*m := by
        have h := Nat.mul_le_mul_left p (show j+1 ≤ m by omega)
        rw [Nat.mul_add, Nat.mul_one] at h
        exact h
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_not.mpr ⟨2*j+1, ?_⟩⟩
      have he : p*(2*j+1) = 2*(p*j) + p := by ring
      omega
    · intro i hi
      obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hmem
      obtain ⟨j, hj⟩ := exists_of_dvd_odd hp (not_not.mp hdvd)
      rw [Finset.mem_range, hj, hdiv]
      by_contra hc
      have hle : p*m ≤ p*j := Nat.mul_le_mul_left p (by omega)
      omega
    · intro j _
      exact hdiv j
    · intro i hi
      obtain ⟨-, hdvd⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, hj⟩ := exists_of_dvd_odd hp (not_not.mp hdvd)
      rw [hj, hdiv]
    · intro j _
      have hnat : 2*(p*j+k)+1 = p*(2*j+1) := by
        have he : p*(2*j+1) = 2*(p*j) + p := by ring
        omega
      rw [hnat]
      push_cast
      ring
  have h2 : (∏ i ∈ (Finset.range n).filter (fun i => ¬ ¬ p ∣ (2*i+1)),
      ((2*i+1 : ℕ) : ℤ_[p]))
      = (p : ℤ_[p])^m * ∏ j ∈ Finset.range m, ((2*j+1 : ℕ) : ℤ_[p]) := by
    rw [← hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hall := Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun i => ¬ p ∣ (2*i+1)) (fun i => ((2*i+1 : ℕ) : ℤ_[p]))
  rw [h1, h2] at hall
  exact hall.symm

/-- The same split for the denominator of `A_n`: the even numbers `2i+2`,
`i < n`, divisible by `p` are the `p(2j+2)` with `j < m`. -/
lemma prod_even_factor_split {k m n : ℕ} (hp : p = 2*k+1) (hn : n = p*m+k) :
    ∏ i ∈ Finset.range n, ((2*i+2 : ℕ) : ℤ_[p])
      = evenPartP p n *
        ((p : ℤ_[p])^m * ∏ j ∈ Finset.range m, ((2*j+2 : ℕ) : ℤ_[p])) := by
  classical
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hdiv : ∀ j : ℕ, (p*j+2*k)/p = j := by
    intro j
    rw [Nat.mul_add_div hppos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h1 : (∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ (2*i+2)),
      ((2*i+2 : ℕ) : ℤ_[p])) = evenPartP p n := by
    rw [evenPartP_eq_range, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold padFactor
    by_cases h : p ∣ (2*i+2) <;> simp [h]
  have hbij : (∏ j ∈ Finset.range m, ((p : ℤ_[p]) * ((2*j+2 : ℕ) : ℤ_[p])))
      = ∏ i ∈ (Finset.range n).filter (fun i => ¬ ¬ p ∣ (2*i+2)),
          ((2*i+2 : ℕ) : ℤ_[p]) := by
    refine Finset.prod_nbij' (fun j => p*j+2*k) (fun i => i/p) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      have hle : p*j + p ≤ p*m := by
        have h := Nat.mul_le_mul_left p (show j+1 ≤ m by omega)
        rw [Nat.mul_add, Nat.mul_one] at h
        exact h
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_not.mpr ⟨2*j+2, ?_⟩⟩
      have he : p*(2*j+2) = 2*(p*j) + 2*p := by ring
      omega
    · intro i hi
      obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hmem
      obtain ⟨j, hj⟩ := exists_of_dvd_even hp (not_not.mp hdvd)
      rw [Finset.mem_range, hj, hdiv]
      by_contra hc
      have hle : p*m ≤ p*j := Nat.mul_le_mul_left p (by omega)
      omega
    · intro j _
      exact hdiv j
    · intro i hi
      obtain ⟨-, hdvd⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, hj⟩ := exists_of_dvd_even hp (not_not.mp hdvd)
      rw [hj, hdiv]
    · intro j _
      have hnat : 2*(p*j+2*k)+2 = p*(2*j+2) := by
        have he : p*(2*j+2) = 2*(p*j) + 2*p := by ring
        omega
      rw [hnat]
      push_cast
      ring
  have h2 : (∏ i ∈ (Finset.range n).filter (fun i => ¬ ¬ p ∣ (2*i+2)),
      ((2*i+2 : ℕ) : ℤ_[p]))
      = (p : ℤ_[p])^m * ∏ j ∈ Finset.range m, ((2*j+2 : ℕ) : ℤ_[p]) := by
    rw [← hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hall := Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun i => ¬ p ∣ (2*i+2)) (fun i => ((2*i+2 : ℕ) : ℤ_[p]))
  rw [h1, h2] at hall
  exact hall.symm

/-- Congruent numerators and a unit denominator give congruent ratios. -/
lemma dvd_sub_of_ratio {r : ℕ} {an am O E : ℤ_[p]}
    (hfac : an * E = am * O) (hE : ‖E‖ = 1)
    (hcong : (p : ℤ_[p])^r ∣ O - E) : (p : ℤ_[p])^r ∣ an - am := by
  have hinv : E * E.inv = 1 := PadicInt.mul_inv hE
  have h : an - am = (am * (O - E)) * E.inv := by
    linear_combination E.inv * hfac + (am - an) * hinv
  rw [h]
  exact (hcong.mul_left am).mul_right _

/-- The Morita-style recurrence for the integral scalars: `A_{k+1}(2k+2) =
A_k(2k+1)`, which is `A_{k+1}/A_k = (2k+1)/(2k+2)`.  It follows from
`(k+1)·binom(2k+2,k+1) = 2(2k+1)·binom(2k,k)` and `4·(1/4) = 1`. -/
lemma Apad_succ_mul (hp3 : 3 < p) (k : ℕ) :
    Apad p (k+1) * ((2*k+2 : ℕ) : ℤ_[p]) = Apad p k * ((2*k+1 : ℕ) : ℤ_[p]) := by
  have hrec : (k+1) * (Nat.choose (2*(k+1)) (k+1)) = 2*(2*k+1) * Nat.choose (2*k) k := by
    simpa [Nat.centralBinom] using Nat.succ_mul_centralBinom_succ k
  have hcast : ((k : ℤ_[p])+1) * (Nat.choose (2*(k+1)) (k+1) : ℤ_[p])
      = 2*(2*(k : ℤ_[p])+1) * (Nat.choose (2*k) k : ℤ_[p]) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[p]) hrec
  have h4 := four_mul_quarter (p := p) hp3
  rw [Apad, Apad]
  push_cast
  linear_combination (2*(quarter p)^(k+1)) * hcast
    + ((quarter p)^k * (2*(k : ℤ_[p])+1) * (Nat.choose (2*k) k : ℤ_[p])) * h4

/-- `A_k` clears its denominator: `A_k ∏_{i<k}(2i+2) = ∏_{i<k}(2i+1)`, the
integral form of `A_k = ∏_{i=1}^k (2i-1)/(2i)`. -/
lemma Apad_mul_even (hp3 : 3 < p) (k : ℕ) :
    Apad p k * (∏ i ∈ Finset.range k, ((2*i+2 : ℕ) : ℤ_[p]))
      = ∏ i ∈ Finset.range k, ((2*i+1 : ℕ) : ℤ_[p]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc Apad p (k+1) * ∏ i ∈ Finset.range (k+1), ((2*i+2 : ℕ) : ℤ_[p])
        = (Apad p (k+1) * ((2*k+2 : ℕ) : ℤ_[p])) *
            ∏ i ∈ Finset.range k, ((2*i+2 : ℕ) : ℤ_[p]) := by
          rw [Finset.prod_range_succ]; ring
      _ = (Apad p k * ((2*k+1 : ℕ) : ℤ_[p])) *
            ∏ i ∈ Finset.range k, ((2*i+2 : ℕ) : ℤ_[p]) := by
          rw [Apad_succ_mul hp3 k]
      _ = (Apad p k * ∏ i ∈ Finset.range k, ((2*i+2 : ℕ) : ℤ_[p])) *
            ((2*k+1 : ℕ) : ℤ_[p]) := by ring
      _ = ∏ i ∈ Finset.range (k+1), ((2*i+1 : ℕ) : ℤ_[p]) := by
          rw [ih, Finset.prod_range_succ]

/-- **Lemma 3's factorization of `A_n`.**  With `p = 2k+1` and `n = pm+k` (that
is, `p^r = 2n+1` and `p^(r-1) = 2m+1`), the multiples of `p` in the numerator and
the denominator of `A_n` contribute exactly `p^m A_m`, so
`A_n · (p-free denominator) = A_m · (p-free numerator)`. -/
lemma Apad_mul_evenPartP (hp3 : 3 < p) {k m n : ℕ} (hp : p = 2*k+1)
    (hn : n = p*m+k) :
    Apad p n * evenPartP p n = Apad p m * oddPartP p n := by
  have hPO := prod_odd_factor_split (p := p) hp hn
  have hPE := prod_even_factor_split (p := p) hp hn
  have hAn := Apad_mul_even (p := p) hp3 n
  have hAm := Apad_mul_even (p := p) hp3 m
  set c : ℤ_[p] := (p : ℤ_[p])^m * ∏ j ∈ Finset.range m, ((2*j+2 : ℕ) : ℤ_[p]) with hc
  have hcne : c ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
    · exact_mod_cast (Fact.out : p.Prime).ne_zero
    · exact_mod_cast (show (2*j+2 : ℕ) ≠ 0 by omega)
  refine mul_right_cancel₀ hcne ?_
  calc Apad p n * evenPartP p n * c
      = Apad p n * (evenPartP p n * c) := by ring
    _ = Apad p n * ∏ i ∈ Finset.range n, ((2*i+2 : ℕ) : ℤ_[p]) := by rw [hPE, hc]
    _ = ∏ i ∈ Finset.range n, ((2*i+1 : ℕ) : ℤ_[p]) := hAn
    _ = oddPartP p n * ((p : ℤ_[p])^m *
          ∏ j ∈ Finset.range m, ((2*j+1 : ℕ) : ℤ_[p])) := hPO
    _ = oddPartP p n * ((p : ℤ_[p])^m *
          (Apad p m * ∏ j ∈ Finset.range m, ((2*j+2 : ℕ) : ℤ_[p]))) := by rw [hAm]
    _ = Apad p m * oddPartP p n * c := by rw [hc]; ring

/-- **Lemma 3, `A_n ≡ A_m mod p^r`**, granted the factorization of `A_n` into its
`p`-free parts and `A_m` (the multiples of `p` in the two products of
`A_k = ∏_{i=1}^k (2i-1)/(2i)` contribute exactly `A_m`).  This supplies the
hypothesis `hA` of `main_of_lemma45` and of `dvd_linear_coeff`. -/
lemma dvd_Apad_sub (hp3 : 3 < p) (hmod : p % 4 = 1) {r n m : ℕ} (hr : 0 < r)
    (hn : p^r = 2*n+1)
    (hfac : Apad p n * evenPartP p n = Apad p m * oddPartP p n) :
    (p : ℤ_[p])^r ∣ Apad p n - Apad p m :=
  dvd_sub_of_ratio hfac (norm_evenPartP_eq_one n)
    (dvd_oddPartP_sub_evenPartP hp3 hmod hr hn)

/-- **Lemma 3's congruence `A_n ≡ A_m mod p^r`, with no further hypotheses.**
For `p ≡ 1 mod 4`, `N = p^r = 2n+1` and `M = p^(r-1) = 2m+1`, the integral
scalars of Lemma 4 satisfy `p^r ∣ A_n - A_m`.  This is exactly the hypothesis
`hA` of `dvd_linear_coeff` and of `main_of_lemma45`, now discharged. -/
theorem dvd_Apad_sub_of_pow (hp3 : 3 < p) (hmod : p % 4 = 1) {r n m : ℕ}
    (hr : 0 < r) (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1) :
    (p : ℤ_[p])^r ∣ Apad p n - Apad p m := by
  obtain ⟨k, hk⟩ : ∃ k, p = 2*k+1 := ⟨p/2, by omega⟩
  have hpow : p^r = p^(r-1) * p := by
    conv_lhs => rw [show r = (r-1)+1 from by omega]
    rw [pow_succ]
  have hnm : n = p*m + k := by
    have ha : 2*n+1 = (2*m+1) * p := by rw [← hm, ← hpow, hn]
    have hb : (2*m+1) * p = 2*(p*m) + p := by ring
    omega
  exact dvd_Apad_sub hp3 hmod hr hn (Apad_mul_evenPartP hp3 hk hnm)

end PadicA

section Lemma3Assembly
variable {p : ℕ} [Fact p.Prime]

/-- The descent with Lemma 3's congruence `A_n ≡ A_m` discharged by
`dvd_Apad_sub_of_pow`: taking the integral scalars to be `Apad`, the hypothesis
`hA` of `main_of_lemma45` is no longer assumed.  What remains is the
interpolation factor `Gc` (Lemmas 2–3), the quotient `c = Q` (Lemma 5a) and the
Lemma 4 comparison `herr` of the linear coefficients. -/
lemma main_of_lemma4 {r n m : ℕ} (hr : 0 < r) (hp3 : 3 < p) (hmod : p % 4 = 1)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1) (g : ℤ_[p])
    (Gc c : ℕ → ℤ_[p]) (s : ℤ_[p])
    (hgred : PadicInt.toZModPow (3*r) g = gammaQuarter p (p^(3*r)))
    (hGgood : IsGood Gc) (hu : IsUnit (Gc 0))
    (hs : Gc 0 * s
      = Apad p n^3 * evalG Gc ((p : ℤ_[p])^(2*(r-1))) - Apad p m^3 * Gc 0)
    (herr : (p : ℤ_[p])^(r+2) ∣ c 1 - s * Gc 1)
    (hgood : IsGood c)
    (hroot : evalG c ((p : ℤ_[p])^(2*(r-1))) = 0)
    (hc0 : ∀ u : ℤ_[p], 64*u = 1 →
      c 0 = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q :=
  main_of_lemma45 hr hp3 g Gc c (Apad p n) (Apad p m) s hgred hGgood hu
    (dvd_Apad_sub_of_pow hp3 hmod hr hn hm) hs herr hgood hroot hc0

/-- **Lemma 4's term error with its scalar `A_l`.**  The valuation hypothesis
`hAl` of `lemma4_term_error` is discharged by `dvd_Apad`: the term of index `l`
of the reversed sum carries the factor `A_l^3`, and `A_l` is divisible by
`p^(v_p binom(2l,l))`. -/
theorem lemma4_term_error_Apad (hp5 : 5 ≤ p) {r l : ℕ} (hl : 0 < l)
    (he : Nat.log p (2*l) ≤ r) {s s' : ℤ_[p]} {f f' a a' : ℕ → ℤ_[p]}
    (hf : IsGood f) (hf' : IsGood f')
    (hs : (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ s - s')
    (hff : ∀ d, (p : ℤ_[p])^((r - Nat.log p (2*l))+2*d) ∣ f d - f' d)
    (ha : ∀ i, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ a i - a' i) :
    (p : ℤ_[p])^(r+2) ∣
      Apad p l^3 * (s * pairProd f a (l/p) 1 - s' * pairProd f' a' (l/p) 1) :=
  lemma4_term_error hp5 hl he (dvd_Apad l) hf hf' hs hff ha

/-- The node congruence that the reversal produces: the reversed denominator
factor has root `N - b_i` where the original has `-b_i`, and the two differ by
`N`, a multiple of `p^k`.  (For the factors divisible by `p` both arguments are
divided by `p` first, which is why `k = r - 1` rather than `r`; the index bound
makes `r - e ≤ r - 1` whenever any such factor occurs.) -/
lemma dvd_node_shift {k : ℕ} {N : ℤ_[p]} (hN : (p : ℤ_[p])^k ∣ N)
    (b : ℕ → ℤ_[p]) (i : ℕ) : (p : ℤ_[p])^k ∣ (N - b i) - (-(b i)) := by
  rw [show (N - b i) - (-(b i)) = N from by ring]
  exact hN

/-- Two quantities each congruent to `1` are congruent: this is how Lemma 4's
normalized cubed scalar and `B_l(N^2)` are compared, both being `1` modulo
`p^(r-e)` by `dvd_cube_prod_sub_one` and `dvd_prod_sub_one`. -/
lemma dvd_sub_of_sub_one {R : Type*} [CommRing R] {x u v : R} (hu : x ∣ u - 1)
    (hv : x ∣ v - 1) : x ∣ u - v := by
  rw [show u - v = (u - 1) - (v - 1) from by ring]
  exact dvd_sub hu hv

end Lemma3Assembly

/-- Congruent factors give congruent products. -/
lemma dvd_mul_sub_mul {R : Type*} [CommRing R] {x x' y y' k : R}
    (hx : k ∣ x - x') (hy : k ∣ y - y') : k ∣ x*y - x'*y' := by
  have e : x*y - x'*y' = x*(y - y') + y'*(x - x') := by ring
  rw [e]
  exact dvd_add (hy.mul_left x) (hx.mul_left y')

section PadicGamma
open Filter
variable {p : ℕ} [Fact p.Prime]

/-- **Morita's `Γ_p` at a nonnegative integer, as a `p`-adic integer.**  This is
the integral lift of the finite model `morita`: `(-1)^n` times the product of the
`j ∈ [1, n)` prime to `p`. -/
noncomputable def gammaNat (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p] :=
  (-1)^n * ∏ j ∈ (Finset.Ico 1 n).filter (fun j => ¬ p ∣ j), (j : ℤ_[p])

@[simp] lemma gammaNat_zero : gammaNat p 0 = 1 := by simp [gammaNat]

@[simp] lemma gammaNat_one : gammaNat p 1 = -1 := by simp [gammaNat]

/-- `gammaNat` reduces to the finite model `morita` modulo every `p^s`. -/
lemma toZModPow_gammaNat (s n : ℕ) :
    PadicInt.toZModPow s (gammaNat p n) = morita p (p^s) n := by
  classical
  rw [gammaNat, morita, map_mul, map_pow, map_neg, map_one, map_prod]
  exact congrArg (fun y => (-1 : ZMod (p^s))^n * y)
    (Finset.prod_congr rfl fun j _ => map_natCast _ _)

/-- The values of `Γ_p` are units (Lemma 2a). -/
lemma norm_gammaNat_eq_one (n : ℕ) : ‖gammaNat p n‖ = 1 := by
  classical
  rw [gammaNat]
  refine norm_mul_eq_one ?_ ?_
  · rw [norm_pow, norm_neg, norm_one, one_pow]
  · refine Finset.prod_induction _ (fun x => ‖x‖ = 1)
      (fun a b ha hb => norm_mul_eq_one ha hb) norm_one ?_
    intro j hj
    exact norm_natCast_eq_one (Finset.mem_filter.mp hj).2

/-- The Morita recurrence, integrally: `Γ_p(n+1) = -n·Γ_p(n)` at units and
`Γ_p(n+1) = -Γ_p(n)` at multiples of `p`. -/
lemma gammaNat_succ (n : ℕ) :
    gammaNat p (n+1) = -(if p ∣ n then 1 else (n : ℤ_[p])) * gammaNat p n := by
  classical
  have hprod : ∏ j ∈ (Finset.Ico 1 (n+1)).filter (fun j => ¬ p ∣ j), (j : ℤ_[p])
      = (∏ j ∈ (Finset.Ico 1 n).filter (fun j => ¬ p ∣ j), (j : ℤ_[p])) *
        (if p ∣ n then 1 else (n : ℤ_[p])) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.prod_filter, Finset.prod_filter,
        Finset.prod_Ico_succ_top hn (fun j => if ¬ p ∣ j then (j : ℤ_[p]) else 1)]
      by_cases h : p ∣ n <;> simp [h]
  rw [gammaNat, gammaNat, hprod, pow_succ]
  by_cases h : p ∣ n <;> simp [h] <;> ring

/-- Every `p`-adic integer is approximated by the natural number `val` of its
reduction. -/
lemma dvd_natCast_toZModPow_val_sub (x : ℤ_[p]) (s : ℕ) :
    (p : ℤ_[p])^s ∣ (((PadicInt.toZModPow s x).val : ℕ) : ℤ_[p]) - x := by
  haveI : NeZero (p^s) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [dvd_iff_toZModPow_eq_zero, map_sub, map_natCast, sub_eq_zero]
  exact ZMod.natCast_zmod_val _

/-- **Lemma 2a for the integral model.**  Congruent nonnegative integers give
congruent values of `Γ_p`; the only input is the block product of units
(`morita_congr`). -/
lemma dvd_gammaNat_sub (hodd : p ≠ 2) {s : ℕ} (hs : 0 < s) {m n : ℕ}
    (h : (p : ℤ_[p])^s ∣ (m : ℤ_[p]) - (n : ℤ_[p])) :
    (p : ℤ_[p])^s ∣ gammaNat p m - gammaNat p n := by
  haveI : NeZero (p^s) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hmod : m ≡ n [MOD p^s] := by
    have h0 := (dvd_iff_toZModPow_eq_zero s _).mp h
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at h0
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h0
  rw [dvd_iff_toZModPow_eq_zero, map_sub, toZModPow_gammaNat, toZModPow_gammaNat,
    morita_congr (Fact.out : p.Prime) hodd hs hmod, sub_self]

/-- The characterisation of `Γ_p(x)` for a `p`-adic argument `x`: the limit of
the values at nonnegative integers congruent to `x`, with no loss of precision.
This is the continuity half of Lemma 2a. -/
def IsGammaP (x g : ℤ_[p]) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ b : ℕ, (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - x →
    (p : ℤ_[p])^s ∣ g - gammaNat p b

/-- **Existence of `Γ_p(x)` for every `p`-adic argument.**  The values at the
truncations of `x` form a Cauchy sequence by `dvd_gammaNat_sub`, and `ℤ_[p]` is
complete. -/
lemma exists_isGammaP (hodd : p ≠ 2) (x : ℤ_[p]) : ∃ g : ℤ_[p], IsGammaP x g := by
  classical
  set b : ℕ → ℕ := fun n => (PadicInt.toZModPow n x).val with hbdef
  have hbx : ∀ n : ℕ, (p : ℤ_[p])^n ∣ ((b n : ℕ) : ℤ_[p]) - x :=
    fun n => dvd_natCast_toZModPow_val_sub x n
  set f : ℕ → ℤ_[p] := fun n => gammaNat p (b n) with hfdef
  have hstep : ∀ n : ℕ, (p : ℤ_[p])^n ∣ f (n+1) - f n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using one_dvd _
    · have hd1 : (p : ℤ_[p])^n ∣ ((b (n+1) : ℕ) : ℤ_[p]) - ((b n : ℕ) : ℤ_[p]) := by
        have h1 : (p : ℤ_[p])^n ∣ ((b (n+1) : ℕ) : ℤ_[p]) - x :=
          dvd_trans (pow_dvd_pow _ (by omega)) (hbx (n+1))
        have h2 := hbx n
        have e : ((b (n+1) : ℕ) : ℤ_[p]) - ((b n : ℕ) : ℤ_[p])
            = (((b (n+1) : ℕ) : ℤ_[p]) - x) - (((b n : ℕ) : ℤ_[p]) - x) := by ring
        rw [e]
        exact dvd_sub h1 h2
      exact dvd_gammaNat_sub hodd hn hd1
  have hcauchy : CauchySeq f := by
    have hp1 : (1 : ℝ)/(p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast (Fact.out : p.Prime).pos)]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    refine cauchySeq_of_le_geometric (1/(p : ℝ)) 1 hp1 fun n => ?_
    have hb1 : ‖f (n+1) - f n‖ ≤ (p : ℝ)^(-(n : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow (f (n+1) - f n) n).mpr
        (by rw [Ideal.mem_span_singleton]; exact hstep n)
    calc dist (f n) (f (n+1)) = ‖f (n+1) - f n‖ := by
          rw [dist_eq_norm, norm_sub_rev]
      _ ≤ (p : ℝ)^(-(n : ℤ)) := hb1
      _ = 1 * (1/(p : ℝ))^n := by
          rw [one_mul, one_div, zpow_neg, zpow_natCast, inv_pow]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g, fun s hs c hc => ?_⟩
  have hev : ∀ᶠ n in atTop, (p : ℤ_[p])^s ∣ f n - gammaNat p c := by
    filter_upwards [eventually_ge_atTop s] with n hn
    have h1 : (p : ℤ_[p])^s ∣ ((b n : ℕ) : ℤ_[p]) - x :=
      dvd_trans (pow_dvd_pow _ hn) (hbx n)
    have hd1 : (p : ℤ_[p])^s ∣ ((b n : ℕ) : ℤ_[p]) - (c : ℤ_[p]) := by
      have e : ((b n : ℕ) : ℤ_[p]) - (c : ℤ_[p])
          = (((b n : ℕ) : ℤ_[p]) - x) - ((c : ℤ_[p]) - x) := by ring
      rw [e]
      exact dvd_sub h1 hc
    exact dvd_gammaNat_sub hodd hs hd1
  exact dvd_of_tendsto (hg.sub_const _) hev

/-- `Γ_p` is well defined: the limit is unique. -/
lemma isGammaP_unique {x g g' : ℤ_[p]} (h : IsGammaP x g) (h' : IsGammaP x g') :
    g = g' := by
  refine eq_of_forall_dvd_sub fun n => ?_
  obtain ⟨b, hb⟩ := exists_natCast_approx x (n+1)
  have h1 := h (n+1) (by omega) b hb
  have h2 := h' (n+1) (by omega) b hb
  have e : g - g' = (g - gammaNat p b) - (g' - gammaNat p b) := by ring
  have hd : (p : ℤ_[p])^(n+1) ∣ g - g' := by rw [e]; exact dvd_sub h1 h2
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : n ≤ n+1)) hd

/-- At a nonnegative integer the limit is the integral model itself. -/
lemma isGammaP_natCast (hodd : p ≠ 2) (n : ℕ) :
    IsGammaP ((n : ℤ_[p])) (gammaNat p n) :=
  fun _ hs _ hb => dvd_gammaNat_sub hodd hs (by rw [← neg_sub]; exact dvd_neg.mpr hb)

/-- `Γ_p(0) = 1`. -/
lemma isGammaP_zero (hodd : p ≠ 2) : IsGammaP (0 : ℤ_[p]) 1 := by
  have h := isGammaP_natCast (p := p) hodd 0
  rwa [Nat.cast_zero, gammaNat_zero] at h

/-- The values of `Γ_p` are units at every `p`-adic argument. -/
lemma norm_eq_one_of_isGammaP {x g : ℤ_[p]} (h : IsGammaP x g) : ‖g‖ = 1 := by
  obtain ⟨b, hb⟩ := exists_natCast_approx x 1
  have h1 := h 1 (by omega) b hb
  rw [pow_one] at h1
  rw [norm_eq_one_iff_not_dvd]
  intro hdvd
  have hgb : (p : ℤ_[p]) ∣ gammaNat p b := by
    have e : gammaNat p b = g - (g - gammaNat p b) := by ring
    rw [e]
    exact dvd_sub hdvd h1
  exact ((norm_eq_one_iff_not_dvd _).mp (norm_gammaNat_eq_one b)) hgb

/-- The reduction of `Γ_p(x)` modulo `p^s` is the finite model at the least
residue of `x`. -/
lemma toZModPow_of_isGammaP {x g : ℤ_[p]} (h : IsGammaP x g) {s : ℕ} (hs : 0 < s) :
    PadicInt.toZModPow s g = morita p (p^s) ((PadicInt.toZModPow s x).val) := by
  have hb := dvd_natCast_toZModPow_val_sub x s
  have hd := h s hs _ hb
  have h0 := (dvd_iff_toZModPow_eq_zero s _).mp hd
  rw [map_sub, toZModPow_gammaNat, sub_eq_zero] at h0
  exact h0

/-- **Lemma 2a over `ℤ_[p]`.**  Congruent `p`-adic arguments give congruent
values. -/
lemma dvd_gammaP_sub {x y g g' : ℤ_[p]} (h : IsGammaP x g)
    (h' : IsGammaP y g') {s : ℕ} (hs : 0 < s) (hxy : (p : ℤ_[p])^s ∣ x - y) :
    (p : ℤ_[p])^s ∣ g - g' := by
  obtain ⟨b, hb⟩ := exists_natCast_approx x s
  have hb' : (p : ℤ_[p])^s ∣ (b : ℤ_[p]) - y := by
    have e : (b : ℤ_[p]) - y = ((b : ℤ_[p]) - x) + (x - y) := by ring
    rw [e]
    exact dvd_add hb hxy
  have h1 := h s hs b hb
  have h2 := h' s hs b hb'
  have e : g - g' = (g - gammaNat p b) - (g' - gammaNat p b) := by ring
  rw [e]
  exact dvd_sub h1 h2

/-- **The Morita recurrence at a `p`-adic unit argument:**
`Γ_p(x+1) = -x·Γ_p(x)`.  Only the finite recurrence `gammaNat_succ` and the
approximation property are used. -/
lemma gammaP_succ_of_unit {x g g₁ : ℤ_[p]} (h : IsGammaP x g)
    (h₁ : IsGammaP (x+1) g₁) (hx : ‖x‖ = 1) : g₁ = -(x * g) := by
  refine eq_of_forall_dvd_sub fun n => ?_
  set s := n + 1 with hs'
  have hs : 0 < s := by omega
  obtain ⟨b, hb⟩ := exists_natCast_approx x s
  have hb1 : (p : ℤ_[p])^s ∣ ((b+1 : ℕ) : ℤ_[p]) - (x+1) := by
    have e : ((b+1 : ℕ) : ℤ_[p]) - (x+1) = (b : ℤ_[p]) - x := by push_cast; ring
    rw [e]; exact hb
  have hnd : ¬ p ∣ b := by
    intro hdvd
    have hpb : (p : ℤ_[p]) ∣ (b : ℤ_[p]) := by
      have hc := (natCast_dvd_iff (p := p) (n := 1) (k := b)).mpr (by rwa [pow_one])
      rwa [pow_one] at hc
    have hps : (p : ℤ_[p]) ∣ (b : ℤ_[p]) - x :=
      dvd_trans (dvd_pow_self _ (by omega : s ≠ 0)) hb
    have hxd : (p : ℤ_[p]) ∣ x := by
      have e : x = (b : ℤ_[p]) - ((b : ℤ_[p]) - x) := by ring
      rw [e]; exact dvd_sub hpb hps
    exact ((norm_eq_one_iff_not_dvd _).mp hx) hxd
  have hrec : gammaNat p (b+1) = -((b : ℤ_[p]) * gammaNat p b) := by
    rw [gammaNat_succ, if_neg hnd]
    ring
  have h1 := h s hs b hb
  have h2 := h₁ s hs (b+1) hb1
  have h1' : (p : ℤ_[p])^s ∣ gammaNat p b - g := by
    have e2 : gammaNat p b - g = -(g - gammaNat p b) := by ring
    rw [e2]; exact dvd_neg.mpr h1
  have hb' : (p : ℤ_[p])^s ∣ x - (b : ℤ_[p]) := by
    have e3 : x - (b : ℤ_[p]) = -((b : ℤ_[p]) - x) := by ring
    rw [e3]; exact dvd_neg.mpr hb
  have key : (p : ℤ_[p])^s ∣ g₁ - -(x * g) := by
    have e : g₁ - -(x * g)
        = (g₁ - gammaNat p (b+1))
          + (-((b : ℤ_[p]) * (gammaNat p b - g)) + (x - (b : ℤ_[p])) * g) := by
      rw [hrec]; ring
    rw [e]
    exact dvd_add h2 (dvd_add (dvd_neg.mpr (h1'.mul_left _)) (hb'.mul_right g))
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : n ≤ s)) key

/-- The Morita recurrence at a non-unit argument: `Γ_p(x+1) = -Γ_p(x)`. -/
lemma gammaP_succ_of_dvd {x g g₁ : ℤ_[p]} (h : IsGammaP x g)
    (h₁ : IsGammaP (x+1) g₁) (hx : (p : ℤ_[p]) ∣ x) : g₁ = -g := by
  refine eq_of_forall_dvd_sub fun n => ?_
  set s := n + 1 with hs'
  have hs : 0 < s := by omega
  obtain ⟨b, hb⟩ := exists_natCast_approx x s
  have hb1 : (p : ℤ_[p])^s ∣ ((b+1 : ℕ) : ℤ_[p]) - (x+1) := by
    have e : ((b+1 : ℕ) : ℤ_[p]) - (x+1) = (b : ℤ_[p]) - x := by push_cast; ring
    rw [e]; exact hb
  have hd : p ∣ b := by
    have hpb : (p : ℤ_[p]) ∣ (b : ℤ_[p]) := by
      have hps : (p : ℤ_[p]) ∣ (b : ℤ_[p]) - x :=
        dvd_trans (dvd_pow_self _ (by omega : s ≠ 0)) hb
      have e : (b : ℤ_[p]) = ((b : ℤ_[p]) - x) + x := by ring
      rw [e]; exact dvd_add hps hx
    have hc := (natCast_dvd_iff (p := p) (n := 1) (k := b)).mp (by rwa [pow_one])
    rwa [pow_one] at hc
  have hrec : gammaNat p (b+1) = -gammaNat p b := by
    rw [gammaNat_succ, if_pos hd]
    ring
  have h1 := h s hs b hb
  have h2 := h₁ s hs (b+1) hb1
  have h1' : (p : ℤ_[p])^s ∣ gammaNat p b - g := by
    have e2 : gammaNat p b - g = -(g - gammaNat p b) := by ring
    rw [e2]; exact dvd_neg.mpr h1
  have key : (p : ℤ_[p])^s ∣ g₁ - -g := by
    have e : g₁ - -g = (g₁ - gammaNat p (b+1)) + -(gammaNat p b - g) := by
      rw [hrec]; ring
    rw [e]
    exact dvd_add h2 (dvd_neg.mpr h1')
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : n ≤ s)) key

/-- The factor of the Morita recurrence at a `p`-adic point: the point itself at
a unit, and `1` at a non-unit. -/
noncomputable def gammaFactor (y : ℤ_[p]) : ℤ_[p] := if ‖y‖ = 1 then y else 1

/-- **The shift identity for `Γ_p` along the nonnegative integers:**
`Γ_p(x+t) = (-1)^t ∏_{j<t} (x+j)* · Γ_p(x)`, where the starred factor is omitted
at the non-units.  Iterating the two forms of the Morita recurrence; this is the
engine of both Lemma 2's product `H_(a+b)/H_a` and Lemma 3's quotient
`A_b/A_a`. -/
lemma gammaP_add_nat {x : ℤ_[p]} {g : ℕ → ℤ_[p]}
    (hg : ∀ j : ℕ, IsGammaP (x + (j : ℤ_[p])) (g j)) (t : ℕ) :
    g t = (-1)^t * (∏ j ∈ Finset.range t, gammaFactor (x + (j : ℤ_[p]))) * g 0 := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : IsGammaP ((x + (t : ℤ_[p])) + 1) (g (t+1)) := by
      have h := hg (t+1)
      rwa [show x + ((t+1 : ℕ) : ℤ_[p]) = (x + (t : ℤ_[p])) + 1 by push_cast; ring] at h
    have hrec : g (t+1) = -(gammaFactor (x + (t : ℤ_[p])) * g t) := by
      by_cases hu : ‖x + (t : ℤ_[p])‖ = 1
      · rw [gammaFactor, if_pos hu]
        exact gammaP_succ_of_unit (hg t) hstep hu
      · rw [gammaFactor, if_neg hu, one_mul]
        exact gammaP_succ_of_dvd (hg t) hstep ((norm_eq_one_iff_not_dvd _).not_left.mp hu)
    rw [hrec, ih, Finset.prod_range_succ, pow_succ]
    ring

/-- At a natural number the Morita factor is the `p`-free factor `padFactor`
used in the two halves of `A_n`. -/
lemma gammaFactor_natCast (n : ℕ) : gammaFactor ((n : ℤ_[p])) = padFactor p n := by
  classical
  unfold gammaFactor padFactor
  by_cases h : p ∣ n
  · have hnd : ¬ ‖((n : ℕ) : ℤ_[p])‖ = 1 := by
      rw [norm_eq_one_iff_not_dvd]
      push_neg
      have hc := (natCast_dvd_iff (p := p) (n := 1) (k := n)).mpr (by rwa [pow_one])
      rwa [pow_one] at hc
    rw [if_neg hnd, if_neg (not_not_intro h)]
  · rw [if_pos (norm_natCast_eq_one h), if_pos h]

/-- **`gammaQuarter` is the reduction of `Γ_p(1/4)`.**  This identifies the
finite product in the statement of `main_theorem` with Morita's `Γ_p` at the
`p`-adic quarter, which is what Lemma 3's interpolation factor
`G(0) = -Γ_p(1/4)^4` refers to. -/
lemma toZModPow_of_isGammaP_quarter (hp3 : 3 < p) {g : ℤ_[p]}
    (h : IsGammaP (quarter p) g) {s : ℕ} (hs : 0 < s) :
    PadicInt.toZModPow s g = gammaQuarter p (p^s) := by
  haveI : NeZero (p^s) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h4 : (4 : ZMod (p^s)) * PadicInt.toZModPow s (quarter p) = 1 := by
    have h := congrArg (PadicInt.toZModPow s) (four_mul_quarter (p := p) hp3)
    rwa [map_mul, map_ofNat, map_one] at h
  have hinv : PadicInt.toZModPow s (quarter p) = (4 : ZMod (p^s))⁻¹ :=
    (ZMod.inv_eq_of_mul_eq_one _ 4 _ h4).symm
  rw [toZModPow_of_isGammaP h hs, gammaQuarter_eq_morita, hinv]

/-- **The canonical lift of `gammaQuarter`.**  Unlike `exists_gamma_lift`, which
only produces *some* preimage of the finite product, this `g` is `Γ_p(1/4)`
itself: it is a unit, it reduces to `gammaQuarter` modulo **every** `p^s`, and it
is the value that Lemma 3's interpolation factor is built from. -/
lemma exists_gammaQuarter_lift (hp3 : 3 < p) :
    ∃ g : ℤ_[p], IsGammaP (quarter p) g ∧ ‖g‖ = 1 ∧
      ∀ s : ℕ, 0 < s → PadicInt.toZModPow s g = gammaQuarter p (p^s) := by
  have hodd : p ≠ 2 := by omega
  obtain ⟨g, hg⟩ := exists_isGammaP (p := p) hodd (quarter p)
  exact ⟨g, hg, norm_eq_one_of_isGammaP hg,
    fun s hs => toZModPow_of_isGammaP_quarter hp3 hg hs⟩

/-- The paired Morita factors at `t+j` and `j-t`, for a shift `t` divisible by
`p`: at a multiple of `p` both are trivial, and otherwise their product is
`j^2 - t^2`.  This is the factor `(1 - t^2/j^2)` of Lemma 2, cleared of
denominators. -/
lemma gammaFactor_mul_pair {x : ℤ_[p]} {j : ℕ} (hpt' : (p : ℤ_[p]) ∣ x) :
    gammaFactor (x + (j : ℤ_[p])) * gammaFactor ((j : ℤ_[p]) - x)
      = if p ∣ j then 1 else ((j : ℤ_[p])^2 - x^2) := by
  classical
  have hj : (p : ℤ_[p]) ∣ (j : ℤ_[p]) ↔ p ∣ j := by
    have hc := natCast_dvd_iff (p := p) (n := 1) (k := j)
    simpa using hc
  have hsum : ((p : ℤ_[p]) ∣ x + (j : ℤ_[p])) ↔ p ∣ j := by
    rw [← hj]
    constructor
    · intro hd
      have e : (j : ℤ_[p]) = (x + (j : ℤ_[p])) - x := by ring
      rw [e]; exact dvd_sub hd hpt'
    · intro hd; exact dvd_add hpt' hd
  have hdif : ((p : ℤ_[p]) ∣ (j : ℤ_[p]) - x) ↔ p ∣ j := by
    rw [← hj]
    constructor
    · intro hd
      have e : (j : ℤ_[p]) = ((j : ℤ_[p]) - x) + x := by ring
      rw [e]; exact dvd_add hd hpt'
    · intro hd; exact dvd_sub hd hpt'
  unfold gammaFactor
  by_cases h : p ∣ j
  · rw [if_neg (by rw [norm_eq_one_iff_not_dvd]; push_neg; exact hsum.mpr h),
      if_neg (by rw [norm_eq_one_iff_not_dvd]; push_neg; exact hdif.mpr h),
      if_pos h, one_mul]
  · rw [if_pos (by rw [norm_eq_one_iff_not_dvd]; exact fun hd => h (hsum.mp hd)),
      if_pos (by rw [norm_eq_one_iff_not_dvd]; exact fun hd => h (hdif.mp hd)),
      if_neg h]
    ring

/-- **Lemma 2's symmetric product, at nonnegative integer centres.**  For a
shift `x` divisible by `p`,
`Γ_p(a+x)·Γ_p(a-x) = Γ_p(x)·Γ_p(-x) · ∏_{0<j<a, p∤j} (j^2 - x^2)`.
Dividing by `Γ_p(a)^2 = ∏ j^2` this is the evaluation
`H_a(x^2) = Γ_p(a+x)Γ_p(a-x)/Γ_p(a)^2` asserted in Lemma 2, in a
denominator-free form and relative to the centre `0`.  (The normalisation
`Γ_p(x)Γ_p(-x) = 1`, that is `H_0 = 1`, is `gammaP_mul_neg_padic`.) -/
lemma gammaP_pair_prod {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x) {Gpl Gmi : ℕ → ℤ_[p]}
    (hpl : ∀ a : ℕ, IsGammaP (x + (a : ℤ_[p])) (Gpl a))
    (hmi : ∀ a : ℕ, IsGammaP (-x + (a : ℤ_[p])) (Gmi a)) (a : ℕ) :
    Gpl a * Gmi a = (Gpl 0 * Gmi 0) *
      ∏ j ∈ Finset.range a, (if p ∣ j then 1 else ((j : ℤ_[p])^2 - x^2)) := by
  classical
  have epl := gammaP_add_nat hpl a
  have emi := gammaP_add_nat hmi a
  have hpair : ∀ j ∈ Finset.range a,
      gammaFactor (x + (j : ℤ_[p])) * gammaFactor (-x + (j : ℤ_[p]))
        = if p ∣ j then 1 else ((j : ℤ_[p])^2 - x^2) := by
    intro j _
    rw [show -x + (j : ℤ_[p]) = (j : ℤ_[p]) - x by ring]
    exact gammaFactor_mul_pair hx
  have hsign : ((-1 : ℤ_[p])^a) * ((-1 : ℤ_[p])^a) = 1 := by
    rw [← mul_pow]
    norm_num
  calc Gpl a * Gmi a
      = (((-1 : ℤ_[p])^a) * ((-1 : ℤ_[p])^a)) *
          ((∏ j ∈ Finset.range a, gammaFactor (x + (j : ℤ_[p]))) *
            (∏ j ∈ Finset.range a, gammaFactor (-x + (j : ℤ_[p])))) *
          (Gpl 0 * Gmi 0) := by rw [epl, emi]; ring
    _ = ((∏ j ∈ Finset.range a, gammaFactor (x + (j : ℤ_[p]))) *
            (∏ j ∈ Finset.range a, gammaFactor (-x + (j : ℤ_[p])))) *
          (Gpl 0 * Gmi 0) := by rw [hsign, one_mul]
    _ = (∏ j ∈ Finset.range a,
            (if p ∣ j then 1 else ((j : ℤ_[p])^2 - x^2))) * (Gpl 0 * Gmi 0) := by
          rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hpair]
    _ = (Gpl 0 * Gmi 0) *
          ∏ j ∈ Finset.range a,
            (if p ∣ j then 1 else ((j : ℤ_[p])^2 - x^2)) := by ring

/-- **The reflected Morita product.**  For `0 < t < p^s` with `p ∣ t`, the
finite model satisfies `Γ_p(t)·Γ_p(p^s - t) = 1`: the top `t` factors of the
block are the reflections of the bottom `t`, so the two products multiply to the
full block product `-1`, and the sign `(-1)^(t - t/p)` is trivial because
`t - t/p = (t/p)(p-1)` is even. -/
lemma morita_mul_reflect {s t : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hs : 0 < s)
    (hpt : p ∣ t) (ht : 0 < t) (hts : t < p^s) [NeZero (p^s)] :
    morita p (p^s) t * morita p (p^s) (p^s - t) = 1 := by
  classical
  have hodd : p ≠ 2 := by omega
  have hqodd : Odd (p^s) := (hp.odd_of_ne_two hodd).pow
  -- the top `t` factors are the reflections of the bottom `t`
  have hrefl : ∏ j ∈ Finset.Ico (p^s - t) (p^s), blockFactor p (p^s) j
      = (-1 : ZMod (p^s))^(unitCard p (Finset.Ico 1 (t+1))) *
        ∏ j ∈ Finset.Ico 1 (t+1), blockFactor p (p^s) j := by
    have hre := Finset.prod_Ico_reflect (fun j => blockFactor p (p^s) j) 1
      (show t+1 ≤ (p^s)+1 by omega)
    rw [show (p^s)+1-(t+1) = p^s - t from by omega,
      show (p^s)+1-1 = p^s from by omega] at hre
    rw [← hre, ← prod_neg_blockFactor]
    have hstep : ∀ i ∈ Finset.Ico 1 (t+1),
        blockFactor p (p^s) (p^s - i) = if ¬ p ∣ i then -(i : ZMod (p^s)) else 1 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact blockFactor_reflect (dvd_pow_self p hs.ne') (by omega)
    rw [Finset.prod_congr rfl hstep]
  -- the sign is trivial
  have hueven : Even (unitCard p (Finset.Ico 1 (t+1))) := by
    obtain ⟨v, hv⟩ := hpt
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hodd)
    obtain ⟨w, hw⟩ : ∃ w, p = 2*w+1 := ⟨p/2, by omega⟩
    have hdiv : t / p = v := by rw [hv, Nat.mul_div_cancel_left v (by omega : 0 < p)]
    refine ⟨v*w, ?_⟩
    rw [unitCard_Ico_one, hdiv]
    have key : t = (v*w + v*w) + v := by rw [hv, hw]; ring
    rw [key, Nat.add_sub_cancel]
  -- the bottom `t` factors are those of `Γ_p(t)`, since `p ∣ t`
  have hQtop : ∏ j ∈ Finset.Ico 1 (t+1), blockFactor p (p^s) j
      = ∏ j ∈ Finset.Ico 1 t, blockFactor p (p^s) j := by
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ t), blockFactor_of_dvd hpt, mul_one]
  -- splitting the block at `p^s - t`
  have hsplit := Finset.prod_Ico_consecutive (fun j => blockFactor p (p^s) j)
    (show 1 ≤ p^s - t by omega) (show p^s - t ≤ p^s by omega)
  rw [prod_blockFactor_full hp hodd hs] at hsplit
  rw [hrefl, hueven.neg_one_pow, one_mul, hQtop] at hsplit
  have hsign : (-1 : ZMod (p^s))^t * (-1 : ZMod (p^s))^(p^s - t) = -1 := by
    rw [← pow_add, show t + (p^s - t) = p^s from by omega]
    exact hqodd.neg_one_pow
  rw [morita, morita, ← prod_blockFactor_eq_filter, ← prod_blockFactor_eq_filter]
  calc (-1 : ZMod (p^s))^t * (∏ j ∈ Finset.Ico 1 t, blockFactor p (p^s) j) *
        ((-1 : ZMod (p^s))^(p^s - t) *
          ∏ j ∈ Finset.Ico 1 (p^s - t), blockFactor p (p^s) j)
      = ((-1 : ZMod (p^s))^t * (-1 : ZMod (p^s))^(p^s - t)) *
          ((∏ j ∈ Finset.Ico 1 (p^s - t), blockFactor p (p^s) j) *
            ∏ j ∈ Finset.Ico 1 t, blockFactor p (p^s) j) := by ring
    _ = (-1 : ZMod (p^s)) * (-1 : ZMod (p^s)) := by rw [hsign, hsplit]
    _ = 1 := by ring

/-- **`Γ_p(t)·Γ_p(-t) = 1` for `p ∣ t`**, the normalisation `H_0 = 1` of
Lemma 2 at the level of Morita's function.  Together with `gammaP_pair_prod`
this is the full evaluation `H_a(t^2) = Γ_p(a+t)Γ_p(a-t)/Γ_p(a)^2`. -/
theorem gammaP_mul_neg {t : ℕ} (hp3 : 3 < p) (hpt : p ∣ t) {g g' : ℤ_[p]}
    (h : IsGammaP ((t : ℤ_[p])) g) (h' : IsGammaP (-(t : ℤ_[p])) g') : g * g' = 1 := by
  have hp : p.Prime := Fact.out
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · -- `t = 0`: both values are `Γ_p(0) = 1`
    have h0 : IsGammaP (0 : ℤ_[p]) 1 := isGammaP_zero (by omega)
    have e1 : g = 1 := isGammaP_unique (by simpa using h) h0
    have e2 : g' = 1 := isGammaP_unique (by simpa using h') h0
    rw [e1, e2, one_mul]
  refine eq_of_forall_dvd_sub fun n => ?_
  set s := n + t + 1 with hs'
  have hs : 0 < s := by omega
  haveI : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hts : t < p^s := by
    have h1 : t < p^t := Nat.lt_pow_self (by omega)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
  -- `g` is approximated by `Γ_p(t)` itself, `g'` by `Γ_p(p^s - t)`
  have h1 : (p : ℤ_[p])^s ∣ g - gammaNat p t := h s hs t (by simp)
  have h2 : (p : ℤ_[p])^s ∣ g' - gammaNat p (p^s - t) := by
    refine h' s hs (p^s - t) ?_
    have e : (((p^s - t : ℕ)) : ℤ_[p]) - -(t : ℤ_[p]) = ((p : ℤ_[p]))^s := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow]
      ring
    rw [e]
  have hprod : (p : ℤ_[p])^s ∣ gammaNat p t * gammaNat p (p^s - t) - 1 := by
    refine (dvd_iff_toZModPow_eq_zero s _).mpr ?_
    rw [map_sub, map_mul, map_one, toZModPow_gammaNat, toZModPow_gammaNat,
      morita_mul_reflect hp hp3 hs hpt ht hts, sub_self]
  have key : (p : ℤ_[p])^s ∣ g * g' - 1 := by
    have e : g * g' - 1
        = g * (g' - gammaNat p (p^s - t))
          + gammaNat p (p^s - t) * (g - gammaNat p t)
          + (gammaNat p t * gammaNat p (p^s - t) - 1) := by ring
    rw [e]
    exact dvd_add (dvd_add (h2.mul_left g) (h1.mul_left _)) hprod
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : n ≤ s)) key

/-- **`Γ_p(x)·Γ_p(-x) = 1` for any `p`-adic `x` divisible by `p`**: approximate
`x` by the multiples of `p` among the natural numbers and use `gammaP_mul_neg`.
This is `H_0 = 1` of Lemma 2 at a `p`-adic shift. -/
theorem gammaP_mul_neg_padic (hp3 : 3 < p) {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x)
    {g g' : ℤ_[p]} (h : IsGammaP x g) (h' : IsGammaP (-x) g') : g * g' = 1 := by
  classical
  have hodd : p ≠ 2 := by omega
  obtain ⟨y, hy⟩ := hx
  refine eq_of_forall_dvd_sub fun n => ?_
  set s := n + 1 with hs'
  have hs : 0 < s := by omega
  obtain ⟨d, hd⟩ := exists_natCast_approx y s
  -- the natural number `c = p*d` is divisible by `p` and close to `x`
  set c := p*d with hcdef
  have hc : (p : ℤ_[p])^s ∣ ((c : ℕ) : ℤ_[p]) - x := by
    have e : ((c : ℕ) : ℤ_[p]) - x = (p : ℤ_[p]) * ((d : ℤ_[p]) - y) := by
      rw [hcdef, hy]
      push_cast
      ring
    rw [e]
    exact Dvd.dvd.mul_left hd _
  have hcneg : (p : ℤ_[p])^s ∣ -x - -(((c : ℕ) : ℤ_[p])) := by
    have e : -x - -(((c : ℕ) : ℤ_[p])) = ((c : ℕ) : ℤ_[p]) - x := by ring
    rw [e]
    exact hc
  obtain ⟨G2, hG2⟩ := exists_isGammaP (p := p) hodd (-(((c : ℕ) : ℤ_[p])))
  have hone : gammaNat p c * G2 = 1 :=
    gammaP_mul_neg hp3 (Dvd.intro d rfl) (isGammaP_natCast hodd c) hG2
  have h1 : (p : ℤ_[p])^s ∣ g - gammaNat p c :=
    dvd_gammaP_sub h (isGammaP_natCast hodd c) hs (by
      rw [show x - ((c : ℕ) : ℤ_[p]) = -(((c : ℕ) : ℤ_[p]) - x) by ring]
      exact dvd_neg.mpr hc)
  have h2 : (p : ℤ_[p])^s ∣ g' - G2 := dvd_gammaP_sub h' hG2 hs hcneg
  have key : (p : ℤ_[p])^s ∣ g * g' - 1 := by
    have e : g * g' - 1 = (g * g' - gammaNat p c * G2) := by rw [hone]
    rw [e]
    exact dvd_mul_sub_mul h1 h2
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : n ≤ s)) key

/-- **Lemma 2's evaluation, at nonnegative integer centres.**  For `p ∣ x`,
`Γ_p(a+x)·Γ_p(a-x) = ∏_{0<j<a, p∤j} (j^2 - x^2)`, which after dividing by
`Γ_p(a)^2 = ∏_{0<j<a, p∤j} j^2` is exactly
`H_a(x^2) = Γ_p(a+x)Γ_p(a-x)/Γ_p(a)^2`.  No analytic input is used: the
normalisation comes from the reflected block product. -/
theorem gammaP_pair_eval (hp3 : 3 < p) {x : ℤ_[p]} (hx : (p : ℤ_[p]) ∣ x)
    {Gpl Gmi : ℕ → ℤ_[p]}
    (hpl : ∀ a : ℕ, IsGammaP (x + (a : ℤ_[p])) (Gpl a))
    (hmi : ∀ a : ℕ, IsGammaP (-x + (a : ℤ_[p])) (Gmi a)) (a : ℕ) :
    Gpl a * Gmi a
      = ∏ j ∈ Finset.range a, (if p ∣ j then 1 else ((j : ℤ_[p])^2 - x^2)) := by
  have h0 : Gpl 0 * Gmi 0 = 1 := by
    refine gammaP_mul_neg_padic hp3 hx ?_ ?_
    · simpa using hpl 0
    · simpa using hmi 0
  rw [gammaP_pair_prod hx hpl hmi a, h0, one_mul]

/-- **Reflection at the midpoint of a block.**  For `p ≡ 1 mod 4` and
`p^s = 2n+1`, the product of the integers in `[1, n]` prime to `p` squares to
`-1` modulo `p^s`: pairing `i` with `p^s - i` turns the square into the full
block product, which is `-1` by Wilson, and the sign `(-1)^c` is trivial because
`2c = φ(p^s)` is divisible by `4`. -/
lemma prod_blockFactor_mid_sq {s n : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hmod : p % 4 = 1) (hs : 0 < s) (hn : p^s = 2*n+1) [NeZero (p^s)] :
    (∏ i ∈ Finset.Ico 1 (n+1), blockFactor p (p^s) i)^2 = -1 := by
  classical
  have hodd : p ≠ 2 := by omega
  set c := unitCard p (Finset.Ico 1 (n+1)) with hc
  set P := ∏ i ∈ Finset.Ico 1 (n+1), blockFactor p (p^s) i with hP
  have h2 : (-1 : ZMod (p^s))^c * P^2 = -1 := by
    have hsplit := Finset.prod_Ico_consecutive (fun j => blockFactor p (p^s) j)
      (show 1 ≤ n+1 by omega) (show n+1 ≤ p^s by omega)
    rw [prod_blockFactor_upper (dvd_pow_self p hs.ne') hn,
      prod_blockFactor_full hp hodd hs] at hsplit
    rw [hP, hc]
    linear_combination hsplit
  obtain ⟨m, hm⟩ : ∃ m, p^(s-1) = 2*m+1 := by
    have hodd' : p^(s-1) % 2 = 1 :=
      Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr (by omega)))
    exact ⟨p^(s-1)/2, by omega⟩
  have hpow : p^s = p^(s-1) * p := by
    conv_lhs => rw [show s = (s-1) + 1 from by omega]
    rw [pow_succ]
  obtain ⟨k, hk⟩ : ∃ k, p = 2*k+1 := ⟨p/2, by omega⟩
  have hnm : n = p*m + k := by
    have ha : 2*n+1 = p^(s-1) * p := by rw [← hpow, hn]
    have hb : p^(s-1) * p = (2*m+1) * p := by rw [hm]
    have hcc : (2*m+1) * p = 2*(p*m) + p := by ring
    omega
  have hdiv : n / p = m := by
    rw [hnm, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt (by omega : k < p),
      Nat.add_zero]
  have hcval : c = n - m := by rw [hc, unitCard_Ico_one, hdiv]
  have hmn : m ≤ n := by
    have : m ≤ p*m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hc2 : 2*c + p^(s-1) = p^s := by omega
  have hphi : Nat.totient (p^s) + p^(s-1) = p^s := by
    rw [Nat.totient_prime_pow hp hs]
    have hstep : p^(s-1) * (p-1) + p^(s-1) = p^(s-1) * p := by
      calc p^(s-1) * (p-1) + p^(s-1) = p^(s-1) * ((p-1) + 1) := by ring
        _ = p^(s-1) * p := by rw [show (p-1) + 1 = p from by omega]
    rw [hstep, ← hpow]
  have h2c : 2*c = p^(s-1) * (p-1) := by
    rw [show 2*c = Nat.totient (p^s) from by omega, Nat.totient_prime_pow hp hs]
  have hcEven : Even c := by
    obtain ⟨j, hj⟩ : 4 ∣ (p-1) := by omega
    have hdouble : 2*c = 2*((p^(s-1) * j) + (p^(s-1) * j)) := by
      rw [h2c, hj]; ring
    exact ⟨p^(s-1) * j, by omega⟩
  rwa [hcEven.neg_one_pow, one_mul] at h2

/-- The same statement for the finite model: `Γ_p(1/2)^2 = -1` modulo `p^s`,
since `(p^s+1)/2` is the least residue of `1/2`. -/
lemma morita_mid_sq {s n : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hmod : p % 4 = 1)
    (hs : 0 < s) (hn : p^s = 2*n+1) [NeZero (p^s)] :
    (morita p (p^s) (n+1))^2 = -1 := by
  classical
  have hsign : ((-1 : ZMod (p^s))^(n+1))^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [morita, mul_pow, hsign, one_mul, ← prod_blockFactor_eq_filter]
  exact prod_blockFactor_mid_sq hp hp3 hmod hs hn

/-- The reduction of the `p`-adic half is the inverse of `2`. -/
lemma toZModPow_half (hp3 : 3 < p) (s : ℕ) :
    PadicInt.toZModPow s (half p) = (2 : ZMod (p^s))⁻¹ := by
  have h := congrArg (PadicInt.toZModPow s) (two_mul_half (p := p) hp3)
  rw [map_mul, map_ofNat, map_one] at h
  exact (ZMod.inv_eq_of_mul_eq_one _ 2 _ h).symm

/-- The least residue of `1/2` modulo `p^s = 2n+1` is `n+1`. -/
lemma val_toZModPow_half {s n : ℕ} (hp3 : 3 < p) (hs : 0 < s) (hn : p^s = 2*n+1)
    [NeZero (p^s)] : (PadicInt.toZModPow s (half p)).val = n+1 := by
  have hple : p ≤ p^s := Nat.le_self_pow hs.ne' p
  have hlt : n+1 < p^s := by omega
  have hmul : ((n+1 : ℕ) : ZMod (p^s)) * 2 = 1 := by
    have h : ((2*(n+1) : ℕ) : ZMod (p^s)) = ((p^s : ℕ) : ZMod (p^s)) + 1 := by
      rw [show 2*(n+1) = p^s + 1 from by omega]
      push_cast
      ring
    rw [ZMod.natCast_self] at h
    push_cast at h ⊢
    linear_combination h
  have hinv : (2 : ZMod (p^s))⁻¹ = ((n+1 : ℕ) : ZMod (p^s)) :=
    ZMod.inv_eq_of_mul_eq_one _ 2 _ (by rw [mul_comm]; exact hmul)
  rw [toZModPow_half hp3, hinv, ZMod.val_cast_of_lt hlt]

/-- **`Γ_p(1/2)^2 = -1` for `p ≡ 1 mod 4`.**  This is the reflection value used
throughout Lemma 3; here it is derived from the midpoint reflection of a block
and Wilson's theorem, with no reflection formula for `Γ_p` needed. -/
theorem gammaP_half_sq (hp3 : 3 < p) (hmod : p % 4 = 1) {g : ℤ_[p]}
    (h : IsGammaP (half p) g) : g^2 = -1 := by
  have hp : p.Prime := Fact.out
  refine eq_of_forall_dvd_sub fun t => ?_
  set s := t + 1 with hs'
  have hs : 0 < s := by omega
  haveI : NeZero (p^s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨n, hn⟩ : ∃ n, p^s = 2*n+1 := by
    have hodd' : p^s % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr (by omega)))
    exact ⟨p^s/2, by omega⟩
  have hred : PadicInt.toZModPow s g = morita p (p^s) (n+1) := by
    rw [toZModPow_of_isGammaP h hs, val_toZModPow_half hp3 hs hn]
  have hzero : PadicInt.toZModPow s (g^2 - -1) = 0 := by
    rw [map_sub, map_pow, map_neg, map_one, hred, morita_mid_sq hp hp3 hmod hs hn]
    ring
  have hdvd : (p : ℤ_[p])^s ∣ g^2 - -1 :=
    (dvd_iff_toZModPow_eq_zero s _).mpr hzero
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : t ≤ s)) hdvd

/-- **The descent with Morita's `Γ_p(1/4)` as the constant.**  Same as
`main_of_lemma4`, except that the gamma constant is no longer an arbitrary lift
of the finite product `gammaQuarter`: it is the `p`-adic value `Γ_p(1/4)`,
characterised by `IsGammaP`, which is the constant that Lemma 3's interpolation
factor `G(z) = -Γ_p(1/4)^4 H_(1/4)(p^2z/16)^2` is built from. -/
lemma main_of_lemma4_gamma {r n m : ℕ} (hr : 0 < r) (hp3 : 3 < p) (hmod : p % 4 = 1)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1) (g : ℤ_[p])
    (hgamma : IsGammaP (quarter p) g)
    (Gc c : ℕ → ℤ_[p]) (s : ℤ_[p])
    (hGgood : IsGood Gc) (hu : IsUnit (Gc 0))
    (hs : Gc 0 * s
      = Apad p n^3 * evalG Gc ((p : ℤ_[p])^(2*(r-1))) - Apad p m^3 * Gc 0)
    (herr : (p : ℤ_[p])^(r+2) ∣ c 1 - s * Gc 1)
    (hgood : IsGood c)
    (hroot : evalG c ((p : ℤ_[p])^(2*(r-1))) = 0)
    (hc0 : ∀ u : ℤ_[p], 64*u = 1 →
      c 0 = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q :=
  main_of_lemma4 hr hp3 hmod hn hm g Gc c s
    (toZModPow_of_isGammaP_quarter hp3 hgamma (by omega)) hGgood hu hs herr hgood
    hroot hc0

end PadicGamma

section GammaSeries
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

/-- A good series has only finitely many terms beyond a bound, so its evaluation
is the corresponding finite sum. -/
lemma evalG_eq_of_support_lt {f : ℕ → ℤ_[p]} (hf : IsGood f) (n : ℕ)
    (hsupp : ∀ d, n ≤ d → f d = 0) (z : ℤ_[p]) :
    evalG f z = ∑ d ∈ Finset.range n, f d * z^d := by
  have hsum := hasSum_evalG hf z
  rw [← hasSum_nat_add_iff' n] at hsum
  have hzero : HasSum (fun i : ℕ => f (i+n) * z^(i+n)) 0 := by
    refine hasSum_zero.congr_fun fun i => ?_
    rw [hsupp (i+n) (by omega), zero_mul]
  have h := hsum.unique hzero
  exact sub_eq_zero.mp h

/-- The evaluation of a power series with good coefficients at an integral
point. -/
noncomputable def evalP (f : PowerSeries ℤ_[p]) (z : ℤ_[p]) : ℤ_[p] :=
  evalG (fun d => coeff d f) z

/-- Evaluation is multiplicative (Lemma 4a for nonnegative degrees). -/
lemma evalP_mul {f g : PowerSeries ℤ_[p]} (hf : IsGoodP f) (hg : IsGoodP g)
    (z : ℤ_[p]) : evalP (f * g) z = evalP f z * evalP g z := by
  unfold evalP
  rw [show (fun d => coeff d (f*g))
      = conv (fun d => coeff d f) (fun d => coeff d g) from
        funext fun n => coeff_mul_eq_conv f g n,
    evalG_conv (isGood_of_isGoodP hf) (isGood_of_isGoodP hg)]

@[simp] lemma evalP_one (z : ℤ_[p]) : evalP (1 : PowerSeries ℤ_[p]) z = 1 := by
  unfold evalP
  rw [evalG_eq_of_support_lt (isGood_of_isGoodP (isGoodP_one (p := p))) 1
    (fun d hd => by rw [coeff_one, if_neg (by omega)]) z]
  simp

/-- Evaluation of the linear factor `1 - p^2 c z`. -/
lemma evalP_linFactor (c z : ℤ_[p]) :
    evalP (linFactor c) z = 1 - (p : ℤ_[p])^2 * c * z := by
  unfold evalP
  rw [evalG_eq_of_support_lt (isGood_of_isGoodP (isGoodP_linFactor c)) 2
    (fun d hd => coeff_linFactor_of_two_le c hd) z,
    Finset.sum_range_succ, Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_linFactor, coeff_one_linFactor]
  ring

/-- Evaluation of a finite product of good series. -/
lemma evalP_prod {ι : Type*} (S : Finset ι) (f : ι → PowerSeries ℤ_[p])
    (hf : ∀ i ∈ S, IsGoodP (f i)) (z : ℤ_[p]) :
    evalP (∏ i ∈ S, f i) z = ∏ i ∈ S, evalP (f i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      have hgood : ∀ i ∈ S, IsGoodP (f i) := fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        evalP_mul (hf a (Finset.mem_insert_self a S))
          (isGoodP_prod S f hgood) z, ih hgood]

/-- The integral form of `Γ_p` as a product of the `p`-free factors. -/
lemma gammaNat_eq_prod_padFactor (a : ℕ) :
    gammaNat p a = (-1)^a * ∏ j ∈ Finset.range a, padFactor p j := by
  classical
  have hset : (Finset.range a).filter (fun j => ¬ p ∣ j)
      = (Finset.Ico 1 a).filter (fun j => ¬ p ∣ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact h2 (dvd_zero p)), h1⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩
      exact ⟨h1, h2⟩
  have hprod : ∏ j ∈ Finset.range a, padFactor p j
      = ∏ j ∈ (Finset.Ico 1 a).filter (fun j => ¬ p ∣ j), (j : ℤ_[p]) := by
    rw [← hset, Finset.prod_filter]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold padFactor
    by_cases h : p ∣ j <;> simp [h]
  rw [gammaNat, hprod]

/-- **The single factor of Lemma 2, cleared of its denominator.**  The factor
`1 - p^2 u^2/j^2` evaluated at `z = u^2`, multiplied by `j^2`, is `j^2 - t^2`
with `t = p u`; at a multiple of `p` both sides are trivial. -/
lemma evalP_factorAt_mul_sq (j : ℕ) (u : ℤ_[p]) :
    evalP (factorAt p j) (u^2) * (padFactor p j)^2
      = if p ∣ j then 1 else ((j : ℤ_[p])^2 - ((p : ℤ_[p])*u)^2) := by
  classical
  unfold factorAt padFactor
  by_cases h : p ∣ j
  · rw [if_pos h, if_neg (not_not_intro h), if_pos h, evalP_one, one_pow, one_mul]
  · have hnorm : ‖(j : ℤ_[p])‖ = 1 := norm_natCast_eq_one h
    have hinv : (j : ℤ_[p]) * ((j : ℤ_[p]).inv) = 1 := PadicInt.mul_inv hnorm
    rw [if_neg h, if_pos h, if_neg h, evalP_linFactor]
    linear_combination (-(p : ℤ_[p])^2 * u^2 * ((j : ℤ_[p]) * (j : ℤ_[p]).inv + 1)) * hinv

/-- **Lemma 2's defining property, at nonnegative integer centres.**
`H_a(u^2) · Γ_p(a)^2 = Γ_p(a+t)·Γ_p(a-t)` for `t = p u`, where
`H_a = ∏_{j<a, p∤j}(1 - p^2 z/j^2)` is the partial product `unitProd`.  This is
the bridge between the two limit constructions of this file: the series `H` of
Lemma 2 and Morita's `Γ_p`. -/
theorem evalP_unitProd_mul_gammaNat_sq {a : ℕ} (hp3 : 3 < p) (u : ℤ_[p])
    {Gpl Gmi : ℕ → ℤ_[p]}
    (hpl : ∀ b : ℕ, IsGammaP ((p : ℤ_[p])*u + (b : ℤ_[p])) (Gpl b))
    (hmi : ∀ b : ℕ, IsGammaP (-((p : ℤ_[p])*u) + (b : ℤ_[p])) (Gmi b)) :
    evalP (unitProd p a) (u^2) * gammaNat p a ^ 2 = Gpl a * Gmi a := by
  classical
  have hx : (p : ℤ_[p]) ∣ (p : ℤ_[p])*u := Dvd.intro u rfl
  have hRHS := gammaP_pair_eval hp3 hx hpl hmi a
  have hsign : ((-1 : ℤ_[p])^a)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  calc evalP (unitProd p a) (u^2) * gammaNat p a ^ 2
      = (∏ j ∈ Finset.range a, evalP (factorAt p j) (u^2)) *
          (((-1 : ℤ_[p])^a)^2 * (∏ j ∈ Finset.range a, padFactor p j)^2) := by
        rw [unitProd, evalP_prod _ _ (fun j _ => isGoodP_factorAt j),
          gammaNat_eq_prod_padFactor, mul_pow]
    _ = (∏ j ∈ Finset.range a, evalP (factorAt p j) (u^2)) *
          (∏ j ∈ Finset.range a, (padFactor p j)^2) := by
        rw [hsign, one_mul, ← Finset.prod_pow]
    _ = ∏ j ∈ Finset.range a,
          (evalP (factorAt p j) (u^2) * (padFactor p j)^2) := by
        rw [Finset.prod_mul_distrib]
    _ = ∏ j ∈ Finset.range a,
          (if p ∣ j then 1 else ((j : ℤ_[p])^2 - ((p : ℤ_[p])*u)^2)) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        exact evalP_factorAt_mul_sq j u
    _ = Gpl a * Gmi a := hRHS.symm

/-- Coefficientwise congruence passes to evaluations. -/
lemma dvd_evalP_sub {k : ℕ} {f g : PowerSeries ℤ_[p]} (hf : IsGoodP f)
    (hg : IsGoodP g) (h : ∀ d, (p : ℤ_[p])^k ∣ coeff d f - coeff d g) (z : ℤ_[p]) :
    (p : ℤ_[p])^k ∣ evalP f z - evalP g z := by
  have hsum := (hasSum_evalG (isGood_of_isGoodP hf) z).sub
    (hasSum_evalG (isGood_of_isGoodP hg) z)
  have hsum' : HasSum (fun d : ℕ => (coeff d f - coeff d g) * z^d)
      (evalP f z - evalP g z) := by
    refine hsum.congr_fun fun d => ?_
    ring
  exact dvd_hasSum hsum' fun d => (h d).mul_right _

/-- **Lemma 2's defining property at a `p`-adic centre.**
`H_a(u^2) · Γ_p(a)^2 = Γ_p(a+t)·Γ_p(a-t)` for `t = p u`, with `H_a` the limit
series of Lemma 2 and `Γ_p` Morita's function, both at arbitrary `p`-adic centre
`a` and `p`-adic `u`.  Both sides are compared with the integer centre
`b ≡ a mod p^s`, where the identity is `evalP_unitProd_mul_gammaNat_sq`.  This is
the statement of Lemma 2 that Lemma 3 applies at the centres `1/4`, `1/2`. -/
theorem evalP_limitProd_mul_gamma_sq (hp3 : 3 < p) (u : ℤ_[p]) {a : ℤ_[p]}
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd a H)
    {ga gpl gmi : ℤ_[p]} (hga : IsGammaP a ga)
    (hgpl : IsGammaP (a + (p : ℤ_[p])*u) gpl)
    (hgmi : IsGammaP (a - (p : ℤ_[p])*u) gmi) :
    evalP H (u^2) * ga^2 = gpl * gmi := by
  classical
  have hodd : p ≠ 2 := by omega
  -- the two shifted families of gamma values at integer centres
  choose Gpl hGpl using fun c : ℕ =>
    exists_isGammaP (p := p) hodd ((p : ℤ_[p])*u + (c : ℤ_[p]))
  choose Gmi hGmi using fun c : ℕ =>
    exists_isGammaP (p := p) hodd (-((p : ℤ_[p])*u) + (c : ℤ_[p]))
  refine eq_of_forall_dvd_sub fun n => ?_
  set s := n + 1 with hs'
  have hs : 0 < s := by omega
  obtain ⟨b, hb⟩ := exists_natCast_approx a s
  have hba : (p : ℤ_[p])^s ∣ a - (b : ℤ_[p]) := by
    have e : a - (b : ℤ_[p]) = -((b : ℤ_[p]) - a) := by ring
    rw [e]
    exact dvd_neg.mpr hb
  -- the identity at the integer centre `b`
  have hkey := evalP_unitProd_mul_gammaNat_sq (p := p) (a := b) hp3 u hGpl hGmi
  -- the four approximations
  have hXd : (p : ℤ_[p])^s ∣ evalP H (u^2) - evalP (unitProd p b) (u^2) :=
    dvd_evalP_sub hHgood (isGoodP_unitProd b)
      (fun d => dvd_trans (pow_dvd_pow _ (by omega : s ≤ s+2)) (hH s hs b hb d)) _
  have hgad : (p : ℤ_[p])^s ∣ ga - gammaNat p b := hga s hs b hb
  have hgpld : (p : ℤ_[p])^s ∣ gpl - Gpl b := by
    refine dvd_gammaP_sub hgpl (hGpl b) hs ?_
    have e : (a + (p : ℤ_[p])*u) - ((p : ℤ_[p])*u + (b : ℤ_[p])) = a - (b : ℤ_[p]) := by ring
    rw [e]
    exact hba
  have hgmid : (p : ℤ_[p])^s ∣ gmi - Gmi b := by
    refine dvd_gammaP_sub hgmi (hGmi b) hs ?_
    have e : (a - (p : ℤ_[p])*u) - (-((p : ℤ_[p])*u) + (b : ℤ_[p])) = a - (b : ℤ_[p]) := by
      ring
    rw [e]
    exact hba
  -- comparing the two sides
  have hL : (p : ℤ_[p])^s ∣ evalP H (u^2) * ga^2
      - evalP (unitProd p b) (u^2) * gammaNat p b^2 := by
    have hsq : (p : ℤ_[p])^s ∣ ga^2 - gammaNat p b^2 := by
      have h := dvd_mul_sub_mul hgad hgad
      rwa [← pow_two, ← pow_two] at h
    exact dvd_mul_sub_mul hXd hsq
  have hR : (p : ℤ_[p])^s ∣ gpl * gmi - Gpl b * Gmi b := dvd_mul_sub_mul hgpld hgmid
  have key : (p : ℤ_[p])^s ∣ evalP H (u^2) * ga^2 - gpl * gmi := by
    have e : evalP H (u^2) * ga^2 - gpl * gmi
        = (evalP H (u^2) * ga^2 - evalP (unitProd p b) (u^2) * gammaNat p b^2)
          - (gpl * gmi - Gpl b * Gmi b) := by
      rw [hkey]
      ring
    rw [e]
    exact dvd_sub hL hR
  exact dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : n ≤ s)) key

end GammaSeries

section NodeRatio
variable {p : ℕ} [Fact p.Prime]

/-- **The numerator split at a general offset.**  Among the odd numbers `2i+1`,
`i < n = pm+j` with `j ≤ k` and `p = 2k+1`, those divisible by `p` are exactly
the `p(2s+1)` with `s < m`.  This generalises `prod_odd_factor_split`, which is
the case `j = k`; the node ratio of Lemma 3 needs the offset `j = (p-1)/4`. -/
lemma prod_odd_factor_split' {k j m n : ℕ} (hp : p = 2*k+1) (hj : j ≤ k)
    (hn : n = p*m+j) :
    ∏ i ∈ Finset.range n, ((2*i+1 : ℕ) : ℤ_[p])
      = oddPartP p n *
        ((p : ℤ_[p])^m * ∏ s ∈ Finset.range m, ((2*s+1 : ℕ) : ℤ_[p])) := by
  classical
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hdiv : ∀ s : ℕ, (p*s+k)/p = s := by
    intro s
    rw [Nat.mul_add_div hppos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h1 : (∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ (2*i+1)),
      ((2*i+1 : ℕ) : ℤ_[p])) = oddPartP p n := by
    rw [oddPartP_eq_range, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold padFactor
    by_cases h : p ∣ (2*i+1) <;> simp [h]
  have hbij : (∏ s ∈ Finset.range m, ((p : ℤ_[p]) * ((2*s+1 : ℕ) : ℤ_[p])))
      = ∏ i ∈ (Finset.range n).filter (fun i => ¬ ¬ p ∣ (2*i+1)),
          ((2*i+1 : ℕ) : ℤ_[p]) := by
    refine Finset.prod_nbij' (fun s => p*s+k) (fun i => i/p) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_range] at hs
      have hle : p*s + p ≤ p*m := by
        have h := Nat.mul_le_mul_left p (show s+1 ≤ m by omega)
        rw [Nat.mul_add, Nat.mul_one] at h
        exact h
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_not.mpr ⟨2*s+1, ?_⟩⟩
      have he : p*(2*s+1) = 2*(p*s) + p := by ring
      omega
    · intro i hi
      obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hmem
      obtain ⟨s, hs⟩ := exists_of_dvd_odd hp (not_not.mp hdvd)
      rw [Finset.mem_range, hs, hdiv]
      by_contra hc
      have hle : p*m ≤ p*s := Nat.mul_le_mul_left p (by omega)
      omega
    · intro s _
      exact hdiv s
    · intro i hi
      obtain ⟨-, hdvd⟩ := Finset.mem_filter.mp hi
      obtain ⟨s, hs⟩ := exists_of_dvd_odd hp (not_not.mp hdvd)
      rw [hs, hdiv]
    · intro s _
      have hnat : 2*(p*s+k)+1 = p*(2*s+1) := by
        have he : p*(2*s+1) = 2*(p*s) + p := by ring
        omega
      rw [hnat]
      push_cast
      ring
  have h2 : (∏ i ∈ (Finset.range n).filter (fun i => ¬ ¬ p ∣ (2*i+1)),
      ((2*i+1 : ℕ) : ℤ_[p]))
      = (p : ℤ_[p])^m * ∏ s ∈ Finset.range m, ((2*s+1 : ℕ) : ℤ_[p]) := by
    rw [← hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hall := Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun i => ¬ p ∣ (2*i+1)) (fun i => ((2*i+1 : ℕ) : ℤ_[p]))
  rw [h1, h2] at hall
  exact hall.symm

/-- The denominator split at a general offset: the even numbers `2i+2`, `i < n`,
divisible by `p` are the `p(2s+2)` with `s < m`. -/
lemma prod_even_factor_split' {k j m n : ℕ} (hp : p = 2*k+1) (hj : j ≤ k)
    (hn : n = p*m+j) :
    ∏ i ∈ Finset.range n, ((2*i+2 : ℕ) : ℤ_[p])
      = evenPartP p n *
        ((p : ℤ_[p])^m * ∏ s ∈ Finset.range m, ((2*s+2 : ℕ) : ℤ_[p])) := by
  classical
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hdiv : ∀ s : ℕ, (p*s+2*k)/p = s := by
    intro s
    rw [Nat.mul_add_div hppos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h1 : (∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ (2*i+2)),
      ((2*i+2 : ℕ) : ℤ_[p])) = evenPartP p n := by
    rw [evenPartP_eq_range, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold padFactor
    by_cases h : p ∣ (2*i+2) <;> simp [h]
  have hbij : (∏ s ∈ Finset.range m, ((p : ℤ_[p]) * ((2*s+2 : ℕ) : ℤ_[p])))
      = ∏ i ∈ (Finset.range n).filter (fun i => ¬ ¬ p ∣ (2*i+2)),
          ((2*i+2 : ℕ) : ℤ_[p]) := by
    refine Finset.prod_nbij' (fun s => p*s+2*k) (fun i => i/p) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_range] at hs
      have hle : p*s + p ≤ p*m := by
        have h := Nat.mul_le_mul_left p (show s+1 ≤ m by omega)
        rw [Nat.mul_add, Nat.mul_one] at h
        exact h
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_not.mpr ⟨2*s+2, ?_⟩⟩
      have he : p*(2*s+2) = 2*(p*s) + 2*p := by ring
      omega
    · intro i hi
      obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hmem
      obtain ⟨s, hs⟩ := exists_of_dvd_even hp (not_not.mp hdvd)
      rw [Finset.mem_range, hs, hdiv]
      by_contra hc
      have hle : p*m ≤ p*s := Nat.mul_le_mul_left p (by omega)
      omega
    · intro s _
      exact hdiv s
    · intro i hi
      obtain ⟨-, hdvd⟩ := Finset.mem_filter.mp hi
      obtain ⟨s, hs⟩ := exists_of_dvd_even hp (not_not.mp hdvd)
      rw [hs, hdiv]
    · intro s _
      have hnat : 2*(p*s+2*k)+2 = p*(2*s+2) := by
        have he : p*(2*s+2) = 2*(p*s) + 2*p := by ring
        omega
      rw [hnat]
      push_cast
      ring
  have h2 : (∏ i ∈ (Finset.range n).filter (fun i => ¬ ¬ p ∣ (2*i+2)),
      ((2*i+2 : ℕ) : ℤ_[p]))
      = (p : ℤ_[p])^m * ∏ s ∈ Finset.range m, ((2*s+2 : ℕ) : ℤ_[p]) := by
    rw [← hbij, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hall := Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun i => ¬ p ∣ (2*i+2)) (fun i => ((2*i+2 : ℕ) : ℤ_[p]))
  rw [h1, h2] at hall
  exact hall.symm

/-- **The factorization of `A_n` at a general offset.**  For `n = pm+j` with
`j ≤ k` and `p = 2k+1`, the multiples of `p` in the two halves of
`A_n = ∏_{i=1}^n (2i-1)/(2i)` contribute exactly `p^m A_m`, so
`A_n · (p-free denominator) = A_m · (p-free numerator)`.  Generalises
`Apad_mul_evenPartP`. -/
lemma Apad_mul_evenPartP' (hp3 : 3 < p) {k j m n : ℕ} (hp : p = 2*k+1) (hj : j ≤ k)
    (hn : n = p*m+j) :
    Apad p n * evenPartP p n = Apad p m * oddPartP p n := by
  have hPO := prod_odd_factor_split' (p := p) hp hj hn
  have hPE := prod_even_factor_split' (p := p) hp hj hn
  have hAn := Apad_mul_even (p := p) hp3 n
  have hAm := Apad_mul_even (p := p) hp3 m
  set c : ℤ_[p] := (p : ℤ_[p])^m * ∏ s ∈ Finset.range m, ((2*s+2 : ℕ) : ℤ_[p]) with hc
  have hcne : c ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.mpr fun s _ => ?_)
    · exact_mod_cast (Fact.out : p.Prime).ne_zero
    · exact_mod_cast (show (2*s+2 : ℕ) ≠ 0 by omega)
  refine mul_right_cancel₀ hcne ?_
  calc Apad p n * evenPartP p n * c
      = Apad p n * (evenPartP p n * c) := by ring
    _ = Apad p n * ∏ i ∈ Finset.range n, ((2*i+2 : ℕ) : ℤ_[p]) := by rw [hPE, hc]
    _ = ∏ i ∈ Finset.range n, ((2*i+1 : ℕ) : ℤ_[p]) := hAn
    _ = oddPartP p n * ((p : ℤ_[p])^m *
          ∏ s ∈ Finset.range m, ((2*s+1 : ℕ) : ℤ_[p])) := hPO
    _ = oddPartP p n * ((p : ℤ_[p])^m *
          (Apad p m * ∏ s ∈ Finset.range m, ((2*s+2 : ℕ) : ℤ_[p]))) := by rw [hAm]
    _ = Apad p m * oddPartP p n * c := by rw [hc]; ring

/-- **The node factorization of Lemma 3.**  At the interpolation node `t ≡ 1 mod
4`, the two half-indices are `α = (t-1)/4` and `β = (pt-1)/4`, and `β = pα +
(p-1)/4`, an offset below `(p-1)/2`.  Hence `A_β/A_α` is the ratio of the two
`p`-free products. -/
lemma Apad_node_mul (hp3 : 3 < p) (hmod : p % 4 = 1) {α β t : ℕ}
    (hα : 4*α+1 = t) (hβ : 4*β+1 = p*t) :
    Apad p β * evenPartP p β = Apad p α * oddPartP p β := by
  obtain ⟨c, hc⟩ : ∃ c, p = 4*c+1 := ⟨p/4, by omega⟩
  have hpt : p*t = 4*(p*α) + p := by rw [← hα]; ring
  refine Apad_mul_evenPartP' hp3 (k := 2*c) (j := c) (m := α) (by omega) (by omega) ?_
  omega

/-- The odd multiples of `p` below `2n`, counted: for `n = pm+j` with `j ≤ k`
and `p = 2k+1` there are exactly `m` of them. -/
lemma card_filter_odd_dvd {k j m n : ℕ} (hp : p = 2*k+1) (hj : j ≤ k)
    (hn : n = p*m+j) :
    ((Finset.range n).filter (fun i => p ∣ (2*i+1))).card = m := by
  classical
  have hppos : 0 < p := (Fact.out : p.Prime).pos
  have hdiv : ∀ s : ℕ, (p*s+k)/p = s := by
    intro s
    rw [Nat.mul_add_div hppos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have h : (Finset.range m).card
      = ((Finset.range n).filter (fun i => p ∣ (2*i+1))).card := by
    refine Finset.card_nbij' (fun s => p*s+k) (fun i => i/p) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.coe_range, Set.mem_Iio] at hs
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      have hle : p*s + p ≤ p*m := by
        have h := Nat.mul_le_mul_left p (show s+1 ≤ m by omega)
        rw [Nat.mul_add, Nat.mul_one] at h
        exact h
      refine ⟨by omega, ⟨2*s+1, ?_⟩⟩
      have he : p*(2*s+1) = 2*(p*s) + p := by ring
      omega
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi
      simp only [Finset.coe_range, Set.mem_Iio]
      obtain ⟨hmem, hdvd⟩ := hi
      obtain ⟨s, hs⟩ := exists_of_dvd_odd hp hdvd
      rw [hs, hdiv]
      by_contra hcon
      have hle : p*m ≤ p*s := Nat.mul_le_mul_left p (by omega)
      omega
    · intro s _
      exact hdiv s
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi
      obtain ⟨-, hdvd⟩ := hi
      obtain ⟨s, hs⟩ := exists_of_dvd_odd hp hdvd
      rw [hs]
      show p * ((p*s+k)/p) + k = p*s+k
      rw [hdiv]
  rw [← h, Finset.card_range]

/-- The multiples of `p` in `[1, n]`, counted, for `n = pm+j` with `j < p`. -/
lemma card_filter_succ_dvd {j m n : ℕ} (hj : j < p) (hn : n = p*m+j) :
    ((Finset.range n).filter (fun i => p ∣ (i+1))).card = m := by
  classical
  rw [Nat.card_multiples, hn, Nat.mul_add_div (Fact.out : p.Prime).pos,
    Nat.div_eq_of_lt hj, Nat.add_zero]

/-- **The two unit counts agree.**  Among `i < n = pm+j` (`j ≤ k`, `p = 2k+1`)
there are as many `i` with `p ∤ 2i+1` as there are with `p ∤ i+1`: both counts
are `n - m`.  This is what makes the powers of `2` cancel between the numerator
and the denominator of the node ratio. -/
lemma card_odd_eq_card_succ {k j m n : ℕ} (hp : p = 2*k+1) (hj : j ≤ k)
    (hn : n = p*m+j) :
    ((Finset.range n).filter (fun i => ¬ p ∣ (2*i+1))).card
      = ((Finset.range n).filter (fun i => ¬ p ∣ (i+1))).card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun i => p ∣ (2*i+1))
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun i => p ∣ (i+1))
  rw [card_filter_odd_dvd hp hj hn, Finset.card_range] at h1
  rw [card_filter_succ_dvd (by omega) hn, Finset.card_range] at h2
  omega

/-- A product of `1`s and copies of a constant is a power of that constant. -/
lemma prod_ite_const {S : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] (x : ℤ_[p]) :
    ∏ i ∈ S, (if P i then (1 : ℤ_[p]) else x)
      = x ^ ((S.filter (fun i => ¬ P i)).card) := by
  classical
  have h1 : ∏ i ∈ S.filter P, (if P i then (1 : ℤ_[p]) else x) = 1 :=
    Finset.prod_eq_one fun i hi => if_pos (Finset.mem_filter.mp hi).2
  have h2 : ∏ i ∈ S.filter (fun i => ¬ P i), (if P i then (1 : ℤ_[p]) else x)
      = x ^ ((S.filter (fun i => ¬ P i)).card) := by
    have hc : ∏ i ∈ S.filter (fun i => ¬ P i), (if P i then (1 : ℤ_[p]) else x)
        = ∏ _i ∈ S.filter (fun i => ¬ P i), x :=
      Finset.prod_congr rfl (fun i hi => if_neg (Finset.mem_filter.mp hi).2)
    rw [hc, Finset.prod_const]
  rw [← Finset.prod_filter_mul_prod_filter_not S P, h1, h2, one_mul]

lemma ne_zero_of_norm_eq_one {x : ℤ_[p]} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro hx
  rw [hx, norm_zero] at h
  exact zero_ne_one h

lemma norm_natCast_eq_one_iff (n : ℕ) : ‖((n : ℕ) : ℤ_[p])‖ = 1 ↔ ¬ p ∣ n := by
  have h : ((p : ℤ_[p]) ∣ (n : ℤ_[p])) ↔ p ∣ n := by
    have hd := natCast_dvd_iff (p := p) (n := 1) (k := n)
    rwa [pow_one, pow_one] at hd
  rw [norm_eq_one_iff_not_dvd, h]

/-- The Morita factor at the half-integer `1/2 + j` is `1/2` times the `p`-free
part of `2j+1`, and `1` at the multiples of `p`. -/
lemma gammaFactor_half_add_eq (hp3 : 3 < p) (j : ℕ) :
    gammaFactor (half p + (j : ℤ_[p]))
      = (if p ∣ (2*j+1) then (1 : ℤ_[p]) else half p) * padFactor p (2*j+1) := by
  classical
  have hfac : half p + (j : ℤ_[p]) = half p * ((2*j+1 : ℕ) : ℤ_[p]) := by
    have h2 := two_mul_half (p := p) hp3
    push_cast
    linear_combination (-(j : ℤ_[p])) * h2
  have hnorm : ‖half p + (j : ℤ_[p])‖ = ‖((2*j+1 : ℕ) : ℤ_[p])‖ := by
    rw [hfac, norm_mul, norm_half_eq_one hp3, one_mul]
  unfold gammaFactor padFactor
  by_cases h : p ∣ (2*j+1)
  · have hne : ¬ ‖half p + (j : ℤ_[p])‖ = 1 := by
      rw [hnorm, norm_natCast_eq_one_iff]
      exact not_not_intro h
    rw [if_neg hne, if_pos h, if_neg (not_not_intro h), mul_one]
  · have heq : ‖half p + (j : ℤ_[p])‖ = 1 := by
      rw [hnorm, norm_natCast_eq_one_iff]
      exact h
    rw [if_pos heq, if_neg h, if_pos h, hfac]

/-- The Morita factor at a negative integer `-i` is `-1` times the `p`-free part
of `i`, and `1` at the multiples of `p`. -/
lemma gammaFactor_neg_natCast_eq (i : ℕ) :
    gammaFactor (-((i : ℕ) : ℤ_[p]))
      = (if p ∣ i then (1 : ℤ_[p]) else -1) * padFactor p i := by
  classical
  unfold gammaFactor padFactor
  by_cases h : p ∣ i
  · have hne : ¬ ‖-((i : ℕ) : ℤ_[p])‖ = 1 := by
      rw [norm_neg, norm_natCast_eq_one_iff]
      exact not_not_intro h
    rw [if_neg hne, if_pos h, if_neg (not_not_intro h), mul_one]
  · have heq : ‖-((i : ℕ) : ℤ_[p])‖ = 1 := by
      rw [norm_neg, norm_natCast_eq_one_iff]
      exact h
    rw [if_pos heq, if_neg h, if_pos h]
    ring

/-- Doubling an index multiplies its `p`-free part by `2`, away from the
multiples of `p`. -/
lemma padFactor_two_mul_eq (hp3 : 3 < p) (i : ℕ) :
    padFactor p (2*i) = (if p ∣ i then (1 : ℤ_[p]) else 2) * padFactor p i := by
  classical
  have hiff : p ∣ 2*i ↔ p ∣ i := by
    constructor
    · intro h
      rcases (Nat.Prime.dvd_mul (Fact.out : p.Prime)).mp h with h2 | h2
      · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
      · exact h2
    · exact fun h => h.mul_left 2
  unfold padFactor
  by_cases h : p ∣ i
  · rw [if_neg (not_not_intro (hiff.mpr h)), if_pos h, if_neg (not_not_intro h), mul_one]
  · rw [if_pos (fun hc => h (hiff.mp hc)), if_neg h, if_pos h]
    push_cast
    ring

/-- **The numerator of the node ratio as a `Γ_p` shift product.**  The product of
the Morita factors at `1/2, 3/2, …, n-1/2`, times `2^c`, is the `p`-free part of
`1·3·5⋯(2n-1)`. -/
lemma prod_gammaFactor_half_mul (hp3 : 3 < p) (n : ℕ) :
    (∏ j ∈ Finset.range n, gammaFactor (half p + (j : ℤ_[p])))
        * 2 ^ (((Finset.range n).filter (fun i => ¬ p ∣ (2*i+1))).card)
      = oddPartP p n := by
  classical
  set c := ((Finset.range n).filter (fun i => ¬ p ∣ (2*i+1))).card with hc
  have h1 : (∏ j ∈ Finset.range n, gammaFactor (half p + (j : ℤ_[p])))
      = (∏ j ∈ Finset.range n, (if p ∣ (2*j+1) then (1 : ℤ_[p]) else half p))
        * ∏ j ∈ Finset.range n, padFactor p (2*j+1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => gammaFactor_half_add_eq hp3 j
  have h2 : ((2 : ℤ_[p]) * half p)^c = 1 := by
    rw [two_mul_half hp3, one_pow]
  rw [h1, prod_ite_const, ← oddPartP_eq_range, ← hc]
  calc (half p)^c * oddPartP p n * 2^c
      = ((2 : ℤ_[p]) * half p)^c * oddPartP p n := by rw [mul_pow]; ring
    _ = oddPartP p n := by rw [h2, one_mul]

/-- The denominator of the node ratio: the `p`-free part of `2·4⋯(2n)` is `2^c`
times the `p`-free part of `n!`. -/
lemma prod_padFactor_succ_mul (hp3 : 3 < p) (n : ℕ) :
    (∏ j ∈ Finset.range n, padFactor p (j+1))
        * 2 ^ (((Finset.range n).filter (fun i => ¬ p ∣ (i+1))).card)
      = evenPartP p n := by
  classical
  have h1 : evenPartP p n
      = (∏ j ∈ Finset.range n, (if p ∣ (j+1) then (1 : ℤ_[p]) else 2))
        * ∏ j ∈ Finset.range n, padFactor p (j+1) := by
    rw [evenPartP_eq_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have he : 2*j+2 = 2*(j+1) := by ring
    rw [he, padFactor_two_mul_eq hp3]
  rw [h1, prod_ite_const]
  ring

/-- Reflecting the index: the Morita factors at `-n, …, -1` are those at
`j - n`, `j < n`, read backwards. -/
lemma prod_gammaFactor_sub_eq (n : ℕ) :
    (∏ j ∈ Finset.range n, gammaFactor ((j : ℤ_[p]) - (n : ℤ_[p])))
      = ∏ j ∈ Finset.range n, gammaFactor (-(((j+1 : ℕ)) : ℤ_[p])) := by
  rw [← Finset.prod_range_reflect (fun j => gammaFactor ((j : ℤ_[p]) - (n : ℤ_[p]))) n]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  have h : (n - 1 - j) + (j+1) = n := by omega
  have hcast : ((n - 1 - j : ℕ) : ℤ_[p]) + ((j+1 : ℕ) : ℤ_[p]) = (n : ℤ_[p]) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[p]) h
  linear_combination hcast

/-- **The denominator of the node ratio as a `Γ_p` shift product.**  The product
of the Morita factors at `j - n`, `j < n`, times `2^c`, is `(-1)^c` times the
`p`-free part of `2·4⋯(2n)`. -/
lemma prod_gammaFactor_neg_mul (hp3 : 3 < p) (n : ℕ) :
    (∏ j ∈ Finset.range n, gammaFactor ((j : ℤ_[p]) - (n : ℤ_[p])))
        * 2 ^ (((Finset.range n).filter (fun i => ¬ p ∣ (i+1))).card)
      = (-1) ^ (((Finset.range n).filter (fun i => ¬ p ∣ (i+1))).card)
        * evenPartP p n := by
  classical
  set c := ((Finset.range n).filter (fun i => ¬ p ∣ (i+1))).card with hc
  have h1 : (∏ j ∈ Finset.range n, gammaFactor (-(((j+1 : ℕ)) : ℤ_[p])))
      = (∏ j ∈ Finset.range n, (if p ∣ (j+1) then (1 : ℤ_[p]) else -1))
        * ∏ j ∈ Finset.range n, padFactor p (j+1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => gammaFactor_neg_natCast_eq (j+1)
  have h2 := prod_padFactor_succ_mul (p := p) hp3 n
  rw [← hc] at h2
  rw [prod_gammaFactor_sub_eq, h1, prod_ite_const, ← hc]
  calc ((-1 : ℤ_[p])^c * ∏ j ∈ Finset.range n, padFactor p (j+1)) * 2^c
      = (-1 : ℤ_[p])^c * ((∏ j ∈ Finset.range n, padFactor p (j+1)) * 2^c) := by ring
    _ = (-1 : ℤ_[p])^c * evenPartP p n := by rw [h2]

/-- `Γ_p(1/2 + n) = (-1)^n ∏_{j<n} (1/2+j)* · Γ_p(1/2)`, the shift from the
half-integer centre. -/
lemma gammaP_half_add_nat_eq (hp3 : 3 < p) {gh gb : ℤ_[p]} (n : ℕ)
    (hgh : IsGammaP (half p) gh) (hgb : IsGammaP (half p + (n : ℤ_[p])) gb) :
    gb = (-1)^n * (∏ j ∈ Finset.range n, gammaFactor (half p + (j : ℤ_[p]))) * gh := by
  have hodd : p ≠ 2 := by omega
  choose G hG using fun c : ℕ => exists_isGammaP (p := p) hodd (half p + (c : ℤ_[p]))
  have hGn : G n = gb := isGammaP_unique (hG n) hgb
  have hG0 : G 0 = gh := by
    refine isGammaP_unique ?_ hgh
    have h := hG 0
    rwa [show half p + ((0 : ℕ) : ℤ_[p]) = half p by push_cast; ring] at h
  have hmain := gammaP_add_nat (x := half p) hG n
  rw [hGn, hG0] at hmain
  exact hmain

/-- `Γ_p(-n) ∏_{j<n} (j-n)* = (-1)^n`, the shift from `-n` up to `Γ_p(0) = 1`. -/
lemma gammaP_neg_nat_eq (hp3 : 3 < p) {gn : ℤ_[p]} (n : ℕ)
    (hgn : IsGammaP (-(n : ℤ_[p])) gn) :
    gn * (∏ j ∈ Finset.range n, gammaFactor ((j : ℤ_[p]) - (n : ℤ_[p]))) = (-1)^n := by
  have hodd : p ≠ 2 := by omega
  choose G hG using fun c : ℕ => exists_isGammaP (p := p) hodd (-(n : ℤ_[p]) + (c : ℤ_[p]))
  have hGn : G n = 1 := by
    refine isGammaP_unique ?_ (isGammaP_zero hodd)
    have h := hG n
    rwa [show -(n : ℤ_[p]) + (n : ℤ_[p]) = 0 by ring] at h
  have hG0 : G 0 = gn := by
    refine isGammaP_unique ?_ hgn
    have h := hG 0
    rwa [show -(n : ℤ_[p]) + ((0 : ℕ) : ℤ_[p]) = -(n : ℤ_[p]) by push_cast; ring] at h
  have hmain := gammaP_add_nat (x := -(n : ℤ_[p])) hG n
  rw [hGn, hG0] at hmain
  have hP : (∏ j ∈ Finset.range n, gammaFactor (-(n : ℤ_[p]) + (j : ℤ_[p])))
      = ∏ j ∈ Finset.range n, gammaFactor ((j : ℤ_[p]) - (n : ℤ_[p])) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    ring
  rw [hP] at hmain
  set P := ∏ j ∈ Finset.range n, gammaFactor ((j : ℤ_[p]) - (n : ℤ_[p])) with hPdef
  have hsq : ((-1 : ℤ_[p])^n) * ((-1 : ℤ_[p])^n) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  linear_combination (-(((-1 : ℤ_[p]))^n)) * hmain - (gn * P) * hsq

/-- The upper node centre: `1/4 + pt/4 = β + 1/2` when `4β+1 = pt`. -/
lemma quarter_add_node (hp3 : 3 < p) {β t : ℕ} (hβ : 4*β+1 = p*t) :
    quarter p + (p : ℤ_[p]) * ((t : ℤ_[p]) * quarter p) = half p + (β : ℤ_[p]) := by
  have hcast : (p : ℤ_[p]) * (t : ℤ_[p]) = 4*(β : ℤ_[p]) + 1 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[p]) hβ.symm
  have h4 := four_mul_quarter (p := p) hp3
  have hh := half_eq_two_mul_quarter (p := p) hp3
  linear_combination (quarter p) * hcast + (β : ℤ_[p]) * h4 - hh

/-- The lower node centre: `1/4 - pt/4 = -β` when `4β+1 = pt`. -/
lemma quarter_sub_node (hp3 : 3 < p) {β t : ℕ} (hβ : 4*β+1 = p*t) :
    quarter p - (p : ℤ_[p]) * ((t : ℤ_[p]) * quarter p) = -(β : ℤ_[p]) := by
  have hcast : (p : ℤ_[p]) * (t : ℤ_[p]) = 4*(β : ℤ_[p]) + 1 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[p]) hβ.symm
  have h4 := four_mul_quarter (p := p) hp3
  linear_combination (-(quarter p)) * hcast - (β : ℤ_[p]) * h4

/-- **Lemma 3's node identity.**  For `p ≡ 1 mod 4` and an interpolation node
`t ≡ 1 mod 4` (so `t = 4α+1` and `pt = 4β+1`), the value of the interpolation
factor `G(z) = -Γ_p(1/4)^4 H_(1/4)(p^2 z/16)^2` at `z = t^2` is exactly the ratio
of the two evaluations of Lemma 1:
`G(t^2)·A_α^2 = A_β^2`, that is, `E(z) = F_n(p^2z) - G(z)F_m(z)` vanishes at
`z = t^2`.

The proof combines Lemma 2's bridge `H_a(u^2)Γ_p(a)^2 = Γ_p(a+pu)Γ_p(a-pu)` at
the centre `1/4` and `u = t/4` — whose two shifted arguments are precisely
`β + 1/2` and `-β` — with the `Γ_p` shift identity at those two centres, the
reflection value `Γ_p(1/2)^2 = -1`, and the factorization of `A_β` into its
`p`-free parts and `A_α`.  No reflection formula for `Γ_p` is used. -/
theorem node_identity (hp3 : 3 < p) (hmod : p % 4 = 1) {α β t : ℕ}
    (hα : 4*α+1 = t) (hβ : 4*β+1 = p*t)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    {g : ℤ_[p]} (hg : IsGammaP (quarter p) g) :
    -(g^4) * (evalP H (((t : ℤ_[p]) * quarter p)^2))^2 * Apad p α^2
      = Apad p β^2 := by
  classical
  have hodd : p ≠ 2 := by omega
  -- the index arithmetic of the node
  obtain ⟨d, hd⟩ : ∃ d, p = 4*d+1 := ⟨p/4, by omega⟩
  have hpt : p*t = 4*(p*α) + p := by rw [← hα]; ring
  have hβd : β = p*α + d := by omega
  have hcard : ((Finset.range β).filter (fun i => ¬ p ∣ (2*i+1))).card
      = ((Finset.range β).filter (fun i => ¬ p ∣ (i+1))).card :=
    card_odd_eq_card_succ (k := 2*d) (j := d) (m := α) (by omega) (by omega) hβd
  -- the three gamma values and the bridge
  obtain ⟨gpl, hgpl'⟩ := exists_isGammaP (p := p) hodd (half p + (β : ℤ_[p]))
  obtain ⟨gmi, hgmi'⟩ := exists_isGammaP (p := p) hodd (-(β : ℤ_[p]))
  obtain ⟨gh, hgh⟩ := exists_isGammaP (p := p) hodd (half p)
  have hgpl : IsGammaP (quarter p + (p : ℤ_[p])*((t : ℤ_[p]) * quarter p)) gpl := by
    rwa [quarter_add_node hp3 hβ]
  have hgmi : IsGammaP (quarter p - (p : ℤ_[p])*((t : ℤ_[p]) * quarter p)) gmi := by
    rwa [quarter_sub_node hp3 hβ]
  have hbridge := evalP_limitProd_mul_gamma_sq hp3 ((t : ℤ_[p]) * quarter p)
    hHgood hH hg hgpl hgmi
  have hpl := gammaP_half_add_nat_eq hp3 β hgh hgpl'
  have hmi := gammaP_neg_nat_eq hp3 β hgmi'
  have hhalf : gh^2 = -1 := gammaP_half_sq hp3 hmod hgh
  have hO := prod_gammaFactor_half_mul (p := p) hp3 β
  have hEv := prod_gammaFactor_neg_mul (p := p) hp3 β
  have hnode := Apad_node_mul (p := p) hp3 hmod hα hβ
  -- abbreviations
  set c₁ := ((Finset.range β).filter (fun i => ¬ p ∣ (2*i+1))).card with hc₁
  set c₂ := ((Finset.range β).filter (fun i => ¬ p ∣ (i+1))).card with hc₂
  set P₁ := ∏ j ∈ Finset.range β, gammaFactor (half p + (j : ℤ_[p])) with hP₁
  set P₂ := ∏ j ∈ Finset.range β, gammaFactor ((j : ℤ_[p]) - (β : ℤ_[p])) with hP₂
  set E := evalP H (((t : ℤ_[p]) * quarter p)^2) with hE
  -- the shifted product identity
  have hsq : ((-1 : ℤ_[p])^β) * ((-1 : ℤ_[p])^β) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hstep : E * g^2 * P₂ = P₁ * gh := by
    calc E * g^2 * P₂ = (gpl * gmi) * P₂ := by rw [hbridge]
      _ = gpl * (gmi * P₂) := by ring
      _ = gpl * (-1 : ℤ_[p])^β := by rw [hmi]
      _ = ((-1 : ℤ_[p])^β * P₁ * gh) * (-1 : ℤ_[p])^β := by rw [hpl]
      _ = ((-1 : ℤ_[p])^β * (-1 : ℤ_[p])^β) * (P₁ * gh) := by ring
      _ = P₁ * gh := by rw [hsq, one_mul]
  have hsquare : -(g^4) * E^2 * P₂^2 = P₁^2 := by
    have h : (E * g^2 * P₂)^2 = (P₁ * gh)^2 := by rw [hstep]
    linear_combination -h - P₁^2 * hhalf
  -- clearing the powers of two
  have hsign : ((-1 : ℤ_[p])^c₂)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hkey : -(g^4) * E^2 * (evenPartP p β)^2 = (oddPartP p β)^2 := by
    have h1 : (P₂ * 2^c₂)^2 = (evenPartP p β)^2 := by
      rw [hEv, mul_pow, hsign, one_mul]
    have h2 : (P₁ * 2^c₁)^2 = (oddPartP p β)^2 := by rw [hO]
    calc -(g^4) * E^2 * (evenPartP p β)^2
        = (-(g^4) * E^2 * P₂^2) * (2^c₂)^2 := by rw [← h1]; ring
      _ = P₁^2 * (2^c₂)^2 := by rw [hsquare]
      _ = P₁^2 * (2^c₁)^2 := by rw [hcard]
      _ = (oddPartP p β)^2 := by rw [← h2]; ring
  -- and the factorization of `A_β`
  have hne : evenPartP p β ≠ 0 := ne_zero_of_norm_eq_one (norm_evenPartP_eq_one β)
  refine mul_right_cancel₀ (pow_ne_zero 2 hne) ?_
  calc -(g^4) * E^2 * Apad p α^2 * (evenPartP p β)^2
      = (-(g^4) * E^2 * (evenPartP p β)^2) * Apad p α^2 := by ring
    _ = (oddPartP p β)^2 * Apad p α^2 := by rw [hkey]
    _ = (Apad p α * oddPartP p β)^2 := by ring
    _ = (Apad p β * evenPartP p β)^2 := by rw [hnode]
    _ = Apad p β^2 * (evenPartP p β)^2 := by ring

/-- **The node identity in the form `E_node` consumes it.**  Read in `ℚ_[p]`,
the value of the interpolation factor at the node `t ≡ 1 mod 4` is the square of
the short ratio `A_{pt/4}/A_{t/4}` of Lemma 1's two evaluations.  Together with
`E_node` (which needs nothing at the nodes `t ≡ 3 mod 4`, where both evaluations
vanish) this is the vanishing assertion of Lemma 3. -/
lemma node_ratio_field (hp3 : 3 < p) (hmod : p % 4 = 1) {t : ℕ} (ht : t % 4 = 1)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    {g : ℤ_[p]} (hg : IsGammaP (quarter p) g) :
    ((-(g^4) * (evalP H (((t : ℤ_[p]) * quarter p)^2))^2 : ℤ_[p]) : ℚ_[p])
      = ((A (p*t/4) : ℚ_[p]) / A (t/4))^2 := by
  have hpt : (p*t) % 4 = 1 := by
    rw [Nat.mul_mod, hmod, ht]
  have hα : 4*(t/4)+1 = t := by omega
  have hβ : 4*(p*t/4)+1 = p*t := by omega
  have hid := node_identity (p := p) hp3 hmod hα hβ hHgood hH hg
  rw [div_pow, eq_div_iff (pow_ne_zero 2 (A_nonzero (K := ℚ_[p]) (t/4)))]
  have hcoe : ((-(g^4) * (evalP H (((t : ℤ_[p]) * quarter p)^2))^2
        * Apad p (t/4)^2 : ℤ_[p]) : ℚ_[p])
      = ((Apad p (p*t/4)^2 : ℤ_[p]) : ℚ_[p]) := congrArg _ hid
  rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_pow, coe_Apad hp3,
    coe_Apad hp3] at hcoe
  exact hcoe

/-- **Lemma 3's unit assertion: `A_n` is a `p`-adic unit for `p^r = 2n+1`.**
Induction on `r`: the factorization `A_n · (p-free denominator) = A_m · (p-free
numerator)` of `Apad_mul_evenPartP` has unit factors on both sides, so `A_n` and
`A_m` have the same norm, and `A_0 = 1`. -/
lemma norm_Apad_eq_one (hp3 : 3 < p) : ∀ {r n : ℕ}, p^r = 2*n+1 → ‖Apad p n‖ = 1 := by
  have hpodd : p % 2 = 1 :=
    Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  intro r
  induction r with
  | zero =>
    intro n hn
    rw [pow_zero] at hn
    have hn0 : n = 0 := by omega
    rw [hn0, Apad_zero, norm_one]
  | succ r ih =>
    intro n hn
    obtain ⟨m, hm⟩ : ∃ m, p^r = 2*m+1 := by
      have hodd : p^r % 2 = 1 :=
        Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hpodd))
      exact ⟨p^r/2, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, p = 2*k+1 := ⟨p/2, by omega⟩
    have ha : 2*n+1 = (2*m+1)*p := by rw [← hm, ← pow_succ, hn]
    have hb : (2*m+1)*p = 2*(p*m) + p := by ring
    have hnm : n = p*m + k := by omega
    have hfac := Apad_mul_evenPartP (p := p) hp3 hk hnm
    have h := congrArg norm hfac
    rwa [norm_mul, norm_mul, norm_evenPartP_eq_one, norm_oddPartP_eq_one,
      mul_one, mul_one, ih hm] at h

/-- `A_n` is a unit of `ℤ_[p]` for `p^r = 2n+1`. -/
lemma isUnit_Apad_of_pow (hp3 : 3 < p) {r n : ℕ} (hn : p^r = 2*n+1) :
    IsUnit (Apad p n) :=
  PadicInt.isUnit_iff.mpr (norm_Apad_eq_one hp3 hn)

end NodeRatio

section InterpolationFactor
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

lemma isGoodP_C (a : ℤ_[p]) : IsGoodP (PowerSeries.C a) := by
  intro d
  match d with
  | 0 => simpa using one_dvd _
  | (n+1) =>
    rw [coeff_C, if_neg (by omega)]
    exact dvd_zero _

@[simp] lemma evalP_C (a z : ℤ_[p]) : evalP (PowerSeries.C a) z = a := by
  unfold evalP
  rw [evalG_eq_of_support_lt (isGood_of_isGoodP (isGoodP_C a)) 1
    (fun d hd => by rw [coeff_C, if_neg (by omega)]) z]
  simp

/-- Rescaling the variable of a good series is substitution into its
evaluation. -/
lemma evalP_rescale (c : ℤ_[p]) {f : PowerSeries ℤ_[p]} (hf : IsGoodP f)
    (z : ℤ_[p]) : evalP (rescale c f) z = evalP f (c*z) := by
  have h1 := hasSum_evalG (isGood_of_isGoodP (isGoodP_rescale c hf)) z
  have h2 := hasSum_evalG (isGood_of_isGoodP hf) (c*z)
  refine h1.unique (h2.congr_fun fun d => ?_)
  rw [coeff_rescale]
  ring

/-- **Lemma 3's interpolation factor, as a power series over `ℤ_[p]`:**
`G(z) = -Γ_p(1/4)^4 · H_(1/4)(p^2 z/16)^2`.  The file's limit series `H` already
carries the `p^2`, so the substitution `z ↦ z/16` is the rescaling by
`(1/4)^2`. -/
noncomputable def Gser (g : ℤ_[p]) (H : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  PowerSeries.C (-(g^4)) *
    (rescale ((quarter p)^2) H * rescale ((quarter p)^2) H)

lemma isGoodP_Gser (g : ℤ_[p]) {H : PowerSeries ℤ_[p]} (hH : IsGoodP H) :
    IsGoodP (Gser g H) :=
  isGoodP_mul (isGoodP_C _)
    (isGoodP_mul (isGoodP_rescale _ hH) (isGoodP_rescale _ hH))

lemma evalP_Gser (g : ℤ_[p]) {H : PowerSeries ℤ_[p]} (hH : IsGoodP H) (z : ℤ_[p]) :
    evalP (Gser g H) z = -(g^4) * (evalP H ((quarter p)^2 * z))^2 := by
  rw [Gser, evalP_mul (isGoodP_C _)
      (isGoodP_mul (isGoodP_rescale _ hH) (isGoodP_rescale _ hH)),
    evalP_mul (isGoodP_rescale _ hH) (isGoodP_rescale _ hH), evalP_C,
    evalP_rescale _ hH]
  ring

lemma constantCoeff_Gser (g : ℤ_[p]) (H : PowerSeries ℤ_[p]) :
    constantCoeff (Gser g H) = -(g^4) * (constantCoeff H)^2 := by
  rw [Gser, map_mul, map_mul, constantCoeff_C, constantCoeff_rescale_eq]
  ring

/-- `G(0) = -Γ_p(1/4)^4`, since Lemma 2's limit series has constant term `1`. -/
lemma coeff_zero_Gser (hp3 : 3 < p) {g : ℤ_[p]} {H : PowerSeries ℤ_[p]}
    (hH : IsLimitProd (quarter p) H) :
    coeff 0 (Gser g H) = -(g^4) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_Gser,
    constantCoeff_of_isLimitProd hH, one_pow, mul_one]

/-- The constant term of `G` is a unit: `Γ_p` takes unit values. -/
lemma isUnit_coeff_zero_Gser (hp3 : 3 < p) {g : ℤ_[p]} {H : PowerSeries ℤ_[p]}
    (hH : IsLimitProd (quarter p) H) (hg : IsGammaP (quarter p) g) :
    IsUnit (coeff 0 (Gser g H)) := by
  rw [coeff_zero_Gser hp3 hH]
  refine PadicInt.isUnit_iff.mpr ?_
  rw [norm_neg, norm_pow, norm_eq_one_of_isGammaP hg, one_pow]

/-- **Lemma 3's vanishing at the interpolation nodes, for the constructed
factor.**  At every node `t ≡ 1 mod 4` with `t = 4α+1` and `pt = 4β+1`,
`G(t^2)·A_α^2 = A_β^2`: the series `E(z) = F_n(p^2z) - G(z)F_m(z)` vanishes
there, by Lemma 1's two evaluations. -/
theorem evalP_Gser_node (hp3 : 3 < p) (hmod : p % 4 = 1) {α β t : ℕ}
    (hα : 4*α+1 = t) (hβ : 4*β+1 = p*t)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    {g : ℤ_[p]} (hg : IsGammaP (quarter p) g) :
    evalP (Gser g H) ((t : ℤ_[p])^2) * Apad p α^2 = Apad p β^2 := by
  rw [evalP_Gser g hHgood, show (quarter p)^2 * (t : ℤ_[p])^2
    = ((t : ℤ_[p]) * quarter p)^2 from by ring]
  exact node_identity hp3 hmod hα hβ hHgood hH hg

/-- **The last node `M^2 = p^(2(r-1))`.**  The node `t = M = p^(r-1)` is
congruent to `1 mod 4` because `p` is, so the node identity applies there and
gives `G(M^2)·A_{m/2}^2 = A_{n/2}^2`.  This is the evaluation point of
`dvd_evalG_node_sub_const` and the root `hroot` that the descent needs. -/
theorem evalP_Gser_last_node (hp3 : 3 < p) (hmod : p % 4 = 1) {r : ℕ} (hr : 0 < r)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    {g : ℤ_[p]} (hg : IsGammaP (quarter p) g) :
    evalP (Gser g H) ((p : ℤ_[p])^(2*(r-1))) * Apad p ((p^(r-1)-1)/4)^2
      = Apad p ((p^r-1)/4)^2 := by
  have hp1 : 1 ≤ p := le_of_lt (by omega)
  have hmod4 : p^(r-1) % 4 = 1 := by
    rw [Nat.pow_mod, hmod, one_pow]
    norm_num
  have hpow : 1 ≤ p^(r-1) := Nat.one_le_pow _ _ (by omega)
  have hα : 4*((p^(r-1)-1)/4)+1 = p^(r-1) := by omega
  have hmul : p * p^(r-1) = p^r := by
    conv_rhs => rw [show r = (r-1)+1 from by omega]
    rw [pow_succ]
    ring
  have hmodN : p^r % 4 = 1 := by
    rw [Nat.pow_mod, hmod, one_pow]
    norm_num
  have hpowN : 1 ≤ p^r := Nat.one_le_pow _ _ (by omega)
  have hβ : 4*((p^r-1)/4)+1 = p * p^(r-1) := by
    rw [hmul]
    omega
  have hnode := evalP_Gser_node (p := p) hp3 hmod hα hβ hHgood hH hg
  have hcast : ((p^(r-1) : ℕ) : ℤ_[p])^2 = (p : ℤ_[p])^(2*(r-1)) := by
    push_cast
    rw [← pow_mul, mul_comm]
  rwa [hcast] at hnode

/-- **The descent with the interpolation factor of Lemma 3 constructed.**  Same
as `main_of_lemma4_gamma`, but the factor `Gc` is no longer an arbitrary good
sequence with a unit constant term: it is the coefficient sequence of
`G(z) = -Γ_p(1/4)^4 H_(1/4)(p^2z/16)^2`, whose goodness and unit constant term
are discharged here, and whose values at the interpolation nodes are given by
`evalP_Gser_node`.  What remains is Lemmas 4 and 5: the quotient `c = Q = E/B_m`
with its scalar relation `hs` and the comparison `herr` of linear
coefficients. -/
lemma main_of_lemma4_Gser {r n m : ℕ} (hr : 0 < r) (hp3 : 3 < p) (hmod : p % 4 = 1)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1) (g : ℤ_[p])
    (hgamma : IsGammaP (quarter p) g)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    (c : ℕ → ℤ_[p]) (s : ℤ_[p])
    (hs : coeff 0 (Gser g H) * s
      = Apad p n^3 * evalP (Gser g H) ((p : ℤ_[p])^(2*(r-1)))
        - Apad p m^3 * coeff 0 (Gser g H))
    (herr : (p : ℤ_[p])^(r+2) ∣ c 1 - s * coeff 1 (Gser g H))
    (hgood : IsGood c)
    (hroot : evalG c ((p : ℤ_[p])^(2*(r-1))) = 0)
    (hc0 : ∀ u : ℤ_[p], 64*u = 1 →
      c 0 = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q :=
  main_of_lemma4_gamma hr hp3 hmod hn hm g hgamma
    (fun d => coeff d (Gser g H)) c s (isGoodP_Gser g hHgood)
    (isUnit_coeff_zero_Gser hp3 hH hgamma) hs herr hgood hroot hc0

/-- **Lemma 5's scalar always exists.**  The relation
`G(0)·s = A_n^3 G(M^2) - A_m^3 G(0)` defining the scalar `s` of Lemma 5 is
solvable whenever `G(0)` is a unit, which `isUnit_coeff_zero_Gser` provides.  So
`s` is not an extra piece of data in the descent: only the comparison `herr` is. -/
lemma exists_scalar_of_isUnit {Gc : ℕ → ℤ_[p]} (hu : IsUnit (Gc 0))
    (an am gM : ℤ_[p]) : ∃ s : ℤ_[p], Gc 0 * s = an^3 * gM - am^3 * Gc 0 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  refine ⟨v * (an^3 * gM - am^3 * Gc 0), ?_⟩
  linear_combination (an^3 * gM - am^3 * Gc 0) * hv

/-- **The descent with the scalar discharged.**  Same as `main_of_lemma4_Gser`,
but `s` is no longer supplied: it is constructed from the unit `G(0)` by
`exists_scalar_of_isUnit`, and the Lemma 4 comparison `herr` is required of
whichever scalar satisfies the defining relation.  The only remaining inputs are
the quotient `c = Q = E/B_m` of Lemma 5a — its goodness, its vanishing at the
last node, and its constant term — together with Lemma 4's comparison of linear
coefficients. -/
lemma main_of_lemma4_Gser' {r n m : ℕ} (hr : 0 < r) (hp3 : 3 < p) (hmod : p % 4 = 1)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1) (g : ℤ_[p])
    (hgamma : IsGammaP (quarter p) g)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    (c : ℕ → ℤ_[p])
    (herr : ∀ s : ℤ_[p], coeff 0 (Gser g H) * s
        = Apad p n^3 * evalP (Gser g H) ((p : ℤ_[p])^(2*(r-1)))
          - Apad p m^3 * coeff 0 (Gser g H) →
      (p : ℤ_[p])^(r+2) ∣ c 1 - s * coeff 1 (Gser g H))
    (hgood : IsGood c)
    (hroot : evalG c ((p : ℤ_[p])^(2*(r-1))) = 0)
    (hc0 : ∀ u : ℤ_[p], 64*u = 1 →
      c 0 = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u) :
    let q := p^(3*r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r-1) q := by
  obtain ⟨s, hs⟩ := exists_scalar_of_isUnit (Gc := fun d => coeff d (Gser g H))
    (isUnit_coeff_zero_Gser hp3 hH hgamma)
    (Apad p n) (Apad p m) (evalP (Gser g H) ((p : ℤ_[p])^(2*(r-1))))
  exact main_of_lemma4_Gser hr hp3 hmod hn hm g hgamma hHgood hH c s hs (herr s hs)
    hgood hroot hc0

end InterpolationFactor

section PositiveFactors
variable {p : ℕ} [Fact p.Prime]

/-- **Lemma 4a's inverse expansion in nonnegative degrees.**  For a unit `c` the
series `(1 - p^2 z/c^2)^{-1} = ∑_{j≥0} (p^2/c^2)^j z^j` is a *good* series with
constant term `1`: its degree-`j` coefficient carries exactly `p^(2j)`.  These
are the denominator factors of `D_N(p^2 z)` whose index is prime to `p`, where
the nonpositive expansion `negInv` would not be integral. -/
noncomputable def posInv (c : ℤ_[p]) : ℕ → ℤ_[p] :=
  fun j => ((p : ℤ_[p])^2 * c.inv^2)^j

@[simp] lemma posInv_zero (c : ℤ_[p]) : posInv c 0 = 1 := by
  rw [posInv, pow_zero]

lemma isGood_posInv (c : ℤ_[p]) : IsGood (posInv c) := by
  intro j
  rw [posInv, mul_pow, ← pow_mul]
  exact dvd_mul_right _ _

/-- **The positive expansion really inverts its factor.**  The coefficient of
`z^(d+1)` in `(1 - p^2 z/c^2)·(1 - p^2 z/c^2)^{-1}` vanishes: this is the
companion of `tailPair_negInv_rec` for the factors prime to `p`, and with it
Lemma 4a's "multiplication cancels every term except `1`" is formal for both
expansions. -/
lemma posInv_succ_rec (c : ℤ_[p]) (d : ℕ) :
    posInv c (d+1) - ((p : ℤ_[p])^2 * c.inv^2) * posInv c d = 0 := by
  simp only [posInv, pow_succ]
  ring

/-- The reversed nodes are still units: subtracting a multiple of `p` from a
unit leaves a unit.  This discharges the norm hypotheses of
`lemma4_term_error_expanded` for the nodes `N - (2i+1)` of the reversal. -/
lemma norm_sub_eq_one_of_dvd {b N : ℤ_[p]} (hb : ‖b‖ = 1) (hN : (p : ℤ_[p]) ∣ N) :
    ‖N - b‖ = 1 := by
  rw [norm_eq_one_iff_not_dvd]
  intro h
  have hbd : (p : ℤ_[p]) ∣ b := by
    rw [show b = N - (N - b) from by ring]
    exact dvd_sub hN h
  exact (norm_eq_one_iff_not_dvd b).mp hb hbd

/-- Congruent nodes give degreewise congruent positive expansions: the gain `k`
of the node congruence survives on top of the `p^(2j)` of the degree.  This is
Lemma 4's "for `p ∤ i` the coefficient of degree `j ≥ 0` is divisible by `p^(2j)`
and its change by `p^(2j+r-e)`". -/
lemma dvd_posInv_sub {k : ℕ} {c c' : ℤ_[p]} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (h : (p : ℤ_[p])^k ∣ c - c') (j : ℕ) :
    (p : ℤ_[p])^(k+2*j) ∣ posInv c j - posInv c' j := by
  have hsq : (p : ℤ_[p])^k ∣ c.inv^2 - c'.inv^2 := dvd_inv_sq_sub_inv_sq hc hc' h
  have hpow : (p : ℤ_[p])^k ∣ (c.inv^2)^j - (c'.inv^2)^j :=
    hsq.trans (sub_dvd_pow_sub_pow _ _ j)
  have e : posInv c j - posInv c' j
      = (p : ℤ_[p])^(2*j) * ((c.inv^2)^j - (c'.inv^2)^j) := by
    rw [posInv, posInv, mul_pow, mul_pow, ← pow_mul]
    ring
  rw [e, show k+2*j = 2*j+k from by ring, pow_add]
  exact mul_dvd_mul (dvd_refl _) hpow

/-- Congruent good series convolve to congruent good series, degree by degree.
Each summand of `∑_{i+j=d}` gains the `k` of one difference and the full `2d`
from the two degrees. -/
lemma dvd_conv_sub {k : ℕ} {f f' g g' : ℕ → ℤ_[p]} (hf' : IsGood f') (hg : IsGood g)
    (hff : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ f d - f' d)
    (hgg : ∀ d, (p : ℤ_[p])^(k+2*d) ∣ g d - g' d) (d : ℕ) :
    (p : ℤ_[p])^(k+2*d) ∣ conv f g d - conv f' g' d := by
  unfold conv
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have e : f i * g (d - i) - f' i * g' (d - i)
      = (f i - f' i) * g (d - i) + f' i * (g (d - i) - g' (d - i)) := by ring
  rw [e]
  refine dvd_add ?_ ?_
  · have hm := mul_dvd_mul (hff i) (hg (d - i))
    rw [← pow_add] at hm
    exact dvd_trans (pow_dvd_pow _ (by omega : k+2*d ≤ k+2*i+2*(d-i))) hm
  · have hm := mul_dvd_mul (hf' i) (hgg (d - i))
    rw [← pow_add] at hm
    exact dvd_trans (pow_dvd_pow _ (by omega : k+2*d ≤ 2*i+(k+2*(d-i)))) hm

/-- The product of the positive expansions over the first `l` nodes, built by
the convolution of good sequences: the coefficient sequence of
`∏_{i<l} (1 - p^2 z/c_i^2)^{-1}`. -/
noncomputable def posProd (c : ℕ → ℤ_[p]) : ℕ → ℕ → ℤ_[p]
  | 0 => fun d => if d = 0 then 1 else 0
  | (l+1) => conv (posProd c l) (posInv (c l))

lemma isGood_posProd (c : ℕ → ℤ_[p]) (l : ℕ) : IsGood (posProd c l) := by
  induction l with
  | zero =>
      intro d
      match d with
      | 0 => simp
      | (d+1) => simp [posProd]
  | succ l ih => exact isGood_conv ih (isGood_posInv (c l))

/-- **Lemma 4's comparison of the factors prime to `p`.**  Congruent nodes give
positive expansions whose product agrees degreewise with the gain `k`. -/
lemma dvd_posProd_sub {k : ℕ} {c c' : ℕ → ℤ_[p]} (hc : ∀ i, ‖c i‖ = 1)
    (hc' : ∀ i, ‖c' i‖ = 1) (h : ∀ i, (p : ℤ_[p])^k ∣ c i - c' i) (l : ℕ) :
    ∀ d, (p : ℤ_[p])^(k+2*d) ∣ posProd c l d - posProd c' l d := by
  induction l with
  | zero =>
      intro d
      rw [show posProd c 0 d - posProd c' 0 d = 0 from by simp [posProd]]
      exact dvd_zero _
  | succ l ih =>
      intro d
      exact dvd_conv_sub (isGood_posProd c' l) (isGood_posInv (c l)) ih
        (dvd_posInv_sub (hc l) (hc' l) (h l)) d

/-- **Lemma 4's term error with both expansions constructed.**  The term of index
`l` of the reversed sum is `A_l^3 · s · ∏(1 - p^2z/c_i^2)^{-1} ·
∏(1 - z/a_i^2)^{-1}`, the first product over the `j` indices prime to `p`
(expanded in nonnegative degrees by `posProd`) and the second over the
`q = ⌊l/p⌋` indices divisible by `p` (expanded in nonpositive degrees by
`pairProd`).  Given the node congruences, which for the reversal are the shifts
`b ↦ N - b` of `dvd_node_shift`, and the scalar congruence, which is
`dvd_cube_prod_sub_one`, the coefficient of `z` of the difference of the two
terms is divisible by `p^(r+2)`.  Only the identification of the reversed sum
with this shape is now missing from Lemma 4. -/
theorem lemma4_term_error_expanded (hp5 : 5 ≤ p) {r l : ℕ} (hl : 0 < l)
    (he : Nat.log p (2*l) ≤ r) {s s' : ℤ_[p]} {c c' a a' : ℕ → ℤ_[p]}
    (hc : ∀ i, ‖c i‖ = 1) (hc' : ∀ i, ‖c' i‖ = 1)
    (hcc : ∀ i, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ c i - c' i)
    (hs : (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ s - s')
    (ha : ∀ i, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ a i - a' i) (j : ℕ) :
    (p : ℤ_[p])^(r+2) ∣ Apad p l^3 *
      (s * pairProd (posProd c j) a (l/p) 1
        - s' * pairProd (posProd c' j) a' (l/p) 1) :=
  lemma4_term_error_Apad hp5 hl he (isGood_posProd c j) (isGood_posProd c' j) hs
    (dvd_posProd_sub hc hc' hcc j) ha

end PositiveFactors

section ExpansionUniqueness
variable {p : ℕ} [Fact p.Prime]

/-- A good sequence obeying the homogeneous geometric recursion `D_{d+1} = u D_d`
with a unit ratio vanishes identically: its entries all have the same norm, while
goodness forces the norm of the `d`-th to be at most `p^(-2d)`. -/
lemma eq_zero_of_isGood_geom {D : ℕ → ℤ_[p]} (hD : IsGood D) {u : ℤ_[p]}
    (hu : ‖u‖ = 1) (hrec : ∀ d, D (d+1) = u * D d) (d : ℕ) : D d = 0 := by
  have hinv : u * u.inv = 1 := PadicInt.mul_inv hu
  have hpow : ∀ e, D e = u^e * D 0 := by
    intro e
    induction e with
    | zero => rw [pow_zero, one_mul]
    | succ e ih => rw [hrec e, ih, pow_succ]; ring
  have hz : D 0 = 0 := by
    refine eq_of_forall_dvd_sub fun n => ?_
    rw [sub_zero]
    have hcancel : (u.inv)^n * u^n = 1 := by
      rw [← mul_pow, mul_comm, hinv, one_pow]
    have h2 : (u.inv)^n * D n = D 0 := by
      rw [hpow n, ← mul_assoc, hcancel, one_mul]
    rw [← h2]
    exact dvd_trans (pow_dvd_pow _ (by omega : n ≤ 2*n)) ((hD n).mul_left _)
  rw [hpow d, hz, mul_zero]

/-- **Lemma 4a's expansion is the unique good one.**  Two good sequences solving
the same inhomogeneous recursion `T_{d+1} - a^{-2} T_d = f_{d+1}` of
`tailPair_negInv_rec` coincide.  Hence the nonpositive expansion of
`(1 - z/a^2)^{-1}` paired against a good series is *characterised* by that
recursion together with the degree bound, with no appeal to a bilateral series
ring: the recursion fixes the sequence even though it says nothing about its
constant term, because the homogeneous solutions are not good. -/
lemma tailPair_negInv_unique {f T T' : ℕ → ℤ_[p]} (hT : IsGood T) (hT' : IsGood T')
    {a : ℤ_[p]} (ha : ‖a‖ = 1)
    (h : ∀ d, T (d+1) - (a.inv)^2 * T d = f (d+1))
    (h' : ∀ d, T' (d+1) - (a.inv)^2 * T' d = f (d+1)) (d : ℕ) : T d = T' d := by
  have hinv : a * a.inv = 1 := PadicInt.mul_inv ha
  have hna : ‖a.inv‖ = 1 := by
    have h1 : ‖a‖ * ‖a.inv‖ = 1 := by rw [← norm_mul, hinv, norm_one]
    rwa [ha, one_mul] at h1
  have hu : ‖(a.inv)^2‖ = 1 := by rw [norm_pow, hna, one_pow]
  have hrec : ∀ e, (fun e => T e - T' e) (e+1) = (a.inv)^2 * (fun e => T e - T' e) e := by
    intro e
    show T (e+1) - T' (e+1) = (a.inv)^2 * (T e - T' e)
    linear_combination (h e) - (h' e)
  have := eq_zero_of_isGood_geom (isGood_sub hT hT') hu hrec d
  exact sub_eq_zero.mp this

/-- The same uniqueness for the `l`-fold product: a family `T_0, …, T_l` of good
sequences with `T_0 = f` in which each stage is obtained from the previous one by
the inverse-factor recursion *is* the iterated mixed product `pairProd`.  This is
the recursion-based characterisation of the coefficient sequences of Lemma 4's
reversed terms. -/
lemma pairProd_unique {f : ℕ → ℤ_[p]} (hf : IsGood f) {a : ℕ → ℤ_[p]}
    (ha : ∀ i, ‖a i‖ = 1) (T : ℕ → ℕ → ℤ_[p]) (hT : ∀ l, IsGood (T l))
    (hT0 : ∀ d, T 0 d = f d)
    (hrec : ∀ l d, T (l+1) (d+1) - ((a l).inv)^2 * T (l+1) d = T l (d+1)) :
    ∀ l d, T l d = pairProd f a l d := by
  intro l
  induction l with
  | zero => exact hT0
  | succ l ih =>
      intro d
      have hrec' : ∀ e, T (l+1) (e+1) - ((a l).inv)^2 * T (l+1) e
          = pairProd f a l (e+1) := by
        intro e
        rw [← ih (e+1)]
        exact hrec l e
      exact tailPair_negInv_unique (f := pairProd f a l) (hT (l+1))
        (isGood_pairProd hf a (l+1)) (ha l) hrec'
        (pairProd_succ_rec hf a l (ha l)) d

/-- **What the nonpositive expansion evaluates to.**  Summing the recursion of
`tailPair_negInv_rec` against `z^d` shows that `T = f·(1 - z/a^2)^{-1}`, read in
nonnegative degrees only, satisfies the inhomogeneous functional equation
`T(z)(1 - z/a^2) = f(z) - f_0 + T_0`.  The constant `T_0 - f_0` is the exact
defect by which this expansion differs from a genuine quotient of functions: it
is the part of the bilateral product carried by the negative degrees.  Nothing
here needs the bilateral ring; the defect is computed, not assumed away. -/
lemma evalG_tailPair_negInv {f : ℕ → ℤ_[p]} (hf : IsGood f) {a : ℤ_[p]}
    (ha : ‖a‖ = 1) (z : ℤ_[p]) :
    evalG (tailPair f (negInv a)) z * (1 - (a.inv)^2 * z)
      = evalG f z - f 0 + tailPair f (negInv a) 0 := by
  set T : ℕ → ℤ_[p] := tailPair f (negInv a) with hTdef
  have hTgood : IsGood T := fun d => dvd_tailPair hf _ d
  have h1 : HasSum (fun d : ℕ => T d * z^d) (evalG T z) := hasSum_evalG hTgood z
  have h2 : HasSum (fun i : ℕ => T (i+1) * z^(i+1)) (evalG T z - T 0) := by
    have := (hasSum_nat_add_iff' (f := fun d : ℕ => T d * z^d) 1).mpr h1
    simpa [Finset.sum_range_one] using this
  have h3 : HasSum (fun i : ℕ => f (i+1) * z^(i+1)) (evalG f z - f 0) := by
    have := (hasSum_nat_add_iff' (f := fun d : ℕ => f d * z^d) 1).mpr
      (hasSum_evalG hf z)
    simpa [Finset.sum_range_one] using this
  have h4 : HasSum (fun d : ℕ => (a.inv)^2 * z * (T d * z^d))
      ((a.inv)^2 * z * evalG T z) := h1.mul_left _
  have h5 : HasSum (fun i : ℕ => f (i+1) * z^(i+1))
      ((evalG T z - T 0) - (a.inv)^2 * z * evalG T z) := by
    refine (h2.sub h4).congr_fun fun i => ?_
    have hr := tailPair_negInv_rec hf ha i
    rw [← hTdef] at hr
    calc f (i+1) * z^(i+1)
        = (T (i+1) - (a.inv)^2 * T i) * z^(i+1) := by rw [hr]
      _ = T (i+1) * z^(i+1) - (a.inv)^2 * z * (T i * z^i) := by ring
  have h6 := h3.unique h5
  linear_combination -h6

end ExpansionUniqueness

section CoeffUniqueness
variable {p : ℕ} [Fact p.Prime]

lemma isGood_shift {f : ℕ → ℤ_[p]} (hf : IsGood f) : IsGood (fun d => f (d+1)) :=
  fun d => dvd_trans (pow_dvd_pow _ (by omega : 2*d ≤ 2*(d+1))) (hf (d+1))

/-- Peeling the constant term off an evaluation: `f(z) = f_0 + z·f⁺(z)`. -/
lemma evalG_shift {f : ℕ → ℤ_[p]} (hf : IsGood f) (z : ℤ_[p]) :
    evalG f z = f 0 + z * evalG (fun d => f (d+1)) z := by
  have h1 : HasSum (fun i : ℕ => f (i+1) * z^(i+1)) (evalG f z - f 0) := by
    have := (hasSum_nat_add_iff' (f := fun d : ℕ => f d * z^d) 1).mpr
      (hasSum_evalG hf z)
    simpa [Finset.sum_range_one] using this
  have h2 : HasSum (fun i : ℕ => f (i+1) * z^(i+1))
      (z * evalG (fun d => f (d+1)) z) := by
    refine ((hasSum_evalG (isGood_shift hf) z).mul_left z).congr_fun fun i => ?_
    ring
  have h3 := h1.unique h2
  linear_combination h3

lemma evalG_sub {f g : ℕ → ℤ_[p]} (hf : IsGood f) (hg : IsGood g) (z : ℤ_[p]) :
    evalG (fun d => f d - g d) z = evalG f z - evalG g z := by
  refine (hasSum_evalG (isGood_sub hf hg) z).unique ?_
  refine ((hasSum_evalG hf z).sub (hasSum_evalG hg z)).congr_fun fun d => ?_
  ring

lemma natCast_prime_ne_zero : ((p : ℤ_[p])) ≠ 0 := by
  intro h
  have hn := congrArg norm h
  rw [PadicInt.norm_p, norm_zero] at hn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  rw [hn] at this
  exact lt_irrefl _ this

/-- **A good series is determined by its values.**  If a good coefficient
sequence evaluates to `0` at every nonzero point of `ℤ_[p]` then it vanishes:
the constant term is divisible by `p^e` for every `e` (evaluate at `z = p^e`),
and the remaining series is handled by induction after cancelling `z`.  This is
the Strassmann-type input the proof needs, in the only form it uses it, and it
is what turns an identity of *values* — as produced by `quotient_of_nodes` —
into an identity of *coefficients*. -/
lemma eq_zero_of_evalG_vanishing : ∀ (d : ℕ) {f : ℕ → ℤ_[p]}, IsGood f →
    (∀ z : ℤ_[p], z ≠ 0 → evalG f z = 0) → f d = 0 := by
  intro d
  induction d with
  | zero =>
      intro f hf h
      refine eq_of_forall_dvd_sub fun e => ?_
      rw [sub_zero]
      have hz : ((p : ℤ_[p])^e) ≠ 0 := pow_ne_zero _ natCast_prime_ne_zero
      have hv := h _ hz
      rw [evalG_shift hf] at hv
      refine ⟨-evalG (fun d => f (d+1)) ((p : ℤ_[p])^e), ?_⟩
      linear_combination hv
  | succ d ih =>
      intro f hf h
      have h0 : f 0 = 0 := by
        refine eq_of_forall_dvd_sub fun e => ?_
        rw [sub_zero]
        have hz : ((p : ℤ_[p])^e) ≠ 0 := pow_ne_zero _ natCast_prime_ne_zero
        have hv := h _ hz
        rw [evalG_shift hf] at hv
        refine ⟨-evalG (fun d => f (d+1)) ((p : ℤ_[p])^e), ?_⟩
        linear_combination hv
      have hshift : ∀ z : ℤ_[p], z ≠ 0 → evalG (fun d => f (d+1)) z = 0 := by
        intro z hz
        have hv := h z hz
        rw [evalG_shift hf, h0, zero_add] at hv
        exact (mul_eq_zero.mp hv).resolve_left hz
      exact ih (isGood_shift hf) hshift

/-- Two good coefficient sequences with the same evaluation everywhere are
equal. -/
theorem evalG_coeff_unique {f g : ℕ → ℤ_[p]} (hf : IsGood f) (hg : IsGood g)
    (h : ∀ z : ℤ_[p], evalG f z = evalG g z) (d : ℕ) : f d = g d := by
  have hz : ∀ z : ℤ_[p], z ≠ 0 → evalG (fun e => f e - g e) z = 0 := by
    intro z _
    rw [evalG_sub hf hg, h z, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_evalG_vanishing d (isGood_sub hf hg) hz)

end CoeffUniqueness

section Bilateral
variable {p : ℕ} [Fact p.Prime]

/-- Summability from *eventual* divisibility: the first `c` terms are
irrelevant. -/
lemma summable_of_dvd_pow_shift {c : ℕ} {g : ℕ → ℤ_[p]}
    (hg : ∀ j, (p : ℤ_[p])^(j - c) ∣ g j) : Summable g := by
  refine (summable_nat_add_iff c).mp
    (summable_of_dvd_pow (g := fun j => g (j + c)) ?_)
  intro j
  have h := hg (j + c)
  rwa [show j + c - c = j from by omega] at h

/-- **Lemma 4a's coefficient condition, in the form the proof needs.**  A
bilateral coefficient sequence `f : ℤ → ℤ_[p]` satisfies `IsBil k` when its
coefficient in degree `n` is divisible by `p^(2n-k)`: integral in every negative
degree, and good up to the defect `k` in the nonnegative ones.  This implies
Lemma 4a's `v_p(a_j) - j → +∞`, and it is closed under the two convolutions
below, the defect adding.  Restricting to integral coefficients costs nothing
for Lemma 4: there the substitution `z ↦ p^2 z` pays for every denominator. -/
def IsBil (k : ℕ) (f : ℤ → ℤ_[p]) : Prop :=
  ∀ n : ℤ, (p : ℤ_[p])^((2*n - (k : ℤ)).toNat) ∣ f n

lemma isBil_mono {k k' : ℕ} (h : k ≤ k') {f : ℤ → ℤ_[p]} (hf : IsBil k f) :
    IsBil k' f := fun n => dvd_trans (pow_dvd_pow _ (by omega)) (hf n)

lemma isBil_sub {k : ℕ} {f g : ℤ → ℤ_[p]} (hf : IsBil k f) (hg : IsBil k g) :
    IsBil k (fun n => f n - g n) := fun n => dvd_sub (hf n) (hg n)

lemma isBil_scalar {k : ℕ} (a : ℤ_[p]) {f : ℤ → ℤ_[p]} (hf : IsBil k f) :
    IsBil k (fun n => a * f n) := fun n => (hf n).mul_left a

/-- **Uniqueness in the bilateral setting.**  A sequence satisfying Lemma 4a's
condition together with the homogeneous recursion `D_{n+1} = u D_n` for a unit
`u`, at *every* integer degree, vanishes identically: all its coefficients have
the same norm, while the condition forces the norm in degree `n` to tend to `0`
as `n → +∞`.  This is what replaces the ring structure of Lemma 4a in
identifying coefficient sequences: a bilateral product of a numerator with
inverse factors is pinned down by its recursions, not by multiplication. -/
lemma eq_zero_of_isBil_geom {k : ℕ} {D : ℤ → ℤ_[p]} (hD : IsBil k D) {u : ℤ_[p]}
    (hu : ‖u‖ = 1) (hrec : ∀ n : ℤ, D (n+1) = u * D n) (n : ℤ) : D n = 0 := by
  have hinv : u * u.inv = 1 := PadicInt.mul_inv hu
  have hpow : ∀ m : ℕ, D (n + m) = u^m * D n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hidx : (n + ((m+1 : ℕ) : ℤ)) = (n + (m : ℤ)) + 1 := by push_cast; ring
        rw [hidx, hrec (n + m), ih, pow_succ]
        ring
  refine eq_of_forall_dvd_sub fun e => ?_
  rw [sub_zero]
  set m : ℕ := e + k + 2 * n.natAbs with hm
  have hcancel : (u.inv)^m * u^m = 1 := by rw [← mul_pow, mul_comm, hinv, one_pow]
  have h2 : (u.inv)^m * D (n + m) = D n := by
    rw [hpow m, ← mul_assoc, hcancel, one_mul]
  rw [← h2]
  refine dvd_trans (pow_dvd_pow _ ?_) ((hD (n + m)).mul_left _)
  omega

/-- Convolution of a bilateral sequence with a series supported in *nonpositive*
degrees (`b j` is the coefficient of `z^(-j)`).  Only `ℕ`-indexed sums occur, so
no two-sided summability is needed. -/
noncomputable def mulNeg (f : ℤ → ℤ_[p]) (b : ℕ → ℤ_[p]) (n : ℤ) : ℤ_[p] :=
  ∑' j : ℕ, f (n + j) * b j

lemma hasSum_mulNeg {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) (b : ℕ → ℤ_[p])
    (n : ℤ) : HasSum (fun j : ℕ => f (n + j) * b j) (mulNeg f b n) := by
  refine (summable_of_dvd_pow_shift (c := k + 2 * n.natAbs) ?_).hasSum
  intro j
  refine dvd_trans (pow_dvd_pow _ ?_) ((hf (n + j)).mul_right _)
  omega

lemma isBil_mulNeg {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) (b : ℕ → ℤ_[p]) :
    IsBil k (mulNeg f b) := by
  intro n
  refine dvd_hasSum (hasSum_mulNeg hf b n) fun j => ?_
  refine dvd_trans (pow_dvd_pow _ ?_) ((hf (n + j)).mul_right _)
  omega

/-- The geometric tail of the nonpositive expansion, at integer degrees. -/
noncomputable def negTailZ (f : ℤ → ℤ_[p]) (a : ℤ_[p]) (n : ℤ) : ℤ_[p] :=
  ∑' j : ℕ, f (n + 1 + j) * (a^2)^j

lemma hasSum_negTailZ {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) (a : ℤ_[p])
    (n : ℤ) :
    HasSum (fun j : ℕ => f (n + 1 + j) * (a^2)^j) (negTailZ f a n) := by
  refine (summable_of_dvd_pow_shift (c := k + 2 * (n+1).natAbs) ?_).hasSum
  intro j
  refine dvd_trans (pow_dvd_pow _ ?_) ((hf (n + 1 + j)).mul_right _)
  omega

lemma negTailZ_succ {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) (a : ℤ_[p]) (n : ℤ) :
    negTailZ f a n = f (n+1) + a^2 * negTailZ f a (n+1) := by
  have h := hasSum_negTailZ hf a n
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, add_zero, pow_zero, mul_one] at h
  have h2 : HasSum (fun i : ℕ => f (n+1+((i+1 : ℕ) : ℤ)) * (a^2)^(i+1))
      (a^2 * negTailZ f a (n+1)) := by
    refine ((hasSum_negTailZ hf a (n+1)).mul_left (a^2)).congr_fun fun i => ?_
    have hidx : n + 1 + ((i+1 : ℕ) : ℤ) = n + 1 + 1 + (i : ℤ) := by push_cast; ring
    rw [hidx, pow_succ]
    ring
  have h3 := h.unique h2
  linear_combination h3

lemma mulNeg_negInv {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) (a : ℤ_[p]) (n : ℤ) :
    mulNeg f (negInv a) n = -(a^2) * negTailZ f a n := by
  have h := hasSum_mulNeg hf (negInv a) n
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, add_zero, negInv_zero, mul_zero, sub_zero] at h
  have h2 : HasSum (fun i : ℕ => f (n+((i+1 : ℕ) : ℤ)) * negInv a (i+1))
      (-(a^2) * negTailZ f a n) := by
    refine ((hasSum_negTailZ hf a n).mul_left (-(a^2))).congr_fun fun i => ?_
    have hidx : n + ((i+1 : ℕ) : ℤ) = n + 1 + (i : ℤ) := by push_cast; ring
    rw [negInv_succ, hidx, pow_succ]
    ring
  exact h.unique h2

/-- **The nonpositive expansion inverts its factor at every integer degree.**
This is `tailPair_negInv_rec` for bilateral sequences, and unlike the one-sided
version it holds in the negative degrees too — which is exactly what makes the
recursion pin the sequence down by `eq_zero_of_isBil_geom`. -/
theorem mulNeg_negInv_rec {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) {a : ℤ_[p]}
    (ha : ‖a‖ = 1) (n : ℤ) :
    mulNeg f (negInv a) (n+1) - (a.inv)^2 * mulNeg f (negInv a) n = f (n+1) := by
  have hinv : a * a.inv = 1 := PadicInt.mul_inv ha
  rw [mulNeg_negInv hf, mulNeg_negInv hf, negTailZ_succ hf a n]
  linear_combination
    ((f (n+1) + a^2 * negTailZ f a (n+1)) * (a * a.inv + 1)) * hinv

/-- Convolution of a bilateral sequence with a good series supported in
*nonnegative* degrees. -/
noncomputable def mulPos (f : ℤ → ℤ_[p]) (c : ℕ → ℤ_[p]) (n : ℤ) : ℤ_[p] :=
  ∑' j : ℕ, f (n - j) * c j

lemma hasSum_mulPos {c : ℕ → ℤ_[p]} (hc : IsGood c) (f : ℤ → ℤ_[p]) (n : ℤ) :
    HasSum (fun j : ℕ => f (n - j) * c j) (mulPos f c n) := by
  refine (summable_of_dvd_pow (g := fun j : ℕ => f (n - j) * c j) ?_).hasSum
  intro j
  exact dvd_trans (pow_dvd_pow _ (by omega : j ≤ 2*j)) ((hc j).mul_left _)

lemma isBil_mulPos {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) {c : ℕ → ℤ_[p]}
    (hc : IsGood c) : IsBil k (mulPos f c) := by
  intro n
  refine dvd_hasSum (hasSum_mulPos hc f n) fun j => ?_
  have h := mul_dvd_mul (hf (n - j)) (hc j)
  rw [← pow_add] at h
  exact dvd_trans (pow_dvd_pow _ (by omega)) h

/-- **The positive expansion inverts its factor at every integer degree**, the
companion of `mulNeg_negInv_rec` for the denominators prime to `p`. -/
theorem mulPos_posInv_rec {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) (c : ℤ_[p])
    (n : ℤ) :
    mulPos f (posInv c) n - ((p : ℤ_[p])^2 * c.inv^2) * mulPos f (posInv c) (n-1)
      = f n := by
  have h := hasSum_mulPos (isGood_posInv c) f n
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h
  simp only [Nat.cast_zero, sub_zero, posInv_zero, mul_one] at h
  have h2 : HasSum (fun i : ℕ => f (n - ((i+1 : ℕ) : ℤ)) * posInv c (i+1))
      (((p : ℤ_[p])^2 * c.inv^2) * mulPos f (posInv c) (n-1)) := by
    refine ((hasSum_mulPos (isGood_posInv c) f (n-1)).mul_left _).congr_fun fun i => ?_
    have hidx : n - ((i+1 : ℕ) : ℤ) = n - 1 - (i : ℤ) := by push_cast; ring
    simp only [posInv]
    rw [hidx, pow_succ]
    ring
  have h3 := h.unique h2
  linear_combination h3

/-- A one-sided sequence read as a bilateral one, extended by zero. -/
noncomputable def ofGood (f : ℕ → ℤ_[p]) : ℤ → ℤ_[p] :=
  fun n => if 0 ≤ n then f n.toNat else 0

@[simp] lemma ofGood_natCast (f : ℕ → ℤ_[p]) (d : ℕ) :
    ofGood f (d : ℤ) = f d := by
  rw [ofGood, if_pos (by omega : (0 : ℤ) ≤ (d : ℤ))]
  simp

lemma isBil_ofGood {f : ℕ → ℤ_[p]} (hf : IsGood f) : IsBil 0 (ofGood f) := by
  intro n
  by_cases h : 0 ≤ n
  · have hval : ofGood f n = f n.toNat := by rw [ofGood, if_pos h]
    rw [hval, show (2*n - ((0 : ℕ) : ℤ)).toNat = 2*n.toNat from by omega]
    exact hf n.toNat
  · have hval : ofGood f n = 0 := by rw [ofGood, if_neg h]
    rw [hval]
    exact dvd_zero _

/-- **The bridge between the two layers.**  In nonnegative degrees the bilateral
product with a nonpositive expansion is the one-sided mixed product `tailPair`,
so every estimate already proved for `tailPair` and `pairProd` — the degree
counts, the error comparisons, Lemma 4's term bound — applies verbatim to the
bilateral objects. -/
lemma mulNeg_ofGood (f b : ℕ → ℤ_[p]) (d : ℕ) :
    mulNeg (ofGood f) b (d : ℤ) = tailPair f b d := by
  unfold mulNeg tailPair
  refine tsum_congr fun j => ?_
  rw [show ((d : ℤ) + (j : ℤ)) = ((d + j : ℕ) : ℤ) from by push_cast; ring,
    ofGood_natCast]

/-- Multiplication of a bilateral sequence by the linear polynomial `1 - u z`,
where `u = 1/a^2` or `u = p^2/c^2` is the reciprocal node of a denominator
factor.  This is a *finite* operation: no convergence is involved, so it is
available for every sequence. -/
noncomputable def mulLin (u : ℤ_[p]) (X : ℤ → ℤ_[p]) : ℤ → ℤ_[p] :=
  fun n => X n - u * X (n-1)

lemma mulLin_sub (u : ℤ_[p]) (X Y : ℤ → ℤ_[p]) (n : ℤ) :
    mulLin u (fun m => X m - Y m) n = mulLin u X n - mulLin u Y n := by
  simp only [mulLin]
  ring

lemma mulLin_comm (u v : ℤ_[p]) (X : ℤ → ℤ_[p]) (n : ℤ) :
    mulLin u (mulLin v X) n = mulLin v (mulLin u X) n := by
  simp only [mulLin]
  ring

/-- Clearing one denominator costs two in the defect of Lemma 4a's condition. -/
lemma isBil_mulLin {k : ℕ} (u : ℤ_[p]) {X : ℤ → ℤ_[p]} (hX : IsBil k X) :
    IsBil (k+2) (mulLin u X) := by
  intro n
  refine dvd_sub (dvd_trans (pow_dvd_pow _ (by omega)) (hX n)) ?_
  exact dvd_trans (pow_dvd_pow _ (by omega)) ((hX (n-1)).mul_left u)

/-- **Dividing by a factor with a unit node is unambiguous.**  Two sequences
satisfying Lemma 4a's condition with the same product against `1 - u z`, for a
unit `u`, coincide.  With `u = 1/a^2` and `‖a‖ = 1` this is the uniqueness of the
nonpositive expansion used at the denominators of `B_m` prime to `p`. -/
lemma eq_of_mulLin_eq_unit {k : ℕ} {X Y : ℤ → ℤ_[p]} (hX : IsBil k X)
    (hY : IsBil k Y) {u : ℤ_[p]} (hu : ‖u‖ = 1)
    (h : ∀ n, mulLin u X n = mulLin u Y n) (n : ℤ) : X n = Y n := by
  have hrec : ∀ m : ℤ, (fun e => X e - Y e) (m+1) = u * (fun e => X e - Y e) m := by
    intro m
    have hm := h (m+1)
    simp only [mulLin, show m+1-1 = m from by ring] at hm
    show X (m+1) - Y (m+1) = u * (X m - Y m)
    linear_combination hm
  exact sub_eq_zero.mp (eq_zero_of_isBil_geom (isBil_sub hX hY) hu hrec n)

/-- **Dividing by a factor with a non-unit reciprocal node is unambiguous**, and
here not even Lemma 4a's condition is needed: integrality suffices, because the
recursion run downwards multiplies by `u` at every step.  With `u = p^2/c^2` and
`‖c‖ = 1` this is the uniqueness of the positive expansion used at the
denominators prime to `p`. -/
lemma eq_of_mulLin_eq_dvd {X Y : ℤ → ℤ_[p]} {u : ℤ_[p]} (hu : (p : ℤ_[p]) ∣ u)
    (h : ∀ n, mulLin u X n = mulLin u Y n) (n : ℤ) : X n = Y n := by
  have hrec : ∀ m : ℤ, X m - Y m = u * (X (m-1) - Y (m-1)) := by
    intro m
    have hm := h m
    simp only [mulLin] at hm
    linear_combination hm
  have hpow : ∀ j : ℕ, ∀ m : ℤ, X m - Y m = u^j * (X (m - j) - Y (m - j)) := by
    intro j
    induction j with
    | zero => intro m; simp
    | succ j ih =>
        intro m
        have hidx : m - ((j+1 : ℕ) : ℤ) = (m - (j : ℤ)) - 1 := by push_cast; ring
        rw [hidx, pow_succ, ih m, hrec (m - (j : ℤ))]
        ring
  refine sub_eq_zero.mp (eq_of_forall_dvd_sub fun e => ?_)
  rw [sub_zero, hpow e n]
  exact ((pow_dvd_pow_of_dvd hu e).mul_right _)

/-- `(1 - z/a^2) · (f · (1 - z/a^2)^{-1}) = f`, at every integer degree. -/
lemma mulLin_mulNeg_negInv {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) {a : ℤ_[p]}
    (ha : ‖a‖ = 1) (n : ℤ) :
    mulLin ((a.inv)^2) (mulNeg f (negInv a)) n = f n := by
  have h := mulNeg_negInv_rec hf ha (n-1)
  rw [show n-1+1 = n from by ring] at h
  simpa only [mulLin] using h

/-- `(1 - p^2 z/c^2) · (f · (1 - p^2 z/c^2)^{-1}) = f`, at every integer
degree. -/
lemma mulLin_mulPos_posInv {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f) (c : ℤ_[p])
    (n : ℤ) :
    mulLin ((p : ℤ_[p])^2 * c.inv^2) (mulPos f (posInv c)) n = f n := by
  simpa only [mulLin] using mulPos_posInv_rec hf c n

/-- Multiplication of a bilateral sequence by a general integral linear factor
`b - w z`.  Every denominator of Lemmas 4 and 5 appears in this cleared shape:
`a^2 - z` for the factors of `B_m` (whose nodes `a = 2i-1` may be divisible by
`p`, so that `1 - z/a^2` itself is not integral) and `c^2 - p^2 z` for the
factors of `D_N(p^2 z)` prime to `p`. -/
noncomputable def mulLinG (b w : ℤ_[p]) (X : ℤ → ℤ_[p]) : ℤ → ℤ_[p] :=
  fun n => b * X n - w * X (n-1)

lemma mulLinG_sub (b w : ℤ_[p]) (X Y : ℤ → ℤ_[p]) (n : ℤ) :
    mulLinG b w (fun m => X m - Y m) n = mulLinG b w X n - mulLinG b w Y n := by
  simp only [mulLinG]
  ring

lemma mulLinG_comm (b w b' w' : ℤ_[p]) (X : ℤ → ℤ_[p]) (n : ℤ) :
    mulLinG b w (mulLinG b' w' X) n = mulLinG b' w' (mulLinG b w X) n := by
  simp only [mulLinG]
  ring

lemma isBil_mulLinG {k : ℕ} (b w : ℤ_[p]) {X : ℤ → ℤ_[p]} (hX : IsBil k X) :
    IsBil (k+2) (mulLinG b w X) := by
  intro n
  refine dvd_sub (dvd_trans (pow_dvd_pow _ (by omega)) ((hX n).mul_left b)) ?_
  exact dvd_trans (pow_dvd_pow _ (by omega)) ((hX (n-1)).mul_left w)

/-- **Clearing a factor `b - w z` with `w` a unit is injective** on sequences
satisfying Lemma 4a's condition: the homogeneous recursion expresses the
coefficient in degree `n` as an integral multiple of the one in degree `n+m`,
whose norm tends to `0`.  With `w = 1` and `b = a^2` this covers every factor of
`B_m`, including the nodes divisible by `p`. -/
lemma eq_of_mulLinG_eq_unit {k : ℕ} {X Y : ℤ → ℤ_[p]} (hX : IsBil k X)
    (hY : IsBil k Y) {b w : ℤ_[p]} (hw : ‖w‖ = 1)
    (h : ∀ n, mulLinG b w X n = mulLinG b w Y n) (n : ℤ) : X n = Y n := by
  have hinv : w * w.inv = 1 := PadicInt.mul_inv hw
  set D : ℤ → ℤ_[p] := fun m => X m - Y m with hD
  have hDbil : IsBil k D := isBil_sub hX hY
  have hstep : ∀ m : ℤ, D m = (w.inv * b) * D (m+1) := by
    intro m
    have hm := h (m+1)
    simp only [mulLinG, show m+1-1 = m from by ring] at hm
    show X m - Y m = (w.inv * b) * (X (m+1) - Y (m+1))
    linear_combination (-w.inv) * hm - (X m - Y m) * hinv
  have hpow : ∀ j : ℕ, ∀ m : ℤ, D m = (w.inv * b)^j * D (m + j) := by
    intro j
    induction j with
    | zero => intro m; simp
    | succ j ih =>
        intro m
        have hidx : m + ((j+1 : ℕ) : ℤ) = (m+1) + (j : ℤ) := by push_cast; ring
        rw [hidx, pow_succ, hstep m, ih (m+1)]
        ring
  refine sub_eq_zero.mp (eq_of_forall_dvd_sub fun e => ?_)
  rw [sub_zero]
  show (p : ℤ_[p])^e ∣ D n
  set j : ℕ := e + k + 2 * n.natAbs with hj
  rw [hpow j n]
  refine dvd_trans (pow_dvd_pow _ ?_) ((hDbil (n + j)).mul_left _)
  omega

/-- **Clearing a factor `b - w z` with `b` a unit and `p ∣ w` is injective**, and
needs only integrality: run upwards, the homogeneous recursion gains a power of
`p` at every step.  With `b = c^2` and `w = p^2` this is the uniqueness of the
positive expansion at the denominators prime to `p`, where the nonpositive
expansion would not be integral. -/
lemma eq_of_mulLinG_eq_dvd {X Y : ℤ → ℤ_[p]} {b w : ℤ_[p]} (hb : ‖b‖ = 1)
    (hw : (p : ℤ_[p]) ∣ w)
    (h : ∀ n, mulLinG b w X n = mulLinG b w Y n) (n : ℤ) : X n = Y n := by
  have hinv : b * b.inv = 1 := PadicInt.mul_inv hb
  set D : ℤ → ℤ_[p] := fun m => X m - Y m with hD
  have hstep : ∀ m : ℤ, D m = (b.inv * w) * D (m-1) := by
    intro m
    have hm := h m
    simp only [mulLinG] at hm
    show X m - Y m = (b.inv * w) * (X (m-1) - Y (m-1))
    linear_combination b.inv * hm - (X m - Y m) * hinv
  have hpow : ∀ j : ℕ, ∀ m : ℤ, D m = (b.inv * w)^j * D (m - j) := by
    intro j
    induction j with
    | zero => intro m; simp
    | succ j ih =>
        intro m
        have hidx : m - ((j+1 : ℕ) : ℤ) = (m-1) - (j : ℤ) := by push_cast; ring
        rw [hidx, pow_succ, hstep m, ih (m-1)]
        ring
  refine sub_eq_zero.mp (eq_of_forall_dvd_sub fun e => ?_)
  rw [sub_zero]
  show (p : ℤ_[p])^e ∣ D n
  rw [hpow e n]
  exact (pow_dvd_pow_of_dvd (hw.mul_left _) e).mul_right _

/-- **The nonpositive expansion inverts the cleared factor `a^2 - z`**, for
*every* integral node `a`, unit or not: `(a^2 - z)·(f·(1-z/a^2)^{-1}) = a^2 f`.
This is the form Lemma 5 needs at the denominators of `B_m`, where `a = 2i-1`
can be a multiple of `p`. -/
theorem mulLinG_mulNeg_negInv {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f)
    (a : ℤ_[p]) (n : ℤ) :
    mulLinG (a^2) 1 (mulNeg f (negInv a)) n = a^2 * f n := by
  have h := negTailZ_succ hf a (n-1)
  rw [show n-1+1 = n from by ring] at h
  simp only [mulLinG, mulNeg_negInv hf]
  rw [h]
  ring

/-- **The positive expansion inverts the cleared factor `c^2 - p^2 z`** for a
unit node `c`. -/
theorem mulLinG_mulPos_posInv {k : ℕ} {f : ℤ → ℤ_[p]} (hf : IsBil k f)
    {c : ℤ_[p]} (hc : ‖c‖ = 1) (n : ℤ) :
    mulLinG (c^2) ((p : ℤ_[p])^2) (mulPos f (posInv c)) n = c^2 * f n := by
  have hinv : c * c.inv = 1 := PadicInt.mul_inv hc
  have h := mulPos_posInv_rec hf c n
  simp only [mulLinG]
  linear_combination c^2 * h
    + ((p : ℤ_[p])^2 * mulPos f (posInv c) (n-1) * (c * c.inv + 1)) * hinv

/-- A cleared linear factor `b - w z` that can be divided out: either its
`z`-coefficient `w` is a unit (the factors `a^2 - z` of `B_m`, any node), or the
factor is `c^2 - p^2 z` with a unit `c` (the factors of `D_N(p^2z)` prime to
`p`). -/
def Clearable (bw : ℤ_[p] × ℤ_[p]) : Prop :=
  ‖bw.2‖ = 1 ∨ (‖bw.1‖ = 1 ∧ (p : ℤ_[p]) ∣ bw.2)

/-- Multiplication by a whole list of cleared linear factors. -/
noncomputable def clearAll (L : List (ℤ_[p] × ℤ_[p])) (X : ℤ → ℤ_[p]) :
    ℤ → ℤ_[p] :=
  L.foldr (fun bw Y => mulLinG bw.1 bw.2 Y) X

@[simp] lemma clearAll_nil (X : ℤ → ℤ_[p]) : clearAll [] X = X := rfl

@[simp] lemma clearAll_cons (bw : ℤ_[p] × ℤ_[p]) (L : List (ℤ_[p] × ℤ_[p]))
    (X : ℤ → ℤ_[p]) :
    clearAll (bw :: L) X = mulLinG bw.1 bw.2 (clearAll L X) := rfl

lemma isBil_clearAll {k : ℕ} (L : List (ℤ_[p] × ℤ_[p])) {X : ℤ → ℤ_[p]}
    (hX : IsBil k X) : IsBil (k + 2 * L.length) (clearAll L X) := by
  induction L with
  | nil => simpa using hX
  | cons bw L ih =>
      rw [clearAll_cons]
      refine isBil_mono ?_ (isBil_mulLinG bw.1 bw.2 ih)
      simp [List.length_cons]
      omega

/-- **Lemma 4a's "clear the denominators and multiply back", as a theorem.**
Two sequences satisfying Lemma 4a's condition whose products with the same list
of cleared denominators agree are equal.  Together with the two inversion
identities (`mulLinG_mulNeg_negInv`, `mulLinG_mulPos_posInv`), which construct
such a product for each factor, this replaces the bilateral series *ring* of
Lemma 4a: every rational identity whose denominators are of the two kinds
occurring in Lemmas 4 and 5 can be cleared and divided back, with no appeal to
associativity of a bilateral convolution. -/
theorem eq_of_clearAll_eq {k : ℕ} (L : List (ℤ_[p] × ℤ_[p]))
    (hL : ∀ bw ∈ L, Clearable bw) {X Y : ℤ → ℤ_[p]} (hX : IsBil k X)
    (hY : IsBil k Y) (h : ∀ n, clearAll L X n = clearAll L Y n) :
    ∀ n, X n = Y n := by
  induction L with
  | nil => exact fun n => h n
  | cons bw L ih =>
      refine ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)) fun n => ?_
      have h' : ∀ m, mulLinG bw.1 bw.2 (clearAll L X) m
          = mulLinG bw.1 bw.2 (clearAll L Y) m := fun m => h m
      rcases hL bw (by simp) with hw | ⟨hb, hw⟩
      · exact eq_of_mulLinG_eq_unit (isBil_clearAll L hX) (isBil_clearAll L hY)
          hw h' n
      · exact eq_of_mulLinG_eq_dvd hb hw h' n

@[simp] lemma ofGood_of_neg (f : ℕ → ℤ_[p]) {n : ℤ} (hn : ¬ (0 : ℤ) ≤ n) :
    ofGood f n = 0 := by rw [ofGood, if_neg hn]

/-- **The positive expansion preserves one-sidedness**: convolving a sequence
supported in nonnegative degrees with a good series supported there is again the
one-sided convolution `conv`. -/
lemma mulPos_ofGood {c : ℕ → ℤ_[p]} (hc : IsGood c) (f : ℕ → ℤ_[p]) (n : ℤ) :
    mulPos (ofGood f) c n = ofGood (conv c f) n := by
  by_cases hn : 0 ≤ n
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = (d : ℤ) := ⟨n.toNat, by omega⟩
    rw [ofGood_natCast]
    refine (hasSum_mulPos hc (ofGood f) (d : ℤ)).unique ?_
    have hzero : ∀ j ∉ Finset.range (d+1), ofGood f ((d : ℤ) - j) * c j = 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [ofGood_of_neg f (by omega : ¬ (0 : ℤ) ≤ (d : ℤ) - j), zero_mul]
    have hfin : HasSum (fun j : ℕ => ofGood f ((d : ℤ) - j) * c j)
        (∑ j ∈ Finset.range (d+1), ofGood f ((d : ℤ) - j) * c j) :=
      hasSum_sum_of_ne_finset_zero hzero
    have heq : ∑ j ∈ Finset.range (d+1), ofGood f ((d : ℤ) - j) * c j
        = conv c f d := by
      unfold conv
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [show ((d : ℤ) - j) = ((d - j : ℕ) : ℤ) from by push_cast; omega,
        ofGood_natCast]
      ring
    rwa [heq] at hfin
  · have hz : ∀ j : ℕ, ofGood f (n - j) * c j = 0 := by
      intro j
      rw [ofGood_of_neg f (by omega : ¬ (0 : ℤ) ≤ n - j), zero_mul]
    have h0 : mulPos (ofGood f) c n = 0 := by
      unfold mulPos
      rw [tsum_congr hz, tsum_zero]
    rw [h0, ofGood_of_neg _ hn]

lemma mulLinG_scalar (b w a : ℤ_[p]) (X : ℤ → ℤ_[p]) (n : ℤ) :
    mulLinG b w (fun m => a * X m) n = a * mulLinG b w X n := by
  simp only [mulLinG]
  ring

/-- Pointwise equal sequences have pointwise equal products with a factor. -/
lemma mulLinG_congr {b w : ℤ_[p]} {X Y : ℤ → ℤ_[p]} (h : ∀ n, X n = Y n) (n : ℤ) :
    mulLinG b w X n = mulLinG b w Y n := by
  simp only [mulLinG, h]

lemma clearAll_congr (L : List (ℤ_[p] × ℤ_[p])) {X Y : ℤ → ℤ_[p]}
    (h : ∀ n, X n = Y n) (n : ℤ) : clearAll L X n = clearAll L Y n := by
  induction L generalizing n with
  | nil => exact h n
  | cons bw L ih => exact mulLinG_congr (fun m => ih m) n

lemma clearAll_scalar (L : List (ℤ_[p] × ℤ_[p])) (a : ℤ_[p]) (X : ℤ → ℤ_[p])
    (n : ℤ) : clearAll L (fun m => a * X m) n = a * clearAll L X n := by
  induction L generalizing n with
  | nil => rfl
  | cons bw L ih =>
      rw [clearAll_cons, clearAll_cons, ← mulLinG_scalar]
      exact mulLinG_congr (fun m => ih m) n

lemma mulLinG_clearAll (b w : ℤ_[p]) (L : List (ℤ_[p] × ℤ_[p])) (X : ℤ → ℤ_[p])
    (n : ℤ) :
    mulLinG b w (clearAll L X) n = clearAll L (mulLinG b w X) n := by
  induction L generalizing n with
  | nil => rfl
  | cons bw' L ih =>
      rw [clearAll_cons, clearAll_cons, mulLinG_comm]
      exact mulLinG_congr (fun m => ih m) n

/-- One denominator of Lemma 4, together with the choice of expansion: `true`
selects the positive expansion at a unit node `c` (the factors prime to `p`),
`false` the nonpositive expansion at a node `a` (the factors divisible by
`p`). -/
noncomputable def expandOne (bc : Bool × ℤ_[p]) (X : ℤ → ℤ_[p]) : ℤ → ℤ_[p] :=
  if bc.1 then mulPos X (posInv bc.2) else mulNeg X (negInv bc.2)

/-- The cleared factor that the chosen expansion inverts. -/
noncomputable def expandFactor (bc : Bool × ℤ_[p]) : ℤ_[p] × ℤ_[p] :=
  if bc.1 then (bc.2^2, (p : ℤ_[p])^2) else (bc.2^2, 1)

noncomputable def expandAll (L : List (Bool × ℤ_[p])) (X : ℤ → ℤ_[p]) : ℤ → ℤ_[p] :=
  L.foldr expandOne X

@[simp] lemma expandAll_nil (X : ℤ → ℤ_[p]) : expandAll [] X = X := rfl

@[simp] lemma expandAll_cons (bc : Bool × ℤ_[p]) (L : List (Bool × ℤ_[p]))
    (X : ℤ → ℤ_[p]) : expandAll (bc :: L) X = expandOne bc (expandAll L X) := rfl

lemma isBil_expandOne {k : ℕ} (bc : Bool × ℤ_[p]) {X : ℤ → ℤ_[p]}
    (hX : IsBil k X) : IsBil k (expandOne bc X) := by
  rw [expandOne]
  split
  · exact isBil_mulPos hX (isGood_posInv bc.2)
  · exact isBil_mulNeg hX (negInv bc.2)

lemma isBil_expandAll {k : ℕ} (L : List (Bool × ℤ_[p])) {X : ℤ → ℤ_[p]}
    (hX : IsBil k X) : IsBil k (expandAll L X) := by
  induction L with
  | nil => exact hX
  | cons bc L ih => exact isBil_expandOne bc ih

/-- Every factor Lemma 4 divides by is `Clearable`. -/
lemma clearable_expandFactor (bc : Bool × ℤ_[p]) (hc : bc.1 = true → ‖bc.2‖ = 1) :
    Clearable (expandFactor bc) := by
  rw [expandFactor]
  by_cases h : bc.1 = true
  · rw [if_pos h]
    refine Or.inr ⟨?_, dvd_pow_self _ (by omega)⟩
    rw [norm_pow, hc h, one_pow]
  · rw [if_neg h]
    exact Or.inl (by simp)

/-- **Multiplying the expansion back by its factor returns the numerator**, for
one factor at a time. -/
lemma clearOne_expandOne {k : ℕ} (bc : Bool × ℤ_[p]) {X : ℤ → ℤ_[p]}
    (hX : IsBil k X) (hc : bc.1 = true → ‖bc.2‖ = 1) (n : ℤ) :
    mulLinG (expandFactor bc).1 (expandFactor bc).2 (expandOne bc X) n
      = bc.2^2 * X n := by
  rw [expandFactor, expandOne]
  by_cases h : bc.1 = true
  · rw [if_pos h, if_pos h]
    exact mulLinG_mulPos_posInv hX (hc h) n
  · rw [if_neg h, if_neg h]
    exact mulLinG_mulNeg_negInv hX bc.2 n

/-- **Lemma 4a's "multiply back", for a whole product of denominators.**  The
iterated expansion of a numerator satisfying Lemma 4a's condition, multiplied by
the list of cleared denominators it was built from, returns the numerator times
the product of the cleared constants.  With `eq_of_clearAll_eq` this is the full
strength of Lemma 4a that the proof uses: a rational function whose denominators
are of these two kinds has a *unique* coefficient sequence satisfying the
condition, and it is the iterated mixed product. -/
theorem clearAll_expandAll {k : ℕ} (L : List (Bool × ℤ_[p]))
    (hL : ∀ bc ∈ L, bc.1 = true → ‖bc.2‖ = 1) {X : ℤ → ℤ_[p]} (hX : IsBil k X)
    (n : ℤ) :
    clearAll (L.map expandFactor) (expandAll L X) n
      = (L.map (fun bc => bc.2^2)).prod * X n := by
  induction L generalizing n with
  | nil => simp
  | cons bc L ih =>
      have hmem : ∀ bc' ∈ L, bc'.1 = true → ‖bc'.2‖ = 1 :=
        fun bc' hbc' => hL bc' (List.mem_cons_of_mem _ hbc')
      have hbc : bc.1 = true → ‖bc.2‖ = 1 := hL bc (by simp)
      rw [List.map_cons, clearAll_cons, expandAll_cons,
        mulLinG_clearAll]
      have hstep : ∀ m : ℤ,
          mulLinG (expandFactor bc).1 (expandFactor bc).2
            (expandOne bc (expandAll L X)) m
            = bc.2^2 * expandAll L X m :=
        fun m => clearOne_expandOne bc (isBil_expandAll L hX) hbc m
      rw [clearAll_congr (L.map expandFactor) hstep n, clearAll_scalar,
        ih hmem n]
      simp [List.map_cons]
      ring

lemma expandOne_congr (bc : Bool × ℤ_[p]) {X Y : ℤ → ℤ_[p]} (h : ∀ n, X n = Y n)
    (n : ℤ) : expandOne bc X n = expandOne bc Y n := by
  rw [expandOne, expandOne]
  split
  · exact tsum_congr fun j => by rw [h]
  · exact tsum_congr fun j => by rw [h]

lemma expandAll_congr (L : List (Bool × ℤ_[p])) {X Y : ℤ → ℤ_[p]}
    (h : ∀ n, X n = Y n) (n : ℤ) : expandAll L X n = expandAll L Y n := by
  induction L generalizing n with
  | nil => exact h n
  | cons bc L ih => exact expandOne_congr bc (fun m => ih m) n

lemma isBil_add {k : ℕ} {f g : ℤ → ℤ_[p]} (hf : IsBil k f) (hg : IsBil k g) :
    IsBil k (fun n => f n + g n) := fun n => dvd_add (hf n) (hg n)

lemma isBil_sum {k : ℕ} {ι : Type*} (S : Finset ι) (F : ι → ℤ → ℤ_[p])
    (hF : ∀ i ∈ S, IsBil k (F i)) : IsBil k (fun n => ∑ i ∈ S, F i n) :=
  fun n => Finset.dvd_sum fun i hi => hF i hi n

/-- The two convolutions are additive in the bilateral factor. -/
lemma mulNeg_sub {k : ℕ} {X Y : ℤ → ℤ_[p]} (hX : IsBil k X) (hY : IsBil k Y)
    (b : ℕ → ℤ_[p]) (n : ℤ) :
    mulNeg (fun m => X m - Y m) b n = mulNeg X b n - mulNeg Y b n := by
  refine (hasSum_mulNeg (isBil_sub hX hY) b n).unique ?_
  refine ((hasSum_mulNeg hX b n).sub (hasSum_mulNeg hY b n)).congr_fun fun j => ?_
  ring

lemma mulPos_sub {c : ℕ → ℤ_[p]} (hc : IsGood c) (X Y : ℤ → ℤ_[p]) (n : ℤ) :
    mulPos (fun m => X m - Y m) c n = mulPos X c n - mulPos Y c n := by
  refine (hasSum_mulPos hc _ n).unique ?_
  refine ((hasSum_mulPos hc X n).sub (hasSum_mulPos hc Y n)).congr_fun fun j => ?_
  ring

lemma mulNeg_scalar {k : ℕ} {X : ℤ → ℤ_[p]} (hX : IsBil k X) (a : ℤ_[p])
    (b : ℕ → ℤ_[p]) (n : ℤ) :
    mulNeg (fun m => a * X m) b n = a * mulNeg X b n := by
  refine (hasSum_mulNeg (isBil_scalar a hX) b n).unique ?_
  refine ((hasSum_mulNeg hX b n).mul_left a).congr_fun fun j => ?_
  ring

lemma mulPos_scalar {c : ℕ → ℤ_[p]} (hc : IsGood c) (a : ℤ_[p]) (X : ℤ → ℤ_[p])
    (n : ℤ) : mulPos (fun m => a * X m) c n = a * mulPos X c n := by
  refine (hasSum_mulPos hc _ n).unique ?_
  refine ((hasSum_mulPos hc X n).mul_left a).congr_fun fun j => ?_
  ring

lemma expandOne_sub {k : ℕ} (bc : Bool × ℤ_[p]) {X Y : ℤ → ℤ_[p]} (hX : IsBil k X)
    (hY : IsBil k Y) (n : ℤ) :
    expandOne bc (fun m => X m - Y m) n = expandOne bc X n - expandOne bc Y n := by
  rw [expandOne, expandOne, expandOne]
  split
  · exact mulPos_sub (isGood_posInv bc.2) X Y n
  · exact mulNeg_sub hX hY (negInv bc.2) n

lemma expandOne_scalar {k : ℕ} (bc : Bool × ℤ_[p]) (a : ℤ_[p]) {X : ℤ → ℤ_[p]}
    (hX : IsBil k X) (n : ℤ) :
    expandOne bc (fun m => a * X m) n = a * expandOne bc X n := by
  rw [expandOne, expandOne]
  split
  · exact mulPos_scalar (isGood_posInv bc.2) a X n
  · exact mulNeg_scalar hX a (negInv bc.2) n

/-- The iterated expansion is additive: the difference of the two reversed sums
of Lemma 4 can be expanded factorwise. -/
lemma expandAll_sub {k : ℕ} (L : List (Bool × ℤ_[p])) {X Y : ℤ → ℤ_[p]}
    (hX : IsBil k X) (hY : IsBil k Y) (n : ℤ) :
    expandAll L (fun m => X m - Y m) n = expandAll L X n - expandAll L Y n := by
  induction L generalizing n with
  | nil => rfl
  | cons bc L ih =>
      rw [expandAll_cons, expandAll_cons, expandAll_cons]
      rw [show expandOne bc (expandAll L fun m => X m - Y m) n
          = expandOne bc (fun m => expandAll L X m - expandAll L Y m) n from
        expandOne_congr bc (fun m => ih m) n]
      exact expandOne_sub bc (isBil_expandAll L hX) (isBil_expandAll L hY) n

lemma expandAll_scalar {k : ℕ} (L : List (Bool × ℤ_[p])) (a : ℤ_[p])
    {X : ℤ → ℤ_[p]} (hX : IsBil k X) (n : ℤ) :
    expandAll L (fun m => a * X m) n = a * expandAll L X n := by
  induction L generalizing n with
  | nil => rfl
  | cons bc L ih =>
      rw [expandAll_cons, expandAll_cons]
      rw [show expandOne bc (expandAll L fun m => a * X m) n
          = expandOne bc (fun m => a * expandAll L X m) n from
        expandOne_congr bc (fun m => ih m) n]
      exact expandOne_scalar bc a (isBil_expandAll L hX) n

lemma conv_comm (f g : ℕ → ℤ_[p]) (d : ℕ) : conv f g d = conv g f d := by
  unfold conv
  rw [← Finset.sum_range_reflect (fun i => g i * f (d - i)) (d+1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [show d + 1 - 1 - i = d - i from by omega, show d - (d - i) = i from by omega]
  ring

lemma expandAll_append (L₁ L₂ : List (Bool × ℤ_[p])) (X : ℤ → ℤ_[p]) :
    expandAll (L₁ ++ L₂) X = expandAll L₁ (expandAll L₂ X) := by
  unfold expandAll
  rw [List.foldr_append]

/-- The nonpositive expansions at the nodes `a_0, …, a_{l-1}`, ordered so that
the outermost factor is the last node — the order of `pairProd`. -/
def negList (a : ℕ → ℤ_[p]) : ℕ → List (Bool × ℤ_[p])
  | 0 => []
  | (l+1) => (false, a l) :: negList a l

/-- The positive expansions at the unit nodes `c_0, …, c_{l-1}`, in the order of
`posProd`. -/
def posList (c : ℕ → ℤ_[p]) : ℕ → List (Bool × ℤ_[p])
  | 0 => []
  | (l+1) => (true, c l) :: posList c l

@[simp] lemma negList_length (a : ℕ → ℤ_[p]) (l : ℕ) : (negList a l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [negList, List.length_cons, ih]

@[simp] lemma posList_length (c : ℕ → ℤ_[p]) (l : ℕ) : (posList c l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [posList, List.length_cons, ih]

lemma mem_negList (a : ℕ → ℤ_[p]) (l : ℕ) {bc : Bool × ℤ_[p]}
    (h : bc ∈ negList a l) : bc.1 = false := by
  induction l with
  | zero => simp [negList] at h
  | succ l ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · rfl
      · exact ih hm

lemma mem_posList (c : ℕ → ℤ_[p]) (l : ℕ) {bc : Bool × ℤ_[p]}
    (h : bc ∈ posList c l) : ∃ i, i < l ∧ bc = (true, c i) := by
  induction l with
  | zero => simp [posList] at h
  | succ l ih =>
      rcases List.mem_cons.mp h with rfl | hm
      · exact ⟨l, by omega, rfl⟩
      · obtain ⟨i, hi, hbc⟩ := ih hm
        exact ⟨i, by omega, hbc⟩

/-- **The nonpositive expansions, bilaterally, are the one-sided `pairProd` in
nonnegative degrees.**  So every estimate proved for `pairProd` — the degree
counts of `dvd_pairProd_strict`, the error comparison of `dvd_term_error_strict`
and Lemma 4's term bound — transfers to the bilateral products. -/
lemma expandAll_negList {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℕ → ℤ_[p]) :
    ∀ (l d : ℕ), expandAll (negList a l) (ofGood f) (d : ℤ) = pairProd f a l d := by
  intro l
  induction l with
  | zero => intro d; rw [negList, expandAll_nil, ofGood_natCast, pairProd_zero]
  | succ l ih =>
      intro d
      have h1 : expandAll (negList a (l+1)) (ofGood f) (d : ℤ)
          = mulNeg (expandAll (negList a l) (ofGood f)) (negInv (a l)) (d : ℤ) := by
        rw [negList, expandAll_cons, expandOne]
        simp
      rw [h1, pairProd_succ]
      unfold mulNeg tailPair
      refine tsum_congr fun j => ?_
      rw [show ((d : ℤ) + (j : ℤ)) = ((d + j : ℕ) : ℤ) from by push_cast; ring,
        ih (d + j)]

/-- The positive expansions, bilaterally, are the one-sided product `posProd`:
they keep the sequence supported in nonnegative degrees. -/
lemma expandAll_posList (c : ℕ → ℤ_[p]) :
    ∀ (l : ℕ) (n : ℤ), expandAll (posList c l) (ofGood (posProd c 0)) n
      = ofGood (posProd c l) n := by
  intro l
  induction l with
  | zero => intro n; rw [posList, expandAll_nil]
  | succ l ih =>
      intro n
      have h1 : expandAll (posList c (l+1)) (ofGood (posProd c 0)) n
          = mulPos (expandAll (posList c l) (ofGood (posProd c 0)))
              (posInv (c l)) n := by
        rw [posList, expandAll_cons, expandOne]
        simp
      have h2 : mulPos (expandAll (posList c l) (ofGood (posProd c 0)))
            (posInv (c l)) n
          = mulPos (ofGood (posProd c l)) (posInv (c l)) n := by
        unfold mulPos
        exact tsum_congr fun j => by rw [ih]
      have hfun : conv (posInv (c l)) (posProd c l) = posProd c (l+1) :=
        funext fun d => conv_comm _ _ d
      rw [h1, h2, mulPos_ofGood (isGood_posInv (c l)) (posProd c l) n, hfun]

/-- **The coefficient sequence of one reversed term of Lemma 4, bilaterally.**
Expanding the `j` denominators prime to `p` positively and the `q` denominators
divisible by `p` negatively, in that order, gives in nonnegative degrees exactly
the sequence `pairProd (posProd c j) a q` that `lemma4_term_error_expanded`
estimates. -/
theorem expandAll_mixed (a c : ℕ → ℤ_[p]) (q j d : ℕ) :
    expandAll (negList a q ++ posList c j) (ofGood (posProd c 0)) (d : ℤ)
      = pairProd (posProd c j) a q d := by
  rw [expandAll_append]
  rw [expandAll_congr (negList a q) (expandAll_posList c j) (d : ℤ)]
  exact expandAll_negList (isGood_posProd c j) a q d

/-- **Division at an integral root, bilaterally.**  Lemma 5a's coefficient
relations `f_0 = -a h_0`, `f_{k+1} = h_k - a h_{k+1}` say exactly that the
bilateral extension of `f` is the product of that of `h` with the cleared factor
`z - a`, whose `z`-coefficient is a unit and which is therefore `Clearable`. -/
lemma good_div_root_bil {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℤ_[p])
    (hroot : evalG f a = 0) :
    ∃ h : ℕ → ℤ_[p], IsGood h ∧
      (∀ w : ℤ_[p], evalG f w = (w - a) * evalG h w) ∧
      ∀ n : ℤ, ofGood f n = mulLinG (-a) (-1) (ofGood h) n := by
  have hs : HasSum (fun j : ℕ => f j * a^j) 0 := by
    have := hasSum_evalG hf a
    rwa [hroot] at this
  obtain ⟨h, hh, h0, hstep⟩ := good_div_root hf a hs
  refine ⟨h, hh, fun w => ?_, fun n => ?_⟩
  · have hH := hasSum_evalG hh w
    have h1 : HasSum (fun k : ℕ => w * (h k * w^k)) (w * evalG h w) := hH.mul_left w
    have h2 : HasSum (fun n : ℕ => h (n+1) * w^(n+1)) (evalG h w - h 0) := by
      have hx := (hasSum_nat_add_iff' (f := fun d : ℕ => h d * w^d) 1).mpr hH
      simpa [Finset.sum_range_one] using hx
    have h3 : HasSum (fun k : ℕ => f (k+1) * w^(k+1))
        (w * evalG h w - a * (evalG h w - h 0)) := by
      refine (h1.sub (h2.mul_left a)).congr_fun fun k => ?_
      rw [hstep k]
      ring
    have h4 : HasSum (fun d : ℕ => f d * w^d)
        ((w * evalG h w - a * (evalG h w - h 0)) + f 0) := by
      rw [← hasSum_nat_add_iff' 1]
      simpa [Finset.sum_range_one] using h3
    have h5 := (hasSum_evalG hf w).unique h4
    rw [h5, h0]
    ring
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn1 : ¬ (0 : ℤ) ≤ n := by omega
    have hn2 : ¬ (0 : ℤ) ≤ n - 1 := by omega
    simp only [mulLinG, ofGood, if_neg hn1, if_neg hn2]
    ring
  · have hn2 : ¬ (0 : ℤ) ≤ (0 : ℤ) - 1 := by omega
    simp only [mulLinG, ofGood, if_neg hn2, if_pos (le_refl (0 : ℤ))]
    simp only [Int.toNat_zero]
    rw [h0]
    ring
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = ((d : ℤ) + 1) := ⟨(n-1).toNat, by omega⟩
    have hidx : ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
    have hidx2 : ((d : ℤ) + 1) - 1 = ((d : ℕ) : ℤ) := by push_cast; ring
    simp only [mulLinG, hidx2]
    rw [hidx, ofGood_natCast, ofGood_natCast, ofGood_natCast, hstep d]
    ring

/-- The same over a finite set of roots: the bilateral extension of a good series
vanishing on `S` is the product of a good series with the `Clearable` factors
`z - a`, `a ∈ S`.  This is Lemma 5a iterated, in the form the division
uniqueness consumes. -/
lemma good_div_roots_bil (S : Finset ℤ_[p]) :
    ∀ {f : ℕ → ℤ_[p]}, IsGood f → (∀ a ∈ S, evalG f a = 0) →
      ∃ (h : ℕ → ℤ_[p]) (L : List (ℤ_[p] × ℤ_[p])), IsGood h ∧
        (∀ bw ∈ L, Clearable bw) ∧ L.length = S.card ∧
        ∀ n : ℤ, ofGood f n = clearAll L (ofGood h) n := by
  classical
  induction S using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, [], hf, by simp, by simp, fun n => rfl⟩
  | @insert a S ha ih =>
      intro f hf hroot
      obtain ⟨h₁, hh₁, hval, hfac⟩ :=
        good_div_root_bil hf a (hroot a (Finset.mem_insert_self a S))
      have hz : ∀ b ∈ S, evalG h₁ b = 0 := by
        intro b hb
        have hne : b - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact ha hb)
        have hb0 := hval b
        rw [hroot b (Finset.mem_insert_of_mem hb)] at hb0
        exact (mul_eq_zero.mp hb0.symm).resolve_left hne
      obtain ⟨h, L, hhgood, hLc, hlen, hfacL⟩ := ih hh₁ hz
      refine ⟨h, (-a, -1) :: L, hhgood, ?_, ?_, fun n => ?_⟩
      · intro bw hbw
        rcases List.mem_cons.mp hbw with rfl | hmem
        · exact Or.inl (by simp)
        · exact hLc bw hmem
      · rw [List.length_cons, hlen, Finset.card_insert_of_notMem ha]
      · rw [hfac n, clearAll_cons]
        exact mulLinG_congr (fun m => hfacL m) n

/-- **Lemma 4a and Lemma 5a combined: the quotient is the expansion.**  If the
bilateral extension of a one-sided good quotient `h`, multiplied back by the
cleared denominators, is the numerator `X` times the cleared constants, then `h`
*is* the iterated mixed expansion of `X` along those denominators.  In the
application `h = Q = E/B_m` comes from `good_div_roots_bil` and `X` is the
reversed numerator of Lemma 4; what remains to be supplied is only the numerator
identity `hnum`, a statement about finitely many coefficients with no
convergence, no ring structure and no analysis in it. -/
theorem eq_expandAll_of_numerator {k : ℕ} {h : ℕ → ℤ_[p]} (hh : IsGood h)
    (L : List (Bool × ℤ_[p])) (hL : ∀ bc ∈ L, bc.1 = true → ‖bc.2‖ = 1)
    {X : ℤ → ℤ_[p]} (hX : IsBil k X)
    (hnum : ∀ n, clearAll (L.map expandFactor) (ofGood h) n
      = (L.map (fun bc => bc.2^2)).prod * X n) (n : ℤ) :
    ofGood h n = expandAll L X n := by
  refine eq_of_clearAll_eq (L.map expandFactor) ?_
    (isBil_mono (Nat.zero_le k) (isBil_ofGood hh)) (isBil_expandAll L hX) ?_ n
  · intro bw hbw
    obtain ⟨bc, hbc, rfl⟩ := List.mem_map.mp hbw
    exact clearable_expandFactor bc (hL bc hbc)
  · intro m
    rw [hnum m, clearAll_expandAll L hL hX m]

/-- **Lemma 4's error bound in the bilateral language.**  The same estimate as
`lemma4_total_error`, with each term written as the bilateral expansion of its
numerator along its own denominators, which is the shape the reversal identity
produces. -/
theorem lemma4_total_error_bil (hp5 : 5 ≤ p) {r n : ℕ}
    {Al s s' : ℕ → ℤ_[p]} {a a' c c' : ℕ → ℕ → ℤ_[p]} {jj : ℕ → ℕ}
    (hle : ∀ l ∈ Finset.Ico 1 (n+1), Nat.log p (2*l) ≤ r)
    (hAl : ∀ l, (p : ℤ_[p])^((Nat.choose (2*l) l).factorization p) ∣ Al l)
    (hc : ∀ l i, ‖c l i‖ = 1) (hc' : ∀ l i, ‖c' l i‖ = 1)
    (hs : ∀ l, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ s l - s' l)
    (hcc : ∀ l i, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ c l i - c' l i)
    (ha : ∀ l i, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ a l i - a' l i) :
    (p : ℤ_[p])^(r+2) ∣ ∑ l ∈ Finset.Ico 1 (n+1),
      Al l^3 * (s l * expandAll (negList (a l) (l/p) ++ posList (c l) (jj l))
          (ofGood (posProd (c l) 0)) 1
        - s' l * expandAll (negList (a' l) (l/p) ++ posList (c' l) (jj l))
          (ofGood (posProd (c' l) 0)) 1) := by
  refine Finset.dvd_sum fun l hl => ?_
  have hl0 : 0 < l := (Finset.mem_Ico.mp hl).1
  have h1 : expandAll (negList (a l) (l/p) ++ posList (c l) (jj l))
      (ofGood (posProd (c l) 0)) 1
      = pairProd (posProd (c l) (jj l)) (a l) (l/p) 1 := by
    have := expandAll_mixed (a l) (c l) (l/p) (jj l) 1
    simpa using this
  have h2 : expandAll (negList (a' l) (l/p) ++ posList (c' l) (jj l))
      (ofGood (posProd (c' l) 0)) 1
      = pairProd (posProd (c' l) (jj l)) (a' l) (l/p) 1 := by
    have := expandAll_mixed (a' l) (c' l) (l/p) (jj l) 1
    simpa using this
  rw [h1, h2]
  exact lemma4_term_error hp5 hl0 (hle l hl) (hAl l) (isGood_posProd (c l) (jj l))
    (isGood_posProd (c' l) (jj l)) (hs l)
    (dvd_posProd_sub (hc l) (hc' l) (hcc l) (jj l)) (ha l)

/-- **Lemma 5's main term in the bilateral language.**  `D_M` is a finite sum of
products of nonpositive expansions, so the coefficient of `z` in `s·G(z)·D_M(z)`
is divisible by `p^(r+2)` as soon as `p^r ∣ s`.  This is `dvd_linear_coeff_DM`
with each term written as the bilateral expansion of its numerator. -/
theorem dvd_linear_coeff_DM_bil {r m : ℕ} {Gc : ℕ → ℤ_[p]} {s : ℤ_[p]}
    (a : ℕ → ℕ → ℤ_[p]) (κ : ℕ → ℤ_[p]) (hG : IsGood Gc)
    (hs : (p : ℤ_[p])^r ∣ s) :
    (p : ℤ_[p])^(r+2) ∣ ∑ l ∈ Finset.range (m+1),
      κ l * expandAll (negList (a l) l) (ofGood (fun d => s * Gc d)) 1 := by
  refine Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ?_ _
  have hgood : IsGood (fun d => s * Gc d) := isGood_scalar s hG
  have h1 : expandAll (negList (a l) l) (ofGood (fun d => s * Gc d)) 1
      = pairProd (fun d => s * Gc d) (a l) l 1 := by
    have := expandAll_negList hgood (a l) l 1
    simpa using this
  rw [h1]
  exact dvd_linear_pairProd (a l) hG hs l

/-- **The capstone of the division calculus.**  If the bilateral extension of a
good series `f` factors through a list of `Clearable` denominators both as
`clearAll L (ofGood h)`, with `h` a *one-sided* good quotient, and as
`clearAll L Y` for some bilateral `Y` satisfying Lemma 4a's condition, then
`Y = ofGood h`.  Applied with `f = E`, `L` the cleared factors of `B_m`,
`h = Q` the quotient of Lemma 5a and `Y` the reversed sum of Lemma 4, this is
precisely Lemma 5's "the quotient equals the difference of the two quotients in
Lemma 4 because `B_m` is invertible in Lemma 4a" — with no bilateral ring. -/
theorem eq_ofGood_of_clearAll_eq {k : ℕ} {h : ℕ → ℤ_[p]} (hh : IsGood h)
    {L : List (ℤ_[p] × ℤ_[p])} (hL : ∀ bw ∈ L, Clearable bw)
    {Y : ℤ → ℤ_[p]} (hY : IsBil k Y)
    (hcl : ∀ n, clearAll L (ofGood h) n = clearAll L Y n) (n : ℤ) :
    ofGood h n = Y n :=
  eq_of_clearAll_eq L hL (isBil_mono (Nat.zero_le k) (isBil_ofGood hh)) hY hcl n

end Bilateral

section ReversalNodes

/-- The count behind Lemma 4's `q = ⌊l/p⌋`: among the indices `j < l` exactly
`⌊l/q⌋` satisfy `q ∣ j+1`. -/
lemma card_filter_dvd_succ (q l : ℕ) :
    ((Finset.range l).filter (fun j => q ∣ j+1)).card = l / q := by
  classical
  induction l with
  | zero => simp
  | succ l ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : q ∣ l+1
      · rw [if_pos h, Finset.card_insert_of_notMem (by simp), ih, Nat.succ_div,
          if_pos h]
      · rw [if_neg h, ih, Nat.succ_div, if_neg h, add_zero]

/-- For odd `q` the even denominator `2j+2` is divisible by `q` exactly when
`j+1` is. -/
lemma dvd_two_mul_succ_iff {q : ℕ} (hq : q % 2 = 1) (j : ℕ) :
    q ∣ 2*j+2 ↔ q ∣ j+1 := by
  have h2 : Nat.Coprime q 2 :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (fun hd => by omega))
  constructor
  · intro h
    refine h2.dvd_of_dvd_mul_right ?_
    rwa [show (j+1)*2 = 2*j+2 from by ring]
  · intro h
    have h3 := h.mul_left 2
    rwa [show 2*(j+1) = 2*j+2 from by ring] at h3

/-- An odd number `2i+1` divisible by `p = 2k+1` has `i = pj+k`.  The
`Fact`-free form of `exists_of_dvd_odd`, needed for the field-level splitting
of `B_n`. -/
lemma exists_of_dvd_odd' {p k : ℕ} (hp : p = 2*k+1) {i : ℕ} (h : p ∣ 2*i+1) :
    ∃ j, i = p*j + k := by
  obtain ⟨c, hc⟩ := h
  rcases Nat.even_or_odd c with ⟨t, ht⟩ | ⟨t, ht⟩
  · exfalso
    have he : p*c = 2*(p*t) := by rw [ht]; ring
    omega
  · refine ⟨t, ?_⟩
    have he : p*c = 2*(p*t) + p := by rw [ht]; ring
    omega

/-- **Lemma 3's factorisation `B_n(p^2 z) = U(z)·B_m(z)`.**  With `p = 2k+1` and
`n = pm+k` — that is `2n+1 = p(2m+1)`, the relation between the two summation
bounds — the factors of `B_n(p^2 z)` indexed by the odd numbers divisible by `p`
reproduce `B_m(z)` exactly, because `2(pj+k)+1 = p(2j+1)` cancels the `p^2` in
the numerator.  What is left is the product `U` over the odd numbers below `2n+1`
prime to `p`, which Lemma 3 shows to be `1` modulo `p^(r+2)`.  This is one of the
inputs to the numerator identity of Lemma 4. -/
lemma B_split {K : Type*} [Field K] [CharZero K] {p k m n : ℕ} (hp : p = 2*k+1)
    (hp0 : 0 < p) (hn : n = p*m+k) (z : K) :
    B n ((p : K)^2*z)
      = (∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ (2*i+1)),
          (1 - (p : K)^2*z/(2*(i : K)+1)^2)) * B m z := by
  classical
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpk : (p : K) = 2*(k : K)+1 := by
    exact_mod_cast congrArg (Nat.cast : ℕ → K) hp
  have hdiv : ∀ j : ℕ, (p*j+k)/p = j := by
    intro j
    rw [Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hbij : (∏ j ∈ Finset.range m, (1 - z/(2*(j : K)+1)^2))
      = ∏ i ∈ (Finset.range n).filter (fun i => ¬ ¬ p ∣ (2*i+1)),
          (1 - (p : K)^2*z/(2*(i : K)+1)^2) := by
    refine Finset.prod_nbij' (fun j => p*j+k) (fun i => i/p) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      have hle : p*j + p ≤ p*m := by
        have h := Nat.mul_le_mul_left p (show j+1 ≤ m by omega)
        rw [Nat.mul_add, Nat.mul_one] at h
        exact h
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), not_not.mpr ⟨2*j+1, ?_⟩⟩
      have he : p*(2*j+1) = 2*(p*j) + p := by ring
      omega
    · intro i hi
      obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hmem
      obtain ⟨j, hj⟩ := exists_of_dvd_odd' hp (not_not.mp hdvd)
      rw [Finset.mem_range, hj, hdiv]
      by_contra hc
      have hle : p*m ≤ p*j := Nat.mul_le_mul_left p (by omega)
      omega
    · intro j _
      exact hdiv j
    · intro i hi
      obtain ⟨-, hdvd⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, hj⟩ := exists_of_dvd_odd' hp (not_not.mp hdvd)
      rw [hj, hdiv]
    · intro j _
      have hc : (2*((p*j+k : ℕ) : K)+1) = (p : K)*(2*(j : K)+1) := by
        push_cast
        rw [hpk]
        ring
      rw [hc, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hpne)]
  have hU := Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun i => ¬ p ∣ (2*i+1)) (fun i => (1 - (p : K)^2*z/(2*(i : K)+1)^2))
  rw [← hbij] at hU
  unfold B
  exact hU.symm

/-- A positive multiple of `p` is `p(i+1)`. -/
lemma exists_of_dvd_succ {p j : ℕ} (hp0 : 0 < p) (h : p ∣ j+1) :
    ∃ i, j+1 = p*(i+1) := by
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := by
    rintro rfl
    omega
  exact ⟨c - 1, by rw [hc]; congr 1; omega⟩

/-- **The reversed node divisible by `p`, divided by `p`.**  If `j+1 = p(i+1)`
then `2j+2 = p(2i+2)`, so the denominator `N - (2j+2)` of a reversed term at
`N = p^r` is `p` times the corresponding denominator `M - (2i+2)` at
`M = p^(r-1)`.  This is Lemma 4's "for `p ∣ i` ... the same ratio argument after
dividing both arguments by `p`", and it is what makes the factor
`1 - p^2 z/(N-(2j+2))^2` equal to the integral factor `1 - z/(M-(2i+2))^2`
expanded in nonpositive degrees. -/
lemma node_eq_p_mul_field {K : Type*} [Field K] [CharZero K] {p r j i : ℕ}
    (hr : 0 < r) (hj : j+1 = p*(i+1)) :
    (p : K)^r - (2*(j : K)+2)
      = (p : K) * ((p : K)^(r-1) - (2*(i : K)+2)) := by
  have hcast : (j : K) + 1 = (p : K) * ((i : K) + 1) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → K) hj
  have hpow : (p : K)^r = (p : K) * (p : K)^(r-1) := by
    conv_lhs => rw [show r = 1 + (r-1) from by omega]
    rw [pow_add, pow_one]
  rw [hpow]
  linear_combination (-2 : K) * hcast

/-- The `p`-divisible indices `j < l` are indexed by `i < ⌊l/p⌋` through
`j = p(i+1)-1`.  This is the index bijection behind Lemma 4's claim that the
denominators divisible by `p` of the reversed term at level `r` are the
denominators of the reversed term at level `r-1`. -/
lemma prod_filter_dvd_succ {M : Type*} [CommMonoid M] {p : ℕ} (hp0 : 0 < p)
    (f : ℕ → M) (l : ℕ) :
    ∏ j ∈ (Finset.range l).filter (fun j => p ∣ j+1), f j
      = ∏ i ∈ Finset.range (l/p), f (p*(i+1) - 1) := by
  classical
  refine Finset.prod_nbij' (fun j => (j+1)/p - 1) (fun i => p*(i+1) - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hmem
    obtain ⟨c, hc⟩ := hdvd
    have hc1 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · rw [Nat.mul_zero] at hc; omega
      · exact h
    have hq : (j+1)/p = c := by rw [hc, Nat.mul_div_cancel_left _ hp0]
    have hcp : c*p ≤ l := by
      rw [Nat.mul_comm, ← hc]
      omega
    have hcle : c ≤ l/p := (Nat.le_div_iff_mul_le hp0).mpr hcp
    rw [Finset.mem_range, hq]
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    have hle : p * (l/p) ≤ l := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self l p
    have h1 : p*(i+1) ≤ l :=
      le_trans (Nat.mul_le_mul_left p (show i+1 ≤ l/p by omega)) hle
    have hp1 : 0 < p*(i+1) := Nat.mul_pos hp0 (Nat.succ_pos i)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · rw [Nat.sub_add_cancel hp1]
      exact ⟨i+1, rfl⟩
  · intro j hj
    obtain ⟨-, hdvd⟩ := Finset.mem_filter.mp hj
    obtain ⟨c, hc⟩ := hdvd
    have hc1 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · rw [Nat.mul_zero] at hc; omega
      · exact h
    have hq : (j+1)/p = c := by rw [hc, Nat.mul_div_cancel_left _ hp0]
    rw [hq, Nat.sub_add_cancel hc1, ← hc, Nat.add_sub_cancel]
  · intro i _
    have hp1 : 0 < p*(i+1) := Nat.mul_pos hp0 (Nat.succ_pos i)
    rw [Nat.sub_add_cancel hp1, Nat.mul_div_cancel_left _ hp0,
      Nat.add_sub_cancel]
  · intro j hj
    obtain ⟨-, hdvd⟩ := Finset.mem_filter.mp hj
    obtain ⟨c, hc⟩ := hdvd
    have hc1 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · rw [Nat.mul_zero] at hc; omega
      · exact h
    have hq : (j+1)/p = c := by rw [hc, Nat.mul_div_cancel_left _ hp0]
    rw [hq, Nat.sub_add_cancel hc1, ← hc, Nat.add_sub_cancel]

/-- Hence the interpolation factor at such a node loses its `p^2`: the factor of
`B_n(p^2 z)` at the node `N - (2j+2)` is the factor of `B_m(z)` at
`M - (2i+2)`. -/
lemma factor_node_div {K : Type*} [Field K] [CharZero K] {p r j i : ℕ}
    (hr : 0 < r) (hp0 : 0 < p) (hj : j+1 = p*(i+1)) (z : K) :
    1 - (p : K)^2*z/((p : K)^r - (2*(j : K)+2))^2
      = 1 - z/((p : K)^(r-1) - (2*(i : K)+2))^2 := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [node_eq_p_mul_field hr hj, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 hpne)]

/-- **The denominators of one reversed term, split.**  The `l` interpolation
factors of the reversed term of index `l` at level `r` split into the `l - ⌊l/p⌋`
factors at nodes prime to `p` — the ones expanded positively, where the `p^2` in
the numerator survives and supplies the degree count — and the `⌊l/p⌋` factors
`1 - z/(M-(2i+2))^2` at level `r-1`, expanded in nonpositive degrees.  This is
the shape `expandAll_mixed` consumes. -/
lemma prod_factor_node_split {K : Type*} [Field K] [CharZero K] {p r : ℕ}
    (hr : 0 < r) (hp0 : 0 < p) (l : ℕ) (z : K) :
    (∏ j ∈ Finset.range l, (1 - (p : K)^2*z/((p : K)^r - (2*(j : K)+2))^2))
      = (∏ j ∈ (Finset.range l).filter (fun j => ¬ p ∣ (j+1)),
            (1 - (p : K)^2*z/((p : K)^r - (2*(j : K)+2))^2))
        * ∏ i ∈ Finset.range (l/p),
            (1 - z/((p : K)^(r-1) - (2*(i : K)+2))^2) := by
  classical
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.range l)
    (fun j => ¬ p ∣ (j+1))
    (fun j => (1 - (p : K)^2*z/((p : K)^r - (2*(j : K)+2))^2))
  rw [← hsplit]
  congr 1
  have hpred : (Finset.range l).filter (fun j => ¬ ¬ p ∣ (j+1))
      = (Finset.range l).filter (fun j => p ∣ (j+1)) :=
    Finset.filter_congr (fun j _ => not_not)
  rw [hpred, prod_filter_dvd_succ hp0]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp1 : 0 < p*(i+1) := Nat.mul_pos hp0 (Nat.succ_pos i)
  exact factor_node_div hr hp0 (Nat.sub_add_cancel hp1) z

/-- **Lemma 4's reversal in the `N`-form, as a quotient.**  Away from the poles,
the term of index `n-l` of `F_n(w)` is the top term `A_n^3 B_n(w)` times the
cubed numerators `∏_{j<l}(N-(2j+1))` divided by the cubed denominators
`∏_{j<l}(N-(2j+2))` and the interpolation factors `1 - w/(N-(2j+2))^2`.  This is
the field-level shape whose coefficient sequence the numerator identity of
Lemma 4 has to match. -/
lemma F_reverse_div_N {K : Type*} [Field K] [CharZero K] (n : ℕ) (N w : K)
    (hN : (2*(n : K)+1) = N)
    (hodd : ∀ j < n, (N - (2*(j : K)+2)) ≠ 0)
    (hfac : ∀ j < n, (1 - w/(N - (2*(j : K)+2))^2) ≠ 0) :
    F n w = ∑ l ∈ Finset.range (n+1),
      (A n : K)^3 * B n w * (∏ j ∈ Finset.range l, (N - (2*(j : K)+1)))^3 /
        ((∏ j ∈ Finset.range l, (N - (2*(j : K)+2)))^3 *
          ∏ j ∈ Finset.range l, (1 - w/(N - (2*(j : K)+2))^2)) := by
  subst hN
  rw [F_reverse]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  have hden : ((∏ j ∈ Finset.range l, ((2*(n : K)+1) - (2*(j : K)+2)))^3 *
      ∏ j ∈ Finset.range l, (1 - w/((2*(n : K)+1) - (2*(j : K)+2))^2)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j hj => ?_))
      (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
    · exact hodd j (by have := Finset.mem_range.mp hj; omega)
    · exact hfac j (by have := Finset.mem_range.mp hj; omega)
  rw [eq_div_iff hden]
  exact term_reverse_N n l (by omega) w

/-- The reversed nodes are nonzero: `2j+2 < 2n+2` cannot equal the odd number
`2n+1 = p^r`.  This discharges the hypothesis `hodd` of `F_reverse_div_N` and
`F_reverse_div_split`. -/
lemma node_ne_zero_field {K : Type*} [Field K] [CharZero K] {p r n j : ℕ}
    (hn : p^r = 2*n+1) (hj : j < n) : ((p : K)^r - (2*(j : K)+2)) ≠ 0 := by
  intro h
  have hc : ((p^r : ℕ) : K) = ((2*j+2 : ℕ) : K) := by
    push_cast
    linear_combination h
  have := Nat.cast_injective (R := K) hc
  omega

/-- `N = 2n+1 = p^r` in any field of characteristic zero. -/
lemma node_cast {K : Type*} [Field K] [CharZero K] {p r n : ℕ} (hn : p^r = 2*n+1) :
    (2*(n : K)+1) = (p : K)^r := by
  exact_mod_cast congrArg (Nat.cast : ℕ → K) hn.symm

/-- **The reversed sum with its denominators split.**  Combining
`F_reverse_div_N` with `prod_factor_node_split`: at `w = p^2 z` the
interpolation factors of the term of index `n-l` separate into the `l - ⌊l/p⌋`
factors at nodes prime to `p`, which keep their `p^2`, and the `⌊l/p⌋` factors
`1 - z/(M-(2i+2))^2` at the lower level `M = p^(r-1)`.  This is the field-level
statement that the bilateral expansion of Lemma 4a has to reproduce coefficient
by coefficient. -/
lemma F_reverse_div_split {K : Type*} [Field K] [CharZero K] {p r n : ℕ}
    (hr : 0 < r) (hp0 : 0 < p) (hn : p^r = 2*n+1) (z : K)
    (hodd : ∀ j < n, ((p : K)^r - (2*(j : K)+2)) ≠ 0)
    (hfac : ∀ j < n, (1 - (p : K)^2*z/((p : K)^r - (2*(j : K)+2))^2) ≠ 0) :
    F n ((p : K)^2*z) = ∑ l ∈ Finset.range (n+1),
      (A n : K)^3 * B n ((p : K)^2*z) *
        (∏ j ∈ Finset.range l, ((p : K)^r - (2*(j : K)+1)))^3 /
        ((∏ j ∈ Finset.range l, ((p : K)^r - (2*(j : K)+2)))^3 *
          ((∏ j ∈ (Finset.range l).filter (fun j => ¬ p ∣ (j+1)),
              (1 - (p : K)^2*z/((p : K)^r - (2*(j : K)+2))^2))
            * ∏ i ∈ Finset.range (l/p),
                (1 - z/((p : K)^(r-1) - (2*(i : K)+2))^2))) := by
  classical
  rw [F_reverse_div_N n ((p : K)^r) ((p : K)^2*z) (node_cast hn) hodd hfac]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [prod_factor_node_split hr hp0 l z]

/-- The complementary count: `l - ⌊l/p⌋` of the `l` denominators are prime to
`p` and are the positively expanded factors. -/
lemma card_filter_not_dvd_succ (q l : ℕ) :
    ((Finset.range l).filter (fun j => ¬ q ∣ j+1)).card = l - l / q := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.range l) (p := fun j => q ∣ j+1)
  rw [card_filter_dvd_succ, Finset.card_range] at h
  omega

/-- **The relation between the two summation bounds.**  With `p = 2k+1`,
`2n+1 = p^r` and `2m+1 = p^(r-1)` one has `n = pm+k`, which is the hypothesis
`B_split`, `prod_odd_factor_split` and `prod_even_factor_split` take. -/
lemma bound_relation {p r n m k : ℕ} (hr : 0 < r) (hp : p = 2*k+1)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1) : n = p*m + k := by
  have h1 : p^r = p * p^(r-1) := by
    conv_lhs => rw [show r = 1+(r-1) from by omega]
    rw [pow_add, pow_one]
  rw [hm] at h1
  have h2 : p*(2*m+1) = 2*(p*m) + p := by ring
  omega

/-- **Any finite product is a product over an initial segment of an
enumeration.**  The mixed expansions of Lemma 4a are built by iterating over
`Finset.range j`, one node at a time, so the unordered product over the
denominators prime to `p` has to be presented as such an iteration. -/
lemma exists_enum_prod {M : Type*} [CommMonoid M] (S : Finset ℕ) (f : ℕ → M) :
    ∃ e : ℕ → ℕ, (∀ i, i < S.card → e i ∈ S) ∧
      ∏ x ∈ S, f x = ∏ i ∈ Finset.range S.card, f (e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a S ha ih =>
      obtain ⟨e, hmem, hprod⟩ := ih
      refine ⟨fun i => if i = S.card then a else e i, ?_, ?_⟩
      · intro i hi
        rw [Finset.card_insert_of_notMem ha] at hi
        by_cases h : i = S.card
        · simp [h]
        · simp only [if_neg h]
          exact Finset.mem_insert_of_mem (hmem i (by omega))
      · have hcong : ∏ i ∈ Finset.range S.card, f (if i = S.card then a else e i)
            = ∏ i ∈ Finset.range S.card, f (e i) :=
          Finset.prod_congr rfl fun i hi => by
            rw [if_neg (by have := Finset.mem_range.mp hi; omega)]
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
          Finset.prod_range_succ]
        simp only [if_true]
        rw [hcong, hprod, mul_comm]

/-- **The positively expanded nodes of one reversed term, as a sequence.**  The
`l - ⌊l/p⌋` denominators prime to `p` are enumerated by an `e : ℕ → ℕ`, so the
product over them is the iterated product `posProd` expands. -/
lemma exists_posNode_enum {K : Type*} [Field K] [CharZero K] {p : ℕ} (r l : ℕ)
    (z : K) :
    ∃ e : ℕ → ℕ, (∀ i, i < l - l/p → (e i < l ∧ ¬ p ∣ (e i + 1))) ∧
      (∏ j ∈ (Finset.range l).filter (fun j => ¬ p ∣ (j+1)),
          (1 - (p : K)^2*z/((p : K)^r - (2*(j : K)+2))^2))
        = ∏ i ∈ Finset.range (l - l/p),
            (1 - (p : K)^2*z/((p : K)^r - (2*((e i : ℕ) : K)+2))^2) := by
  classical
  obtain ⟨e, hmem, hprod⟩ := exists_enum_prod
    ((Finset.range l).filter (fun j => ¬ p ∣ (j+1)))
    (fun j => (1 - (p : K)^2*z/((p : K)^r - (2*(j : K)+2))^2))
  have hcard := card_filter_not_dvd_succ p l
  refine ⟨e, fun i hi => ?_, ?_⟩
  · have h := hmem i (by rw [hcard]; exact hi)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_range.mp h1, h2⟩
  · rw [hprod, hcard]

end ReversalNodes

section ReversalNodesPadic
variable {p : ℕ} [Fact p.Prime]

/-- The reversed denominator node `N - (2j+2)` at `N = p^r`, `r ≥ 1`, is
divisible by `p` exactly when `p ∣ j+1`.  This is what splits the denominators
of a reversed term into the ones expanded positively and the ones expanded in
nonpositive degrees. -/
lemma dvd_node_iff {r : ℕ} (hr : 0 < r) (hodd : p % 2 = 1) (j : ℕ) :
    (p : ℤ_[p]) ∣ ((p : ℤ_[p])^r - (2*(j : ℤ_[p])+2)) ↔ p ∣ j+1 := by
  have hA : (p : ℤ_[p]) ∣ (p : ℤ_[p])^r := dvd_pow_self _ (by omega)
  have hcast : (2*(j : ℤ_[p])+2) = ((2*j+2 : ℕ) : ℤ_[p]) := by push_cast; ring
  have hnat : ((p : ℤ_[p]) ∣ ((2*j+2 : ℕ) : ℤ_[p])) ↔ p ∣ 2*j+2 := by
    have h : ((p : ℤ_[p])^1 ∣ ((2*j+2 : ℕ) : ℤ_[p])) ↔ p^1 ∣ (2*j+2) :=
      natCast_dvd_iff
    rwa [pow_one, pow_one] at h
  rw [hcast]
  constructor
  · intro h
    have h2 : (p : ℤ_[p]) ∣ ((2*j+2 : ℕ) : ℤ_[p]) := by
      have hd := dvd_sub hA h
      rwa [sub_sub_cancel] at hd
    exact (dvd_two_mul_succ_iff hodd j).mp (hnat.mp h2)
  · intro h
    exact dvd_sub hA (hnat.mpr ((dvd_two_mul_succ_iff hodd j).mpr h))

/-- The remaining reversed nodes are units, which is the norm hypothesis of
`lemma4_term_error_expanded` for the positively expanded factors. -/
lemma norm_node_eq_one {r : ℕ} (hr : 0 < r) (hodd : p % 2 = 1) {j : ℕ}
    (hj : ¬ p ∣ j+1) : ‖(p : ℤ_[p])^r - (2*(j : ℤ_[p])+2)‖ = 1 := by
  refine norm_sub_eq_one_of_dvd ?_ (dvd_pow_self _ (by omega))
  rw [show (2*(j : ℤ_[p])+2) = ((2*j+2 : ℕ) : ℤ_[p]) from by push_cast; ring]
  exact (norm_natCast_eq_one_iff (2*j+2)).mpr
    (fun hd => hj ((dvd_two_mul_succ_iff hodd j).mp hd))

/-- The `p`-adic form of `node_eq_p_mul_field`: a reversed node divisible by `p`
is `p` times the corresponding node one level down. -/
lemma node_eq_p_mul {r : ℕ} (hr : 0 < r) {j i : ℕ} (hj : j+1 = p*(i+1)) :
    (p : ℤ_[p])^r - (2*(j : ℤ_[p])+2)
      = (p : ℤ_[p]) * ((p : ℤ_[p])^(r-1) - (2*(i : ℤ_[p])+2)) := by
  have hcast : (j : ℤ_[p]) + 1 = (p : ℤ_[p]) * ((i : ℤ_[p]) + 1) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[p]) hj
  have hpow : (p : ℤ_[p])^r = (p : ℤ_[p]) * (p : ℤ_[p])^(r-1) := by
    conv_lhs => rw [show r = 1 + (r-1) from by omega]
    rw [pow_add, pow_one]
  rw [hpow]
  linear_combination (-2 : ℤ_[p]) * hcast

/-- **The node congruences the reversal produces.**  Replacing `N - (2j+2)` by
`-(2j+2)`, as Lemma 4 does when comparing the reversed term with the
corresponding term of `A_n^3 U D_N`, changes the node by `N = p^r`. -/
lemma dvd_reversed_node_sub {r : ℕ} (j : ℕ) :
    (p : ℤ_[p])^r ∣ ((p : ℤ_[p])^r - (2*(j : ℤ_[p])+2)) - (-(2*(j : ℤ_[p])+2)) := by
  rw [show ((p : ℤ_[p])^r - (2*(j : ℤ_[p])+2)) - (-(2*(j : ℤ_[p])+2))
      = (p : ℤ_[p])^r from by ring]

/-- **Lemma 4's index bound for the upper sum.**  Every index `1 ≤ l ≤ n` of the
reversed sum satisfies `⌊log_p 2l⌋ ≤ r`, because `2l < 2n+1 = p^r`.  This
discharges the hypothesis `hle` of `lemma4_total_error` and
`lemma4_total_error_bil`. -/
lemma log_bound_of_le {q r n l : ℕ} (hn : q^r = 2*n+1) (hl : 0 < l) (hle : l ≤ n) :
    Nat.log q (2*l) ≤ r := by
  have h : 2*l < q^r := by omega
  exact le_of_lt (Nat.log_lt_of_lt_pow (by omega) h)

/-- The same bound one level down, which is the sharper `e ≤ r-1` that Lemma 4
uses for the lower sum. -/
lemma log_bound_of_le' {q r m l : ℕ} (hm : q^(r-1) = 2*m+1) (hl : 0 < l)
    (hle : l ≤ m) : Nat.log q (2*l) ≤ r - 1 := by
  have h : 2*l < q^(r-1) := by omega
  exact le_of_lt (Nat.log_lt_of_lt_pow (by omega) h)

open Classical in
/-- **Lemma 4's node count, for the actual reversed nodes.**  Exactly `⌊l/p⌋` of
the `l` denominators `N - (2j+2)` of the reversed term of index `l` are
divisible by `p`, so the mixed expansion of that term has `⌊l/p⌋` nonpositive
factors — the number the degree count of `dvd_pairProd_strict` assumes. -/
theorem card_filter_node_dvd {r : ℕ} (hr : 0 < r) (hodd : p % 2 = 1) (l : ℕ) :
    ((Finset.range l).filter
        (fun j : ℕ => (p : ℤ_[p]) ∣ ((p : ℤ_[p])^r - (2*((j : ℕ) : ℤ_[p])+2)))).card
      = l / p := by
  rw [← card_filter_dvd_succ p l]
  exact congrArg Finset.card (Finset.filter_congr fun j _ => dvd_node_iff hr hodd j)

/-- The reversed node as a `p`-adic integer and as an element of `ℚ_[p]` agree:
the bridge between the field-level reversal (`F_reverse_div_split`) and the
coefficient sequences of Lemma 4a. -/
lemma coe_node (r j : ℕ) :
    ((((p : ℤ_[p])^r - (2*(j : ℤ_[p])+2) : ℤ_[p]) : ℚ_[p]))
      = (p : ℚ_[p])^r - (2*(j : ℚ_[p])+2) := by
  push_cast [show ((2 : ℤ_[p]) : ℚ_[p]) = 2 from rfl]
  ring

/-- **Lemma 4's total error with the index bound discharged.**  Same as
`lemma4_total_error_bil`, but the hypothesis `⌊log_p 2l⌋ ≤ r` for every index of
the reversed sum is now derived from `2n+1 = p^r` by `log_bound_of_le`, so the
only hypotheses left are the scalar, node and factor congruences the reversal
produces. -/
theorem lemma4_total_error_bound (hp5 : 5 ≤ p) {r n : ℕ} (hn : p^r = 2*n+1)
    {Al s s' : ℕ → ℤ_[p]} {a a' c c' : ℕ → ℕ → ℤ_[p]} {jj : ℕ → ℕ}
    (hAl : ∀ l, (p : ℤ_[p])^((Nat.choose (2*l) l).factorization p) ∣ Al l)
    (hc : ∀ l i, ‖c l i‖ = 1) (hc' : ∀ l i, ‖c' l i‖ = 1)
    (hs : ∀ l, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ s l - s' l)
    (hcc : ∀ l i, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ c l i - c' l i)
    (ha : ∀ l i, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ a l i - a' l i) :
    (p : ℤ_[p])^(r+2) ∣ ∑ l ∈ Finset.Ico 1 (n+1),
      Al l^3 * (s l * expandAll (negList (a l) (l/p) ++ posList (c l) (jj l))
          (ofGood (posProd (c l) 0)) 1
        - s' l * expandAll (negList (a' l) (l/p) ++ posList (c' l) (jj l))
          (ofGood (posProd (c' l) 0)) 1) := by
  refine lemma4_total_error_bil hp5 (fun l hl => ?_) hAl hc hc' hs hcc ha
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hl
  exact log_bound_of_le hn h1 (by omega)

end ReversalNodesPadic

section QuotientEval
open Polynomial
variable {p : ℕ} [Fact p.Prime]

/-- The cleared recursion of the nonpositive expansion, valid at every integral
node (unit or not): `a^2 T_(d+1) - T_d = a^2 f_(d+1)`. -/
lemma tailPair_negInv_rec' {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℤ_[p]) (d : ℕ) :
    a^2 * tailPair f (negInv a) (d+1) - tailPair f (negInv a) d = a^2 * f (d+1) := by
  rw [tailPair_negInv hf, tailPair_negInv hf, negTail_succ hf a d]
  ring

/-- The cleared evaluation of the nonpositive expansion:
`T(z)(a^2 - z) = a^2 (f(z) - f_0 + T_0)`. -/
lemma evalG_tailPair_negInv' {f : ℕ → ℤ_[p]} (hf : IsGood f) (a z : ℤ_[p]) :
    evalG (tailPair f (negInv a)) z * (a^2 - z)
      = a^2 * (evalG f z - f 0 + tailPair f (negInv a) 0) := by
  set T : ℕ → ℤ_[p] := tailPair f (negInv a) with hTdef
  have hTgood : IsGood T := fun d => dvd_tailPair hf _ d
  have h1 : HasSum (fun d : ℕ => T d * z^d) (evalG T z) := hasSum_evalG hTgood z
  have h2 : HasSum (fun i : ℕ => T (i+1) * z^(i+1)) (evalG T z - T 0) := by
    have := (hasSum_nat_add_iff' (f := fun d : ℕ => T d * z^d) 1).mpr h1
    simpa [Finset.sum_range_one] using this
  have h3 : HasSum (fun i : ℕ => f (i+1) * z^(i+1)) (evalG f z - f 0) := by
    have := (hasSum_nat_add_iff' (f := fun d : ℕ => f d * z^d) 1).mpr
      (hasSum_evalG hf z)
    simpa [Finset.sum_range_one] using this
  have h4 : HasSum (fun d : ℕ => z * (T d * z^d)) (z * evalG T z) := h1.mul_left _
  have h5 : HasSum (fun i : ℕ => a^2 * (f (i+1) * z^(i+1)))
      (a^2 * (evalG T z - T 0) - z * evalG T z) := by
    refine ((h2.mul_left (a^2)).sub h4).congr_fun fun i => ?_
    have hr := tailPair_negInv_rec' hf a i
    rw [← hTdef] at hr
    calc a^2 * (f (i+1) * z^(i+1))
        = (a^2 * T (i+1) - T i) * z^(i+1) := by rw [hr]; ring
      _ = a^2 * (T (i+1) * z^(i+1)) - z * (T i * z^i) := by ring
  have h6 := (h3.mul_left (a^2)).unique h5
  linear_combination -h6

lemma degree_C_mul_le' (x : ℤ_[p]) (P : ℤ_[p][X]) :
    (Polynomial.C x * P).degree ≤ P.degree := by
  rw [C_mul']
  exact degree_smul_le _ _

lemma natDegree_prod_C_sub_X_le(b : ℕ → ℤ_[p]) (S : Finset ℕ) :
    (∏ i ∈ S, (Polynomial.C (b i) - X : ℤ_[p][X])).natDegree ≤ S.card := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ S, (Polynomial.C (b i) - X : ℤ_[p][X]).natDegree ≤ ∑ i ∈ S, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (natDegree_sub_le _ _).trans ?_
        simp
    _ = S.card := by simp

lemma eval_prod_C_sub_X (b : ℕ → ℤ_[p]) (S : Finset ℕ) (z : ℤ_[p]) :
    (∏ i ∈ S, (Polynomial.C (b i) - X : ℤ_[p][X])).eval z = ∏ i ∈ S, (b i - z) := by
  rw [eval_prod]
  simp

/-- **Evaluation of an iterated nonpositive expansion.**  Up to a polynomial of
degree `< q` (the polar part), the `q`-fold mixed product evaluates to the
quotient of functions, in cleared form. -/
theorem pairProd_eval {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℕ → ℤ_[p]) (q : ℕ) :
    ∃ P : ℤ_[p][X], P.degree < (q : WithBot ℕ) ∧ ∀ z : ℤ_[p],
      evalG (pairProd f a q) z * ∏ i ∈ Finset.range q, ((a i)^2 - z)
        = evalG f z * ∏ i ∈ Finset.range q, (a i)^2 - P.eval z := by
  induction q with
  | zero => exact ⟨0, by simp, fun z => by simp⟩
  | succ q ih =>
    obtain ⟨P, hP, hPe⟩ := ih
    set κ : ℤ_[p] := pairProd f a q 0 - pairProd f a (q+1) 0 with hκ
    refine ⟨Polynomial.C ((a q)^2) * (P + Polynomial.C κ * ∏ i ∈ Finset.range q, (Polynomial.C ((a i)^2) - X)), ?_, ?_⟩
    · refine lt_of_le_of_lt (degree_C_mul_le' _ _) ?_
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_trans hP (by exact_mod_cast Nat.lt_succ_self q)
      · refine lt_of_le_of_lt (degree_C_mul_le' _ _) ?_
        refine lt_of_le_of_lt (degree_le_of_natDegree_le
          (natDegree_prod_C_sub_X_le (fun i => (a i)^2) (Finset.range q))) ?_
        rw [Finset.card_range]
        exact_mod_cast Nat.lt_succ_self q
    · intro z
      have hstep := evalG_tailPair_negInv' (isGood_pairProd hf a q) (a q) z
      rw [← pairProd_succ] at hstep
      have hP' := hPe z
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      simp only [eval_mul, eval_add, eval_C, eval_prod_C_sub_X (fun i => (a i)^2)]
      have e1 : evalG (pairProd f a (q+1)) z *
            ((∏ i ∈ Finset.range q, ((a i)^2 - z)) * ((a q)^2 - z))
          = (evalG (pairProd f a (q+1)) z * ((a q)^2 - z))
            * ∏ i ∈ Finset.range q, ((a i)^2 - z) := by ring
      rw [e1, hstep]
      have e2 : pairProd f a q 0 - pairProd f a (q+1) 0 = κ := hκ.symm
      linear_combination (a q)^2 * hP' - (a q)^2 * (∏ i ∈ Finset.range q, ((a i)^2 - z)) * e2

/-- The same, multiplied up to a common denominator of `m ≥ q` factors. -/
theorem pairProd_eval_ext {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℕ → ℤ_[p]) {q m : ℕ}
    (hq : q ≤ m) :
    ∃ P : ℤ_[p][X], P.degree < (m : WithBot ℕ) ∧ ∀ z : ℤ_[p],
      evalG (pairProd f a q) z * ∏ i ∈ Finset.range m, ((a i)^2 - z)
        = evalG f z * (∏ i ∈ Finset.range q, (a i)^2)
            * (∏ i ∈ Finset.Ico q m, ((a i)^2 - z)) - P.eval z := by
  obtain ⟨P, hP, hPe⟩ := pairProd_eval hf a q
  refine ⟨P * ∏ i ∈ Finset.Ico q m, (Polynomial.C ((a i)^2) - X), ?_, ?_⟩
  · by_cases hP0 : P = 0
    · rw [hP0, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe m
    · have h1 : P.natDegree < q := (natDegree_lt_iff_degree_lt hP0).mpr hP
      have h2 := natDegree_prod_C_sub_X_le (fun i => (a i)^2) (Finset.Ico q m)
      rw [Nat.card_Ico] at h2
      have h3 : (P * ∏ i ∈ Finset.Ico q m, (Polynomial.C ((a i)^2) - X)).natDegree < m :=
        lt_of_le_of_lt natDegree_mul_le (by omega)
      exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h3)
  · intro z
    have hsplit : ∏ i ∈ Finset.range m, ((a i)^2 - z)
        = (∏ i ∈ Finset.range q, ((a i)^2 - z)) * ∏ i ∈ Finset.Ico q m, ((a i)^2 - z) :=
      (Finset.prod_range_mul_prod_Ico _ hq).symm
    rw [hsplit, ← mul_assoc, hPe z, eval_mul, eval_prod_C_sub_X (fun i => (a i)^2)]
    ring

lemma evalG_add {f g : ℕ → ℤ_[p]} (hf : IsGood f) (hg : IsGood g) (z : ℤ_[p]) :
    evalG (fun d => f d + g d) z = evalG f z + evalG g z := by
  refine (hasSum_evalG (isGood_add hf hg) z).unique ?_
  refine ((hasSum_evalG hf z).add (hasSum_evalG hg z)).congr_fun fun d => ?_
  ring

lemma evalG_zero_fun (z : ℤ_[p]) : evalG (fun _ : ℕ => (0 : ℤ_[p])) z = 0 := by
  refine (hasSum_evalG (isGood_zero (p := p)) z).unique ?_
  simp

lemma isGood_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℤ_[p])
    (hF : ∀ l ∈ S, IsGood (F l)) : IsGood (fun d => ∑ l ∈ S, F l d) :=
  fun d => Finset.dvd_sum fun l hl => hF l hl d

lemma evalG_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℤ_[p])
    (hF : ∀ l ∈ S, IsGood (F l)) (z : ℤ_[p]) :
    evalG (fun d => ∑ l ∈ S, F l d) z = ∑ l ∈ S, evalG (F l) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact evalG_zero_fun z
  | @insert i S hi ih =>
      have hS : ∀ l ∈ S, IsGood (F l) := fun l hl => hF l (Finset.mem_insert_of_mem hl)
      have hfun : (fun d => ∑ l ∈ insert i S, F l d)
          = fun d => F i d + ∑ l ∈ S, F l d := by
        funext d
        rw [Finset.sum_insert hi]
      rw [hfun, evalG_add (hF i (Finset.mem_insert_self i S)) (isGood_finset_sum S F hS),
        ih hS, Finset.sum_insert hi]

/-- **Evaluation of a finite sum of mixed products over a common denominator.** -/
theorem sum_pairProd_eval {ι : Type*} (S : Finset ι) (κ : ι → ℤ_[p])
    (f : ι → ℕ → ℤ_[p]) (hf : ∀ l, IsGood (f l)) (a : ℕ → ℤ_[p]) (q : ι → ℕ) (m : ℕ)
    (hq : ∀ l ∈ S, q l ≤ m) :
    ∃ P : ℤ_[p][X], P.degree < (m : WithBot ℕ) ∧ ∀ z : ℤ_[p],
      evalG (fun d => ∑ l ∈ S, κ l * pairProd (f l) a (q l) d) z
          * ∏ i ∈ Finset.range m, ((a i)^2 - z)
        = (∑ l ∈ S, κ l * (evalG (f l) z * (∏ i ∈ Finset.range (q l), (a i)^2)
            * (∏ i ∈ Finset.Ico (q l) m, ((a i)^2 - z)))) - P.eval z := by
  classical
  have hgood : ∀ l, IsGood (fun d => κ l * pairProd (f l) a (q l) d) :=
    fun l => isGood_scalar _ (isGood_pairProd (hf l) a (q l))
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨0, by simp, fun z => ?_⟩
      simp only [Finset.sum_empty, eval_zero, sub_zero]
      rw [evalG_zero_fun, zero_mul]
  | @insert i S hi ih =>
      obtain ⟨P, hP, hPe⟩ := ih (fun l hl => hq l (Finset.mem_insert_of_mem hl))
      obtain ⟨Q, hQ, hQe⟩ := pairProd_eval_ext (hf i) a (hq i (Finset.mem_insert_self i S))
      refine ⟨Polynomial.C (κ i) * Q + P, ?_, fun z => ?_⟩
      · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ hP)
        exact lt_of_le_of_lt (degree_C_mul_le' _ _) hQ
      · have hfun : (fun d => ∑ l ∈ insert i S, κ l * pairProd (f l) a (q l) d)
            = fun d => κ i * pairProd (f i) a (q i) d
                + ∑ l ∈ S, κ l * pairProd (f l) a (q l) d := by
          funext d
          rw [Finset.sum_insert hi]
        rw [hfun, evalG_add (hgood i) (isGood_finset_sum S _ (fun l _ => hgood l)),
          evalG_scalar _ (isGood_pairProd (hf i) a (q i)), Finset.sum_insert hi,
          eval_add, eval_mul, eval_C]
        have h1 := hPe z
        have h2 := hQe z
        linear_combination κ i * h2 + h1

/-- A polynomial of degree `< m` with `m` distinct roots vanishes. -/
lemma poly_eq_zero_of_roots {P : ℤ_[p][X]} {m : ℕ} (hP : P.degree < (m : WithBot ℕ))
    (b : ℕ → ℤ_[p]) (hinj : Set.InjOn b (Finset.range m : Set ℕ))
    (hroot : ∀ i < m, P.eval (b i) = 0) : P = 0 := by
  classical
  by_contra hP0
  have h1 : P.natDegree < m := (natDegree_lt_iff_degree_lt hP0).mpr hP
  refine hP0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P
    ((Finset.range m).image b) ?_ ?_)
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hroot i (Finset.mem_range.mp hi)
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact h1

lemma continuous_evalG {f : ℕ → ℤ_[p]} (hf : IsGood f) : Continuous (evalG f) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgeo : Summable (fun j : ℕ => ((p : ℝ)⁻¹)^j) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  unfold evalG
  refine continuous_tsum (fun d => by fun_prop) hgeo fun d z => ?_
  exact norm_le_of_dvd (dvd_pow_evalTerm hf z d)

lemma tendsto_add_pow (b : ℤ_[p]) :
    Filter.Tendsto (fun e : ℕ => b + (p : ℤ_[p])^e) Filter.atTop (nhds b) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h0 : Filter.Tendsto (fun e : ℕ => (p : ℤ_[p])^e) Filter.atTop (nhds 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ hp1
  simpa using h0.const_add b

/-- Two continuous functions agreeing at `b + p^e` for every `e` agree at `b`. -/
lemma eq_of_eq_add_pow {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {F G : ℤ_[p] → Y} (hF : Continuous F) (hG : Continuous G) (b : ℤ_[p])
    (h : ∀ e : ℕ, F (b + (p : ℤ_[p])^e) = G (b + (p : ℤ_[p])^e)) : F b = G b := by
  have h1 := (hF.tendsto b).comp (tendsto_add_pow b)
  have h2 := (hG.tendsto b).comp (tendsto_add_pow b)
  have h3 : (F ∘ fun e : ℕ => b + (p : ℤ_[p])^e) = (G ∘ fun e : ℕ => b + (p : ℤ_[p])^e) :=
    funext h
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

/-- A good sequence vanishing at every `p^e` vanishes. -/
lemma eq_zero_of_evalG_pow : ∀ (d : ℕ) {f : ℕ → ℤ_[p]}, IsGood f →
    (∀ e : ℕ, evalG f ((p : ℤ_[p])^e) = 0) → f d = 0 := by
  intro d
  induction d with
  | zero =>
      intro f hf h
      refine eq_of_forall_dvd_sub fun e => ?_
      rw [sub_zero]
      have hv := h e
      rw [evalG_shift hf] at hv
      refine ⟨-evalG (fun d => f (d+1)) ((p : ℤ_[p])^e), ?_⟩
      linear_combination hv
  | succ d ih =>
      intro f hf h
      have h0 : f 0 = 0 := by
        refine eq_of_forall_dvd_sub fun e => ?_
        rw [sub_zero]
        have hv := h e
        rw [evalG_shift hf] at hv
        refine ⟨-evalG (fun d => f (d+1)) ((p : ℤ_[p])^e), ?_⟩
        linear_combination hv
      have hshift : ∀ e : ℕ, evalG (fun d => f (d+1)) ((p : ℤ_[p])^e) = 0 := by
        intro e
        have hz : ((p : ℤ_[p])^e) ≠ 0 := pow_ne_zero _ natCast_prime_ne_zero
        have hv := h e
        rw [evalG_shift hf, h0, zero_add] at hv
        exact (mul_eq_zero.mp hv).resolve_left hz
      exact ih (isGood_shift hf) hshift

/-- A flat congruence of good series passes through the mixed products. -/
lemma dvd_pairProd_flat {K : ℕ} {f f' : ℕ → ℤ_[p]} (hf : IsGood f) (hf' : IsGood f')
    (h : ∀ d, (p : ℤ_[p])^K ∣ f d - f' d) (a : ℕ → ℤ_[p]) (l d : ℕ) :
    (p : ℤ_[p])^K ∣ pairProd f a l d - pairProd f' a l d := by
  rw [pairProd_sub hf hf' a l d]
  have hg : IsGood (fun e => f e - f' e) := isGood_sub hf hf'
  have key : ∀ l d, (p : ℤ_[p])^K ∣ pairProd (fun e => f e - f' e) a l d := by
    intro l
    induction l with
    | zero => exact h
    | succ l ih =>
        intro d
        rw [pairProd_succ]
        exact dvd_hasSum (hasSum_tailPair (isGood_pairProd hg a l) _ d)
          fun j => (ih (d+j)).mul_right _
  exact key l d

lemma pairProd_scalar (x : ℤ_[p]) {f : ℕ → ℤ_[p]} (hf : IsGood f) (a : ℕ → ℤ_[p])
    (l d : ℕ) : pairProd (fun e => x * f e) a l d = x * pairProd f a l d := by
  induction l generalizing d with
  | zero => rfl
  | succ l ih =>
      rw [pairProd_succ, pairProd_succ]
      have h1 := hasSum_tailPair (isGood_pairProd (isGood_scalar x hf) a l) (negInv (a l)) d
      have h2 := (hasSum_tailPair (isGood_pairProd hf a l) (negInv (a l)) d).mul_left x
      refine h1.unique (h2.congr_fun fun j => ?_)
      rw [ih]
      ring

end QuotientEval

section ScalarRatios
variable {p : ℕ} [Fact p.Prime]

lemma A_succ' {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (A (k+1) : K) = A k * ((2*(k : K)+1)/(2*k+2)) := by
  rw [A, Finset.prod_range_succ, A]

/-- The reversed scalar: `A_k = A_(k+l) · A_l · ∏_{j<l} (1 - N/(2j+1))/(1 - N/(2j+2))`
with `N = 2(k+l)+1`. -/
lemma A_reverse_ratio {K : Type*} [Field K] [CharZero K] (l : ℕ) : ∀ k : ℕ,
    (A k : K) = A (k+l) * A l * ∏ j ∈ Finset.range l,
      ((1 - (2*((k+l : ℕ) : K)+1)/(2*(j : K)+1)) / (1 - (2*((k+l : ℕ) : K)+1)/(2*(j : K)+2))) := by
  induction l with
  | zero => intro k; simp [A]
  | succ l ih =>
      intro k
      have h := ih (k+1)
      rw [show k+1+l = k+(l+1) from by omega] at h
      rw [Finset.prod_range_succ, A_succ' l]
      have hk : (A (k+1) : K) = A k * ((2*(k : K)+1)/(2*k+2)) := A_succ' k
      have h1 : (2*(k : K)+1) ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
      have h2 : (2*(k : K)+2) ≠ 0 := by exact_mod_cast (show 2*k+2 ≠ 0 by omega)
      have h3 : (2*(l : K)+1) ≠ 0 := by exact_mod_cast (show 2*l+1 ≠ 0 by omega)
      have h4 : (2*(l : K)+2) ≠ 0 := by exact_mod_cast (show 2*l+2 ≠ 0 by omega)
      have hc : ((k+(l+1) : ℕ) : K) = (k : K) + l + 1 := by push_cast; ring
      have e1 : (1 - (2*((k+(l+1) : ℕ) : K)+1)/(2*(l : K)+1)) = -(2*(k : K)+2)/(2*(l : K)+1) := by
        rw [hc]; field_simp; ring
      have e2 : (1 - (2*((k+(l+1) : ℕ) : K)+1)/(2*(l : K)+2)) = -(2*(k : K)+1)/(2*(l : K)+2) := by
        rw [hc]; field_simp; ring
      rw [e1, e2]
      have hAk : (A k : K) = A (k+1) * ((2*(k : K)+2)/(2*k+1)) := by
        rw [hk]; field_simp
      rw [hAk, h]
      field_simp

lemma norm_one_sub_eq_one {t : ℚ_[p]} (ht : ‖t‖ < 1) : ‖1 - t‖ = 1 := by
  have h := Padic.add_eq_max_of_ne (q := (1 : ℚ_[p])) (r := -t)
    (by rw [norm_one, norm_neg]; exact ne_of_gt ht)
  rw [norm_one, norm_neg, max_eq_left ht.le] at h
  rwa [sub_eq_add_neg]

lemma norm_ratio_sub_one_le {t u : ℚ_[p]} {ε : ℝ} (hε : ε < 1) (ht : ‖t‖ ≤ ε)
    (hu : ‖u‖ ≤ ε) : ‖(1 - t)/(1 - u) - 1‖ ≤ ε := by
  have hu1 : ‖1 - u‖ = 1 := norm_one_sub_eq_one (lt_of_le_of_lt hu hε)
  have hne : (1 - u) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu1
    exact zero_ne_one hu1
  have e : (1 - t)/(1 - u) - 1 = (u - t)/(1 - u) := by
    field_simp
    ring
  rw [e, norm_div, hu1, div_one]
  calc ‖u - t‖ = ‖u + -t‖ := by rw [sub_eq_add_neg]
    _ ≤ max ‖u‖ ‖-t‖ := Padic.nonarchimedean _ _
    _ ≤ ε := max_le hu (by rwa [norm_neg])

lemma norm_prod_sub_one_le {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1) (x : ℕ → ℚ_[p]) (l : ℕ)
    (h : ∀ j < l, ‖x j - 1‖ ≤ ε) : ‖∏ j ∈ Finset.range l, x j - 1‖ ≤ ε := by
  induction l with
  | zero => simpa using h0
  | succ l ih =>
      have ih' := ih (fun j hj => h j (by omega))
      have hl := h l (by omega)
      have hx1 : ‖x l‖ ≤ 1 := by
        have e : x l = (x l - 1) + 1 := by ring
        rw [e]
        exact (Padic.nonarchimedean _ _).trans
          (max_le (hl.trans hε) (by rw [norm_one]))
      rw [Finset.prod_range_succ]
      have e : (∏ j ∈ Finset.range l, x j) * x l - 1
          = (∏ j ∈ Finset.range l, x j - 1) * x l + (x l - 1) := by ring
      rw [e]
      refine (Padic.nonarchimedean _ _).trans (max_le ?_ hl)
      rw [norm_mul]
      calc ‖∏ j ∈ Finset.range l, x j - 1‖ * ‖x l‖ ≤ ε * 1 :=
            mul_le_mul ih' hx1 (norm_nonneg _) h0
        _ = ε := mul_one ε

/-- An element of `ℚ_[p]` within `p^(-g)` of `1` is a `p`-adic integer congruent
to `1` modulo `p^g`. -/
lemma exists_padicInt_of_norm_sub_one (x : ℚ_[p]) (g : ℕ)
    (h : ‖x - 1‖ ≤ (p : ℝ)^(-(g : ℤ))) :
    ∃ y : ℤ_[p], (y : ℚ_[p]) = x ∧ (p : ℤ_[p])^g ∣ y - 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hε : (p : ℝ)^(-(g : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
  have hx : ‖x‖ ≤ 1 := by
    have e : x = (x - 1) + 1 := by ring
    rw [e]
    exact (Padic.nonarchimedean _ _).trans (max_le (h.trans hε) (by rw [norm_one]))
  obtain ⟨y, hy⟩ : ∃ y : ℤ_[p], (y : ℚ_[p]) = x :=
    ⟨⟨x, show x ∈ PadicInt.subring p from hx⟩, rfl⟩
  refine ⟨y, hy, ?_⟩
  have hn : ‖y - 1‖ ≤ (p : ℝ)^(-(g : ℤ)) := by
    rw [PadicInt.norm_def]
    push_cast
    rw [hy]
    exact h
  exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ g).mp hn)

lemma norm_natCast_ge {b e : ℕ} (hb : 0 < b) (hlt : b < p^(e+1)) :
    (p : ℝ)^(-(e : ℤ)) ≤ ‖(b : ℚ_[p])‖ := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 : ‖(b : ℚ_[p])‖ ≤ (p : ℝ)^(-(e : ℤ) - 1) :=
    (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ _).mp hcon
  have h2 : ‖((b : ℤ) : ℚ_[p])‖ ≤ (p : ℝ)^(-((e+1 : ℕ) : ℤ)) := by
    rw [show (-((e+1 : ℕ) : ℤ)) = -(e : ℤ) - 1 from by push_cast; ring]
    exact_mod_cast h1
  have h3 := (Padic.norm_int_le_pow_iff_dvd (p := p) (b : ℤ) (e+1)).mp h2
  have h4 : p^(e+1) ∣ b := by exact_mod_cast h3
  exact absurd (Nat.le_of_dvd hb h4) (by omega)

lemma norm_pow_div_le {R e b : ℕ} (he : e ≤ R) (hb : 0 < b) (hlt : b < p^(e+1)) :
    ‖(p : ℚ_[p])^R / (b : ℚ_[p])‖ ≤ (p : ℝ)^(-((R - e : ℕ) : ℤ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hbn := norm_natCast_ge (p := p) hb hlt
  have hbpos : 0 < ‖(b : ℚ_[p])‖ := lt_of_lt_of_le (zpow_pos hp0 _) hbn
  rw [norm_div, norm_pow, Padic.norm_p, div_le_iff₀ hbpos]
  calc ((p : ℝ)⁻¹)^R = (p : ℝ)^(-((R - e : ℕ) : ℤ)) * (p : ℝ)^(-(e : ℤ)) := by
        rw [← zpow_add₀ hp0.ne', inv_pow, ← zpow_natCast, ← zpow_neg]
        congr 1
        push_cast [Nat.cast_sub he]
        ring
    _ ≤ (p : ℝ)^(-((R - e : ℕ) : ℤ)) * ‖(b : ℚ_[p])‖ :=
        mul_le_mul_of_nonneg_left hbn (zpow_nonneg hp0.le _)

/-- **Lemma 4's normalized scalar.**  For `p^R = 2ν+1` and `l ≤ ν`, the reversed
scalar `A_(ν-l)` is `A_ν · A_l` times a `p`-adic integer congruent to `1` modulo
`p^(R - ⌊log_p 2l⌋)`. -/
theorem exists_revScalar (hp3 : 3 < p) {R ν l : ℕ} (hν : p^R = 2*ν+1) (hl : l ≤ ν) :
    ∃ s : ℤ_[p], Apad p (ν - l) = Apad p ν * Apad p l * s ∧
      (p : ℤ_[p])^(R - Nat.log p (2*l)) ∣ s - 1 := by
  have hp1 : 1 < p := by omega
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · exact ⟨1, by simp, by simp⟩
  have hlog : Nat.log p (2*l) < R := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hlt : 2*l < p^(Nat.log p (2*l) + 1) := Nat.lt_pow_succ_log_self hp1 _
  set g := R - Nat.log p (2*l) with hg
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp1
  have hε1 : (p : ℝ)^(-(g : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hpR (by omega))
  have hN : (2*((ν : ℕ) : ℚ_[p])+1) = (p : ℚ_[p])^R := by
    exact_mod_cast (congrArg (Nat.cast : ℕ → ℚ_[p]) hν).symm
  set x : ℕ → ℚ_[p] := fun j =>
    (1 - (2*((ν : ℕ) : ℚ_[p])+1)/(2*(j : ℚ_[p])+1)) / (1 - (2*((ν : ℕ) : ℚ_[p])+1)/(2*(j : ℚ_[p])+2))
    with hx
  have hxj : ∀ j < l, ‖x j - 1‖ ≤ (p : ℝ)^(-(g : ℤ)) := by
    intro j hj
    refine norm_ratio_sub_one_le hε1 ?_ ?_
    · rw [hN]
      have := norm_pow_div_le (p := p) (R := R) (e := Nat.log p (2*l)) (b := 2*j+1)
        hlog.le (by omega) (by omega)
      simpa using this
    · rw [hN]
      have := norm_pow_div_le (p := p) (R := R) (e := Nat.log p (2*l)) (b := 2*j+2)
        hlog.le (by omega) (by omega)
      simpa using this
  have hprod := norm_prod_sub_one_le (zpow_nonneg (by positivity) _) hε1.le x l hxj
  obtain ⟨s, hs, hsd⟩ := exists_padicInt_of_norm_sub_one _ g hprod
  refine ⟨s, ?_, hsd⟩
  have hrat := A_reverse_ratio (K := ℚ_[p]) l (ν - l)
  rw [show ν - l + l = ν from by omega] at hrat
  apply PadicInt.ext
  push_cast
  rw [coe_Apad hp3, coe_Apad hp3, coe_Apad hp3, hs]
  exact hrat

/-- **`B_l(N^2) ≡ 1`.**  The scalar `B_l(N^2)` of `D_N`, for `N = p^R = 2ν+1` and
`l ≤ ν`, is a `p`-adic integer congruent to `1` modulo `p^(R - ⌊log_p 2l⌋)`. -/
theorem exists_Bscalar {R ν l : ℕ} (hν : p^R = 2*ν+1) (hl : l ≤ ν) :
    ∃ σ : ℤ_[p], (σ : ℚ_[p]) = B l ((2*((ν : ℕ) : ℚ_[p])+1)^2) ∧
      (p : ℤ_[p])^(R - Nat.log p (2*l)) ∣ σ - 1 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · exact ⟨1, by simp [B], by simp⟩
  have hlog : Nat.log p (2*l) < R := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hlt : 2*l < p^(Nat.log p (2*l) + 1) := Nat.lt_pow_succ_log_self hp1 _
  set g := R - Nat.log p (2*l) with hg
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp1
  have hε1 : (p : ℝ)^(-(g : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hpR.le)
  have hε0 : (0 : ℝ) ≤ (p : ℝ)^(-(g : ℤ)) := zpow_nonneg (by positivity) _
  have hN : (2*((ν : ℕ) : ℚ_[p])+1) = (p : ℚ_[p])^R := by
    exact_mod_cast (congrArg (Nat.cast : ℕ → ℚ_[p]) hν).symm
  have hxj : ∀ j < l, ‖(1 - (2*((ν : ℕ) : ℚ_[p])+1)^2/(2*(j : ℚ_[p])+1)^2) - 1‖
      ≤ (p : ℝ)^(-(g : ℤ)) := by
    intro j hj
    have h1 := norm_pow_div_le (p := p) (R := R) (e := Nat.log p (2*l)) (b := 2*j+1)
      hlog.le (by omega) (by omega)
    have e : (1 - (2*((ν : ℕ) : ℚ_[p])+1)^2/(2*(j : ℚ_[p])+1)^2) - 1
        = -(((p : ℚ_[p])^R / ((2*j+1 : ℕ) : ℚ_[p]))^2) := by
      rw [hN]
      push_cast
      rw [div_pow]
      ring
    rw [e, norm_neg, norm_pow]
    calc ‖(p : ℚ_[p])^R / ((2*j+1 : ℕ) : ℚ_[p])‖^2
        ≤ ((p : ℝ)^(-(g : ℤ)))^2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (p : ℝ)^(-(g : ℤ)) * (p : ℝ)^(-(g : ℤ)) := by ring
      _ ≤ (p : ℝ)^(-(g : ℤ)) * 1 := mul_le_mul_of_nonneg_left hε1 hε0
      _ = (p : ℝ)^(-(g : ℤ)) := mul_one _
  have hprod := norm_prod_sub_one_le hε0 hε1 _ l hxj
  obtain ⟨σ, hσ, hσd⟩ := exists_padicInt_of_norm_sub_one _ g hprod
  exact ⟨σ, hσ, hσd⟩

end ScalarRatios

section RevSeries
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

lemma coeQ_prod {ι : Type*} (S : Finset ι) (f : ι → ℤ_[p]) :
    (((∏ i ∈ S, f i : ℤ_[p])) : ℚ_[p]) = ∏ i ∈ S, (f i : ℚ_[p]) :=
  map_prod (PadicInt.Coe.ringHom (p := p)) f S

lemma coeQ_sum {ι : Type*} (S : Finset ι) (f : ι → ℤ_[p]) :
    (((∑ i ∈ S, f i : ℤ_[p])) : ℚ_[p]) = ∑ i ∈ S, (f i : ℚ_[p]) :=
  map_sum (PadicInt.Coe.ringHom (p := p)) f S

lemma coeQ_inv {x : ℤ_[p]} (hx : ‖x‖ = 1) : ((x.inv : ℤ_[p]) : ℚ_[p]) = (x : ℚ_[p])⁻¹ := by
  have h := PadicInt.mul_inv hx
  have h2 : (x : ℚ_[p]) * ((x.inv : ℤ_[p]) : ℚ_[p]) = 1 := by
    have := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) h
    simpa using this
  exact eq_inv_of_mul_eq_one_right h2

/-- The positive expansion of `(1 - p^2 z/c^2)^{-1}` as a power series. -/
noncomputable def posSer (c : ℤ_[p]) : PowerSeries ℤ_[p] := PowerSeries.mk (posInv c)

lemma isGoodP_posSer (c : ℤ_[p]) : IsGoodP (posSer c) := by
  intro d
  rw [posSer, coeff_mk]
  exact isGood_posInv c d

lemma posSer_mul_linFactor (c : ℤ_[p]) : posSer c * linFactor (c.inv^2) = 1 := by
  refine PowerSeries.ext fun d => ?_
  rw [linFactor, mul_sub, mul_one, map_sub,
    show posSer c * (PowerSeries.C ((p : ℤ_[p])^2 * c.inv^2) * PowerSeries.X)
      = PowerSeries.C ((p : ℤ_[p])^2 * c.inv^2) * posSer c * PowerSeries.X from by ring]
  cases d with
  | zero =>
      rw [coeff_zero_mul_X, posSer, coeff_mk, posInv_zero]
      simp
  | succ d =>
      rw [coeff_succ_mul_X, coeff_C_mul, posSer, coeff_mk, coeff_mk, coeff_one,
        if_neg (Nat.succ_ne_zero d)]
      have h := posInv_succ_rec c d
      linear_combination h

lemma evalP_posSer_mul (c z : ℤ_[p]) :
    evalP (posSer c) z * (1 - (p : ℤ_[p])^2 * c.inv^2 * z) = 1 := by
  rw [← evalP_linFactor, ← evalP_mul (isGoodP_posSer c) (isGoodP_linFactor _),
    posSer_mul_linFactor, evalP_one]

lemma congP_posSer {k : ℕ} {c c' : ℤ_[p]} (hc : ‖c‖ = 1) (hc' : ‖c'‖ = 1)
    (h : (p : ℤ_[p])^k ∣ c - c') : CongP k (posSer c) (posSer c') := by
  intro d
  rw [posSer, posSer, coeff_mk, coeff_mk, show 2*d+k = k+2*d from by ring]
  exact dvd_posInv_sub hc hc' h d

/-- The reversed node `N - (2j+2)`. -/
noncomputable def rnode (N : ℤ_[p]) (j : ℕ) : ℤ_[p] := N - (2*(j : ℤ_[p])+2)

/-- The positive factor attached to the index `j` of a reversed term: trivial
when `p ∣ j+1` (those denominators are expanded in nonpositive degrees). -/
noncomputable def posFac (node : ℕ → ℤ_[p]) (j : ℕ) : PowerSeries ℤ_[p] :=
  if p ∣ j+1 then 1 else posSer (node j)

lemma isGoodP_posFac (node : ℕ → ℤ_[p]) (j : ℕ) : IsGoodP (posFac node j) := by
  unfold posFac
  split
  · exact isGoodP_one
  · exact isGoodP_posSer _

/-- The good part of the reversed term of index `l`: `U(z)` times the positive
expansions of the denominators prime to `p`. -/
noncomputable def revSer (n : ℕ) (node : ℕ → ℤ_[p]) (l : ℕ) : PowerSeries ℤ_[p] :=
  oddProd p n * ∏ j ∈ Finset.range l, posFac node j

lemma isGoodP_oddProd (n : ℕ) : IsGoodP (oddProd p n) :=
  isGoodP_prod _ _ fun _ _ => isGoodP_factorAt _

lemma isGoodP_revSer (n : ℕ) (node : ℕ → ℤ_[p]) (l : ℕ) : IsGoodP (revSer n node l) :=
  isGoodP_mul (isGoodP_oddProd n) (isGoodP_prod _ _ fun _ _ => isGoodP_posFac _ _)

lemma revSer_succ (n : ℕ) (node : ℕ → ℤ_[p]) (l : ℕ) :
    revSer n node (l+1) = revSer n node l * posFac node l := by
  rw [revSer, revSer, Finset.prod_range_succ, mul_assoc]

lemma coe_evalP_factorAt (j : ℕ) (z : ℤ_[p]) :
    ((evalP (factorAt p j) z : ℤ_[p]) : ℚ_[p])
      = if p ∣ j then 1 else 1 - (p : ℚ_[p])^2 * (z : ℚ_[p]) / (j : ℚ_[p])^2 := by
  by_cases h : p ∣ j
  · simp [factorAt, h]
  · rw [factorAt, if_neg h, if_neg h, evalP_linFactor]
    push_cast
    rw [coeQ_inv (norm_natCast_eq_one h)]
    push_cast
    rw [div_eq_mul_inv, inv_pow]
    ring

lemma coe_evalP_oddProd (n : ℕ) (z : ℤ_[p]) :
    ((evalP (oddProd p n) z : ℤ_[p]) : ℚ_[p])
      = ∏ i ∈ (Finset.range n).filter (fun i => ¬ p ∣ (2*i+1)),
          (1 - (p : ℚ_[p])^2 * (z : ℚ_[p]) / (2*(i : ℚ_[p])+1)^2) := by
  rw [oddProd, evalP_prod _ _ (fun _ _ => isGoodP_factorAt _), coeQ_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [coe_evalP_factorAt]
  by_cases h : p ∣ 2*i+1
  · rw [if_pos h, if_neg (not_not.mpr h)]
  · rw [if_neg h, if_pos h]
    push_cast
    rfl

lemma coe_evalP_posFac_mul {node : ℕ → ℤ_[p]} (j : ℕ) (hunit : ¬ p ∣ j+1 → ‖node j‖ = 1)
    (z : ℤ_[p]) :
    ((evalP (posFac node j) z : ℤ_[p]) : ℚ_[p])
      * (if p ∣ j+1 then 1 else 1 - (p : ℚ_[p])^2 * (z : ℚ_[p]) / ((node j : ℤ_[p]) : ℚ_[p])^2)
      = 1 := by
  by_cases h : p ∣ j+1
  · simp [posFac, h]
  · rw [posFac, if_neg h, if_neg h]
    have h1 := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) (evalP_posSer_mul (node j) z)
    simp only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_pow,
      PadicInt.coe_natCast] at h1
    rw [coeQ_inv (hunit h)] at h1
    have e : (1 - (p : ℚ_[p])^2 * (z : ℚ_[p]) / ((node j : ℤ_[p]) : ℚ_[p])^2)
        = (1 - (p : ℚ_[p])^2 * (((node j : ℤ_[p]) : ℚ_[p]))⁻¹^2 * (z : ℚ_[p])) := by
      rw [div_eq_mul_inv, inv_pow]
      ring
    rw [e]
    exact h1

lemma coe_rnode (N : ℤ_[p]) (j : ℕ) :
    ((rnode N j : ℤ_[p]) : ℚ_[p]) = (N : ℚ_[p]) - (2*(j : ℚ_[p])+2) := by
  unfold rnode
  push_cast [show ((2 : ℤ_[p]) : ℚ_[p]) = 2 from rfl]
  ring

/-- The tail of `B_m`, cleared: with `a_i = (2m+1) - (2i+2)` the first `m-j`
constants and the last `j` cleared factors give `B_j(z)` times all the
constants. -/
lemma B_tail {K : Type*} [Field K] [CharZero K] (m : ℕ) (z : K) : ∀ j : ℕ, j ≤ m →
    (∏ i ∈ Finset.range (m-j), ((2*(m : K)+1) - (2*(i : K)+2))^2)
      * ∏ i ∈ Finset.Ico (m-j) m, (((2*(m : K)+1) - (2*(i : K)+2))^2 - z)
    = B j z * ∏ i ∈ Finset.range m, ((2*(m : K)+1) - (2*(i : K)+2))^2 := by
  intro j
  induction j with
  | zero => intro _; simp [B]
  | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have ht : m - j = (m - (j+1)) + 1 := by omega
      rw [ht, Finset.prod_range_succ] at ih'
      rw [Finset.prod_eq_prod_Ico_succ_bot (show m - (j+1) < m by omega)]
      have hcast : ((m - (j+1) : ℕ) : K) = (m : K) - j - 1 := by
        rw [Nat.cast_sub hj]; push_cast; ring
      have hnode : (2*(m : K)+1) - (2*((m - (j+1) : ℕ) : K)+2) = 2*(j : K)+1 := by
        rw [hcast]; ring
      have hne : (2*(j : K)+1) ≠ 0 := by exact_mod_cast (show 2*j+1 ≠ 0 by omega)
      have hB : B (j+1) z = B j z * (1 - z/(2*(j : K)+1)^2) := by
        rw [B, Finset.prod_range_succ, B]
      rw [hnode] at ih' ⊢
      rw [hB]
      have e : (2*(j : K)+1)^2 - z = (2*(j : K)+1)^2 * (1 - z/(2*(j : K)+1)^2) := by
        field_simp
      rw [e]
      linear_combination (1 - z/(2*(j : K)+1)^2) * ih'

lemma succ_div_of_not_dvd' {p l : ℕ} (hp0 : 0 < p) (h : ¬ p ∣ l+1) : (l+1)/p = l/p := by
  have hdm := Nat.div_add_mod l p
  have hlt := Nat.mod_lt l hp0
  have hne : l % p + 1 ≠ p := by
    intro he
    apply h
    refine ⟨l/p + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [Nat.mul_comm]; omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

/-- **One reversed term is `B_(n-l)(p^2 z)`.**  At every `z` that is not one of
the lower nodes, the good part of the reversed term of index `l` times the
surviving part `B_(m-⌊l/p⌋)(z)` of `B_m` is `B_(n-l)(p^2 z)`. -/
lemma coe_evalP_revSer_mul_B (hp3 : 3 < p) {r n m : ℕ} (hr : 0 < r) (hn : p^r = 2*n+1)
    (hm : p^(r-1) = 2*m+1) (z : ℤ_[p])
    (hz : ∀ i < m, (z : ℚ_[p]) ≠ ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2) :
    ∀ l, l ≤ n →
      ((evalP (revSer n (rnode ((p : ℤ_[p])^r)) l) z : ℤ_[p]) : ℚ_[p])
          * B (m - l/p) (z : ℚ_[p])
        = B (n - l) ((p : ℚ_[p])^2 * (z : ℚ_[p])) := by
  have hpP := (Fact.out : p.Prime)
  have hp0 : 0 < p := hpP.pos
  have hodd : p % 2 = 1 := by
    rcases hpP.eq_two_or_odd with h | h
    · omega
    · exact h
  obtain ⟨k, hk⟩ : ∃ k, p = 2*k+1 := ⟨p/2, by omega⟩
  have hnm : n = p*m + k := bound_relation hr hk hn hm
  have hNQ : (2*(n : ℚ_[p])+1) = (p : ℚ_[p])^r := by
    exact_mod_cast (congrArg (Nat.cast : ℕ → ℚ_[p]) hn).symm
  have hMQ : (2*(m : ℚ_[p])+1) = (p : ℚ_[p])^(r-1) := by
    exact_mod_cast (congrArg (Nat.cast : ℕ → ℚ_[p]) hm).symm
  intro l
  induction l with
  | zero =>
      intro _
      rw [revSer, Finset.prod_range_zero, mul_one, coe_evalP_oddProd, Nat.zero_div,
        Nat.sub_zero, Nat.sub_zero]
      exact (B_split hk hp0 hnm (z : ℚ_[p])).symm
  | succ l ih =>
      intro hl
      have ih' := ih (by omega)
      have hBn : B (n - l) ((p : ℚ_[p])^2 * (z : ℚ_[p]))
          = B (n - (l+1)) ((p : ℚ_[p])^2 * (z : ℚ_[p]))
            * (1 - (p : ℚ_[p])^2 * (z : ℚ_[p]) / ((p : ℚ_[p])^r - (2*(l : ℚ_[p])+2))^2) := by
        have hs : n - l = (n - (l+1)) + 1 := by omega
        rw [hs, B, Finset.prod_range_succ, ← B]
        congr 2
        have hcast : ((n - (l+1) : ℕ) : ℚ_[p]) = (n : ℚ_[p]) - l - 1 := by
          rw [Nat.cast_sub hl]; push_cast; ring
        rw [hcast, ← hNQ]
        ring
      rw [hBn] at ih'
      rw [revSer_succ, evalP_mul (isGoodP_revSer _ _ _) (isGoodP_posFac _ _)]
      push_cast
      have hpos := coe_evalP_posFac_mul (node := rnode ((p : ℤ_[p])^r)) l
        (fun h => norm_node_eq_one hr hodd h) z
      rw [coe_rnode] at hpos
      push_cast at hpos
      by_cases hd : p ∣ l+1
      · rw [if_pos hd, mul_one] at hpos
        obtain ⟨i, hi⟩ := exists_of_dvd_succ hp0 hd
        have hli : l/p = i := by
          refine Nat.div_eq_of_lt_le ?_ ?_
          · have : i * p + p = l + 1 := by rw [hi]; ring
            omega
          · have : (i+1) * p = l + 1 := by rw [hi]; ring
            omega
        have hli1 : (l+1)/p = i+1 := by
          rw [hi]; exact Nat.mul_div_cancel_left _ hp0
        have him : i + 1 ≤ m := by
          by_contra hc
          have h1 : p*(m+1) ≤ p*(i+1) := Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_add, Nat.mul_one] at h1
          omega
        have hfac := factor_node_div (K := ℚ_[p]) hr hp0 hi (z : ℚ_[p])
        rw [hfac] at ih'
        rw [hli] at ih'
        rw [hli1, hpos, mul_one]
        have hs : m - i = (m - (i+1)) + 1 := by omega
        have hcast : ((m - (i+1) : ℕ) : ℚ_[p]) = (m : ℚ_[p]) - i - 1 := by
          rw [Nat.cast_sub him]; push_cast; ring
        have hBm : B (m - i) (z : ℚ_[p]) = B (m - (i+1)) (z : ℚ_[p])
            * (1 - (z : ℚ_[p]) / ((p : ℚ_[p])^(r-1) - (2*(i : ℚ_[p])+2))^2) := by
          rw [hs, B, Finset.prod_range_succ, ← B]
          congr 2
          rw [hcast, ← hMQ]
          ring
        rw [hBm, ← mul_assoc] at ih'
        have hane : ((p : ℚ_[p])^(r-1) - (2*(i : ℚ_[p])+2)) ≠ 0 := by
          rw [← hMQ]
          have : (2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2) = ((2*(m - (i+1))+1 : ℕ) : ℚ_[p]) := by
            push_cast [Nat.cast_sub him]; ring
          rw [this]
          exact_mod_cast (show 2*(m-(i+1))+1 ≠ 0 by omega)
        have hφ : (1 - (z : ℚ_[p]) / ((p : ℚ_[p])^(r-1) - (2*(i : ℚ_[p])+2))^2) ≠ 0 := by
          intro h0
          have h1 : (z : ℚ_[p]) = ((p : ℚ_[p])^(r-1) - (2*(i : ℚ_[p])+2))^2 :=
            (div_eq_one_iff_eq (pow_ne_zero 2 hane)).mp (sub_eq_zero.mp h0).symm
          rw [← hMQ] at h1
          exact hz i (by omega) h1
        exact mul_right_cancel₀ hφ ih'
      · rw [if_neg hd] at hpos
        rw [succ_div_of_not_dvd' hp0 hd]
        linear_combination
          ((evalP (posFac (rnode ((p : ℤ_[p])^r)) l) z : ℤ_[p]) : ℚ_[p]) * ih'
          + B (n - (l+1)) ((p : ℚ_[p])^2 * (z : ℚ_[p])) * hpos

end RevSeries

section QuotientE
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

/-- **The quotient `Q = E/B_m`, defined by its reversed expansion.** -/
noncomputable def Qseq (r n m : ℕ) (Gs : PowerSeries ℤ_[p]) : ℕ → ℤ_[p] := fun d =>
  (∑ l ∈ Finset.range (n+1), Apad p (n-l)^3 *
      pairProd (fun e => coeff e (revSer n (rnode ((p : ℤ_[p])^r)) l))
        (rnode ((p : ℤ_[p])^(r-1))) (l/p) d)
  - ∑ l ∈ Finset.range (m+1), Apad p (m-l)^3 *
      pairProd (fun e => coeff e Gs) (rnode ((p : ℤ_[p])^(r-1))) l d

lemma isGood_Qseq (r n m : ℕ) {Gs : PowerSeries ℤ_[p]} (hG : IsGoodP Gs) :
    IsGood (Qseq r n m Gs) :=
  isGood_sub
    (isGood_finset_sum _ _ fun l _ =>
      isGood_scalar _ (isGood_pairProd (isGoodP_revSer _ _ l) _ _))
    (isGood_finset_sum _ _ fun l _ => isGood_scalar _ (isGood_pairProd hG _ _))

/-- The cleared numerator of the reversed sums. -/
noncomputable def RE (r n m : ℕ) (Gs : PowerSeries ℤ_[p]) (z : ℤ_[p]) : ℤ_[p] :=
  (∑ l ∈ Finset.range (n+1), Apad p (n-l)^3 *
      (evalP (revSer n (rnode ((p : ℤ_[p])^r)) l) z
        * (∏ i ∈ Finset.range (l/p), (rnode ((p : ℤ_[p])^(r-1)) i)^2)
        * ∏ i ∈ Finset.Ico (l/p) m, ((rnode ((p : ℤ_[p])^(r-1)) i)^2 - z)))
  - ∑ l ∈ Finset.range (m+1), Apad p (m-l)^3 *
      (evalP Gs z
        * (∏ i ∈ Finset.range l, (rnode ((p : ℤ_[p])^(r-1)) i)^2)
        * ∏ i ∈ Finset.Ico l m, ((rnode ((p : ℤ_[p])^(r-1)) i)^2 - z))

lemma continuous_evalP {f : PowerSeries ℤ_[p]} (hf : IsGoodP f) : Continuous (evalP f) :=
  continuous_evalG (isGood_of_isGoodP hf)

lemma continuous_RE (r n m : ℕ) {Gs : PowerSeries ℤ_[p]} (hG : IsGoodP Gs) :
    Continuous (RE r n m Gs) := by
  unfold RE
  refine Continuous.sub ?_ ?_
  · refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
    refine ((continuous_evalP (isGoodP_revSer _ _ l)).mul continuous_const).mul ?_
    exact continuous_finsetProd _ fun i _ => continuous_const.sub continuous_id
  · refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
    refine ((continuous_evalP hG).mul continuous_const).mul ?_
    exact continuous_finsetProd _ fun i _ => continuous_const.sub continuous_id

lemma continuous_F (b : ℕ) : Continuous (fun w : ℚ_[p] => F b w) := by
  unfold F B
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun i _ => by fun_prop

lemma coe_rnodeM {r m : ℕ} (hm : p^(r-1) = 2*m+1) (i : ℕ) :
    ((rnode ((p : ℤ_[p])^(r-1)) i : ℤ_[p]) : ℚ_[p])
      = (2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2) := by
  have hMQ : (2*(m : ℚ_[p])+1) = (p : ℚ_[p])^(r-1) := by
    exact_mod_cast (congrArg (Nat.cast : ℕ → ℚ_[p]) hm).symm
  rw [coe_rnode, hMQ]
  push_cast
  rfl

lemma rnodeM_eq_natCast {r m : ℕ} (hm : p^(r-1) = 2*m+1) {i : ℕ} (hi : i < m) :
    rnode ((p : ℤ_[p])^(r-1)) i = ((2*(m-1-i)+1 : ℕ) : ℤ_[p]) := by
  have hM : (p : ℤ_[p])^(r-1) = ((2*m+1 : ℕ) : ℤ_[p]) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ_[p]) hm
  unfold rnode
  rw [hM]
  have hc : ((m-1-i : ℕ) : ℤ_[p]) = (m : ℤ_[p]) - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  push_cast
  rw [hc]
  ring

lemma rnodeM_sq_injOn {r m : ℕ} (hm : p^(r-1) = 2*m+1) :
    Set.InjOn (fun i => (rnode ((p : ℤ_[p])^(r-1)) i)^2) (Finset.range m : Set ℕ) := by
  intro i hi j hj h
  rw [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only at h
  rw [rnodeM_eq_natCast hm hi, rnodeM_eq_natCast hm hj] at h
  have h2 : (2*(m-1-i)+1)^2 = (2*(m-1-j)+1)^2 := by exact_mod_cast h
  have h3 := Nat.pow_left_injective (show 2 ≠ 0 by norm_num) h2
  omega

lemma F_reflect {K : Type*} [Field K] [CharZero K] (b : ℕ) (w : K) :
    ∑ l ∈ Finset.range (b+1), (A (b-l) : K)^3 * B (b-l) w = F b w := by
  rw [F]
  have h := Finset.sum_range_reflect (fun k => (A k : K)^3 * B k w) (b+1)
  simpa using h

/-- **The cleared numerator is the cleared `E`**, away from the lower nodes. -/
lemma coe_RE (hp3 : 3 < p) {r n m : ℕ} (hr : 0 < r) (hn : p^r = 2*n+1)
    (hm : p^(r-1) = 2*m+1) (Gs : PowerSeries ℤ_[p]) (z : ℤ_[p])
    (hz : ∀ i < m, (z : ℚ_[p]) ≠ ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2) :
    ((RE r n m Gs z : ℤ_[p]) : ℚ_[p])
      = (F n ((p : ℚ_[p])^2 * (z : ℚ_[p])) - ((evalP Gs z : ℤ_[p]) : ℚ_[p]) * F m (z : ℚ_[p]))
        * ∏ i ∈ Finset.range m, ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2 := by
  have hpP := (Fact.out : p.Prime)
  have hp0 : 0 < p := hpP.pos
  obtain ⟨k, hk⟩ : ∃ k, p = 2*k+1 := ⟨p/2, by
    rcases hpP.eq_two_or_odd with h | h <;> omega⟩
  have hnm : n = p*m + k := bound_relation hr hk hn hm
  have h1 : ∀ l ∈ Finset.range (n+1),
      ((Apad p (n-l)^3 *
        (evalP (revSer n (rnode ((p : ℤ_[p])^r)) l) z
          * (∏ i ∈ Finset.range (l/p), (rnode ((p : ℤ_[p])^(r-1)) i)^2)
          * ∏ i ∈ Finset.Ico (l/p) m, ((rnode ((p : ℤ_[p])^(r-1)) i)^2 - z)) : ℤ_[p]) : ℚ_[p])
      = ((A (n-l) : ℚ_[p])^3 * B (n-l) ((p : ℚ_[p])^2 * (z : ℚ_[p])))
        * ∏ i ∈ Finset.range m, ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2 := by
    intro l hl
    have hln : l ≤ n := by rw [Finset.mem_range] at hl; omega
    have hq : l/p ≤ m := by
      have h1 : l/p ≤ n/p := Nat.div_le_div_right hln
      have h2 : n/p = m := by
        rw [hnm, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      omega
    rw [PadicInt.coe_mul, PadicInt.coe_pow, coe_Apad hp3, PadicInt.coe_mul, PadicInt.coe_mul,
      coeQ_prod, coeQ_prod]
    simp only [PadicInt.coe_sub, PadicInt.coe_pow, coe_rnodeM hm]
    have hB := B_tail (K := ℚ_[p]) m (z : ℚ_[p]) (m - l/p) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hq] at hB
    have hT := coe_evalP_revSer_mul_B hp3 hr hn hm z hz l hln
    linear_combination
      (A (n-l) : ℚ_[p])^3 * ((evalP (revSer n (rnode ((p : ℤ_[p])^r)) l) z : ℤ_[p]) : ℚ_[p]) * hB
      + (A (n-l) : ℚ_[p])^3
        * (∏ i ∈ Finset.range m, ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2) * hT
  have h2 : ∀ l ∈ Finset.range (m+1),
      ((Apad p (m-l)^3 *
        (evalP Gs z
          * (∏ i ∈ Finset.range l, (rnode ((p : ℤ_[p])^(r-1)) i)^2)
          * ∏ i ∈ Finset.Ico l m, ((rnode ((p : ℤ_[p])^(r-1)) i)^2 - z)) : ℤ_[p]) : ℚ_[p])
      = ((A (m-l) : ℚ_[p])^3 * B (m-l) (z : ℚ_[p]))
        * (((evalP Gs z : ℤ_[p]) : ℚ_[p])
          * ∏ i ∈ Finset.range m, ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2) := by
    intro l hl
    have hlm : l ≤ m := by rw [Finset.mem_range] at hl; omega
    rw [PadicInt.coe_mul, PadicInt.coe_pow, coe_Apad hp3, PadicInt.coe_mul, PadicInt.coe_mul,
      coeQ_prod, coeQ_prod]
    simp only [PadicInt.coe_sub, PadicInt.coe_pow, coe_rnodeM hm]
    have hB := B_tail (K := ℚ_[p]) m (z : ℚ_[p]) (m - l) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hlm] at hB
    linear_combination
      (A (m-l) : ℚ_[p])^3 * ((evalP Gs z : ℤ_[p]) : ℚ_[p]) * hB
  rw [RE, PadicInt.coe_sub, coeQ_sum, coeQ_sum, Finset.sum_congr rfl h1,
    Finset.sum_congr rfl h2, ← Finset.sum_mul, ← Finset.sum_mul, F_reflect, F_reflect]
  ring

/-- The evaluation of `Qseq` over the common denominator, up to a polynomial of
degree `< m`. -/
lemma Qseq_poly (hp3 : 3 < p) {r n m : ℕ} (hr : 0 < r) (hn : p^r = 2*n+1)
    (hm : p^(r-1) = 2*m+1) {Gs : PowerSeries ℤ_[p]} (hG : IsGoodP Gs) :
    ∃ P : Polynomial ℤ_[p], P.degree < (m : WithBot ℕ) ∧ ∀ z : ℤ_[p],
      evalG (Qseq r n m Gs) z * ∏ i ∈ Finset.range m, ((rnode ((p : ℤ_[p])^(r-1)) i)^2 - z)
        = RE r n m Gs z - P.eval z := by
  have hpP := (Fact.out : p.Prime)
  have hp0 : 0 < p := hpP.pos
  obtain ⟨k, hk⟩ : ∃ k, p = 2*k+1 := ⟨p/2, by
    rcases hpP.eq_two_or_odd with h | h <;> omega⟩
  have hnm : n = p*m + k := bound_relation hr hk hn hm
  have hq : ∀ l ∈ Finset.range (n+1), l/p ≤ m := by
    intro l hl
    have hln : l ≤ n := by rw [Finset.mem_range] at hl; omega
    have h1 : l/p ≤ n/p := Nat.div_le_div_right hln
    have h2 : n/p = m := by
      rw [hnm, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    omega
  obtain ⟨P1, hP1, h1⟩ := sum_pairProd_eval (Finset.range (n+1))
    (fun l => Apad p (n-l)^3)
    (fun l e => coeff e (revSer n (rnode ((p : ℤ_[p])^r)) l))
    (fun l => isGoodP_revSer _ _ l) (rnode ((p : ℤ_[p])^(r-1))) (fun l => l/p) m hq
  obtain ⟨P2, hP2, h2⟩ := sum_pairProd_eval (Finset.range (m+1))
    (fun l => Apad p (m-l)^3)
    (fun _ e => coeff e Gs)
    (fun _ => hG) (rnode ((p : ℤ_[p])^(r-1))) (fun l => l) m
    (fun l hl => Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  refine ⟨P1 - P2, lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hP1 hP2), fun z => ?_⟩
  have hsplit : evalG (Qseq r n m Gs) z
      = evalG (fun d => ∑ l ∈ Finset.range (n+1), Apad p (n-l)^3 *
          pairProd (fun e => coeff e (revSer n (rnode ((p : ℤ_[p])^r)) l))
            (rnode ((p : ℤ_[p])^(r-1))) (l/p) d) z
        - evalG (fun d => ∑ l ∈ Finset.range (m+1), Apad p (m-l)^3 *
          pairProd (fun e => coeff e Gs) (rnode ((p : ℤ_[p])^(r-1))) l d) z :=
    evalG_sub
      (isGood_finset_sum _ _ fun l _ =>
        isGood_scalar _ (isGood_pairProd (isGoodP_revSer _ _ l) _ _))
      (isGood_finset_sum _ _ fun l _ => isGood_scalar _ (isGood_pairProd hG _ _)) z
  rw [hsplit, sub_mul, h1 z, h2 z, Polynomial.eval_sub]
  unfold RE evalP
  ring

/-- **The quotient is the quotient.**  If `E(z) = F_n(p^2 z) - G(z) F_m(z)`
vanishes at the lower nodes, then the sequence `Qseq` evaluates to `E/B_m` at
every point of `ℤ_[p]` that is not a lower node. -/
theorem Qseq_spec (hp3 : 3 < p) {r n m : ℕ} (hr : 0 < r) (hn : p^r = 2*n+1)
    (hm : p^(r-1) = 2*m+1) {Gs : PowerSeries ℤ_[p]} (hG : IsGoodP Gs)
    (hvan : ∀ i < m,
      F n ((p : ℚ_[p])^2 * ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2)
        - ((evalP Gs ((rnode ((p : ℤ_[p])^(r-1)) i)^2) : ℤ_[p]) : ℚ_[p])
          * F m (((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2) = 0)
    (z : ℤ_[p])
    (hz : ∀ i < m, (z : ℚ_[p]) ≠ ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2) :
    ((evalG (Qseq r n m Gs) z : ℤ_[p]) : ℚ_[p]) * B m (z : ℚ_[p])
      = F n ((p : ℚ_[p])^2 * (z : ℚ_[p])) - ((evalP Gs z : ℤ_[p]) : ℚ_[p]) * F m (z : ℚ_[p]) := by
  have hpP := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := by
    rcases hpP.eq_two_or_odd with h | h <;> omega
  obtain ⟨P, hP, hPe⟩ := Qseq_poly hp3 hr hn hm hG
  set a : ℕ → ℤ_[p] := rnode ((p : ℤ_[p])^(r-1)) with ha
  set Pi0 : ℚ_[p] := ∏ i ∈ Finset.range m, ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2 with hPi0
  have hcoe : Continuous (fun z : ℤ_[p] => (z : ℚ_[p])) := continuous_subtype_val
  have hcF : Continuous (fun z : ℤ_[p] => ((RE r n m Gs z : ℤ_[p]) : ℚ_[p])) :=
    hcoe.comp (continuous_RE r n m hG)
  have hcG : Continuous (fun z : ℤ_[p] =>
      (F n ((p : ℚ_[p])^2 * (z : ℚ_[p])) - ((evalP Gs z : ℤ_[p]) : ℚ_[p]) * F m (z : ℚ_[p])) * Pi0) := by
    refine Continuous.mul (Continuous.sub ?_ (Continuous.mul ?_ ?_)) continuous_const
    · exact (continuous_F n).comp (continuous_const.mul hcoe)
    · exact hcoe.comp (continuous_evalP hG)
    · exact (continuous_F m).comp hcoe
  have hRE0 : ∀ i < m, RE r n m Gs ((a i)^2) = 0 := by
    intro i hi
    have key := eq_of_eq_add_pow hcF hcG ((a i)^2) (fun e => by
      refine coe_RE hp3 hr hn hm Gs _ (fun j hj => ?_)
      intro heq
      rw [← coe_rnodeM hm j, ← PadicInt.coe_pow] at heq
      have heq' := PadicInt.ext heq
      rw [ha, rnodeM_eq_natCast hm hi, rnodeM_eq_natCast hm hj] at heq'
      have h2 : (2*(m-1-i)+1)^2 + p^e = (2*(m-1-j)+1)^2 := by exact_mod_cast heq'
      have hx : (2*(m-1-i)+1)^2 % 2 = 1 := by simp [Nat.pow_mod, Nat.add_mod]
      have hy : (2*(m-1-j)+1)^2 % 2 = 1 := by simp [Nat.pow_mod, Nat.add_mod]
      have hpe : p^e % 2 = 1 := by rw [Nat.pow_mod, hodd]; simp
      omega)
    have h0 : ((RE r n m Gs ((a i)^2) : ℤ_[p]) : ℚ_[p]) = 0 := by
      rw [key]
      have hc : (((a i)^2 : ℤ_[p]) : ℚ_[p]) = ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2 := by
        rw [PadicInt.coe_pow, ha, coe_rnodeM hm]
      rw [hc, hvan i hi, zero_mul]
    apply PadicInt.ext
    rw [h0, PadicInt.coe_zero]
  have hP0 : P = 0 := by
    refine poly_eq_zero_of_roots hP (fun i => (a i)^2) (rnodeM_sq_injOn hm) (fun i hi => ?_)
    have h := hPe ((a i)^2)
    rw [hRE0 i hi, Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_self _), mul_zero] at h
    show Polynomial.eval ((a i)^2) P = 0
    linear_combination h
  have hall := hPe z
  rw [hP0, Polynomial.eval_zero, sub_zero] at hall
  have hcast := congrArg (fun y : ℤ_[p] => (y : ℚ_[p])) hall
  simp only [PadicInt.coe_mul, coeQ_prod, PadicInt.coe_sub, PadicInt.coe_pow, ha,
    coe_rnodeM hm] at hcast
  rw [coe_RE hp3 hr hn hm Gs z hz] at hcast
  have hB := B_tail (K := ℚ_[p]) m (z : ℚ_[p]) m le_rfl
  rw [Nat.sub_self, Finset.prod_range_zero, one_mul, ← Finset.range_eq_Ico] at hB
  rw [hB] at hcast
  have hPine : Pi0 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero 2 ?_
    rw [Finset.mem_range] at hi
    have : (2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2) = ((2*(m-1-i)+1 : ℕ) : ℚ_[p]) := by
      rw [← coe_rnodeM hm i, rnodeM_eq_natCast hm hi]
      exact PadicInt.coe_natCast _
    rw [this]
    exact_mod_cast (show 2*(m-1-i)+1 ≠ 0 by omega)
  refine mul_right_cancel₀ hPine ?_
  rw [← hcast]
  ring

end QuotientE

section Instantiate
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

lemma nodeQ_eq {m i : ℕ} (hi : i < m) :
    (2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2) = ((2*(m-1-i)+1 : ℕ) : ℚ_[p]) := by
  have hc : ((m-1-i : ℕ) : ℚ_[p]) = (m : ℚ_[p]) - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  push_cast
  rw [hc]
  ring

/-- The numerator vanishes at the interpolation nodes, for the constructed `G`. -/
lemma Gser_hvan (hp3 : 3 < p) (hmod : p % 4 = 1) {r n m : ℕ} (hr : 0 < r)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    {g : ℤ_[p]} (hg : IsGammaP (quarter p) g) :
    ∀ i < m, F n ((p : ℚ_[p])^2 * ((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2)
      - ((evalP (Gser g H) ((rnode ((p : ℤ_[p])^(r-1)) i)^2) : ℤ_[p]) : ℚ_[p])
        * F m (((2*(m : ℚ_[p])+1) - (2*(i : ℚ_[p])+2))^2) = 0 := by
  intro i hi
  rw [nodeQ_eq hi, rnodeM_eq_natCast hm hi]
  generalize ht : 2*(m-1-i)+1 = t
  have ht2 : t % 2 = 1 := by omega
  have htm : t ≤ 2*m+1 := by omega
  have hp2 : p % 2 = 1 := by omega
  have hpt2 : (p*t) % 2 = 1 := by
    rw [Nat.mul_mod, hp2, ht2]
  have hpt4 : (p*t) % 4 = t % 4 := by
    rw [Nat.mul_mod, hmod, one_mul, Nat.mod_mod]
  have hmul : p * p^(r-1) = p^r := by
    conv_rhs => rw [show r = (r-1)+1 from by omega]
    rw [pow_succ]
    ring
  have hptn : p*t ≤ 2*n+1 := by
    calc p*t ≤ p*(2*m+1) := Nat.mul_le_mul_left _ htm
      _ = 2*n+1 := by rw [← hm, hmul, hn]
  have h1 : (p : ℚ_[p])^2 * ((t : ℕ) : ℚ_[p])^2 = (((p*t : ℕ)) : ℚ_[p])^2 := by
    push_cast
    ring
  rw [h1, F_square (p*t) n hpt2 hptn, F_square t m ht2 htm]
  by_cases h4 : t % 4 = 1
  · rw [if_pos (hpt4.trans h4), if_pos h4]
    have hnode := evalP_Gser_node (p := p) hp3 hmod (α := t/4) (β := p*t/4) (t := t)
      (by omega) (by omega) hHgood hH hg
    have h2 := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hnode
    simp only [PadicInt.coe_mul, PadicInt.coe_pow, coe_Apad hp3] at h2
    linear_combination -h2
  · rw [if_neg (by rw [hpt4]; exact h4), if_neg h4]
    ring

lemma B_at_zero {K : Type*} [Field K] (k : ℕ) : B k (0 : K) = 1 := by
  simp [B]

/-- The constant term of the quotient sequence. -/
lemma Qseq_zero_Gser (hp3 : 3 < p) (hmod : p % 4 = 1) {r n m : ℕ} (hr : 0 < r)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    {g : ℤ_[p]} (hg : IsGammaP (quarter p) g) (u : ℤ_[p]) (hu : 64*u = 1) :
    Qseq r n m (Gser g H) 0 = binomSum n u - -(g^4) * binomSum m u := by
  have hGg := isGoodP_Gser g hHgood
  have h := Qseq_spec hp3 hr hn hm hGg
    (Gser_hvan hp3 hmod hr hn hm hHgood hH hg) 0 (by
      intro i hi
      rw [nodeQ_eq hi, PadicInt.coe_zero]
      exact (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))).symm)
  rw [evalG_at_zero (isGood_Qseq r n m hGg), PadicInt.coe_zero, B_at_zero, mul_one,
    mul_zero, F_zero, F_zero] at h
  have he : evalP (Gser g H) 0 = -(g^4) := by
    rw [evalP, evalG_at_zero (isGood_of_isGoodP hGg)]
    exact coeff_zero_Gser hp3 hH
  rw [he] at h
  have hu' : ((u : ℤ_[p]) : ℚ_[p]) = (64 : ℚ_[p])⁻¹ := by
    have h64 := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hu
    simp only [PadicInt.coe_mul, PadicInt.coe_one] at h64
    have hc : ((64 : ℤ_[p]) : ℚ_[p]) = 64 := map_ofNat (PadicInt.Coe.ringHom (p := p)) 64
    rw [hc] at h64
    exact eq_inv_of_mul_eq_one_right h64
  apply PadicInt.ext
  rw [h, ← hu']
  have hb : ∀ b : ℕ, ((binomSum b u : ℤ_[p]) : ℚ_[p]) = binomSum b (u : ℚ_[p]) :=
    fun b => map_binomSum (PadicInt.Coe.ringHom (p := p)) b u
  push_cast
  rw [hb, hb]

/-- The quotient sequence vanishes at the last node `M^2`. -/
lemma Qseq_root_Gser (hp3 : 3 < p) (hmod : p % 4 = 1) {r n m : ℕ} (hr : 0 < r)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    {g : ℤ_[p]} (hg : IsGammaP (quarter p) g) :
    evalG (Qseq r n m (Gser g H)) ((p : ℤ_[p])^(2*(r-1))) = 0 := by
  have hGg := isGoodP_Gser g hHgood
  have hzQ : (((p : ℤ_[p])^(2*(r-1)) : ℤ_[p]) : ℚ_[p]) = (((2*m+1 : ℕ)) : ℚ_[p])^2 := by
    rw [← hm]
    push_cast
    rw [← pow_mul, mul_comm]
  have h := Qseq_spec hp3 hr hn hm hGg
    (Gser_hvan hp3 hmod hr hn hm hHgood hH hg) ((p : ℤ_[p])^(2*(r-1))) (by
      intro i hi
      rw [nodeQ_eq hi, hzQ]
      intro hcon
      have h2 : (2*m+1)^2 = (2*(m-1-i)+1)^2 := by exact_mod_cast hcon
      have h3 := Nat.pow_left_injective (show 2 ≠ 0 by norm_num) h2
      omega)
  have hmul : p * p^(r-1) = p^r := by
    conv_rhs => rw [show r = (r-1)+1 from by omega]
    rw [pow_succ]
    ring
  have hM4 : (2*m+1) % 4 = 1 := by
    rw [← hm, Nat.pow_mod, hmod, one_pow]
    norm_num
  have hN4 : (2*n+1) % 4 = 1 := by
    rw [← hn, Nat.pow_mod, hmod, one_pow]
    norm_num
  have hlast := evalP_Gser_last_node (p := p) hp3 hmod hr hHgood hH hg
  rw [hm, hn] at hlast
  have h2 := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hlast
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, coe_Apad hp3] at h2
  have hpz : (p : ℚ_[p])^2 * (((p : ℤ_[p])^(2*(r-1)) : ℤ_[p]) : ℚ_[p])
      = (((2*n+1 : ℕ)) : ℚ_[p])^2 := by
    rw [← hn, ← hmul]
    push_cast
    ring
  rw [hpz, hzQ, F_square (2*n+1) n (by omega) le_rfl,
    F_square (2*m+1) m (by omega) le_rfl, if_pos hN4, if_pos hM4] at h
  have hd1 : (2*m+1-1)/4 = (2*m+1)/4 := by omega
  have hd2 : (2*n+1-1)/4 = (2*n+1)/4 := by omega
  rw [hd1, hd2] at h2
  have hB : B m ((((2*m+1 : ℕ)) : ℚ_[p])^2) ≠ 0 := by
    have := B_last (K := ℚ_[p]) (2*m+1)
    rwa [show (2*m+1-1)/2 = m from by omega] at this
  have hz0 : ((evalG (Qseq r n m (Gser g H)) ((p : ℤ_[p])^(2*(r-1))) : ℤ_[p]) : ℚ_[p]) = 0 := by
    have h5 : ((evalG (Qseq r n m (Gser g H)) ((p : ℤ_[p])^(2*(r-1))) : ℤ_[p]) : ℚ_[p])
        * B m ((((2*m+1 : ℕ)) : ℚ_[p])^2) = 0 := by
      rw [h]
      push_cast at h2 ⊢
      linear_combination -h2
    exact (mul_eq_zero.mp h5).resolve_right hB
  apply PadicInt.ext
  rw [hz0, PadicInt.coe_zero]

end Instantiate

section StepA
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

lemma norm_rnode_zero (hodd : p % 2 = 1) {j : ℕ} (hj : ¬ p ∣ j+1) :
    ‖rnode (0 : ℤ_[p]) j‖ = 1 := by
  unfold rnode
  refine norm_sub_eq_one_of_dvd ?_ (dvd_zero _)
  rw [show (2*(j : ℤ_[p])+2) = ((2*j+2 : ℕ) : ℤ_[p]) from by push_cast; ring]
  exact (norm_natCast_eq_one_iff (2*j+2)).mpr
    (fun hd => hj ((dvd_two_mul_succ_iff hodd j).mp hd))

lemma norm_rnode_pow {r : ℕ} (hr : 0 < r) (hodd : p % 2 = 1) {j : ℕ} (hj : ¬ p ∣ j+1) :
    ‖rnode ((p : ℤ_[p])^r) j‖ = 1 := norm_node_eq_one hr hodd hj

/-- The good parts of the reversed term at the nodes `N - (2j+2)` and `-(2j+2)`
are congruent with gain `k ≤ r`. -/
lemma congP_revSer {r k : ℕ} (hr : 0 < r) (hk : k ≤ r) (hodd : p % 2 = 1) (n l : ℕ) :
    CongP k (revSer n (rnode ((p : ℤ_[p])^r)) l) (revSer n (rnode (0 : ℤ_[p])) l) := by
  unfold revSer
  refine congP_mul (isGoodP_oddProd n) (isGoodP_prod _ _ fun _ _ => isGoodP_posFac _ _)
    (congP_refl _ _) ?_
  refine congP_prod _ _ _ _ (fun _ _ => isGoodP_posFac _ _)
    (fun _ _ => isGoodP_posFac _ _) fun j _ => ?_
  unfold posFac
  by_cases hj : p ∣ j+1
  · rw [if_pos hj, if_pos hj]
    exact congP_refl _ _
  · rw [if_neg hj, if_neg hj]
    refine congP_posSer (norm_rnode_pow hr hodd hj) (norm_rnode_zero hodd hj) ?_
    unfold rnode
    rw [show (p : ℤ_[p])^r - (2*(j : ℤ_[p])+2) - (0 - (2*(j : ℤ_[p])+2)) = (p : ℤ_[p])^r
      from by ring]
    exact pow_dvd_pow _ hk

lemma dvd_cube_sub {x s σ : ℤ_[p]} (hs : x ∣ s - 1) (hσ : x ∣ σ - 1) : x ∣ s^3 - σ := by
  refine dvd_sub_of_sub_one ?_ hσ
  rw [show s^3 - 1 = (s - 1) * (s^2 + s + 1) from by ring]
  exact hs.mul_right _

/-- **Lemma 4, upper sum, one term.** -/
lemma upper_term_error (hp5 : 5 ≤ p) {r n l : ℕ} (hr : 0 < r) (hn : p^r = 2*n+1)
    (hl : l ≤ n) {s σ : ℤ_[p]}
    (hs : (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ s - 1)
    (hσ : (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ σ - 1) :
    (p : ℤ_[p])^(r+2) ∣ Apad p l^3 *
      (s^3 * pairProd (fun e => coeff e (revSer n (rnode ((p : ℤ_[p])^r)) l))
          (rnode ((p : ℤ_[p])^(r-1))) (l/p) 1
        - σ * pairProd (fun e => coeff e (revSer n (rnode (0 : ℤ_[p])) l))
          (rnode (0 : ℤ_[p])) (l/p) 1) := by
  have hpP := (Fact.out : p.Prime)
  have hodd : p % 2 = 1 := by
    rcases hpP.eq_two_or_odd with h | h
    · omega
    · exact h
  have hf := isGood_of_isGoodP (isGoodP_revSer (p := p) n (rnode ((p : ℤ_[p])^r)) l)
  have hf' := isGood_of_isGoodP (isGoodP_revSer (p := p) n (rnode (0 : ℤ_[p])) l)
  have hff : ∀ d, (p : ℤ_[p])^((r - Nat.log p (2*l))+2*d) ∣
      coeff d (revSer n (rnode ((p : ℤ_[p])^r)) l)
        - coeff d (revSer n (rnode (0 : ℤ_[p])) l) := by
    intro d
    have h := congP_revSer (p := p) (k := r - Nat.log p (2*l)) hr (Nat.sub_le _ _) hodd n l d
    rwa [show 2*d + (r - Nat.log p (2*l)) = (r - Nat.log p (2*l)) + 2*d from by ring] at h
  rcases Nat.lt_or_ge l p with hlp | hlp
  · -- no nonpositive factor: the nodes are irrelevant
    have hq : l/p = 0 := Nat.div_eq_of_lt hlp
    rw [hq]
    simp only [pairProd_zero]
    have h := dvd_term_error_strict (p := p) (k := r - Nat.log p (2*l))
      (a := rnode (0 : ℤ_[p])) (a' := rnode (0 : ℤ_[p])) hf hf' (dvd_cube_sub hs hσ) hff
      (fun i => by simp) 0 1
    simp only [pairProd_zero] at h
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp only [Nat.mul_zero, Nat.log_zero_right, Nat.sub_zero] at h
      exact (dvd_trans (pow_dvd_pow _ (by omega)) h).mul_left _
    · have he := log_bound_of_le hn hl0 hl
      have h4 := lemma4_term_error_Apad (p := p) hp5 hl0 he
        (a := rnode (0 : ℤ_[p])) (a' := rnode (0 : ℤ_[p])) hf hf' (dvd_cube_sub hs hσ) hff
        (fun i => by simp)
      rw [hq] at h4
      simpa only [pairProd_zero] using h4
  · have hl0 : 0 < l := by omega
    have he := log_bound_of_le hn hl0 hl
    have he1 : 0 < Nat.log p (2*l) := Nat.log_pos (by omega) (by omega)
    refine lemma4_term_error_Apad (p := p) hp5 hl0 he hf hf' (dvd_cube_sub hs hσ) hff ?_
    intro i
    unfold rnode
    rw [show (p : ℤ_[p])^(r-1) - (2*(i : ℤ_[p])+2) - (0 - (2*(i : ℤ_[p])+2))
      = (p : ℤ_[p])^(r-1) from by ring]
    exact pow_dvd_pow _ (by omega)

/-- **Lemma 4, lower sum, one term.** -/
lemma lower_term_error {r m l : ℕ} (hm : p^(r-1) = 2*m+1) (hl0 : 0 < l)
    (hl : l ≤ m) {s σ : ℤ_[p]} {Gc : ℕ → ℤ_[p]} (hG : IsGood Gc)
    (hs : (p : ℤ_[p])^(r - 1 - Nat.log p (2*l)) ∣ s - 1)
    (hσ : (p : ℤ_[p])^(r - 1 - Nat.log p (2*l)) ∣ σ - 1) :
    (p : ℤ_[p])^(r+2) ∣
      s^3 * pairProd Gc (rnode ((p : ℤ_[p])^(r-1))) l 1
        - σ * pairProd Gc (rnode (0 : ℤ_[p])) l 1 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have he := log_bound_of_le' hm hl0 hl
  have he2 : Nat.log p (2*l) < 2*l := Nat.log_lt_self p (by omega)
  have h := dvd_term_error_strict (p := p) (k := r - 1 - Nat.log p (2*l))
    (a := rnode ((p : ℤ_[p])^(r-1))) (a' := rnode (0 : ℤ_[p])) hG hG (dvd_cube_sub hs hσ)
    (fun d => by simp) (fun i => by
      unfold rnode
      rw [show (p : ℤ_[p])^(r-1) - (2*(i : ℤ_[p])+2) - (0 - (2*(i : ℤ_[p])+2))
        = (p : ℤ_[p])^(r-1) from by ring]
      exact pow_dvd_pow _ (by omega)) l 1
  exact dvd_trans (pow_dvd_pow _ (by omega)) h

/-- Scalar families for the reversed sums, exact at `l = 0`. -/
lemma exists_revScalar_family (hp3 : 3 < p) {R ν : ℕ} (hν : p^R = 2*ν+1) :
    ∃ s : ℕ → ℤ_[p], s 0 = 1 ∧ ∀ l ≤ ν, Apad p (ν - l) = Apad p ν * Apad p l * s l ∧
      (p : ℤ_[p])^(R - Nat.log p (2*l)) ∣ s l - 1 := by
  classical
  have h : ∀ l, ∃ s : ℤ_[p], l ≤ ν → (Apad p (ν - l) = Apad p ν * Apad p l * s ∧
      (p : ℤ_[p])^(R - Nat.log p (2*l)) ∣ s - 1) := by
    intro l
    by_cases hl : l ≤ ν
    · obtain ⟨s, hs⟩ := exists_revScalar (p := p) hp3 hν hl
      exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun h => absurd h hl⟩
  choose s hs using h
  refine ⟨fun l => if l = 0 then 1 else s l, by simp, fun l hl => ?_⟩
  by_cases h0 : l = 0
  · subst h0
    simp
  · simp only [if_neg h0]
    exact hs l hl

lemma exists_Bscalar_family {R ν : ℕ} (hν : p^R = 2*ν+1) :
    ∃ σ : ℕ → ℤ_[p], σ 0 = 1 ∧ ∀ l ≤ ν,
      ((σ l : ℤ_[p]) : ℚ_[p]) = B l ((2*((ν : ℕ) : ℚ_[p])+1)^2) ∧
      (p : ℤ_[p])^(R - Nat.log p (2*l)) ∣ σ l - 1 := by
  classical
  have h : ∀ l, ∃ σ : ℤ_[p], l ≤ ν →
      (((σ : ℤ_[p]) : ℚ_[p]) = B l ((2*((ν : ℕ) : ℚ_[p])+1)^2) ∧
      (p : ℤ_[p])^(R - Nat.log p (2*l)) ∣ σ - 1) := by
    intro l
    by_cases hl : l ≤ ν
    · obtain ⟨s, hs⟩ := exists_Bscalar (p := p) hν hl
      exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun h => absurd h hl⟩
  choose σ hσ using h
  refine ⟨fun l => if l = 0 then 1 else σ l, by simp, fun l hl => ?_⟩
  by_cases h0 : l = 0
  · subst h0
    simp [B]
  · simp only [if_neg h0]
    exact hσ l hl

/-- **Lemma 4, summed.**  The linear coefficient of the quotient sequence agrees
modulo `p^(r+2)` with the difference of the two main terms. -/
theorem Qseq_one_cong (hp5 : 5 ≤ p) {r n m : ℕ} (hr : 0 < r) (hn : p^r = 2*n+1)
    (hm : p^(r-1) = 2*m+1) {Gs : PowerSeries ℤ_[p]} (hG : IsGoodP Gs)
    {s s' σ σ' : ℕ → ℤ_[p]}
    (hs : ∀ l ≤ n, Apad p (n - l) = Apad p n * Apad p l * s l ∧
      (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ s l - 1)
    (hσ : ∀ l ≤ n, (p : ℤ_[p])^(r - Nat.log p (2*l)) ∣ σ l - 1)
    (hs0 : s' 0 = 1) (hσ0 : σ' 0 = 1)
    (hs' : ∀ l ≤ m, Apad p (m - l) = Apad p m * Apad p l * s' l ∧
      (p : ℤ_[p])^(r - 1 - Nat.log p (2*l)) ∣ s' l - 1)
    (hσ' : ∀ l ≤ m, (p : ℤ_[p])^(r - 1 - Nat.log p (2*l)) ∣ σ' l - 1) :
    (p : ℤ_[p])^(r+2) ∣ Qseq r n m Gs 1
      - (Apad p n^3 * ∑ l ∈ Finset.range (n+1), Apad p l^3 * σ l *
            pairProd (fun e => coeff e (revSer n (rnode (0 : ℤ_[p])) l))
              (rnode (0 : ℤ_[p])) (l/p) 1
        - Apad p m^3 * ∑ l ∈ Finset.range (m+1), Apad p l^3 * σ' l *
            pairProd (fun e => coeff e Gs) (rnode (0 : ℤ_[p])) l 1) := by
  unfold Qseq
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [show ∀ a b c d : ℤ_[p], a - b - (c - d) = (a - c) - (b - d) from fun _ _ _ _ => by ring,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine dvd_sub (Finset.dvd_sum fun l hl => ?_) (Finset.dvd_sum fun l hl => ?_)
  · have hln : l ≤ n := by
      have := Finset.mem_range.mp hl
      omega
    obtain ⟨h1, h2⟩ := hs l hln
    have h := upper_term_error (p := p) hp5 hr hn hln h2 (hσ l hln)
    rw [h1]
    have e : (Apad p n * Apad p l * s l)^3 *
          pairProd (fun e => coeff e (revSer n (rnode ((p : ℤ_[p])^r)) l))
            (rnode ((p : ℤ_[p])^(r-1))) (l/p) 1
        - Apad p n^3 * (Apad p l^3 * σ l *
            pairProd (fun e => coeff e (revSer n (rnode (0 : ℤ_[p])) l))
              (rnode (0 : ℤ_[p])) (l/p) 1)
        = Apad p n^3 * (Apad p l^3 *
          ((s l)^3 * pairProd (fun e => coeff e (revSer n (rnode ((p : ℤ_[p])^r)) l))
              (rnode ((p : ℤ_[p])^(r-1))) (l/p) 1
            - σ l * pairProd (fun e => coeff e (revSer n (rnode (0 : ℤ_[p])) l))
              (rnode (0 : ℤ_[p])) (l/p) 1)) := by ring
    rw [e]
    exact h.mul_left _
  · have hlm : l ≤ m := by
      have := Finset.mem_range.mp hl
      omega
    obtain ⟨h1, h2⟩ := hs' l hlm
    rw [h1]
    have e : (Apad p m * Apad p l * s' l)^3 *
          pairProd (fun e => coeff e Gs) (rnode ((p : ℤ_[p])^(r-1))) l 1
        - Apad p m^3 * (Apad p l^3 * σ' l *
            pairProd (fun e => coeff e Gs) (rnode (0 : ℤ_[p])) l 1)
        = Apad p m^3 * (Apad p l^3 *
          ((s' l)^3 * pairProd (fun e => coeff e Gs) (rnode ((p : ℤ_[p])^(r-1))) l 1
            - σ' l * pairProd (fun e => coeff e Gs) (rnode (0 : ℤ_[p])) l 1)) := by ring
    rw [e]
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [hs0, hσ0]
      simp
    · exact ((lower_term_error (p := p) hm hl0 hlm (isGood_of_isGoodP hG) h2
        (hσ' l hlm)).mul_left _).mul_left _

end StepA

section FieldSplit
variable {K : Type*} [Field K] [CharZero K]

lemma C_succ' (l : ℕ) (w : K) : C (l+1) w = C l w * (1 - w/(2*(l : K)+2)^2) := by
  unfold C
  rw [Finset.prod_range_succ]

lemma B_succ' (l : ℕ) (w : K) : B (l+1) w = B l w * (1 - w/(2*(l : K)+1)^2) := by
  unfold B
  rw [Finset.prod_range_succ]

/-- The even denominators split along the multiples of `p`, at every length. -/
lemma C_split {p : ℕ} (hp0 : 0 < p) (z : K) (l : ℕ) :
    C l ((p : K)^2 * z)
      = (∏ j ∈ (Finset.range l).filter (fun j => ¬ p ∣ j+1),
          (1 - (p : K)^2 * z/(2*(j : K)+2)^2)) * C (l/p) z := by
  classical
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction l with
  | zero => simp [C]
  | succ l ih =>
    rw [C_succ', ih, Finset.range_add_one, Finset.filter_insert]
    by_cases h : p ∣ l+1
    · rw [if_neg (not_not.mpr h)]
      have hdiv : (l+1)/p = l/p + 1 := by rw [Nat.succ_div, if_pos h]
      have hmul : l+1 = p*((l+1)/p) := (Nat.mul_div_cancel' h).symm
      rw [hdiv] at hmul
      rw [hdiv, C_succ']
      have hcast : 2*(l : K)+2 = (p : K) * (2*((l/p : ℕ) : K)+2) := by
        have h2 := congrArg (Nat.cast : ℕ → K) hmul
        push_cast at h2
        linear_combination 2*h2
      rw [hcast, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hpne)]
      ring
    · rw [if_pos h, Finset.prod_insert (by simp), succ_div_of_not_dvd' hp0 h]
      ring

/-- The odd denominators split along the multiples of `p`, at every length. -/
lemma B_split_gen {p k : ℕ} (hp : p = 2*k+1) (z : K) (l : ℕ) :
    B l ((p : K)^2 * z)
      = (∏ i ∈ (Finset.range l).filter (fun i => ¬ p ∣ 2*i+1),
          (1 - (p : K)^2 * z/(2*(i : K)+1)^2)) * B ((l+k)/p) z := by
  classical
  have hp0 : 0 < p := by omega
  have hodd : p % 2 = 1 := by omega
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpK : (p : K) = 2*(k : K)+1 := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hp
  induction l with
  | zero =>
    have h0 : (0+k)/p = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]
    simp [B]
  | succ l ih =>
    rw [B_succ', ih, Finset.range_add_one, Finset.filter_insert]
    have hiff : p ∣ 2*l+1 ↔ p ∣ (l+k)+1 := by
      rw [← dvd_two_mul_succ_iff hodd (l+k)]
      rw [show 2*(l+k)+2 = (2*l+1) + p from by omega]
      exact (Nat.dvd_add_self_right).symm
    have hlk : l+1+k = (l+k)+1 := by omega
    by_cases h : p ∣ 2*l+1
    · rw [if_neg (not_not.mpr h)]
      have h' := hiff.mp h
      have hdiv : ((l+k)+1)/p = (l+k)/p + 1 := by rw [Nat.succ_div, if_pos h']
      have hmul : (l+k)+1 = p*(((l+k)+1)/p) := (Nat.mul_div_cancel' h').symm
      rw [hdiv] at hmul
      rw [hlk, hdiv, B_succ']
      have hcast : 2*(l : K)+1 = (p : K) * (2*(((l+k)/p : ℕ) : K)+1) := by
        have h2 := congrArg (Nat.cast : ℕ → K) hmul
        push_cast at h2
        linear_combination 2*h2 + hpK
      rw [hcast, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 hpne)]
      ring
    · rw [if_pos h, Finset.prod_insert (by simp), hlk,
        succ_div_of_not_dvd' hp0 (fun hd => h (hiff.mpr hd))]
      ring

lemma C_ne_zero_of (l : ℕ) (w : K) (hw : ∀ i : ℕ, ((i : K)+1)^2 - w/4 ≠ 0) : C l w ≠ 0 := by
  unfold C
  refine Finset.prod_ne_zero_iff.mpr fun i _ h => hw i ?_
  have hne : (2*(i : K)+2)^2 ≠ 0 :=
    pow_ne_zero 2 (by exact_mod_cast (show 2*i+2 ≠ 0 by omega))
  have h1 := (div_eq_iff hne).mp (sub_eq_zero.mp h).symm
  rw [h1]
  ring

lemma ratio_aux (g a N b X Y : K) (hX : X ≠ 0) (hY : Y ≠ 0) :
    g*a^2*(N*b)^2/(X*Y)*X = g*N^2*(a^2*b^2/Y) := by
  field_simp

/-- **Lemma 3's ratio of the two `D`'s**, with the denominators cleared. -/
lemma D_ratio {p k n' m' : ℕ} (hp : p = 2*k+1) (hk : k % 2 = 0) (hn' : n' = p*m' + k/2)
    (gM : K) (hg : gM * (A m' : K)^2 = (A n' : K)^2) (z : K)
    (hz1 : ∀ i : ℕ, ((i : K)+1)^2 - (p : K)^2 * z/4 ≠ 0)
    (hz2 : ∀ i : ℕ, ((i : K)+1)^2 - z/4 ≠ 0) :
    D (2*n') ((p : K)^2 * z)
        * (∏ j ∈ (Finset.range (2*n')).filter (fun j => ¬ p ∣ j+1),
            (1 - (p : K)^2 * z/(2*(j : K)+2)^2))
      = gM * (∏ i ∈ (Finset.range n').filter (fun i => ¬ p ∣ 2*i+1),
            (1 - (p : K)^2 * (z/4)/(2*(i : K)+1)^2))^2 * D (2*m') z := by
  have hp0 : 0 < p := by omega
  have hd1 : (2*n')/p = 2*m' := by
    rw [hn', show 2*(p*m' + k/2) = p*(2*m') + k from by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]; omega,
      Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hd2 : (n'+k)/p = m' := by
    rw [hn', show p*m' + k/2 + k = p*m' + (k/2+k) from by omega,
      Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hC := C_split (K := K) hp0 z (2*n')
  rw [hd1] at hC
  have hB := B_split_gen (K := K) hp (z/4) n'
  rw [hd2] at hB
  have hCne : C (2*n') ((p : K)^2 * z) ≠ 0 := C_ne_zero_of _ _ hz1
  rw [hC] at hCne
  have hDen := left_ne_zero_of_mul hCne
  have hCm := right_ne_zero_of_mul hCne
  rw [D_normalized n' _ hz1, D_normalized m' z hz2, hC,
    show (p : K)^2 * z/4 = (p : K)^2 * (z/4) from by ring, hB, ← hg]
  exact ratio_aux _ _ _ _ _ _ hDen hCm

lemma C_tail {m q : ℕ} (hq : q ≤ m) (z : K) :
    (∏ i ∈ Finset.range q, (2*(i : K)+2)^2)
        * (∏ i ∈ Finset.Ico q m, ((2*(i : K)+2)^2 - z)) * C q z
      = C m z * ∏ i ∈ Finset.range m, (2*(i : K)+2)^2 := by
  have h1 : ∏ i ∈ Finset.Ico q m, ((2*(i : K)+2)^2 - z)
      = (∏ i ∈ Finset.Ico q m, (2*(i : K)+2)^2)
        * ∏ i ∈ Finset.Ico q m, (1 - z/(2*(i : K)+2)^2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hne : (2*(i : K)+2)^2 ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast (show 2*i+2 ≠ 0 by omega))
    field_simp
  have h2 : C m z = C q z * ∏ i ∈ Finset.Ico q m, (1 - z/(2*(i : K)+2)^2) := by
    unfold C
    rw [Finset.prod_range_mul_prod_Ico _ hq]
  have h3 := Finset.prod_range_mul_prod_Ico (fun i : ℕ => (2*(i : K)+2)^2) hq
  rw [h1, h2, ← h3]
  ring

end FieldSplit

section StepB
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

/-- The denominator of `V`: the even denominators prime to `p`. -/
noncomputable def DenS (p : ℕ) [Fact p.Prime] (n : ℕ) : PowerSeries ℤ_[p] :=
  rescale (quarter p) (unitProd p (n+1))

/-- The square root of the numerator of `V`. -/
noncomputable def NumS (p : ℕ) [Fact p.Prime] (n : ℕ) : PowerSeries ℤ_[p] :=
  rescale ((quarter p)^2) (rescale 4 (oddProd p (n/2)))

/-- The series `G(M^2) U(z) Num(z)^2`, i.e. `U · G(M^2) V · Den`. -/
noncomputable def WS (p : ℕ) [Fact p.Prime] (gM : ℤ_[p]) (n : ℕ) : PowerSeries ℤ_[p] :=
  PowerSeries.C gM * (oddProd p n * (NumS p n * NumS p n))

lemma isGoodP_DenS (n : ℕ) : IsGoodP (DenS p n) := isGoodP_rescale _ (isGoodP_unitProd _)

lemma isGoodP_NumS (n : ℕ) : IsGoodP (NumS p n) :=
  isGoodP_rescale _ (isGoodP_rescale _ (isGoodP_oddProd _))

lemma isGoodP_WS (gM : ℤ_[p]) (n : ℕ) : IsGoodP (WS p gM n) :=
  isGoodP_mul (isGoodP_C _)
    (isGoodP_mul (isGoodP_oddProd _) (isGoodP_mul (isGoodP_NumS n) (isGoodP_NumS n)))

lemma coe_four : ((4 : ℤ_[p]) : ℚ_[p]) = (4 : ℚ_[p]) :=
  map_ofNat (PadicInt.Coe.ringHom (p := p)) 4

lemma coe_quarter (hp3 : 3 < p) : ((quarter p : ℤ_[p]) : ℚ_[p]) = (4 : ℚ_[p])⁻¹ := by
  have h4 : (4 : ℚ_[p]) * ((quarter p : ℤ_[p]) : ℚ_[p]) = 1 := by
    have h := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (four_mul_quarter (p := p) hp3)
    simp only [PadicInt.coe_mul, PadicInt.coe_one] at h
    rw [← coe_four]
    exact h
  exact (inv_eq_of_mul_eq_one_right h4).symm

lemma coe_evalP_DenS (hp3 : 3 < p) (n : ℕ) (z : ℤ_[p]) :
    ((evalP (DenS p n) z : ℤ_[p]) : ℚ_[p])
      = ∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ j+1),
          (1 - (p : ℚ_[p])^2 * (z : ℚ_[p])/(2*(j : ℚ_[p])+2)^2) := by
  rw [DenS, evalP_rescale _ (isGoodP_unitProd _), unitProd,
    evalP_prod _ _ (fun _ _ => isGoodP_factorAt _), coeQ_prod, Finset.prod_range_succ',
    coe_evalP_factorAt, if_pos (dvd_zero p), mul_one, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [coe_evalP_factorAt]
  by_cases h : p ∣ j+1
  · rw [if_pos h, if_neg (not_not.mpr h)]
  · rw [if_neg h, if_pos h, PadicInt.coe_mul, coe_quarter hp3]
    have hne : (j : ℚ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    push_cast
    field_simp
    ring

lemma coe_evalP_NumS (hp3 : 3 < p) (n : ℕ) (z : ℤ_[p]) :
    ((evalP (NumS p n) z : ℤ_[p]) : ℚ_[p])
      = ∏ i ∈ (Finset.range (n/2)).filter (fun i => ¬ p ∣ 2*i+1),
          (1 - (p : ℚ_[p])^2 * ((z : ℚ_[p])/4)/(2*(i : ℚ_[p])+1)^2) := by
  rw [NumS, evalP_rescale _ (isGoodP_rescale _ (isGoodP_oddProd _)),
    evalP_rescale _ (isGoodP_oddProd _), coe_evalP_oddProd]
  have hc : (((4 : ℤ_[p]) * ((quarter p)^2 * z) : ℤ_[p]) : ℚ_[p]) = (z : ℚ_[p])/4 := by
    rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, coe_quarter hp3, coe_four]
    field_simp
  rw [hc]

lemma coe_evalP_revSer_zero (hodd : p % 2 = 1) (n l : ℕ) (z : ℤ_[p]) :
    ((evalP (revSer n (rnode (0 : ℤ_[p])) l) z : ℤ_[p]) : ℚ_[p])
        * ∏ j ∈ (Finset.range l).filter (fun j => ¬ p ∣ j+1),
            (1 - (p : ℚ_[p])^2 * (z : ℚ_[p])/(2*(j : ℚ_[p])+2)^2)
      = ((evalP (oddProd p n) z : ℤ_[p]) : ℚ_[p]) := by
  rw [revSer, evalP_mul (isGoodP_oddProd n) (isGoodP_prod _ _ fun _ _ => isGoodP_posFac _ _),
    evalP_prod _ _ (fun _ _ => isGoodP_posFac _ _), PadicInt.coe_mul, coeQ_prod, mul_assoc,
    Finset.prod_filter, ← Finset.prod_mul_distrib, Finset.prod_eq_one, mul_one]
  intro j _
  have h := coe_evalP_posFac_mul (node := rnode (0 : ℤ_[p])) j
    (fun hj => norm_rnode_zero hodd hj) z
  by_cases hj : p ∣ j+1
  · rw [if_pos hj] at h
    rw [if_neg (not_not.mpr hj)]
    exact h
  · rw [if_neg hj] at h
    rw [if_pos hj]
    have e : (((0 : ℤ_[p]) : ℚ_[p]) - (2*(j : ℚ_[p])+2))^2 = (2*(j : ℚ_[p])+2)^2 := by
      rw [PadicInt.coe_zero]
      ring
    rw [coe_rnode, e] at h
    exact h

lemma coe_evalP_WS (hp3 : 3 < p) (gM : ℤ_[p]) (n : ℕ) (z : ℤ_[p]) :
    ((evalP (WS p gM n) z : ℤ_[p]) : ℚ_[p])
      = (gM : ℚ_[p]) * (((evalP (oddProd p n) z : ℤ_[p]) : ℚ_[p])
        * (∏ i ∈ (Finset.range (n/2)).filter (fun i => ¬ p ∣ 2*i+1),
          (1 - (p : ℚ_[p])^2 * ((z : ℚ_[p])/4)/(2*(i : ℚ_[p])+1)^2))^2) := by
  rw [WS, evalP_mul (isGoodP_C _)
      (isGoodP_mul (isGoodP_oddProd _) (isGoodP_mul (isGoodP_NumS n) (isGoodP_NumS n))),
    evalP_mul (isGoodP_oddProd _) (isGoodP_mul (isGoodP_NumS n) (isGoodP_NumS n)),
    evalP_mul (isGoodP_NumS n) (isGoodP_NumS n), evalP_C]
  simp only [PadicInt.coe_mul, coe_evalP_NumS hp3]
  ring

lemma rnode_zero_sq (i : ℕ) : (rnode (0 : ℤ_[p]) i)^2 = (((2*i+2)^2 : ℕ) : ℤ_[p]) := by
  unfold rnode
  push_cast
  ring

lemma coe_rnode_zero_sq (i : ℕ) :
    ((rnode (0 : ℤ_[p]) i : ℤ_[p]) : ℚ_[p])^2 = (2*(i : ℚ_[p])+2)^2 := by
  rw [coe_rnode, PadicInt.coe_zero]
  ring

lemma nonpole_nat (t : ℕ) (ht : t % 2 = 1) (i : ℕ) :
    ((i : ℚ_[p])+1)^2 - ((t : ℕ) : ℚ_[p])/4 ≠ 0 := by
  intro h
  have h2 : ((4*(i+1)^2 : ℕ) : ℚ_[p]) = ((t : ℕ) : ℚ_[p]) := by
    push_cast
    linear_combination 4*h
  have h3 : 4*(i+1)^2 = t := by exact_mod_cast h2
  omega

/-- The cleared upper main term. -/
noncomputable def LB (n m : ℕ) (κ : ℕ → ℤ_[p]) (z : ℤ_[p]) : ℤ_[p] :=
  ∑ l ∈ Finset.range (n+1), κ l *
    (evalG (fun e => coeff e (DenS p n * revSer n (rnode (0 : ℤ_[p])) l)) z
      * (∏ i ∈ Finset.range (l/p), (rnode (0 : ℤ_[p]) i)^2)
      * ∏ i ∈ Finset.Ico (l/p) m, ((rnode (0 : ℤ_[p]) i)^2 - z))

/-- The cleared lower main term. -/
noncomputable def RB (m : ℕ) (κ : ℕ → ℤ_[p]) (W : PowerSeries ℤ_[p]) (z : ℤ_[p]) : ℤ_[p] :=
  ∑ l ∈ Finset.range (m+1), κ l *
    (evalG (fun e => coeff e W) z
      * (∏ i ∈ Finset.range l, (rnode (0 : ℤ_[p]) i)^2)
      * ∏ i ∈ Finset.Ico l m, ((rnode (0 : ℤ_[p]) i)^2 - z))

lemma isGoodP_DenRev (n l : ℕ) : IsGoodP (DenS p n * revSer n (rnode (0 : ℤ_[p])) l) :=
  isGoodP_mul (isGoodP_DenS n) (isGoodP_revSer _ _ l)

lemma continuous_LB (n m : ℕ) (κ : ℕ → ℤ_[p]) : Continuous (LB (p := p) n m κ) := by
  unfold LB
  refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
  refine ((continuous_evalP (isGoodP_DenRev n l)).mul continuous_const).mul ?_
  exact continuous_finsetProd _ fun i _ => continuous_const.sub continuous_id

lemma continuous_RB (m : ℕ) (κ : ℕ → ℤ_[p]) {W : PowerSeries ℤ_[p]} (hW : IsGoodP W) :
    Continuous (RB (p := p) m κ W) := by
  unfold RB
  refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
  refine ((continuous_evalP hW).mul continuous_const).mul ?_
  exact continuous_finsetProd _ fun i _ => continuous_const.sub continuous_id

lemma coe_LB (hp3 : 3 < p) {n m : ℕ} (hnp : n/p = m) {σ : ℕ → ℤ_[p]}
    (hσ : ∀ l ≤ n, ((σ l : ℤ_[p]) : ℚ_[p]) = B l ((2*((n : ℕ) : ℚ_[p])+1)^2))
    (z : ℤ_[p]) (hz : ∀ i : ℕ, ((i : ℚ_[p])+1)^2 - (p : ℚ_[p])^2 * (z : ℚ_[p])/4 ≠ 0) :
    ((LB n m (fun l => Apad p l^3 * σ l) z : ℤ_[p]) : ℚ_[p])
      = D n ((p : ℚ_[p])^2 * (z : ℚ_[p]))
        * ((∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ j+1),
              (1 - (p : ℚ_[p])^2 * (z : ℚ_[p])/(2*(j : ℚ_[p])+2)^2))
          * ((evalP (oddProd p n) z : ℤ_[p]) : ℚ_[p]) * C m (z : ℚ_[p])
          * ∏ i ∈ Finset.range m, (2*(i : ℚ_[p])+2)^2) := by
  have hpP := (Fact.out : p.Prime)
  have hp0 : 0 < p := hpP.pos
  have hodd : p % 2 = 1 := by
    rcases hpP.eq_two_or_odd with h | h <;> omega
  rw [LB, coeQ_sum, D, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hln : l ≤ n := by rw [Finset.mem_range] at hl; omega
  have hq : l/p ≤ m := by
    rw [← hnp]
    exact Nat.div_le_div_right hln
  have hCl : C l ((p : ℚ_[p])^2 * (z : ℚ_[p])) ≠ 0 := C_ne_zero_of _ _ hz
  have hCs := C_split (K := ℚ_[p]) hp0 (z : ℚ_[p]) l
  have hT := C_tail (K := ℚ_[p]) hq (z : ℚ_[p])
  have hE := coe_evalP_revSer_zero (p := p) hodd n l z
  have hev : ((evalG (fun e => coeff e (DenS p n * revSer n (rnode (0 : ℤ_[p])) l)) z : ℤ_[p]) : ℚ_[p])
      = (∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ j+1),
              (1 - (p : ℚ_[p])^2 * (z : ℚ_[p])/(2*(j : ℚ_[p])+2)^2))
        * ((evalP (revSer n (rnode (0 : ℤ_[p])) l) z : ℤ_[p]) : ℚ_[p]) := by
    have h1 := evalP_mul (isGoodP_DenS (p := p) n) (isGoodP_revSer n (rnode (0 : ℤ_[p])) l) z
    unfold evalP at h1
    rw [h1, PadicInt.coe_mul]
    have h2 := coe_evalP_DenS (p := p) hp3 n z
    unfold evalP at h2
    rw [h2]
    rfl
  rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, coe_Apad hp3, hσ l hln,
    PadicInt.coe_mul, PadicInt.coe_mul, coeQ_prod, coeQ_prod, hev]
  simp only [PadicInt.coe_sub, PadicInt.coe_pow, coe_rnode_zero_sq]
  rw [div_mul_eq_mul_div, eq_div_iff hCl, hCs]
  linear_combination
    ((A l : ℚ_[p])^3 * B l ((2*((n : ℕ) : ℚ_[p])+1)^2)
      * (∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ j+1),
              (1 - (p : ℚ_[p])^2 * (z : ℚ_[p])/(2*(j : ℚ_[p])+2)^2))
      * ((evalP (revSer n (rnode (0 : ℤ_[p])) l) z : ℤ_[p]) : ℚ_[p])
      * (∏ j ∈ (Finset.range l).filter (fun j => ¬ p ∣ j+1),
              (1 - (p : ℚ_[p])^2 * (z : ℚ_[p])/(2*(j : ℚ_[p])+2)^2))) * hT
    + ((A l : ℚ_[p])^3 * B l ((2*((n : ℕ) : ℚ_[p])+1)^2)
      * (∏ j ∈ (Finset.range n).filter (fun j => ¬ p ∣ j+1),
              (1 - (p : ℚ_[p])^2 * (z : ℚ_[p])/(2*(j : ℚ_[p])+2)^2))
      * C m (z : ℚ_[p]) * ∏ i ∈ Finset.range m, (2*(i : ℚ_[p])+2)^2) * hE

lemma coe_RB (hp3 : 3 < p) {m : ℕ} {σ : ℕ → ℤ_[p]}
    (hσ : ∀ l ≤ m, ((σ l : ℤ_[p]) : ℚ_[p]) = B l ((2*((m : ℕ) : ℚ_[p])+1)^2))
    (W : PowerSeries ℤ_[p])
    (z : ℤ_[p]) (hz : ∀ i : ℕ, ((i : ℚ_[p])+1)^2 - (z : ℚ_[p])/4 ≠ 0) :
    ((RB m (fun l => Apad p l^3 * σ l) W z : ℤ_[p]) : ℚ_[p])
      = D m (z : ℚ_[p])
        * (((evalP W z : ℤ_[p]) : ℚ_[p]) * C m (z : ℚ_[p])
          * ∏ i ∈ Finset.range m, (2*(i : ℚ_[p])+2)^2) := by
  rw [RB, coeQ_sum, D, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlm : l ≤ m := by rw [Finset.mem_range] at hl; omega
  have hCl : C l (z : ℚ_[p]) ≠ 0 := C_ne_zero_of _ _ hz
  have hT := C_tail (K := ℚ_[p]) hlm (z : ℚ_[p])
  rw [PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow, coe_Apad hp3, hσ l hlm,
    PadicInt.coe_mul, PadicInt.coe_mul, coeQ_prod, coeQ_prod]
  simp only [PadicInt.coe_sub, PadicInt.coe_pow, coe_rnode_zero_sq]
  rw [div_mul_eq_mul_div, eq_div_iff hCl]
  unfold evalP
  linear_combination
    ((A l : ℚ_[p])^3 * B l ((2*((m : ℕ) : ℚ_[p])+1)^2)
      * ((evalG (fun e => coeff e W) z : ℤ_[p]) : ℚ_[p])) * hT

/-- The two cleared main terms agree at every odd natural number: this is
Lemma 3's identity `D_N(p^2 z) = G(M^2) V(z) D_M(z)` with denominators cleared. -/
lemma LB_eq_RB_odd (hp3 : 3 < p) (hmod : p % 4 = 1) {r n m : ℕ} (hr : 0 < r)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1) {σ σ' : ℕ → ℤ_[p]}
    (hσ : ∀ l ≤ n, ((σ l : ℤ_[p]) : ℚ_[p]) = B l ((2*((n : ℕ) : ℚ_[p])+1)^2))
    (hσ' : ∀ l ≤ m, ((σ' l : ℤ_[p]) : ℚ_[p]) = B l ((2*((m : ℕ) : ℚ_[p])+1)^2))
    {gM : ℤ_[p]} (hgM : gM * Apad p (m/2)^2 = Apad p (n/2)^2)
    (t : ℕ) (ht : t % 2 = 1) :
    LB n m (fun l => Apad p l^3 * σ l) (t : ℤ_[p])
      = RB m (fun l => Apad p l^3 * σ' l) (WS p gM n) (t : ℤ_[p]) := by
  have hpP := (Fact.out : p.Prime)
  have hp0 : 0 < p := hpP.pos
  obtain ⟨k', hk'⟩ : ∃ k', p = 2*(2*k')+1 := ⟨p/4, by omega⟩
  have hnm : n = p*m + 2*k' := bound_relation hr hk' hn hm
  have hm4 : p^(r-1) % 4 = 1 := by
    rw [Nat.pow_mod, hmod, one_pow]
    norm_num
  obtain ⟨m', rfl⟩ : ∃ m', m = 2*m' := ⟨m/2, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n', n = 2*n' := ⟨p*m' + k', by rw [hnm]; ring⟩
  subst hn'
  have hn2 : n' = p*m' + (2*k')/2 := by
    have h1 : 2*n' = 2*(p*m' + k') := by rw [hnm]; ring
    omega
  have hnp : (2*n')/p = 2*m' := by
    rw [hnm, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] at hgM
  have hg : ((gM : ℤ_[p]) : ℚ_[p]) * (A m' : ℚ_[p])^2 = (A n' : ℚ_[p])^2 := by
    have h := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hgM
    simpa only [PadicInt.coe_mul, PadicInt.coe_pow, coe_Apad hp3] using h
  have hcz : (((t : ℕ) : ℤ_[p]) : ℚ_[p]) = ((t : ℕ) : ℚ_[p]) := PadicInt.coe_natCast t
  have hz2 : ∀ i : ℕ, ((i : ℚ_[p])+1)^2 - ((t : ℕ) : ℚ_[p])/4 ≠ 0 := nonpole_nat t ht
  have hz1 : ∀ i : ℕ, ((i : ℚ_[p])+1)^2 - (p : ℚ_[p])^2 * ((t : ℕ) : ℚ_[p])/4 ≠ 0 := by
    intro i
    have hpt : (p : ℚ_[p])^2 * ((t : ℕ) : ℚ_[p]) = ((p^2*t : ℕ) : ℚ_[p]) := by
      push_cast
      ring
    rw [hpt]
    refine nonpole_nat (p^2*t) ?_ i
    have hp2 : p % 2 = 1 := by omega
    rw [Nat.mul_mod, Nat.pow_mod, hp2, ht]
  have hD := D_ratio (K := ℚ_[p]) hk' (by omega) hn2 ((gM : ℤ_[p]) : ℚ_[p]) hg
    ((t : ℕ) : ℚ_[p]) hz1 hz2
  apply PadicInt.ext
  rw [coe_LB hp3 hnp hσ _ (by rw [hcz]; exact hz1),
    coe_RB hp3 hσ' _ _ (by rw [hcz]; exact hz2), coe_evalP_WS hp3, hcz,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  linear_combination
    (((evalP (oddProd p (2*n')) ((t : ℕ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p])
      * C (2*m') ((t : ℕ) : ℚ_[p])
      * ∏ i ∈ Finset.range (2*m'), (2*(i : ℚ_[p])+2)^2) * hD

/-- **Lemma 3's product comparison, as an identity of coefficient sequences.**
`Den · U · D_N(p^2 z)` and `G(M^2) · U · Num^2 · D_M(z)` have the same expansion. -/
theorem main_term_identity (hp3 : 3 < p) (hmod : p % 4 = 1) {r n m : ℕ} (hr : 0 < r)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1) {σ σ' : ℕ → ℤ_[p]}
    (hσ : ∀ l ≤ n, ((σ l : ℤ_[p]) : ℚ_[p]) = B l ((2*((n : ℕ) : ℚ_[p])+1)^2))
    (hσ' : ∀ l ≤ m, ((σ' l : ℤ_[p]) : ℚ_[p]) = B l ((2*((m : ℕ) : ℚ_[p])+1)^2))
    {gM : ℤ_[p]} (hgM : gM * Apad p (m/2)^2 = Apad p (n/2)^2) (d : ℕ) :
    ∑ l ∈ Finset.range (n+1), (Apad p l^3 * σ l) *
        pairProd (fun e => coeff e (DenS p n * revSer n (rnode (0 : ℤ_[p])) l))
          (rnode (0 : ℤ_[p])) (l/p) d
      = ∑ l ∈ Finset.range (m+1), (Apad p l^3 * σ' l) *
        pairProd (fun e => coeff e (WS p gM n)) (rnode (0 : ℤ_[p])) l d := by
  have hpP := (Fact.out : p.Prime)
  have hp0 : 0 < p := hpP.pos
  have hodd : p % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, p = 2*k+1 := ⟨p/2, by omega⟩
  have hnm : n = p*m + k := bound_relation hr hk hn hm
  have hnp : n/p = m := by
    rw [hnm, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hq : ∀ l ∈ Finset.range (n+1), l/p ≤ m := by
    intro l hl
    have hln : l ≤ n := by rw [Finset.mem_range] at hl; omega
    rw [← hnp]
    exact Nat.div_le_div_right hln
  set a : ℕ → ℤ_[p] := rnode (0 : ℤ_[p]) with ha
  obtain ⟨P1, hP1, h1⟩ := sum_pairProd_eval (Finset.range (n+1))
    (fun l => Apad p l^3 * σ l)
    (fun l e => coeff e (DenS p n * revSer n a l))
    (fun l => isGoodP_DenRev n l) a (fun l => l/p) m hq
  obtain ⟨P2, hP2, h2⟩ := sum_pairProd_eval (Finset.range (m+1))
    (fun l => Apad p l^3 * σ' l)
    (fun _ e => coeff e (WS p gM n))
    (fun _ => isGoodP_WS gM n) a (fun l => l) m
    (fun l hl => Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  have hLR := fun t ht => LB_eq_RB_odd (p := p) hp3 hmod hr hn hm hσ hσ' hgM t ht
  have heven : ∀ i : ℕ, (2*i+2)^2 % 2 = 0 := by
    intro i
    have h0 : (2*i+2) % 2 = 0 := by omega
    rw [Nat.pow_mod, h0]
  have hpe : ∀ e : ℕ, p^e % 2 = 1 := by
    intro e
    rw [Nat.pow_mod, hodd]
    simp
  have hnode : ∀ i, LB n m (fun l => Apad p l^3 * σ l) ((a i)^2)
      = RB m (fun l => Apad p l^3 * σ' l) (WS p gM n) ((a i)^2) := by
    intro i
    refine eq_of_eq_add_pow (continuous_LB n m _) (continuous_RB m _ (isGoodP_WS gM n)) _
      (fun e => ?_)
    rw [ha, rnode_zero_sq]
    have hc : (((2*i+2)^2 : ℕ) : ℤ_[p]) + (p : ℤ_[p])^e = (((2*i+2)^2 + p^e : ℕ) : ℤ_[p]) := by
      push_cast
      ring
    rw [hc]
    refine hLR _ ?_
    have := heven i
    have := hpe e
    omega
  have hP : P1 - P2 = 0 := by
    refine poly_eq_zero_of_roots
      (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hP1 hP2))
      (fun i => (a i)^2) ?_ (fun i hi => ?_)
    · intro i _ j _ h
      simp only [ha, rnode_zero_sq] at h
      have h2 : (2*i+2)^2 = (2*j+2)^2 := by exact_mod_cast h
      have h3 := Nat.pow_left_injective (show 2 ≠ 0 by norm_num) h2
      omega
    · have e1 := h1 ((a i)^2)
      have e2 := h2 ((a i)^2)
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_self _), mul_zero] at e1 e2
      have e3 := hnode i
      unfold LB RB at e3
      show Polynomial.eval ((a i)^2) (P1 - P2) = 0
      rw [Polynomial.eval_sub]
      linear_combination e1 - e2 + e3
  have hg1 : IsGood (fun d => ∑ l ∈ Finset.range (n+1), (Apad p l^3 * σ l) *
        pairProd (fun e => coeff e (DenS p n * revSer n a l)) a (l/p) d) :=
    isGood_finset_sum _ _ fun l _ =>
      isGood_scalar _ (isGood_pairProd (isGoodP_DenRev n l) _ _)
  have hg2 : IsGood (fun d => ∑ l ∈ Finset.range (m+1), (Apad p l^3 * σ' l) *
        pairProd (fun e => coeff e (WS p gM n)) a l d) :=
    isGood_finset_sum _ _ fun l _ =>
      isGood_scalar _ (isGood_pairProd (isGoodP_WS gM n) _ _)
  have hzero := eq_zero_of_evalG_pow d (isGood_sub hg1 hg2) (fun e => by
    rw [evalG_sub hg1 hg2]
    have e1 := h1 ((p : ℤ_[p])^e)
    have e2 := h2 ((p : ℤ_[p])^e)
    have hc : (p : ℤ_[p])^e = ((p^e : ℕ) : ℤ_[p]) := by push_cast; ring
    have e3 := hLR (p^e) (hpe e)
    rw [← hc] at e3
    unfold LB RB at e3
    have e4 : Polynomial.eval ((p : ℤ_[p])^e) P1 = Polynomial.eval ((p : ℤ_[p])^e) P2 := by
      have := congrArg (Polynomial.eval ((p : ℤ_[p])^e)) hP
      rw [Polynomial.eval_sub, Polynomial.eval_zero] at this
      exact sub_eq_zero.mp this
    have hPi : ∏ i ∈ Finset.range m, ((a i)^2 - (p : ℤ_[p])^e) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      rw [ha, rnode_zero_sq, hc, sub_ne_zero]
      intro h
      have h2 : (2*i+2)^2 = p^e := by exact_mod_cast h
      have := heven i
      have := hpe e
      omega
    refine mul_right_cancel₀ hPi ?_
    rw [zero_mul, sub_mul, e1, e2]
    linear_combination e3 - e4)
  exact sub_eq_zero.mp hzero

end StepB

section FinalBound
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

lemma congFlat_DenS (hp3 : 3 < p) {r n : ℕ} (hr : 0 < r) (hn : p^r = 2*n+1) :
    CongFlat (r+2) (DenS p n) 1 := by
  have h := congFlat_rescale (quarter p) (congFlat_one_unitProd_mid (p := p) hp3 hr hn)
  rwa [map_one] at h

lemma congFlat_oddProd (hp3 : 3 < p) {r n : ℕ} (hr : 0 < r) (hn : p^r = 2*n+1) :
    CongFlat (r+2) (oddProd p n) 1 := by
  have h := congFlat_rescale (quarter p) (congFlat_one_rescale_oddProd (p := p) hp3 hr hn)
  intro d
  have hd := h d
  have h4 : quarter p * 4 = 1 := by rw [mul_comm]; exact four_mul_quarter hp3
  rw [map_one, coeff_rescale, coeff_rescale, ← mul_assoc, ← mul_pow, h4, one_pow, one_mul] at hd
  exact hd

lemma congFlat_NumS (hp3 : 3 < p) (hmod : p % 4 = 1) {r n : ℕ} (hr : 0 < r)
    (hn : p^r = 2*n+1) {H : PowerSeries ℤ_[p]} (hH : IsLimitProd (quarter p) H) :
    CongFlat (r+2) (NumS p n) (rescale ((quarter p)^2) H) := by
  have h4 : p^r % 4 = 1 := by
    rw [Nat.pow_mod, hmod, one_pow]
    norm_num
  have hq : p^r = 4*(n/2)+1 := by omega
  obtain ⟨H2, hH2, -, -⟩ := exists_limitProd_good (p := p) hp3 (half p)
  have h1 : H2 = 1 := isLimitProd_half_eq_one hp3 hH2
  have h2 := isLimitProd_add_natCast hp3 hH2 (n/2)
  rw [h1, one_mul] at h2
  have h3 : (∏ j ∈ Finset.range (n/2), factorP (half p + (j : ℤ_[p])))
      = rescale 4 (oddProd p (n/2)) := by
    rw [oddProd, map_prod]
    exact Finset.prod_congr rfl fun j _ => factorP_half_add hp3 j
  rw [h3] at h2
  exact congFlat_rescale _ (congFlat_quarter_shift hp3 hr hq h2 hH)

lemma congFlat_WS (hp3 : 3 < p) (hmod : p % 4 = 1) {r n : ℕ} (hr : 0 < r)
    (hn : p^r = 2*n+1) {H : PowerSeries ℤ_[p]} (hH : IsLimitProd (quarter p) H)
    (gM : ℤ_[p]) :
    CongFlat (r+2) (WS p gM n)
      (PowerSeries.C gM * (rescale ((quarter p)^2) H * rescale ((quarter p)^2) H)) := by
  have hN := congFlat_NumS (p := p) hp3 hmod hr hn hH
  have h := congFlat_mul (congFlat_refl (r+2) (PowerSeries.C gM))
    (congFlat_mul (congFlat_oddProd (p := p) hp3 hr hn) (congFlat_mul hN hN))
  rwa [one_mul] at h

/-- **Lemma 5, the linear coefficient.** -/
theorem Qseq_linear_bound (hp3 : 3 < p) (hmod : p % 4 = 1) {r n m : ℕ} (hr : 0 < r)
    (hn : p^r = 2*n+1) (hm : p^(r-1) = 2*m+1)
    {H : PowerSeries ℤ_[p]} (hHgood : IsGoodP H) (hH : IsLimitProd (quarter p) H)
    {g : ℤ_[p]} (hg : IsGammaP (quarter p) g) (s : ℤ_[p])
    (hs : coeff 0 (Gser g H) * s
        = Apad p n^3 * evalP (Gser g H) ((p : ℤ_[p])^(2*(r-1)))
          - Apad p m^3 * coeff 0 (Gser g H)) :
    (p : ℤ_[p])^(r+2) ∣ Qseq r n m (Gser g H) 1 - s * coeff 1 (Gser g H) := by
  have hp5 : 5 ≤ p := by omega
  have hGg : IsGoodP (Gser g H) := isGoodP_Gser g hHgood
  have hG : IsGood (fun e => coeff e (Gser g H)) := isGood_of_isGoodP hGg
  set gM : ℤ_[p] := evalP (Gser g H) ((p : ℤ_[p])^(2*(r-1))) with hgMdef
  have hGM : (p : ℤ_[p])^r ∣ gM - coeff 0 (Gser g H) :=
    dvd_trans (pow_dvd_pow _ (by omega)) (dvd_evalG_node_sub_const hG hr)
  have hsr : (p : ℤ_[p])^r ∣ s :=
    dvd_scalar_of_cong (dvd_Apad_sub_of_pow hp3 hmod hr hn hm) hGM
      (isUnit_coeff_zero_Gser hp3 hH hg) hs
  have hsG : (p : ℤ_[p])^(r+2) ∣ s * coeff 1 (Gser g H) := by
    have h := mul_dvd_mul hsr (hGg 1)
    rwa [← pow_add] at h
  refine dvd_sub ?_ hsG
  obtain ⟨sU, -, hsU⟩ := exists_revScalar_family (p := p) hp3 hn
  obtain ⟨σ, -, hσ⟩ := exists_Bscalar_family (p := p) hn
  obtain ⟨sL, hsL0, hsL⟩ := exists_revScalar_family (p := p) hp3 hm
  obtain ⟨σ', hσ'0, hσ'⟩ := exists_Bscalar_family (p := p) hm
  have hA := Qseq_one_cong (p := p) hp5 hr hn hm hGg hsU (fun l hl => (hσ l hl).2)
    hsL0 hσ'0 hsL (fun l hl => (hσ' l hl).2)
  have hgM : gM * Apad p (m/2)^2 = Apad p (n/2)^2 := by
    have h := evalP_Gser_last_node (p := p) hp3 hmod hr hHgood hH hg
    rw [hm, hn] at h
    rwa [show (2*m+1-1)/4 = m/2 from by omega, show (2*n+1-1)/4 = n/2 from by omega] at h
  have hId := main_term_identity (p := p) hp3 hmod hr hn hm (fun l hl => (hσ l hl).1)
    (fun l hl => (hσ' l hl).1) hgM 1
  set a0 : ℕ → ℤ_[p] := rnode (0 : ℤ_[p]) with ha0
  have hWg : IsGood (fun e => coeff e (WS p gM n)) := isGood_of_isGoodP (isGoodP_WS gM n)
  -- first: remove `Den`
  have h1 : (p : ℤ_[p])^(r+2) ∣
      (∑ l ∈ Finset.range (n+1), Apad p l^3 * σ l *
          pairProd (fun e => coeff e (revSer n a0 l)) a0 (l/p) 1)
      - ∑ l ∈ Finset.range (n+1), (Apad p l^3 * σ l) *
          pairProd (fun e => coeff e (DenS p n * revSer n a0 l)) a0 (l/p) 1 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    rw [← mul_sub]
    refine Dvd.dvd.mul_left ?_ _
    refine dvd_pairProd_flat (isGood_of_isGoodP (isGoodP_revSer n a0 l))
      (isGood_of_isGoodP (isGoodP_DenRev n l)) (fun d => ?_) a0 (l/p) 1
    have hc := congFlat_symm (congFlat_mul (congFlat_DenS (p := p) hp3 hr hn)
      (congFlat_refl (r+2) (revSer n a0 l)))
    rw [one_mul] at hc
    exact hc d
  -- second: the lower sums
  have hF4 : ∀ e, (p : ℤ_[p])^(r+2) ∣
      (Apad p n^3 * coeff e (WS p gM n) - Apad p m^3 * coeff e (Gser g H))
        - s * coeff e (Gser g H) := by
    intro e
    have hW := congFlat_WS (p := p) hp3 hmod hr hn hH gM e
    rw [coeff_C_mul] at hW
    have hG0 := coeff_zero_Gser (p := p) (g := g) hp3 hH
    rw [hG0] at hs
    have hGe : coeff e (Gser g H)
        = -(g^4) * coeff e (rescale ((quarter p)^2) H * rescale ((quarter p)^2) H) := by
      rw [Gser, coeff_C_mul]
    rw [hGe]
    have e2 : (Apad p n^3 * coeff e (WS p gM n)
          - Apad p m^3 * (-(g^4) * coeff e (rescale ((quarter p)^2) H * rescale ((quarter p)^2) H)))
          - s * (-(g^4) * coeff e (rescale ((quarter p)^2) H * rescale ((quarter p)^2) H))
        = Apad p n^3 * (coeff e (WS p gM n)
          - gM * coeff e (rescale ((quarter p)^2) H * rescale ((quarter p)^2) H)) := by
      linear_combination
        (-(coeff e (rescale ((quarter p)^2) H * rescale ((quarter p)^2) H))) * hs
    rw [e2]
    exact hW.mul_left _
  have h2 : (p : ℤ_[p])^(r+2) ∣
      Apad p n^3 * (∑ l ∈ Finset.range (m+1), (Apad p l^3 * σ' l) *
          pairProd (fun e => coeff e (WS p gM n)) a0 l 1)
      - Apad p m^3 * ∑ l ∈ Finset.range (m+1), Apad p l^3 * σ' l *
          pairProd (fun e => coeff e (Gser g H)) a0 l 1 := by
    have hDM := dvd_linear_coeff_DM (p := p) (r := r) (m := m) a0
      (fun l => Apad p l^3 * σ' l) hG hsr
    have hsplit : Apad p n^3 * (∑ l ∈ Finset.range (m+1), (Apad p l^3 * σ' l) *
          pairProd (fun e => coeff e (WS p gM n)) a0 l 1)
        - Apad p m^3 * ∑ l ∈ Finset.range (m+1), Apad p l^3 * σ' l *
          pairProd (fun e => coeff e (Gser g H)) a0 l 1
        = (∑ l ∈ Finset.range (m+1), (Apad p l^3 * σ' l) *
            (pairProd (fun e => Apad p n^3 * coeff e (WS p gM n)
                - Apad p m^3 * coeff e (Gser g H)) a0 l 1
              - pairProd (fun e => s * coeff e (Gser g H)) a0 l 1))
          + ∑ l ∈ Finset.range (m+1), (Apad p l^3 * σ' l) *
              pairProd (fun e => s * coeff e (Gser g H)) a0 l 1 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← pairProd_sub (isGood_scalar _ hWg) (isGood_scalar _ hG),
        pairProd_scalar _ hWg, pairProd_scalar _ hG]
      ring
    rw [hsplit]
    refine dvd_add (Finset.dvd_sum fun l _ => Dvd.dvd.mul_left ?_ _) hDM
    exact dvd_pairProd_flat (isGood_sub (isGood_scalar _ hWg) (isGood_scalar _ hG))
      (isGood_scalar _ hG) hF4 a0 l 1
  rw [hId] at h1
  have hfinal : Qseq r n m (Gser g H) 1
      = (Qseq r n m (Gser g H) 1
          - (Apad p n^3 * ∑ l ∈ Finset.range (n+1), Apad p l^3 * σ l *
                pairProd (fun e => coeff e (revSer n a0 l)) a0 (l/p) 1
            - Apad p m^3 * ∑ l ∈ Finset.range (m+1), Apad p l^3 * σ' l *
                pairProd (fun e => coeff e (Gser g H)) a0 l 1))
        + Apad p n^3 * ((∑ l ∈ Finset.range (n+1), Apad p l^3 * σ l *
              pairProd (fun e => coeff e (revSer n a0 l)) a0 (l/p) 1)
            - ∑ l ∈ Finset.range (m+1), (Apad p l^3 * σ' l) *
              pairProd (fun e => coeff e (WS p gM n)) a0 l 1)
        + (Apad p n^3 * (∑ l ∈ Finset.range (m+1), (Apad p l^3 * σ' l) *
              pairProd (fun e => coeff e (WS p gM n)) a0 l 1)
            - Apad p m^3 * ∑ l ∈ Finset.range (m+1), Apad p l^3 * σ' l *
              pairProd (fun e => coeff e (Gser g H)) a0 l 1) := by ring
  rw [hfinal]
  exact dvd_add (dvd_add hA (h1.mul_left _)) h2

end FinalBound

/-- Swisher (H.3), full modulus for the branch p ≡ 1 modulo 4. -/
theorem main_theorem (p r : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hmod : p % 4 = 1) (hr : 0 < r) :
    let q := p ^ (3 * r)
    halfSum p r q = -(gammaQuarter p q ^ 4) * halfSum p (r - 1) q := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by omega
  have hpow : ∀ e : ℕ, p^e % 2 = 1 := by
    intro e
    rw [Nat.pow_mod, hodd]
    simp
  obtain ⟨n, hn⟩ : ∃ n, p^r = 2*n+1 := ⟨p^r/2, by have := hpow r; omega⟩
  obtain ⟨m, hm⟩ : ∃ m, p^(r-1) = 2*m+1 := ⟨p^(r-1)/2, by have := hpow (r-1); omega⟩
  obtain ⟨g, hg⟩ := exists_isGammaP (p := p) (by omega) (quarter p)
  obtain ⟨H, hH, hHgood, -⟩ := exists_limitProd_good (p := p) hp3 (quarter p)
  have hc0 : ∀ u : ℤ_[p], 64*u = 1 →
      Qseq r n m (Gser g H) 0
        = binomSum ((p^r-1)/2) u - -(g^4) * binomSum ((p^(r-1)-1)/2) u := by
    intro u hu
    rw [show (p^r-1)/2 = n from by omega, show (p^(r-1)-1)/2 = m from by omega]
    exact Qseq_zero_Gser hp3 hmod hr hn hm hHgood hH hg u hu
  exact main_of_lemma4_Gser' hr hp3 hmod hn hm g hg hHgood hH (Qseq r n m (Gser g H))
    (fun s hs => Qseq_linear_bound hp3 hmod hr hn hm hHgood hH hg s hs)
    (isGood_Qseq r n m (isGoodP_Gser g hHgood))
    (Qseq_root_Gser hp3 hmod hr hn hm hHgood hH hg) hc0

lemma hypotheses_satisfiable :
    ∃ p r : ℕ, p.Prime ∧ 3 < p ∧ p % 4 = 1 ∧ 0 < r := by
  exact ⟨5, 1, by decide, by decide, by decide, by decide⟩

/-- The (5, 1) row of compute/checks.csv at one extra digit of precision. -/
lemma small_values :
    halfSum 5 1 625 = 144 ∧ halfSum 5 0 625 = 1 ∧
    gammaQuarter 5 625 ^ 4 = 106 ∧
    halfSum 5 1 625 + gammaQuarter 5 625 ^ 4 * halfSum 5 0 625 = 250 := by
  set_option maxRecDepth 10000 in
    set_option maxHeartbeats 2000000 in
      decide +kernel

end P068
