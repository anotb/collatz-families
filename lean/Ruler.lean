module

public import Std

@[expose] public section
/-!
Fixed geometric weights for a binary program. The ratio of consecutive
weights is 2^23 / 3^13. Only the translation depends on the program's
constant term.
-/

namespace FamilyDrop

def pattern : {d : Nat} → (Fin d → Bool) → Nat
  | 0, _ => 0
  | d+1, u =>
    (3^13)^d * (u 0).toNat + 2^23 * pattern (d := d) (fun i => u i.succ)

theorem pattern_injective {d : Nat} {u v : Fin d → Bool} (he : pattern u = pattern v) :
    u = v := by
  induction d with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    rw [pattern, pattern] at he
    have hp : (3^13)^d % 2 = 1 := by
      rw [Nat.pow_mod]
      simp
    have hbit : u 0 = v 0 := by
      cases hu : u 0 <;> cases hv : v 0 <;> simp [hu,hv] at he hp ⊢ <;> omega
    rw [hbit] at he
    have htail := ih (u := fun i => u i.succ) (v := fun i => v i.succ)
      (Nat.mul_left_cancel (Nat.two_pow_pos 23) (Nat.add_left_cancel he))
    funext i
    exact Fin.cases hbit (fun j => congrFun htail j) i

private theorem geometric_bound {d : Nat} (u : Fin d → Bool) :
    3^13 * pattern u + (3^13)^d ≤ (2^23)^d := by
  induction d with
  | zero => simp [pattern]
  | succ d ih =>
    have h := ih (fun i => u i.succ)
    have hp : 0 < (3^13)^d := Nat.pow_pos (by decide)
    rw [pattern, Nat.pow_succ, Nat.pow_succ (2^23)]
    cases h0 : u 0 <;> simp at h hp ⊢ <;> omega

theorem pattern_lt {d : Nat} (u : Fin d → Bool) :
    pattern u < 2^(23*d) := by
  have hb := geometric_bound u
  have hp : 0 < (3^13)^d := Nat.pow_pos (by decide)
  rw [Nat.pow_mul]
  omega

/-- The i-th individual coefficient in a pattern of length d. -/
def rulerWeight {d : Nat} (i : Fin d) : Nat :=
  (2^23)^i.val * (3^13)^(d-1-i.val)

private theorem weight_head (d : Nat) :
    rulerWeight (0 : Fin (d+1)) = (3^13)^d := by
  simp [rulerWeight]

private theorem weight_tail {d : Nat} (i : Fin d) :
    rulerWeight i.succ = 2^23 * rulerWeight i := by
  unfold rulerWeight
  rw [Fin.val_succ, Nat.pow_succ (2^23),
    show d+1-1-(i.val+1) = d-1-i.val by omega, Nat.mul_comm _ (2^23), Nat.mul_assoc]

theorem ruler_ratio {d : Nat} (i : Fin d) :
    rulerWeight i.succ * 3^13 = rulerWeight i.castSucc * 2^23 := by
  rw [weight_tail]
  unfold rulerWeight
  rw [Fin.val_castSucc, show d+1-1-i.val = (d-1-i.val).succ by omega,
     Nat.pow_succ (3^13), Nat.mul_comm _ (2^23)]
  simp only [Nat.mul_assoc]

private theorem scaled_sum (c : Nat) (xs : List Nat) :
    (xs.map (c * ·)).sum = c * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

theorem pattern_sum {d : Nat} (u : Fin d → Bool) :
    pattern u = (List.ofFn (fun i : Fin d => rulerWeight i * (u i).toNat)).sum := by
  induction d with
  | zero => simp [pattern]
  | succ d ih =>
    rw [pattern, ih, List.ofFn_succ, List.sum_cons, weight_head, ← scaled_sum, List.map_ofFn]
    simp only [Function.comp_def, weight_tail, Nat.mul_assoc]

private theorem pattern_empty (d : Nat) :
    pattern (fun _ : Fin d => false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [pattern,ih]

theorem pattern_single {d : Nat} (i : Fin d) :
    pattern (fun j : Fin d => decide (j=i)) = rulerWeight i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [pattern,weight_head]
      have hn (j : Fin d) : j.succ ≠ 0 := by
        intro he
        have h : j.val + 1 = 0 := congrArg Fin.val he
        omega
      simp [hn,pattern_empty]
    · have hn : (0 : Fin (d+1)) ≠ j.succ := by
        intro he
        have h : 0 = j.val+1 := congrArg Fin.val he
        omega
      rw [pattern,weight_tail]
      simp [hn,ih]

private theorem earlier_gap {d : Nat} (i : Fin d) :
    pattern (fun j : Fin d => decide (j<i)) + (3^13)^(d-1) ≤ rulerWeight i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [weight_head]
      simp [pattern_empty]
    · have h0 : (0 : Fin (d+1)) < j.succ := by change 0 < j.val+1; omega
      have hp : (3^13)^d = (3^13)^(d-1) * 3^13 := by
        rw [← Nat.pow_succ, show (d-1).succ = d by omega]
      have hb := Nat.mul_le_mul_left (2^23) (ih j)
      have hn : 0 < (3^13)^(d-1) := Nat.pow_pos (by decide)
      rw [pattern, weight_tail]
      simp only [h0, decide_true, Bool.toNat_true, Nat.mul_one, Fin.succ_lt_succ_iff,
        Nat.add_sub_cancel, hp]
      omega

/-- Any positive common multiple of the coefficients remains
superincreasing, so greedy decoding from the largest weight is valid. -/
theorem ruler_super {d D : Nat} (hD : 0 < D) (i : Fin d) :
    (List.ofFn (fun j : Fin d => D * rulerWeight j * (decide (j<i)).toNat)).sum <
      D * rulerWeight i := by
  have h := earlier_gap i
  have hp : 0 < (3^13)^(d-1) := Nat.pow_pos (by decide)
  have hh : pattern (fun j : Fin d => decide (j<i)) < rulerWeight i := by omega
  have bound := Nat.mul_lt_mul_of_pos_left hh hD
  rw [pattern_sum, ← scaled_sum, List.map_ofFn] at bound
  simpa only [Function.comp_def, Nat.mul_assoc] using bound

/-- Put one more bit in place by adding 2^n if necessary. -/
def liftBits (R y b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let t := liftBits R y b n
    if (y+R*t)/2^n % 2=b/2^n % 2 then t else t+2^n

theorem ruler_lift_binary {R : Nat} (hr : R % 2 = 1) (n y b : Nat) :
    let t:=liftBits R y b n
    t < 2^n ∧ (y + R*t) % 2^n = b % 2^n := by
  induction n with
  | zero => simp [liftBits,Nat.mod_one]
  | succ n ih =>
    let t := liftBits R y b n
    have ht : t < 2^n := ih.1
    have he : (y + R*t) % 2^n = b % 2^n := ih.2
    change liftBits R y b (n+1) < _ ∧ (y+R*liftBits R y b (n+1))%_=_
    rw [liftBits]
    by_cases h : (y + R*t) / 2^n % 2 = b / 2^n % 2
    · simp only [show liftBits R y b n=t from rfl, ite_eq_left h]
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := b), he, h]
    · simp only [show liftBits R y b n=t from rfl, ite_eq_right h]
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_comm R (2^n),
          Nat.mod_pow_succ, Nat.mod_pow_succ (x := b), Nat.add_mul_mod_self_left,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), he]
      have hh : ((y+R*t)/2^n + R) % 2 = b/2^n % 2 := by omega
      rw [hh]

/-- Increment to the simultaneous congruence class. -/
def paired (R n y b c : Nat) :=
  let z := (R+c-y%R) % R
  z + R * liftBits R (y+z) b n

private theorem ruler_paired {R : Nat} (hr : R % 2 = 1) (n y b c : Nat) (hc : c < R) :
    let t := paired R n y b c
    t < R * 2^n ∧
      (y+t) % 2^n = b % 2^n ∧ (y+t) % R = c := by
  let z := (R+c-y%R) % R
  have hz : z < R := Nat.mod_lt _ (by omega)
  have h0 : (y+z) % R = c := by
    have hle : y%R ≤ R+c := by
      have h := Nat.mod_lt y (show R>0 by omega)
      omega
    unfold z
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.add_mod_mod, Nat.add_sub_of_le hle,
        Nat.add_mod_left, Nat.mod_eq_of_lt hc]
  let t := liftBits R (y+z) b n
  have ht : t < 2^n := (ruler_lift_binary hr n (y+z) b).1
  have he : (y+z+R*t)%2^n = b%2^n := (ruler_lift_binary hr n (y+z) b).2
  change z+R*t < _ ∧ (y+(z+R*t)) % _ = _ ∧ (y+(z+R*t))%_ = _
  refine ⟨?_, by rw [← Nat.add_assoc]; exact he, ?_⟩
  · have hm := Nat.mul_le_mul_left R ht
    rw [Nat.mul_succ] at hm
    omega
  · rw [← Nat.add_assoc, Nat.add_mul_mod_self_left, h0]


def dilation (M e c : Nat) :=
  let R := 3^(40*M)
  let n := 399*M+e
  R*2^n + paired R n 0 c 0

def shiftBase (M e b : Nat) :=
  let y:= 2^(500*M+e-1)
  y+paired (3^(40*M)) (399*M+e) y b 3

private theorem ruler_room {d M e N t D : Nat} (hp : 0 < M) (hd : d ≤ M)
    (hn : N ≤ 2^(463*M+e)) (ht : t < N) (hD : D ≤ 2*N) (u : Fin d → Bool) :
    2^(500*M+e-1) ≤ 2^(500*M+e-1)+t+D*pattern u ∧
    2^(500*M+e-1)+t+D*pattern u < 2^(500*M+e) ∧
    2^(500*M+e-1)+t+D*pattern u < 2^(500*M+e-1)+2^(490*M+e) := by
  have hpow : D ≤ 2^(464*M+e) := by
    have h := Nat.mul_le_mul_left 2 hn
    rw [Nat.mul_comm 2 (2^(463*M+e)), ← Nat.pow_succ] at h
    exact Nat.le_trans (Nat.le_trans hD h) (Nat.pow_le_pow_right (by decide) (by omega))
  have hv : D*pattern u ≤ 2^(490*M+e-1) := by
    have h := Nat.mul_le_mul hpow (Nat.le_of_lt (pattern_lt u))
    rw [← Nat.pow_add] at h
    exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))
  have ht' : t < 2^(490*M+e-1) := Nat.lt_of_lt_of_le ht
    (Nat.le_trans hn (Nat.pow_le_pow_right (by decide) (by omega)))
  have h0 : 2^(490*M+e)=2^(490*M+e-1)*2 := by
    rw [← Nat.pow_succ,show (490*M+e-1).succ=490*M+e by omega]
  have he := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 490*M+e-1≤500*M+e-2)
  have h1 : 2^(500*M+e-1) = 2^(500*M+e-2)*2 := by
    rw [← Nat.pow_succ, show (500*M+e-2).succ = 500*M+e-1 by omega]
  have h2 : 2^(500*M+e) = 2^(500*M+e-1)*2 := by
    rw [← Nat.pow_succ, show (500*M+e-1).succ = 500*M+e by omega]
  omega

/-- All translations of a fixed binary coefficient use the same positive
multiplier, and every generated word lies in the same ternary class. -/
theorem ruler {d M e : Nat} (hp : 0 < M) (hd : d ≤ M) (c : Nat) :
    let D:=dilation M e c
    0 < D ∧ ∀ b : Nat, ∀ u : Fin d → Bool,
      let a:=shiftBase M e b
      let x := a + D * pattern u
      2^(500*M+e-1) ≤ x ∧ x < 2^(500*M+e) ∧
      x % 2^(399*M+e) = (b + c * pattern u) % 2^(399*M+e) ∧
      x % 3^(40*M) = 3 ∧ x < 2^(500*M+e-1)+2^(490*M+e) := by
  let n := 399*M+e
  let R := 3^(40*M)
  let N := R * 2^n
  have hr : R % 2 = 1 := by
    unfold R
    rw [Nat.pow_mod]
    simp
  have hR : 3 < R := by
    have h := Nat.pow_lt_pow_right (a:=3) (m:=1) (n:=40*M) (by decide) (by omega)
    simpa [R] using h
  have hpR : 0 < R := by omega
  have hN : 0 < N := Nat.mul_pos hpR (Nat.two_pow_pos _)
  have hs : N ≤ 2^(463*M+e) := by
    have h3 : R ≤ 2^(64*M) := by
      unfold R
      rw [show 40*M = 5*(8*M) by omega, show 64*M = 8*(8*M) by omega,
        Nat.pow_mul 3 5 (8*M), Nat.pow_mul 2 8 (8*M)]
      exact Nat.pow_le_pow_left (show 3^5 ≤ 2^8 by decide) (8*M)
    have h := Nat.mul_le_mul_right (2^n) h3
    rw [← Nat.pow_add, show 64*M+n = 463*M+e by unfold n; omega] at h
    exact h
  let v:=paired R n 0 c 0
  have ⟨hv,hc,hrv⟩:=ruler_paired hr n 0 c 0 hpR
  rw [Nat.zero_add] at hc hrv
  let D := N+v
  have hd0 : 0 < D := by unfold D; omega
  have hd1 : D ≤ 2*N := by change v < N at hv; unfold D; omega
  have low : D % 2^n = c % 2^n := by
    unfold D N
    rw [Nat.mul_comm R, Nat.mul_add_mod, hc]
  have high : D % R = 0 := by
    unfold D N
    rw [Nat.mul_add_mod, hrv]
  refine ⟨hd0,?_⟩
  intro b
  let t:=paired R n (2^(500*M+e-1)) b 3
  have ⟨ht,hb,hb'⟩:=ruler_paired hr n (2^(500*M+e-1)) b 3 hR
  intro u
  have bound := ruler_room hp hd hs ht hd1 u
  refine ⟨bound.1,bound.2.1,?_,?_,bound.2.2⟩
  · change (2^(500*M+e-1)+t + D*pattern u) % 2^n = (b+c*pattern u) % 2^n
    rw [Nat.add_mod, hb, Nat.mul_mod D, low, ← Nat.mul_mod, ← Nat.add_mod]
  · change (2^(500*M+e-1)+t + D*pattern u) % R = 3
    rw [Nat.add_mod, hb', Nat.mul_mod D, high, Nat.zero_mul, Nat.zero_mod,
        Nat.add_zero, Nat.mod_eq_of_lt hR]

end FamilyDrop
end
