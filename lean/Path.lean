module

public import Std

@[expose] public section
/-! Ordinary Collatz steps and the clock counting halvings. -/
namespace FamilyDrop

def C (x : Nat) := if x%2=0 then x/2 else 3*x+1

def atStep : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => atStep n (C x)

/-- Every ordinary value at dates 1 through t exceeds the start. -/
def Above (x t : Nat) : Prop :=
  ∀ j, 0<j → j≤t → x < atStep j x

def Drops (x t : Nat) : Prop :=
  ∃ j, j≤t ∧ atStep j x < x

def T (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2

def run : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => run n (T x)

def odds : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => x%2 + odds n (T x)

theorem step_add (a b x : Nat) :
    atStep (a+b) x=atStep b (atStep a x) := by
  induction a generalizing x with
  | zero => simp [atStep]
  | succ a ih => rw [Nat.succ_add, atStep, atStep, ih]

theorem run_add (a b x : Nat) :
    run (a+b) x=run b (run a x) := by
  induction a generalizing x with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add, run, run, ih]

theorem odds_add (a b x : Nat) :
    odds (a+b) x=odds a x + odds b (run a x) := by
  induction a generalizing x with
  | zero => simp [run, odds]
  | succ a ih => rw [Nat.succ_add, odds, odds, run, ih, Nat.add_assoc]

theorem at_one (x : Nat) : atStep (1+x%2) x=T x := by
  rcases Nat.mod_two_eq_zero_or_one x with h|h
  · simp [h, T, atStep, C]
  · have : (3*x+1)%2=0 := by omega
    simp [h, this, T, atStep, C]

theorem clock (j x : Nat) : atStep (j+odds j x) x=run j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [odds,run,show j+1+(x%2 + odds j (T x))=1+x%2+(j+odds j (T x)) by omega,
        step_add,at_one,ih]

theorem shift (k x y : Nat) :
    run k (x + 2^k*y) = run k x + 3^(odds k x)*y ∧
    odds k (x + 2^k*y) = odds k x := by
  induction k generalizing x y with
  | zero => simp [run,odds]
  | succ k ih =>
    have a : (x+2^(k+1)*y)%2=x%2 := by
      rw [Nat.pow_succ',Nat.mul_assoc]; omega
    have b : T (x+2^(k+1)*y)=T x+2^k*(3^(x%2)*y) := by
      unfold T
      rw [a]
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · simp only [h, Nat.pow_zero, Nat.one_mul, ite_true, Nat.pow_succ' (n:=k), Nat.mul_assoc]
        omega
      · simp only [h, Nat.pow_one, show ¬(1:Nat)=0 by decide, ite_false]
        rw [Nat.pow_succ', Nat.mul_assoc 2, Nat.mul_left_comm (2^k) 3 y]
        omega
    obtain ⟨e,f⟩ := ih (T x) (3^(x%2)*y)
    simp only [run, odds, a, b, e, f]
    rw [Nat.pow_add 3, ← Nat.mul_assoc, Nat.mul_comm (3^(odds k (T x)))]
    exact ⟨rfl,trivial⟩

theorem positive {x : Nat} (hx : 0<x) (k : Nat) : 0<run k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => rw [run]; apply ih; unfold T; split <;> omega

theorem ordinary_min (r x : Nat) : x ≤ 2^r * atStep r x := by
  induction r generalizing x with
  | zero => simp [atStep]
  | succ r ih =>
    have l : x ≤ 2 * C x := by unfold C; split <;> omega
    rw [atStep,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans l (Nat.mul_le_mul_left 2 (ih _))

theorem scale (r x : Nat) :
    3^(odds r x)*x ≤ 2^r*run r x ∧
    2^r*run r x < 3^(odds r x)*(x+2^r) := by
  induction r generalizing x with
  | zero => simp [odds,run]
  | succ r ih =>
    have ⟨l,u⟩ := ih (T x)
    have w : 3^(x%2)*x ≤ 2*T x := by
      unfold T
      rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h] <;> omega
    have t : 2*(T x+2^r) ≤ 3^(x%2)*(x+2*2^r) := by
      rcases Nat.mod_two_eq_zero_or_one x with h|h
      · unfold T; simp [h]; omega
      · have : 0<2^r := Nat.two_pow_pos r
        unfold T; simp only [h, Nat.pow_one]; split <;> omega
    let a:=3^(odds r (T x))
    rw [odds, run, Nat.pow_add, Nat.mul_comm (3^(x%2)), Nat.pow_succ' (n:=r)]
    constructor
    · rw [Nat.mul_assoc, Nat.mul_assoc 2]
      have v := Nat.mul_le_mul_left a w
      rw [Nat.mul_left_comm a 2] at v
      exact Nat.le_trans v (Nat.mul_le_mul_left 2 l)
    · rw [Nat.mul_assoc 2, Nat.mul_assoc]
      have v := Nat.mul_le_mul_left a t
      rw [Nat.mul_left_comm a 2] at v
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left u (by decide : 0<2)) v

end FamilyDrop
end
