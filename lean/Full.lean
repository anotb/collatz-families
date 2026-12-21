module

public import Difference

@[expose] public section
/-! Total response of a whole dyadic block. Every odd stride has
    the same value, computable by a second-order recurrence. -/
namespace FamilyDrop

def ordinaryOdds : Nat → Nat → Nat
  | 0,_ => 0
  | m+1,x => x%2 + ordinaryOdds m (C x)

def jump (m x : Nat) := 6^ordinaryOdds m x

theorem ordinary_shift (m x z : Nat) :
    atStep m (x+2^m*z) = atStep m x + jump m x*z := by
  induction m generalizing x z with
  | zero => simp [atStep,jump,ordinaryOdds]
  | succ m ih =>
    have e : C (x+2^(m+1)*z)=C x+2^m*(6^(x%2)*z) := by
      rw [Nat.pow_succ',Nat.mul_assoc]
      unfold C
      rw [show (x+2*(2^m*z))%2=x%2 by omega]
      rcases Nat.mod_two_eq_zero_or_one x with l|l
      · rw [l,Nat.pow_zero,Nat.one_mul,ite_eq_left rfl,ite_eq_left rfl];omega
      · rw [l,Nat.pow_one,Nat.mul_left_comm (2^m) 6,ite_eq_right (by decide : (1:Nat)≠0),ite_eq_right (by decide : (1:Nat)≠0)];omega
    rw [atStep,atStep,e,ih,jump,jump,ordinaryOdds,Nat.pow_add,
        ←Nat.mul_assoc (6^(ordinaryOdds m _)),Nat.mul_comm (6^(ordinaryOdds m _))]

theorem jump_even (m u : Nat) : jump (m+1) (2*u)=jump m u := by
  have h : C (2*u)=u := by unfold C;rw [Nat.mul_mod_right];simp
  rw [jump,ordinaryOdds,h,Nat.mul_mod_right,Nat.zero_add]
  rfl

theorem jump_odd (m u : Nat) : jump (m+2) (2*u+1)=6*jump m (3*u+2) := by
  have h : C (2*u+1)=2*(3*u+2) := by unfold C;split <;> omega
  change 6^((2*u+1)%2+ordinaryOdds (m+1) (C (2*u+1))) = _
  rw [h,Nat.pow_add,show (2*u+1)%2=1 by omega,Nat.pow_one]
  exact congrArg (6*·) (jump_even _ _)

/-- Sum from zero up to, but excluding, n. -/
def span (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => span f n+f n

theorem span_pair (f : Nat → Nat) (n : Nat) :
    span f (2*n)=span (fun i => f (2*i)) n+span (fun i => f (2*i+1)) n := by
  induction n with
  | zero => simp [span]
  | succ n ih => rw [Nat.mul_succ 2,span,span,ih,span,span];omega

theorem span_add (f : Nat → Nat) (n r : Nat) :
    span f (n+r)=span f n+span (fun i => f (n+i)) r := by
  induction r with
  | zero => simp [span]
  | succ r ih => rw [Nat.add_succ,span,ih,span,Nat.add_assoc]

theorem span_mul (f : Nat → Nat) (n a : Nat) :
    span (fun i => a*f i) n=a*span f n := by
  induction n with
  | zero => simp [span]
  | succ n ih => rw [span,ih,span,Nat.mul_add]

def full (m a d : Nat) := span (fun i => jump m (a+d*i)) (2^m)

def mass : Nat → Nat
  | 0 => 1
  | 1 => 7
  | m+2 => mass (m+1)+12*mass m

private theorem decimate (m a d : Nat) :
    full (m+2) a d =
      span (fun i => jump (m+2) (a+2*d*i)) (2^(m+1)) +
      span (fun i => jump (m+2) (a+d+2*d*i)) (2^(m+1)) := by
  unfold full
  rw [Nat.pow_succ',span_pair]
  congr 2
  · funext i;rw [Nat.mul_left_comm,← Nat.mul_assoc]
  · funext i;congr 1;rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm,
      ← Nat.mul_assoc];omega

private theorem reduce_even (m a d : Nat) (h : a%2=0) :
    span (fun i => jump (m+2) (a+2*d*i)) (2^(m+1)) =
    full (m+1) (a/2) d := by
  unfold full
  apply congrArg (fun f => span f (2^(m+1)))
  funext i
  rw [show a+2*d*i=2*(a/2+d*i) by rw [Nat.mul_assoc];omega, jump_even]

private theorem reduce_odd (m a d : Nat) (h : a%2=1) :
    span (fun i => jump (m+2) (a+2*d*i)) (2^(m+1)) =
    6*(full m (3*(a/2)+2) (3*d)+full m (3*(a/2)+2+3*d*2^m) (3*d)) := by
  let f (i : Nat):=jump m (3*(a/2)+2+3*d*i)
  have eq : (fun i => jump (m+2) (a+2*d*i))=fun i => 6*f i := by
    funext i
    rw [show a+2*d*i=2*(a/2+d*i)+1 by rw [Nat.mul_assoc];omega,jump_odd]
    unfold f
    rw [Nat.mul_add,Nat.mul_assoc 3 d, Nat.add_right_comm (3*(a/2))]
  rw [eq,span_mul,Nat.pow_succ',Nat.two_mul,span_add]
  unfold full f
  simp only [Nat.mul_add (3*d),Nat.add_assoc]

theorem full_stride (m : Nat) : ∀ a d, d%2=1 → full m a d=mass m := by
  induction m using mass.induct with
  | case1 =>
    intro a d _
    simp [mass,full,jump,ordinaryOdds,span]
  | case2 =>
    intro a d hd
    have w : full 1 a d=6^(a%2)+6^((a+d)%2):=by
      simp [full,jump,span,ordinaryOdds]
    rw [w,mass]
    rcases Nat.mod_two_eq_zero_or_one a with p|p
    · rw [p,show (a+d)%2=1 by omega]
    · rw [p,show (a+d)%2=0 by omega]
  | case3 m ih1 ih2 =>
    intro a d hd
    rw [decimate,mass]
    have odd : (3*d)%2=1:=by omega
    rcases Nat.mod_two_eq_zero_or_one a with p|p
    · rw [reduce_even m _ _ p,reduce_odd m _ _ (by omega),ih1 _ _ hd,ih2 _ _ odd,ih2 _ _ odd]
      omega
    · rw [reduce_odd m _ _ p,reduce_even m _ _ (by omega),ih2 _ _ odd,ih2 _ _ odd,ih1 _ _ hd]
      omega

def sumWindow (m a d : Nat) :=
  ((List.range (2^m)).map (fun i => atStep m (a+d*i))).sum

private theorem as_span (m a d : Nat) :
    sumWindow m a d = span (fun i => atStep m (a+d*i)) (2^m) := by
  have aux (n : Nat) (f : Nat → Nat) : ((List.range n).map f).sum=span f n := by
    induction n with
    | zero => simp [span]
    | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,span];simp
  exact aux _ _

private theorem span_distrib (f g : Nat → Nat) (n : Nat) :
    span (fun i => f i + g i) n = span f n + span g n := by
  induction n with
  | zero => simp [span]
  | succ n ih => rw [span,span,span,ih];omega

theorem window_difference (m a d : Nat) (hd : d%2=1) :
    sumWindow m (a+2^m) d = sumWindow m a d + mass m := by
  rw [←full_stride m a d hd]
  rw [as_span,as_span]
  unfold full
  rw [← span_distrib]
  apply congrArg (fun f => span f (2^m))
  funext i
  have h:=ordinary_shift m (a+d*i) 1
  rw [Nat.mul_one,Nat.mul_one] at h
  rw [Nat.add_right_comm a]
  exact h

theorem closed_form (m : Nat) :
    7*(mass m : Int)+3*((-3:Int)^m)=10*(4:Int)^m := by
  induction m using mass.induct with
  | case1 => decide
  | case2 => decide
  | case3 n ih1 ih2 =>
    rw [mass,Int.natCast_add,Int.natCast_mul]
    rw [Int.pow_succ,Int.pow_succ,Int.pow_succ 4,Int.pow_succ 4]
    rw [Int.pow_succ,Int.pow_succ 4] at ih1
    omega

#print axioms window_difference
#print axioms closed_form

end FamilyDrop
end
