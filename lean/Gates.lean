module

public import Cuts

@[expose] public section
/-! Changing a bit advances the anchor by one, even for an absent literal. -/
namespace FamilyDrop

inductive Stage where
  | waiting
  | satisfied
  | failed
  deriving DecidableEq

inductive Mark where
  | absent
  | always
  | pos
  | neg
  deriving DecidableEq

def Mark.holds : Mark → Bool → Bool
  | .absent, _ => false
  | .always, _ => true
  | .pos, b => b
  | .neg, b => !b

inductive Action where
  | read (p : Mark) (b : Bool)
  | close
  deriving DecidableEq

def offset : Stage → Nat
  | .waiting => 0
  | .satisfied => 2
  | .failed => 6

def start : Action → Nat
  | .read .absent b => 815484 + b.toNat
  | .read .always b => 75964 + b.toNat
  | .read .pos b => 254203 + b.toNat
  | .read .neg b => 7257032 + b.toNat
  | .close => 3777

def finish : Action → Nat
  | .read .absent _ => 154991
  | .read .always _ => 14438
  | .read .pos _ => 48314
  | .read .neg _ => 1379261
  | .close => 722

def advance : Action → Stage → Stage
  | .read p b, .waiting => if p.holds b then .satisfied else .waiting
  | .read _ _, s => s
  | .close, .satisfied => .waiting
  | .close, _ => .failed

theorem gate (a : Action) (s : Stage) :
    odds 23 (start a + offset s)=13 ∧
    run 23 (start a + offset s)=finish a + offset (advance a s) := by
  cases a with
  | read p b => cases p <;> cases b <;> cases s <;> decide +kernel
  | close => cases s <;> decide +kernel

def play : List Action → Stage → Stage
  | [], s => s
  | a::as, s => play as (advance a s)

theorem play_append (u v : List Action) (s : Stage) :
    play (u++v) s = play v (play u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons a as ih => exact ih (advance a s)

def previous (n : Nat) (a : Action) (v : Nat) :=
  start a + 2^23*((inv n)^13*(v+(2^n*2000000-finish a)))

def pack (n : Nat) : List Action → Nat → Nat
  | [], v => v
  | a::as, v => previous n a (pack n as v)

theorem pack_append (n : Nat) (u w : List Action) (v : Nat) :
    pack n (u++w) v=pack n u (pack n w v) := by
  induction u with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,pack,ih]

theorem fits (n : Nat) (a : Action) : finish a ≤ 2^n*2000000 := by
  have big := Nat.mul_le_mul_right 2000000 (Nat.two_pow_pos n)
  cases a with
  | close => simp only [finish];omega
  | read p _ => cases p <;> simp only [finish] <;> omega

theorem instruction {n t x v : Nat} (ht : t≤n) (a : Action) (s : Stage)
    (h : x%2^(23+t)=(previous n a v+offset s)%2^(23+t)) :
    odds 23 x=13 ∧ run 23 x%2^t=(v+offset (advance a s))%2^t := by
  let z:=v+(2^n*2000000-finish a)
  let d:=offset (advance a s)
  obtain ⟨e,f⟩ := track h
  rw [previous, Nat.add_right_comm (start a)] at e f
  obtain ⟨p,r⟩ := shift 23 (start a+offset s) ((inv n)^13*z)
  obtain ⟨i,j⟩:=gate a s
  refine ⟨e.trans (r.trans i),?_⟩
  apply f.trans
  change run 23 (start a+offset s+2^23*((inv n)^13*z))%2^t=(v+d)%2^t
  rw [p,i,j,add_same (undo ht 13 z)]
  have lo : (2^n*2000000)%2^t=0 :=
    (keep ht (show (2^n*2000000)%2^n=0%2^n by simp)).trans (Nat.zero_mod _)
  have w : finish a+offset (advance a s)+z=v+d+2^n*2000000 := by
    unfold d z
    have := fits n a
    omega
  rw [w,Nat.add_mod,lo,Nat.add_zero,Nat.mod_mod]

/-- One instruction can consume any of the known lower bits first.
    The affine series is built at a common precision n. -/
theorem execute {n t x v : Nat} (u : List Action) (s : Stage)
    (ht : 23*u.length+t≤n)
    (hx : x%2^(23*u.length+t)=(pack n u v+offset s)%2^(23*u.length+t)) :
    odds (23*u.length) x=13*u.length ∧
    run (23*u.length) x%2^t=(v+offset (play u s))%2^t := by
  induction u generalizing s x with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero,Nat.zero_add,pack] at hx
    exact ⟨rfl,hx⟩
  | cons a u ih =>
    let k:=23*u.length
    have len : 23*(a::u).length = 23+k := by unfold k; simp; omega
    rw [len, Nat.add_assoc, pack] at hx
    rw [len] at ht
    have sm : k+t≤n := by omega
    obtain ⟨c,d⟩:=instruction sm a s hx
    obtain ⟨j,g⟩:=ih (advance a s) sm d
    rw [len,odds_add,run_add,c]
    refine ⟨?_,g⟩
    unfold k
    rw [j,List.length_cons]; omega

def factor (n : Nat) := 2^23*(inv n)^13

theorem more (n : Nat) (a : Action) (x y : Nat) :
    previous n a (x+y)=previous n a x + factor n*y := by
  unfold previous factor
  rw [Nat.add_right_comm x y, Nat.mul_add, Nat.mul_add  (2^23),
      ← Nat.add_assoc, Nat.mul_assoc (2^23)]

theorem slot (n : Nat) (p : Mark) (b : Bool) (x : Nat) :
    previous n (.read p b) x = previous n (.read p false) x + b.toNat := by
  have h : start (.read p b)=start (.read p false)+b.toNat := by cases p <;> rfl
  have e : finish (.read p b)=finish (.read p false) := by cases p <;> rfl
  rw [previous,previous,h,e,Nat.add_right_comm (start (.read p false))]

theorem scale_pack (n : Nat) (u : List Action) (x y : Nat) :
    pack n u (x+y)=pack n u x+(factor n)^u.length*y := by
  induction u with
  | nil => simp [pack]
  | cons a u ih =>
    rw [pack,ih,more,pack,List.length_cons,Nat.pow_succ',Nat.mul_assoc]

#print axioms gate
#print axioms execute
end FamilyDrop
end
