module

public import Logic
public import Ruler

@[expose] public section

/-! All formulas of one rectangular shape use one and the same
   coefficient of the assignment. Only the translation changes. -/
namespace FamilyDrop

variable {d : Nat}

def zeroBits : Assignment d := fun _ => false

def digits (n : Nat) : {d : Nat} → Assignment d → Nat
  | 0,_ => 0
  | d+1,u => (u 0).toNat + factor n * digits n (d:=d) (fun i => u i.succ)

theorem digit_row (n : Nat) (c : Row d) (u : Assignment d) (v : Nat) :
    pack n (readRow c u) v = pack n (readRow c zeroBits) v + digits n u := by
  induction d with
  | zero => simp [readRow,digits]
  | succ d ih =>
    let q := fun i : Fin d => c i.succ
    let y := fun i : Fin d => u i.succ
    have eq : readRow c u = Action.read (c 0) (u 0) :: readRow q y := List.ofFn_succ
    have ez : readRow c zeroBits = Action.read (c 0) false :: readRow q zeroBits :=
      List.ofFn_succ
    rw [eq,ez,pack,pack,ih q y,slot,more,digits]
    change _ = _ + ((u 0).toNat + factor n * digits n y)
    omega

theorem clause (n : Nat) (c : Row d) (u : Assignment d) (v w : Nat) :
    pack n (row c u) (v+w)=pack n (row c zeroBits) v+
        (digits n u+(factor n)^(d+1)*w) := by
  rw [scale_pack,row_size,row,row,pack_append,digit_row,pack_append,Nat.add_assoc]

def copies (n d : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => 1 + (factor n)^(d+1)*copies n d m

theorem expression (n : Nat) (f : List (Row d)) (u : Assignment d) (v : Nat) :
    pack n (program f u) v =
      pack n (program f zeroBits) v + copies n d f.length * digits n u := by
  induction f with
  | nil => simp [program,copies]
  | cons c cs ih =>
    rw [program,program,pack_append,pack_append,ih,clause,List.length_cons,copies,
        Nat.add_mul,Nat.one_mul,Nat.mul_assoc ((factor n)^(d+1))]

private theorem poly (n : Nat) (u : Assignment d) :
    ((3^13)^d * digits n u) % 2^n = ((3^13) * pattern u) % 2^n := by
  induction d with
  | zero => simp [digits,pattern]
  | succ d ih =>
    let y := fun i : Fin d => u i.succ
    let v:=digits n y
    let K:=(3^13)^d
    have mid : ((3^13) * (factor n * v)) % 2^n = (2^23*v)%2^n := by
      unfold factor
      rw [Nat.mul_assoc, Nat.mul_left_comm (3^13) (2^23)]
      exact mul_same (undo (Nat.le_refl n) 13 _) _
    have tail : K * (3^13 * (factor n*v)) %2^n =
                 (3^13 * (2^23 * pattern y)) %2^n := by
      rw [mul_same mid, Nat.mul_left_comm K (2^23),Nat.mul_left_comm (3^13) (2^23)]
      exact mul_same (ih y) (2^23)
    rw [digits,pattern,Nat.pow_succ',Nat.mul_add,Nat.mul_add (3^13),Nat.mul_assoc]
    rw [Nat.mul_comm (3^13) ((3^13)^d),Nat.mul_assoc ((3^13)^d)]
    exact add_same tail _

def common (n d : Nat) := (inv n)^(13*d) * (3^13)

theorem recover (n : Nat) (u : Assignment d) :
    digits n u % 2^n = (common n d * pattern u) % 2^n := by
  have e := mul_same (poly n u) ((inv n)^(13*d))
  rw [← Nat.pow_mul,Nat.mul_left_comm _ (3^(13*d)),undo (Nat.le_refl n), ← Nat.mul_assoc] at e
  exact e

end FamilyDrop
end
