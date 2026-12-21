module

public import Linear

@[expose] public section
/-! From a formula to a single translated pattern of starting integers. -/
namespace FamilyDrop

variable {d : Nat}

def seed (r t : Nat) (f : List (Row d)) (v : Nat) :=
  entry r t (pack (r+t) (program f zeroBits) v)

def coeff (r t d l : Nat) :=
  2^r*((inv (r+t))^r*(copies (r+t) d l * common (r+t) d))

theorem shift_entry (r t x y : Nat) :
    entry r t (x+y)=entry r t x+2^r*((inv (r+t))^r*y) := by
  unfold entry
  rw [Nat.add_right_comm x y, Nat.mul_add, Nat.mul_add (2^r), ← Nat.add_assoc]

theorem linear (r t : Nat) (f : List (Row d)) (v : Nat) (u : Assignment d) :
    (seed r t f v + coeff r t d f.length * pattern u)%2^(r+t)=
       entry r t (pack (r+t) (program f u) v)%2^(r+t) := by
  rw [expression,shift_entry]
  unfold seed coeff
  rw [Nat.mul_assoc (2^r), Nat.mul_assoc ((inv (r+t))^r),
      Nat.mul_assoc (copies _ _ _)]
  exact add_same (mul_same (mul_same (mul_same (recover (r+t) u).symm _) _) _) _

theorem compile {M e x : Nat} (f : List (Row d)) (u : Assignment d)
    (len : (d+1)*f.length=M) (v : Nat)
    (h : x%2^(399*M+e) =
      (seed (237*M) (162*M+e) f v +
        coeff (237*M) (162*M+e) d f.length * pattern u)%2^(399*M+e)) :
    odds (237*M) x=237*M ∧ odds (260*M) x=250*M ∧
    (run (260*M) x)%2^(139*M+e)=
      (v+offset (play (program f u) .waiting))%2^(139*M+e) := by
  rw [show 399*M+e=237*M+(162*M+e) by omega, linear] at h
  obtain ⟨l,eh⟩:=enter h
  have le : (program f u).length=M := (size f u).trans len
  have a : 23*(program f u).length+(139*M+e)=162*M+e := by omega
  have b : 260*M=237*M+23*(program f u).length := by omega
  have spec := execute (n:=237*M+(162*M+e)) (t:=139*M+e)
       (v:=v) (x:=run (237*M) x) (program f u) .waiting (by omega)
       (by rw [a]; exact eh)
  rw [b,odds_add,run_add,l,spec.1,le] at *
  exact ⟨rfl,by omega,spec.2⟩

end FamilyDrop
end
