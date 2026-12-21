module

public import Low

@[expose] public section
/-! Passing a prescribed low part through the map. -/
namespace FamilyDrop

theorem keep {n m x y : Nat} (hm : m≤n) (h : x%2^n=y%2^n) :
    x%2^m=y%2^m := by
  have d := Nat.pow_dvd_pow 2 hm
  rw [← Nat.mod_mod_of_dvd x d, ← Nat.mod_mod_of_dvd y d, h]

theorem mul_same {x y N : Nat} (h : x%N=y%N) (c : Nat) :
    (c*x)%N=(c*y)%N := by rw [Nat.mul_mod, Nat.mul_mod c y, h]

theorem add_same {x y N : Nat} (h : x%N=y%N) (c : Nat) :
    (c+x)%N=(c+y)%N := by rw [Nat.add_mod, Nat.add_mod c y, h]

theorem high_cancel {r t x y : Nat} (e : 2^r*x%2^(r+t)=2^r*y%2^(r+t)) :
    x%2^t=y%2^t := by
  rw [Nat.pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at e
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) e

theorem high_push {r t x y : Nat} (e : x%2^t=y%2^t) :
    2^r*x%2^(r+t)=2^r*y%2^(r+t) := by
  rw [Nat.pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, e]

theorem track {k t x y : Nat} (h : x%2^(k+t)=y%2^(k+t)) :
    odds k x=odds k y ∧ (run k x)%2^t=(run k y)%2^t := by
  let u := x%2^(k+t)
  have eq (a : Nat) : odds k (u+2^(k+t)*a)=odds k u ∧
      run k (u+2^(k+t)*a)%2^t=run k u%2^t := by
    rw [Nat.pow_add, Nat.mul_assoc]
    have p := shift k u (2^t*a)
    rw [p.1,p.2,Nat.mul_left_comm (3^_) (2^t),Nat.add_mul_mod_self_left]
    exact ⟨rfl,rfl⟩
  have v := eq (x / 2^(k+t))
  have w := eq (y / 2^(k+t))
  have ex : u+2^(k+t)*(x/2^(k+t))=x := Nat.mod_add_div _ _
  have ey : u+2^(k+t)*(y/2^(k+t))=y := by unfold u; rw [h,Nat.mod_add_div]
  rw [ex] at v
  rw [ey] at w
  exact ⟨v.1.trans w.1.symm,v.2.trans w.2.symm⟩

/-- An explicit inverse to three to any required binary precision. -/
def inv (n : Nat) := (2*4^n+1)/3

theorem undo {n t : Nat} (ht : t≤n) (q x : Nat) :
    3^q*((inv n)^q*x)%2^t=x%2^t := by
  have r : 4^n%3=1 := by rw [Nat.pow_mod];simp
  have v : 3*inv n=1+2*4^n := by unfold inv; omega
  have i : (3*inv n)%2^t=1%2^t := by
    apply keep (n:=n) ht
    rw [v, show 4^n=2^n*2^n by rw [← Nat.mul_pow], Nat.mul_left_comm,
        Nat.add_mul_mod_self_left]
  have w : (3*inv n)^q%2^t=1%2^t := by
    rw [Nat.pow_mod, i, ← Nat.pow_mod, Nat.one_pow]
  rw [← Nat.mul_assoc, ← Nat.mul_pow, Nat.mul_comm ((3*inv n)^q) x, mul_same w,
      Nat.mul_one]

def entry (r t v : Nat) :=
  2^(r+t)-1 + 2^r*((inv (r+t))^r*(v+1))

theorem enter {r t x v : Nat} (h : x%2^(r+t)=entry r t v%2^(r+t)) :
    odds r x=r ∧ run r x%2^t=v%2^t := by
  let y := (inv (r+t))^r*(v+1)
  have a : (x+1)%2^(r+t)=2^r*y%2^(r+t) := by
    have z:=add_same h 1
    rw [Nat.add_comm 1 x,entry, ← Nat.add_assoc, Nat.add_sub_of_le (Nat.two_pow_pos _),
        Nat.add_mod_left] at z
    exact z
  have dx : (x+1)%2^r=0 := (keep (Nat.le_add_right r t) a).trans (Nat.mul_mod_right _ _)
  obtain ⟨l,u⟩:=streak dx
  have b := mul_same a (3^r)
  rw [← u, Nat.mul_left_comm (3^r) (2^r)] at b
  have c := (high_cancel b).trans (undo (by omega : t≤r+t) r (v+1))
  refine ⟨l,?_⟩
  have e:=add_same c (2^t-1)
  rw [Nat.add_comm (run r x),Nat.add_comm v,← Nat.add_assoc,← Nat.add_assoc,
      Nat.sub_add_cancel (Nat.two_pow_pos _), Nat.add_mod_left,Nat.add_mod_left] at e
  exact e

end FamilyDrop
end
