module

public import Sum

@[expose] public section
/-!
A residue class either has an eventual uniform bound on the time of
first descent, or has arbitrarily late, finite descents. Both properties
of an infinite class have a finite test.
-/
namespace FamilyDrop

def Clear (k b : Nat) : Prop :=
  ∀ j, 0<j → j≤k → 2^j<3^(odds j b)

def Late (k b : Nat) : Prop :=
  ∀ t L : Nat, ∃ x, L≤x ∧ x%2^k=b%2^k ∧ Above x t ∧ ∃ s, Drops x s

/-- All sufficiently large members of a failing class have a short descent. -/
theorem blocked {k b x : Nat} (hc : ¬ Clear k b)
    (eq : x%2^k=b%2^k) (lo : 2^(2*k)≤x) : Drops x (2*k) := by
  have ex : ∃ j, 0<j ∧ j≤k ∧ 3^(odds j b)≤2^j := by
    apply Classical.byContradiction
    intro h
    exact hc (fun j a c => Nat.lt_of_not_ge (fun r => h ⟨j,a,c,r⟩))
  obtain ⟨j,p,a,c⟩:=ex
  have o : odds j x=odds j b:=(track (k:=j) (t:=0) (keep (by omega) eq)).1
  have strict : 3^(odds j x)<2^j := by
    rw [o]
    apply Nat.lt_of_le_of_ne c
    intro h
    have lhs : 3^(odds j b)%2=1 := by rw [Nat.pow_mod];simp
    have rhs : 2^j%2=0 := by
      obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le p
      rw [hm,Nat.pow_add,Nat.pow_one,Nat.mul_mod_right]
    rw [h,rhs] at lhs
    cases lhs
  refine ⟨j+odds j x,by have :=count_le j x;omega,?_⟩
  rw [clock]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  apply Nat.lt_of_lt_of_le (scale j x).2
  rw [Nat.mul_add]
  have q : 3^(odds j x)*2^j ≤ x := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt strict))
    rw [← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lo
  have r := Nat.mul_le_mul_right x strict
  rw [Nat.succ_mul] at r
  omega

/-- Prescribe the next output residue after k shortcuts, far up the class. -/
theorem aim (k b w r L : Nat) :
    ∃ x, L≤x ∧ x%2^k=b%2^k ∧ run k x % 2^r = w%2^r := by
  let s:=b+2^k*L
  let D:=3^(odds k s)
  have p : D%2=1 := by unfold D; rw [Nat.pow_mod];simp
  let n:=liftBits D (run k s) w r
  refine ⟨s+2^k*n,?_,?_,?_⟩
  · have := Nat.le_mul_of_pos_left L (Nat.two_pow_pos k)
    unfold s;omega
  · unfold s
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  · rw [(shift k s n).1]
    exact (ruler_lift_binary p r (run k s) w).2

private theorem finite_drop {q x : Nat} (hx : 2^q≤x)
    (h : run q x % 2^(2*q+1)=0) : ∃ s, Drops x s := by
  have e:=(halves h).2
  have z:=scale q x
  have p : run q x < 2^(2*q+1) * x := by
    have v:=Nat.le_mul_of_pos_left (run q x) (Nat.two_pow_pos q)
    have a : 3^(odds q x) ≤ 2^(2*q) := by
      rw [Nat.pow_mul]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (count_le q x))
        (Nat.pow_le_pow_left (by decide) q)
    exact Nat.lt_of_le_of_lt v <| Nat.lt_of_lt_of_le z.2 <| by
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul a (by omega)
  let j:=q+(2*q+1)
  refine ⟨j+odds j x,_,Nat.le_refl _,?_⟩
  rw [clock]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(2*q+1))
  unfold j
  rw [run_add,e]
  exact p

theorem extend {k b : Nat} (hc : Clear k b) : Late k b := by
  intro t L
  let q:=k+t
  obtain ⟨a,_,ha,r⟩:=aim k b (2^t-1) t 0
  obtain ⟨x,hx,hb,z⟩:=aim q a 0 (2*q+1) (L+2^q)
  have eq : x%2^k=b%2^k := (keep (by unfold q;omega : k≤q) hb).trans ha
  have low : 2^q≤x:=by omega
  refine ⟨x,by omega,eq,?_,finite_drop low (z.trans (Nat.zero_mod _))⟩
  have lift:= (track (k:=k) (t:=t) hb).2.trans r
  have h : (run k x+1)%2^t=0 := by
    rw [Nat.add_comm,add_same lift,Nat.add_sub_of_le (Nat.two_pow_pos t),Nat.mod_self]
  have good (j : Nat) (p : 0<j) (s : j≤k) : 2^j<3^(odds j x) := by
    rw [(track (k:=j) (t:=0) (keep (by omega) eq)).1]
    exact hc j p s
  have ok (j : Nat) (p : 0<j) (s : j≤q) : 2^j<3^(odds j x) := by
    by_cases c : j≤k
    · exact good j p c
    obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤j)
    rw [odds_add,full_prefix (by unfold q at *;omega : u≤t) (streak h).1,
      Nat.pow_add,Nat.pow_add]
    have a1 : 2^k≤3^(odds k x) := by
      by_cases g : k=0
      · simp [g,odds]
      exact Nat.le_of_lt (good k (by omega) (Nat.le_refl _))
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ a1)
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by decide) (by omega))
      (Nat.pow_pos (by decide))
  intro j hj ht
  refine above_clock (x:=x) (t:=q) ?_ j hj (by unfold q;omega)
  intro i hi hq
  apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (ok i hi hq)
    (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) low)) (scale i x).1

theorem incompatible {x t s : Nat} (hs : s≤t) (u : Above x t) (v : Drops x s) : False := by
  obtain ⟨i,hi,a⟩:=v
  cases i with
  | zero => exact Nat.lt_irrefl x a
  | succ i => exact Nat.lt_asymm a (u _ (by omega) (by omega))

theorem late_iff (k b : Nat) : Late k b ↔ Clear k b := by
  refine ⟨fun g => ?_,extend⟩
  obtain ⟨x,l,e,h,_⟩:=g (2*k) (2^(2*k))
  exact Classical.byContradiction
    (fun n => incompatible (Nat.le_refl _) h (blocked n e l))

def Unbounded (d A D k : Nat) : Prop :=
  ∀ t L : Nat, ∃ x, L≤x ∧ (∃ u : Assignment d, x%2^k=(A+D*pattern u)%2^k)
    ∧ Above x t ∧ ∃ s, Drops x s

theorem certificate (d A D k : Nat) : Unbounded d A D k ↔
    ∃ u : Assignment d, Clear k (A+D*pattern u) := by
  constructor
  · intro h
    obtain ⟨x,l,⟨u,r⟩,a,_⟩:=h (2*k) (2^(2*k))
    exact ⟨u,Classical.byContradiction
      (fun n => incompatible (Nat.le_refl _) a (blocked n r l))⟩
  · rintro ⟨u,c⟩ t L
    obtain ⟨x,l,r,a,b⟩:=extend c t L
    exact ⟨x,l,⟨u,r⟩,a,b⟩

variable {d : Nat}

/-- All high lifts of the same output used for the height theorem. -/
theorem high_lifts (f : List (Row d)) (h : 2≤(d+1)*f.length)
    (u : Assignment d) (x : Nat) :
    let M:=(d+1)*f.length
    let e:=400*M+1
    let b:=base f e+spacing d f.length e*pattern u
    x%2^(399*M)=b%2^(399*M) → 2^(399*M)≤x →
    (Satisfies f u → Above x (1000*M)) ∧ (¬Satisfies f u → Drops x (649*M)) := by
  intro M e b eq lo
  have ⟨p,o,yes,no,_⟩:=(placed e rfl h).2 f rfl u
  have a:=(track (k:=237*M) (t:=0) (keep (by omega) eq)).1.trans p.2.2.2.2.1
  have z:=track (k:=260*M) (t:=139*M) (keep (by omega) eq)
  have w:=z.1.trans o
  constructor
  · intro ok
    have g : (run (260*M) x+6)%2^(139*M)=0 := by
      rw [Nat.add_comm, add_same z.2,Nat.add_comm]
      exact (keep (by omega : 139*M≤139*M+e)
        ((yes ok).trans (Nat.zero_mod _).symm)).trans (Nat.zero_mod _)
    exact late (e:=0) h (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo) a w g
  · intro bad
    have g : run (260*M) x%2^(139*M)=0 :=
      z.2.trans <| (keep (by omega : 139*M≤139*M+e)
        ((no bad).trans (Nat.zero_mod _).symm)).trans (Nat.zero_mod _)
    exact early h lo w g

theorem class_iff (f : List (Row d)) (h : 2≤(d+1)*f.length)
    (u : Assignment d) :
    let M:=(d+1)*f.length
    let e:=400*M+1
    Clear (399*M) (base f e+spacing d f.length e*pattern u) ↔ Satisfies f u := by
  intro M e
  let b:=base f e+spacing d f.length e*pattern u
  have lo := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 399*M≤2*(399*M))
  constructor
  · intro clear
    obtain ⟨x,l,r,a,_⟩:=extend clear (649*M) (2^(399*M))
    exact Classical.byContradiction
      (fun bad => incompatible (Nat.le_refl _) a ((high_lifts f h u x r l).2 bad))
  · intro ok
    let x:=b+2^(399*M)*2^(399*M)
    have l : 2^(2*(399*M))≤x := by
      unfold x; rw [Nat.two_mul, Nat.pow_add];omega
    have r : x%2^(399*M)=b%2^(399*M):=Nat.add_mul_mod_self_left _ _ _
    have a:=(high_lifts f h u x r (Nat.le_trans lo l)).1 ok
    exact Classical.byContradiction
      (fun bad => incompatible (by unfold M;omega) a (blocked bad r l))

theorem infinite_search (f : List (Row d)) (h : 2≤(d+1)*f.length) :
    let M:=(d+1)*f.length
    let e:=400*M+1
    Unbounded d (base f e) (spacing d f.length e) (399*M) ↔ ∃ u, Satisfies f u := by
  intro M e
  rw [certificate]
  exact exists_congr (class_iff f h)

#print axioms certificate
#print axioms high_lifts
#print axioms infinite_search

end FamilyDrop
end
