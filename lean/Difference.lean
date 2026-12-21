module

public import Together

@[expose] public section
/-! A dyadic difference of two sums recovers the number of assignments
exactly, even inside a common block of first arrivals. -/
namespace FamilyDrop

theorem step_difference {x t s : Nat} (h : odds t x=s) (v : Nat) :
    atStep (t+s) (x+2^(t+s)*v) = atStep (t+s) x+6^s*v := by
  have a:=shift t x (2^s*v)
  rw [h] at a
  rw [Nat.pow_add, Nat.mul_assoc]
  conv => lhs; arg 1; rw [←a.2]
  conv => rhs; lhs; arg 1; rw [←h]
  rw [clock, clock, a.1,← Nat.mul_assoc,←Nat.mul_pow]

private theorem at_clock {M x : Nat} (h : 2≤M) (p : 0<x)
    (o : odds (260*M) x=250*M)
    (yes : (run (260*M) x+6)%2^(139*M+(400*M+1))=0) :
    ∀ v, atStep (900*M+1) (x+2^(900*M+1)*v) =
      atStep (900*M+1) x+6^(445*M-1)*v := by
  have a:= (large_at_length h p o yes).2.2.1
  have g:=step_difference a
  rw [show 455*M+2+(445*M-1)=900*M+1 by omega] at g
  exact g

private theorem below_clock {M x : Nat}
    (o : odds (260*M) x=250*M)
    (no : run (260*M) x%2^(139*M+(400*M+1))=0) :
    ∀ v, atStep (900*M+1) (x+2^(900*M+1)*v) =
      atStep (900*M+1) x+6^(250*M)*v := by
  have h0 : run (260*M) x % 2^(390*M+1)=0 :=
    (keep (by omega : 390*M+1≤139*M+(400*M+1))
      (no.trans (Nat.zero_mod _).symm)).trans (Nat.zero_mod _)
  have a : odds (260*M+(390*M+1)) x=250*M := by
    rw [odds_add,o,(halves h0).1,Nat.add_zero]
  have g:=step_difference a
  rw [show 260*M+(390*M+1)+250*M=900*M+1 by omega] at g
  exact g

variable {d : Nat}

def increment (M : Nat) := 6^(445*M-1)-6^(250*M)

theorem increment_pos {M : Nat} (h : 2≤M) : 0<increment M :=
  Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem spread (f : List (Row d)) (h : 2≤(d+1)*f.length)
    (u : Assignment d) (v : Nat) :
    let M:=(d+1)*f.length
    let e:=400*M+1
    let m:=900*M+1
    let x:=base f e+spacing d f.length e*pattern u
    let t:=atStep m (x+2^m*v)
    let z:=atStep m (x+2^m*(v+1))
    (Satisfies f u → z=t+6^(445*M-1)) ∧
    (¬Satisfies f u → z=t+6^(250*M)) := by
  intro M e m x t z
  obtain ⟨p,o,yes,no,_⟩:=(placed e rfl h).2 f rfl u
  constructor
  · intro b
    have l:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) p.1
    have r:=at_clock h l o (yes b)
    unfold t z m
    rw [r,r,Nat.mul_succ,Nat.add_assoc]
  · intro b
    have r:=below_clock o (no b)
    unfold t z m
    rw [r,r,Nat.mul_succ,Nat.add_assoc]

private theorem total_shift {α : Type} {l : List α} {p : α → Bool}
    (z t : α → Nat) (a b : Nat) (h : a≤b)
    (yes : ∀ u, p u=true → z u=t u+b) (no : ∀ u, p u=false → z u=t u+a) :
    (l.map z).sum=(l.map t).sum+l.length*a+(l.filter p).length*(b-a) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    cases e : p u with
    | false =>
      have v:=no u e
      simp only [List.map_cons,List.sum_cons,List.filter_cons,e,
        Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.succ_mul]
      omega
    | true =>
      have v:=yes u e
      simp only [List.map_cons,List.sum_cons,List.filter_cons,e,
        ↓reduceIte,List.length_cons,Nat.succ_mul]
      omega

theorem exact_difference (f : List (Row d)) (h : 2≤(d+1)*f.length) (v : Nat) :
    let M:=(d+1)*f.length
    let m:=900*M+1
    let e:=400*M+1
    let D:=spacing d f.length e
    let A:=base f e+2^m*v
    total d (A+2^m) D m =
      total d A D m + 2^d*6^(250*M) + solutions f * increment M := by
  classical
  intro M m e D A
  have l:6^(250*M) ≤ 6^(445*M-1):=
    Nat.pow_le_pow_right (by decide) (by unfold M;omega)
  unfold solutions total increment
  rw [←enum_length d]
  apply total_shift (p:=fun u=>decide (Satisfies f u)) _ _ _ _ l
  · intro u b
    have e1:=(spread f h u v).1 (of_decide_eq_true b)
    change atStep m (base f e+D*pattern u+2^m*(v+1))=atStep m (base f e+D*pattern u+2^m*v)+_ at e1
    rw [Nat.mul_succ, ←Nat.add_assoc (base f e+D*pattern u),Nat.add_right_comm (base f e) (D*pattern u),
        Nat.add_right_comm (base f e+2^m*v)] at e1
    exact e1
  · intro u b
    have e1:=(spread f h u v).2 (of_decide_eq_false b)
    change atStep m (base f e+D*pattern u+2^m*(v+1))=atStep m (base f e+D*pattern u+2^m*v)+_ at e1
    rw [Nat.mul_succ,←Nat.add_assoc (base f e+D*pattern u),Nat.add_right_comm (base f e) (D*pattern u),
        Nat.add_right_comm (base f e+2^m*v)] at e1
    exact e1

#print axioms exact_difference

/-- One choice of block, common arrival and spacing, before any formula is
given. Both copies and all the integers between them have that same arrival. -/
theorem one_block (d c y L : Nat) (h : 2≤(d+1)*c) (hy : y%3≠0) :
    let M:=(d+1)*c
    let m:=900*M+1
    let e:=400*M+1
    let D:=spacing d c e
    0<D ∧ 0<increment M ∧ ∃ W J, L≤W ∧ W%2^m=0 ∧
      (∀ r, r<2^(m+1) → First (W+r) y J) ∧
      ∀ f : List (Row d), f.length=c →
        let A:=base f e+W
        (∀ u : Assignment d,
          let b := base f e+D*pattern u
          Width b m ∧ EarlyAnswers (W+b) M (Satisfies f u)) ∧
        total d (A+2^m) D m =
          total d A D m + 2^d*6^(250*M) + solutions f * increment M := by
  intro M m e D
  have hh:=height_gap d c h
  obtain ⟨w,j,l,r,s⟩:=aligned_time (2^(m+1)) L y (2^m) 0 (Nat.two_pow_pos _) hy
  rw [Nat.zero_mod] at r
  refine ⟨hh.1,increment_pos h,w,j,l,r,s,?_⟩
  intro f hlen A
  constructor
  · intro u b
    have p : Width b m:=((hh.2 f hlen).2 u).1
    have eq : (w+b)%2^m=b%2^m:=by rw [← Nat.mod_add_mod,r,Nat.zero_add]
    have l: 2^(399*M) ≤ w+b:=Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (show 399*M≤m-1 by unfold m;omega))
      (Nat.le_trans p.1 (Nat.le_add_left _ _))
    have k:=copy f (by rw [hlen];exact h) u (w+b)
    dsimp only at k
    rw [hlen] at k
    exact ⟨p,k eq l⟩
  · obtain ⟨v,ev⟩:=Nat.dvd_of_mod_eq_zero r
    have z:=exact_difference f (by rw [hlen];exact h) v
    dsimp only at z
    rw [hlen] at z
    unfold A
    rw [ev]
    exact z

#print axioms one_block

end FamilyDrop
end
