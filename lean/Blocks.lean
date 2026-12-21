module

public import Pairing

@[expose] public section
/-! A whole interval can share one first arrival. We only need existence,
    so we merge its members one at a time. -/
namespace FamilyDrop

def Together (x n t : Nat) : Prop :=
  ∀ i, i≤n → run t (x+i)=run t x ∧ odds t (x+i)=odds t x

theorem Together.raise {x n t : Nat} (h : Together x n t) (v : Nat) :
    Together (x+2^t*v) n t := by
  intro i le
  obtain ⟨r,o⟩:=h i le
  rw [Nat.add_right_comm x, (shift _ (x+i) v).1,(shift _ (x+i) v).2,
    (shift _ x v).1,(shift _ x v).2,r,o]
  exact ⟨rfl,rfl⟩

theorem merge (n : Nat) : ∃ x t, Together x n t := by
  induction n with
  | zero => exact ⟨0,0,fun i hi => by simp [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨x,t,h⟩:=ih
    let z:=x+(n+1)
    obtain ⟨v,j,r,o⟩:=pair (run t z) (odds t z) (run t x) (odds t x)
    refine ⟨x+2^t*v,t+j,?_⟩
    intro i hi
    rw [run_add,run_add,odds_add,odds_add]
    by_cases l : i≤n
    · obtain ⟨a,b⟩:= h.raise v i l
      rw [a,b]
      exact ⟨rfl,rfl⟩
    · rw [show i=n+1 by omega,Nat.add_right_comm x,(shift t _ v).1,
        (shift t _ v).2,(shift t _ v).1,(shift t _ v).2]
      exact ⟨r,o⟩

private theorem no_odds {t z : Nat} (h : odds t z=0) :
    z=2^t*run t z := by
  induction t generalizing z with
  | zero => simp [run]
  | succ t ih =>
    rw [odds] at h
    have e : z=2*T z:=by unfold T;split <;> omega
    have g:=ih (z:=T z) (by omega)
    rw [run,Nat.pow_succ',Nat.mul_assoc,←g,←e]

theorem Together.positive_odds {x n t : Nat} (h : Together x n t) (hn : 0<n) :
    0<odds t x := by
  obtain ⟨a,b⟩:=h 1 hn
  have l:=no_odds (t:=t) (z:=x)
  have m:=no_odds (t:=t) (z:=x+1)
  rw [a,b] at m
  by_cases e : odds t x=0
  · have :=l e;have :=m e;omega
  · omega

def First (x y j : Nat) := atStep j x=y ∧ ∀ i, i<j → y<atStep i x

private theorem first_halves (y e : Nat) (p : 0<y) : First (2^e*y) y e := by
  refine ⟨terminate_at y e,?_⟩
  intro i hi
  have a:=ordinary_min i (2^e*y)
  have g:=Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<2) hi) p
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le g a)

private theorem jump_to_first {x t z y e : Nat} (p : 0<y)
    (l : 2^z*(y+1) ≤ x) (ht : t≤z) (v : atStep t x=2^e*y) :
    First x y (t+e) := by
  obtain ⟨a,b⟩:=first_halves y e p
  refine ⟨by rw [step_add,v,a],?_⟩
  intro i hi
  by_cases low : i<t
  · have h1:=Nat.mul_le_mul_right (y+1)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤z))
    have h2:=Nat.le_trans h1 (Nat.le_trans l (ordinary_min i x))
    exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos i)
  obtain ⟨j,rfl⟩:= Nat.exists_eq_add_of_le (by omega : t≤i)
  rw [step_add,v]
  exact b _ (by omega)

/-- Every member of a long consecutive block first enters [1,y] at y,
    at the same ordinary time. -/
theorem common_time (n L y : Nat) (hy : y%3≠0) :
    ∃ x h, L≤x ∧ ∀ j, j<n → First (x+j) y h := by
  obtain ⟨a,t,g⟩:=merge (n+1)
  let F:= 2^(2*t)*(y+1)+L
  let z:=a+2^t*F
  have p:Together z (n+1) t:=g.raise F
  obtain ⟨w,e,r⟩:=inflate (run t z) y (odds t z)
    (unit_from_odd _ _ (p.positive_odds (by omega))) hy
  let x:=z+2^t*w
  have l : F≤x:=Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    (Nat.le_trans (Nat.le_add_left _ a) (Nat.le_add_right _ _))
  have s : run t x=2^e*y:= (shift t z w).1.trans r
  refine ⟨x,t+odds t x+e,Nat.le_trans (Nat.le_add_left _ _) l,?_⟩
  intro j hj
  have ⟨u,v⟩:=(p.raise w) j (by omega : j≤n+1)
  have up : 2^(2*t)*(y+1) ≤ x+j :=
    Nat.le_trans (Nat.le_add_right _ L) (Nat.le_trans l (Nat.le_add_right _ _))
  apply jump_to_first (by omega) up (by have :=count_le t x;omega)
  change _=odds t x at v
  rw [←v,clock]
  exact u.trans s

/-- Choose the residue of the left endpoint independently of the target. -/
theorem aligned_time (n L y P a : Nat) (hp : 0<P) (hy : y%3≠0) :
    ∃ x h, L≤x ∧ x%P=a%P ∧ ∀ j, j<n → First (x+j) y h := by
  obtain ⟨z,t,l,f⟩:=common_time (P+n) L y hy
  let i:=(P+a%P-z%P)%P
  have hi : i<P:=Nat.mod_lt _ hp
  refine ⟨z+i,t,by omega,?_,?_⟩
  · unfold i
    have v:=Nat.mod_lt z hp
    rw [Nat.add_mod_mod,Nat.add_mod z,Nat.add_mod_mod,
       Nat.add_sub_of_le (show z%P≤P+a%P by omega),
       Nat.add_mod_left,Nat.mod_mod]
  · intro j hj
    rw [Nat.add_assoc]
    exact f (i+j) (by omega)

#print axioms aligned_time

/-- A start with a late descent inside a whole aligned block
    reaching the selected destination together. -/
def BlockLate (k b y : Nat) : Prop :=
  ∀ t L, ∃ x j, L≤x ∧ x%2^k=0 ∧
    (∀ i, i<2^k → First (x+i) y j) ∧ Above (x+b%2^k) t

theorem clear_above {k x : Nat} (hc : Clear k x) (p : 0<x) : Above x k := by
  intro i hi hw
  refine above_clock (t:=k) ?_ _ hi (by omega)
  intro j hj jl
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hc _ hj jl) p) (scale _ _).1

theorem aligned_late {k b y : Nat} (hy : y%3≠0) : BlockLate k b y ↔ Clear k b := by
  constructor
  · intro h
    obtain ⟨x,j,lo,c,_,a⟩:=h (2*k) (2^(2*k))
    have p : (x+b%2^k)%2^k=b%2^k:=by
      rw [Nat.add_mod_mod,← Nat.mod_add_mod,c,Nat.zero_add]
    exact Classical.byContradiction (fun bad =>
      incompatible (Nat.le_refl _) a (blocked bad p (Nat.le_trans lo (Nat.le_add_right _ _))))
  intro hc t L
  let q:=k+t
  obtain ⟨z,l,c,d,_⟩:=extend hc (2*q) (2^(2*q))
  have cz : Clear q z:=Classical.byContradiction (fun bad =>
    incompatible (Nat.le_refl _) d (blocked bad rfl l))
  let P:=2^k
  let a:=P*(z/P)
  have za : a+b%P=z := by
    change z%P=b%P at c
    rw [←c,Nat.add_comm,Nat.mod_add_div]
  obtain ⟨x,j,h,v,w⟩:=aligned_time P (L+1) y (2^q) a (Nat.two_pow_pos _) hy
  have e : x%P=0 := (keep (by unfold q;omega : k≤q) v).trans (Nat.mul_mod_right _ _)
  have z1 : (x+b%P)%2^q=z%2^q:=by
    rw [Nat.add_comm,add_same v, Nat.add_comm,za]
  refine ⟨x,j,by omega,e,w,?_⟩
  intro i hi hi'
  exact clear_above ((clear_congr z1).mpr cz) (by omega) i hi (by unfold q;omega)

#print axioms aligned_late

end FamilyDrop
end
