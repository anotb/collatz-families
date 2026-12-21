module

public import Target

@[expose] public section
/-!
Equalizing two trajectories with fresh binary digits.
A point (a,p) represents all continuations a+3^p u, with p odd
departures already used. The same u is chosen on the two paths.
-/
namespace FamilyDrop

def Meet (a p b q : Nat) : Prop :=
  ∃ u j : Nat, run j (a+3^p*u) = run j (b+3^q*u) ∧
     p+odds j (a+3^p*u) = q+odds j (b+3^q*u)

theorem Meet.symm {a p b q : Nat} (h : Meet a p b q) : Meet b q a p := by
  obtain ⟨u,j,g,e⟩:=h
  exact ⟨u,j,g.symm,e.symm⟩

private theorem continue_word (a p u v t : Nat) :
    let x:=a+3^p*u
    let w:=a+3^p*(u+2^t*v)
    run t w=run t x+3^(p+odds t x)*v ∧ odds t w=odds t x := by
  intro x w
  have e : w=x+2^t*(3^p*v) := by
    unfold w x; rw [Nat.mul_add, Nat.mul_left_comm (3^p), Nat.add_assoc]
  rw [e,(shift t x _).1,(shift t x _).2,Nat.pow_add,Nat.mul_left_comm (3^(odds t x)),Nat.mul_assoc]
  exact ⟨rfl,rfl⟩

theorem back (a p b q u t : Nat)
    (h : Meet (run t (a+3^p*u)) (p+odds t (a+3^p*u))
              (run t (b+3^q*u)) (q+odds t (b+3^q*u))) :
    Meet a p b q := by
  obtain ⟨v,j,g,e⟩:=h
  have aa:=continue_word a p u v t
  have bb:=continue_word b q u v t
  refine ⟨u+2^t*v,t+j,?_,?_⟩
  · rw [run_add,run_add,aa.1,bb.1,g]
  · rw [odds_add,odds_add,aa.1,bb.1,aa.2,bb.2,←Nat.add_assoc,←Nat.add_assoc q,e]

theorem next_bit (a p b q u : Nat)
    (h : Meet (T (a+3^p*u)) (p+(a+3^p*u)%2)
              (T (b+3^q*u)) (q+(b+3^q*u)%2)) : Meet a p b q := by
  apply back a p b q u 1
  simpa [run, odds]

private theorem low_choice (a p r j : Nat) :
    ∃ u, (a+3^p*u)%2^j=r%2^j := by
  have ho : 3^p%2=1:=by rw [Nat.pow_mod];simp
  exact ⟨_,(ruler_lift_binary ho j a r).2⟩

def diff (a b : Nat) := (a-b)+(b-a)

private theorem on_two {x z : Nat} (p : x%4=z) (q : z=1 ∨ z=2) :
    odds 2 x=1 ∧ 4*run 2 x=3*x+z := by
  have h : x=z+2^2*(x/4):=by omega
  rw [h,(shift 2 z _).1,(shift 2 z _).2]
  rcases q with rfl|rfl
  · rw [show odds 2 1=1 by decide,show run 2 1=1 by decide,Nat.pow_one];omega
  · rw [show odds 2 2=1 by decide,show run 2 2=2 by decide,Nat.pow_one];omega

private theorem neighbours (a p : Nat) : Meet a p (a+1) p := by
  obtain ⟨u,h⟩:=low_choice a p 4 3
  let t:=(a+3^p*u)/8
  have ha : a+3^p*u=4+2^3*t := by unfold t;omega
  have hb : a+1+3^p*u=5+2^3*t := by omega
  refine ⟨u,3,?_,?_⟩
  · rw [ha,hb,(shift 3 4 t).1,(shift 3 5 t).1, show run 3 4=run 3 5 by decide,
      show odds 3 4=odds 3 5 by decide]
  · rw [ha,hb,(shift 3 4 t).2,(shift 3 5 t).2,show odds 3 4=odds 3 5 by decide]

private theorem tie_shrink (a b p : Nat) (lt : a+1<b)
    (ih : ∀ x y r, diff x y < diff a b → Meet x r y r) : Meet a p b p := by
  by_cases h : (b-a)%2=0
  · obtain ⟨u,r⟩:=low_choice a p 0 1
    have h1 : (a+3^p*u)%2=0 := r
    have h2 : (b+3^p*u)%2=0 := by omega
    apply next_bit a p b p u
    rw [h1,h2]
    apply ih
    unfold T diff
    rw [ite_eq_left h1,ite_eq_left h2]
    omega
  let z:=if (b-a)%4=1 then 1 else 2
  obtain ⟨u,r⟩:=low_choice a p z 2
  have hz : z=1 ∨ z=2 := by unfold z;split <;> omega
  have h1 : (a+3^p*u)%4=z := r.trans (Nat.mod_eq_of_lt (by omega))
  have h2 : (b+3^p*u)%4=3-z := by
    by_cases k:(b-a)%4=1
    · have zz:z=1:=by simp [z,k]
      omega
    · have zz:z=2:=by simp [z,k]
      omega
  have g:=on_two h1 hz
  have f:=on_two h2 (by omega)
  apply back a p b p u 2
  rw [g.1,f.1]
  apply ih
  unfold diff
  omega

theorem tie (a b p : Nat) : Meet a p b p := by
  suffices h : ∀ n x y r, diff x y ≤ n → Meet x r y r from h _ _ _ _ (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro x y r h
    have e : x=y:=by unfold diff at h;omega
    subst y
    exact ⟨0,0,rfl,rfl⟩
  | succ n ih =>
    have work (x y r : Nat) (l : x≤y) (h : diff x y ≤ n+1) : Meet x r y r := by
      by_cases e : y=x
      · subst y; exact ⟨0,0,rfl,rfl⟩
      by_cases d : y=x+1
      · rw [d];exact neighbours x r
      apply tie_shrink _ _ _ (by omega)
      exact fun _ _ _ hm => ih _ _ _ (by omega)
    intro x y r h
    rcases Nat.le_total x y with z|z
    · exact work x y r z h
    · exact (work y x r z (by unfold diff at *;omega)).symm

private theorem invariant (a p b j u : Nat) :
    diff (a + 3^(p+j)*u) (3^j*(b+3^p*u))=diff a (3^j*b) := by
  rw [Nat.add_comm p j, Nat.pow_add, Nat.mul_add, Nat.mul_assoc (3^j) (3^p)]
  unfold diff;omega

private theorem moving (j : Nat)
    (ih : ∀ a p b, Meet a (p+j) b p)
    (a p b : Nat) (ne : 0<diff a (3^(j+1)*b)) :
    Meet a (p+(j+1)) b p := by
  suffices h : ∀ n x y, 0<diff x (3^(j+1)*y) → diff x (3^(j+1)*y) ≤ n →
      Meet x (p+(j+1)) y p from h _ a b ne (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro x y h r;omega
  | succ n ind =>
    intro x y hn hc
    obtain ⟨u,h⟩:=low_choice x (p+(j+1)) 0 1
    let X:=x+3^(p+(j+1))*u
    let Y:=y+3^p*u
    have ha : X%2=0 :=h
    have hi : diff X (3^(j+1)*Y)=diff x (3^(j+1)*y):=invariant _ _ _ _ _
    apply next_bit x (p+(j+1)) y p u
    change Meet (T X) (_+X%2) (T Y) (_+Y%2)
    rcases Nat.mod_two_eq_zero_or_one Y with h0|h1
    · have xx : 2*T X=X := by unfold T;rw [ite_eq_left ha];omega
      have yy : 2*T Y=Y := by unfold T;rw [ite_eq_left h0];omega
      have hy : 2*(3^(j+1)*T Y)=3^(j+1)*Y:=by rw [Nat.mul_left_comm,yy]
      rw [ha,h0,Nat.add_zero,Nat.add_zero]
      apply ind <;> unfold diff at * <;> omega
    · rw [ha,h1,Nat.add_zero,show p+(j+1)=p+1+j by omega]
      exact ih _ (p+1) _

private theorem move_or_break (j : Nat) (ih : ∀ a p b, Meet a (p+j) b p)
    (a p b : Nat) : Meet a (p+(j+1)) b p := by
  by_cases h : 0<diff a (3^(j+1)*b)
  · exact moving j ih a p b h
  obtain ⟨u,l⟩:=low_choice a (p+(j+1)) 1 1
  let X:=a+3^(p+(j+1))*u
  let Y:=b+3^p*u
  have ha : X%2=1:=l
  have eq : X=3^(j+1)*Y := by
    have v : diff X (3^(j+1)*Y)=diff a (3^(j+1)*b):=invariant _ _ _ _ _
    unfold diff at *;omega
  have hb : Y%2=1:=by
    rw [eq,Nat.mul_mod, Nat.pow_mod,Nat.mod_eq_of_lt (by decide : 1 < 2)] at ha
    simpa using ha
  have xx : 2*T X=3*X+1 := by unfold T;rw [ite_eq_right (by omega)];omega
  have yy : 2*T Y=3*Y+1 := by unfold T;rw [ite_eq_right (by omega)];omega
  have hy : 2*(3^(j+1)*T Y)=3*X+3^(j+1) := by
    rw [Nat.mul_left_comm,yy,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 3,←eq]
  have gt : 1<3^(j+1) := by
    have v:=Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤j+1)
    omega
  apply next_bit a (p+(j+1)) b p u
  change Meet (T X) (_+X%2) (T Y) (_+Y%2)
  rw [ha,hb,show p+(j+1)+1=p+1+(j+1) by omega]
  exact moving j ih _ _ _ (by unfold diff;omega)

theorem pair (a p b q : Nat) : Meet a p b q := by
  have h (j x c y : Nat) : Meet x (c+j) y c := by
    induction j generalizing x c y with
    | zero => exact tie _ _ _
    | succ j ih => exact move_or_break j ih x c y
  rcases Nat.le_total p q with z|z
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le z
    exact (h _ _ _ _).symm
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le z
    exact h _ _ _ _

#print axioms pair

end FamilyDrop
end
