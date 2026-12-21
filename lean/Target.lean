module

public import Readback

@[expose] public section
/-! Every allowed delay can be followed by a visit to a prescribed
positive target prime to three. -/
namespace FamilyDrop

private theorem rotation (n : Nat) : ∃ e t : Nat,
    2^e=1+3^(n+1)*t ∧ t%3=1 := by
  induction n with
  | zero => exact ⟨2,1,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨e,t,h,r⟩:=ih
    let a:=3^n
    refine ⟨e*3,t+3*(a*t*t+a*a*t*t*t),?_,?_⟩
    · rw [Nat.pow_mul,h, Nat.pow_succ 3 (n+1),Nat.pow_succ 3 n]
      unfold a
      grind
    · rw [Nat.add_mul_mod_self_left,r]

private theorem next_digit {v b r : Nat} (eq : v%r=b%r)
    (d : v/r%3=b/r%3) : v%(r*3)=b%(r*3) := by
  rw [Nat.mod_mul, Nat.mod_mul (x:=b),eq,d]

private theorem step_digit {R t v : Nat} (hr : 0<R) (ht : t%3=1) :
    ((1+R*t)*v)%R=v%R ∧
    ((1+R*t)*v)/R % 3 = (v/R+v%3)%3 := by
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_assoc, Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ hr]
  refine ⟨rfl,?_⟩
  rw [Nat.add_mod, Nat.mul_mod,ht, Nat.one_mul,Nat.mod_mod,Nat.mod_add_mod]

private theorem lift_digit {n t e v b : Nat} (he : 2^e=1+3^(n+1)*t) (ht : t%3=1)
    (vb : v%3^(n+1)=b%3^(n+1)) (hb : b%3≠0) :
    ∃ j, 2^j*v%3^(n+2)=b%3^(n+2) := by
  let R:=3^(n+1)
  have hr : 0<R:= Nat.pow_pos (by decide)
  have nonzero (x : Nat) (h : x%R=b%R) : x%3=b%3 := by
    have e := congrArg (·%3) h
    unfold R at e
    rw [Nat.pow_succ',Nat.mod_mul_right_mod,Nat.mod_mul_right_mod] at e
    exact e
  have a:=step_digit (v:=v) hr ht
  have b1:=step_digit (v:=2^e*v) hr ht
  rw [←he] at a b1
  have h1:=(a.1.trans vb)
  have h2:=b1.1.trans h1
  have l:=a.2
  have m:=b1.2
  rw [nonzero _ vb] at l
  rw [nonzero _ h1] at m
  by_cases p : v/R%3=b/R%3
  · exact ⟨0,by rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ 3 (n+1)];exact next_digit vb p⟩
  by_cases q : 2^e*v/R%3=b/R%3
  · exact ⟨e,by rw [Nat.pow_succ 3 (n+1)];exact next_digit h1 q⟩
  refine ⟨e+e,?_⟩
  rw [Nat.pow_add,Nat.mul_assoc,Nat.pow_succ 3 (n+1)]
  apply next_digit h2
  rw [m,Nat.add_mod,l,Nat.add_mod (v/R)]
  have cases3 : ∀ a x c : Fin 3, c.val≠0 → a.val≠x.val →
      (a.val+c.val%3)%3≠x.val → ((a.val+c.val%3)%3+c.val%3)%3=x.val := by decide
  apply cases3 ⟨v/R%3,Nat.mod_lt _ (by decide)⟩ ⟨b/R%3,Nat.mod_lt _ (by decide)⟩
    ⟨b%3,Nat.mod_lt _ (by decide)⟩ hb p
  rw [l,Nat.add_mod] at q
  exact q

private theorem iterate_unit (e y : Nat) (h : y%3≠0) : (2^e*y)%3≠0 := by
  induction e with
  | zero => simpa
  | succ n ih => rw [Nat.pow_succ', Nat.mul_assoc];omega

theorem power_residue (b y n : Nat) (hb : b%3≠0) (hy : y%3≠0) :
    ∃ j : Nat, 2^j*y%3^n = b%3^n := by
  cases n with
  | zero => exact ⟨0,by simp [Nat.mod_one]⟩
  | succ n =>
    induction n with
    | zero =>
      by_cases v : y%3=b%3
      · exact ⟨0,by simpa⟩
      · exact ⟨1,by rw [Nat.pow_one,Nat.pow_one];omega⟩
    | succ n ih =>
      obtain ⟨a,h⟩:=ih
      obtain ⟨e,t,he,ht⟩:=rotation n
      obtain ⟨j,g⟩:=lift_digit he ht h hb
      exact ⟨j+a,by rw [Nat.pow_add,Nat.mul_assoc];exact g⟩

theorem inflate (z y n : Nat) (hz : z%3≠0) (hy : y%3≠0) :
    ∃ w e, z+3^n*w=2^e*y := by
  obtain ⟨a,p⟩:=power_residue z (2^z*y) n hz (iterate_unit z y hy)
  rw [←Nat.mul_assoc,←Nat.pow_add] at p
  have gt : 0<y := by omega
  have l : z ≤ 2^(a+z)*y :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.le_mul_of_pos_right _ gt))
  have pz : (2^(a+z)*y-z)%3^n=0 := by
    have r:= Nat.mod_add_div z (3^n)
    have s:= Nat.mod_add_div (2^(a+z)*y) (3^n)
    rw [p] at s
    have c : 2^(a+z)*y-z=3^n*((2^(a+z)*y)/3^n-z/3^n) := by
      rw [Nat.mul_sub];omega
    rw [c,Nat.mul_mod_right]
  obtain ⟨w,r⟩:=Nat.dvd_of_mod_eq_zero pz
  exact ⟨w,a+z,by omega⟩

theorem terminate_at (y e : Nat) : atStep e (2^e*y)=y := by
  induction e with
  | zero => simp [atStep]
  | succ n ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,atStep,show C (2*(2^n*y))=2^n*y by
      unfold C;rw [Nat.mul_mod_right];simp]
    exact ih

theorem unit_from_odd (j x : Nat) (o : 0<odds j x) : run j x % 3 ≠ 0 := by
  induction j generalizing x with
  | zero => simp [odds] at o
  | succ n ih =>
    rw [odds_add,odds, odds,Nat.add_zero] at o
    rw [run_add]
    change T (run n x)%3 ≠ 0
    unfold T
    split
    · have h:=ih x (by omega);omega
    · omega

/-- Once the prefix contains an odd step, every compatible dyadic and
ternary class can be continued to any fixed target prime to three. -/
theorem continue_to {q b y : Nat} (o : 0<odds q b) (hy : y%3≠0) (g a L : Nat) :
    ∃ x, L≤x ∧ x%2^q=b%2^q ∧ x%3^g=a%3^g ∧ ∃ s, atStep s x=y := by
  have odd : (3^g)%2=1 := by rw [Nat.pow_mod];simp
  let v:=a+3^g*L
  let j:=liftBits (3^g) v b q
  let z:=v+3^g*j
  have hz : z%2^q=b%2^q:=(ruler_lift_binary odd q v b).2
  have ha : z%3^g=a%3^g:=by
    unfold z v;rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  have l : L≤z:=by
    have e:=Nat.le_mul_of_pos_left L (Nat.pow_pos (a:=3) (n:=g) (by decide))
    unfold z v;omega
  have zodd : 0<odds q z:=by
    rw [(track (k:=q) (t:=0) hz).1];exact o
  obtain ⟨w,e,p⟩:=inflate (run q z) y (odds q z+g) (unit_from_odd q z zodd) hy
  let x:=z+2^q*(3^g*w)
  refine ⟨x,Nat.le_trans l (Nat.le_add_right _ _),?_,?_,q+odds q x+e,?_⟩
  · unfold x; rw [Nat.add_mul_mod_self_left,hz]
  · unfold x; rw [Nat.mul_left_comm (2^q),Nat.add_mul_mod_self_left,ha]
  · rw [step_add,clock]
    unfold x
    rw [(shift q z _).1,← Nat.mul_assoc (3^(odds q z)),←Nat.pow_add,p,terminate_at]

/-- Every delay can be followed by a visit to the given y while also
    keeping a prescribed ternary residue. -/
def Routed (k b y g a : Nat) : Prop :=
  ∀ t L, ∃ x, L≤x ∧ y<x ∧ x%2^k=b%2^k ∧ x%3^g=a%3^g ∧
     Above x t ∧ ∃ s, atStep s x=y

theorem route {k b y : Nat} (hc : Clear k b) (hy : y%3≠0) (i r : Nat) :
    Routed k b y i r := by
  intro t L
  let q:=k+t+1
  obtain ⟨a,la,he,p,_⟩:=extend hc (2*q) (2^(2*q))
  have g : Clear q a := Classical.byContradiction (fun bad =>
    incompatible (Nat.le_refl _) p (blocked (b:=a) bad rfl la))
  have h1 :=g q (by unfold q;omega) (Nat.le_refl _)
  have o : 0<odds q a:=by
    apply Classical.byContradiction
    intro h0
    rw [show odds q a=0 by omega,Nat.pow_zero] at h1
    have := Nat.two_pow_pos q
    omega
  obtain ⟨x,l,h2,h3,hit⟩:= continue_to o hy i r (L+y+1)
  have clear:=(clear_congr h2).2 g
  refine ⟨x,by omega,by omega,(keep (by unfold q;omega : k≤q) h2).trans he,h3,?_,hit⟩
  intro j hj hle
  refine above_clock (t:=q) ?_ _ hj (by unfold q;omega)
  intro u hu ht
  apply Nat.lt_of_mul_lt_mul_left (a:=2^u)
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (clear _ hu ht) (by omega))
    (scale u x).1

theorem route_iff (k b y g a : Nat) (hy : y%3≠0) :
    Routed k b y g a ↔ Clear k b := by
  refine ⟨fun r => (late_iff k b).mp ?_,fun c => route c hy g a⟩
  intro t L
  obtain ⟨x,l,h,e,_,p,j,v⟩:= r t L
  exact ⟨x,l,e,p,j,j,Nat.le_refl _,v ▸ h⟩

theorem every_target {d : Nat} (f : List (Row d)) (h : 2≤(d+1)*f.length)
    (u : Assignment d) :
    let M:=(d+1)*f.length
    let e:=400*M+1
    let b:=base f e+spacing d f.length e*pattern u
    (∀ y, y%3≠0 → ∀ g a, Routed (399*M) b y g a) ↔ Satisfies f u := by
  intro M e b
  have z:=class_iff f h u
  dsimp only at z
  rw [←z]
  exact ⟨fun r => (route_iff _ _ 1 0 0 (by decide)).mp (r 1 (by decide) 0 0),
    fun c y hy => route c hy⟩

#print axioms route_iff
#print axioms every_target

end FamilyDrop
end
