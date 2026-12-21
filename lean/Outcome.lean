module

public import Compile
public import Deadline

@[expose] public section

/-!
Translations realize the truth table by one ordinary parity bit.
Satisfying starts have no early descent. Every other start
falls below itself by an earlier, uniform deadline.
-/
namespace FamilyDrop

variable {d : Nat}

def Test (M e x : Nat) (F : Prop) :=
   2^(500*M+e-1) ≤ x ∧ x < 2^(500*M+e) ∧
   x%2=1 ∧ x%3^(40*M)=3 ∧
   odds (237*M) x=237*M ∧
   (atStep (510*M+1) x%2=1 ↔ F) ∧
   (F → Above x (1000*M+2*e+e/2)) ∧
   (¬F → Drops x (649*M))

theorem odd_start {x n : Nat} (hn : 0<n) (h : odds n x=n) : x%2=1 := by
  have le (r z : Nat) : odds r z≤r := by
    induction r generalizing z with
    | zero => exact Nat.le_refl _
    | succ r ih => rw [odds]; have := ih (T z); omega
  cases n with
  | zero => omega
  | succ n =>
    rw [odds] at h
    have := le n (T x)
    omega

private theorem read {M : Nat} (x : Nat) (ho : odds (260*M) x=250*M) :
    atStep (510*M+1) x=C (run (260*M) x) := by
  rw [show 510*M+1=(260*M+odds (260*M) x)+1 by omega,step_add,clock]
  rfl

theorem conclude {M e x : Nat} (hp : 2≤M)
    (f : List (Row d)) (u : Assignment d)
    (lo : 2^(500*M+e-1)≤x) (hi : x<2^(500*M+e)) (crt : x % 3^(40*M) = 3)
    (hr : odds (237*M) x=237*M) (ho : odds (260*M) x=250*M)
    (h : run (260*M) x % 2^(139*M+e) =
          (2^(139*M+e)-6 + offset (play (program f u) .waiting)) % 2^(139*M+e)) :
    Test M e x (Satisfies f u) := by
  have h0 : 2^(399*M)≤x :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) lo
  have hx : 0<x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo
  have p : 6≤2^(139*M+e) := Nat.le_trans (by decide : 6≤2^3)
        (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨lo,hi,odd_start (by omega) hr,crt,hr,?_⟩
  rw [read x ho]
  by_cases ok : Satisfies f u
  · rw [(evaluate f u).2.1 ok,offset,Nat.add_zero] at h
    have hz : (run (260*M) x + 6)%2^(139*M+e)=0 := by
      rw [Nat.add_comm,add_same h,Nat.add_sub_of_le p,Nat.mod_self]
    have a := keep (by omega : 2≤139*M+e) (hz.trans (Nat.zero_mod _).symm)
    have b : C (run (260*M) x)%2=1 := by
      simp only [Nat.zero_mod] at a
      unfold C; split <;> omega
    exact ⟨⟨fun _ => ok, fun _ => b⟩,fun _ => late_strong hp hx hr ho hz,
      fun no => (no ok).elim⟩
  · rw [(evaluate f u).2.2 ok,offset,Nat.sub_add_cancel p,Nat.mod_self] at h
    have a:=keep (by omega : 2≤139*M+e) (h.trans (Nat.zero_mod _).symm)
    have b : C (run (260*M) x)%2=0 := by
      simp only [Nat.zero_mod] at a
      unfold C; split <;> omega
    have hz : run (260*M) x %2^(139*M)=0 :=
      (keep (by omega : 139*M≤139*M+e) (h.trans (Nat.zero_mod _).symm)).trans (Nat.zero_mod _)
    exact ⟨⟨fun no => (by omega), fun y => (ok y).elim⟩,fun y => (ok y).elim,
      fun _ => early hp h0 ho hz⟩

/-- This depends on the dimensions and padding alone. -/
def spacing (d m e : Nat) :=
  let M:=(d+1)*m
  dilation M e (coeff (237*M) (162*M+e) d m)

/-- This is the only input that changes with the formula at fixed dimensions. -/
def base (f : List (Row d)) (e : Nat) :=
  let M:=(d+1)*f.length
  shiftBase M e (seed (237*M) (162*M+e) f (2^(139*M+e)-6))

/-- Fix only the rectangle dimensions and the extra high positions.
    The dilation D is chosen *before* the formula. -/
theorem placed {m M : Nat} (e : Nat) (len : (d+1)*m=M)
    (hp : 2≤M) :
    let D:=spacing d m e
    0<D ∧ ∀ f : List (Row d), f.length=m →
      ∀ u : Assignment d,
        let A:=base f e
        let x := A+D*pattern u
        Test M e x (Satisfies f u) ∧ odds (260*M) x=250*M ∧
        (Satisfies f u → (run (260*M) x + 6)%2^(139*M+e)=0) ∧
        (¬ Satisfies f u → run (260*M) x%2^(139*M+e)=0) ∧
        x < 2^(500*M+e-1)+2^(490*M+e) := by
  have hd : d≤M := by
    cases m with
    | zero => simp at len;omega
    | succ m => rw [Nat.mul_succ] at len;omega
  let c:=coeff (237*M) (162*M+e) d m
  let D:=dilation M e c
  have ⟨hD,spec⟩:=ruler (e:=e) (by omega : 0<M) hd c
  have eq : spacing d m e=D := by unfold spacing; rw [len]
  rw [eq]
  refine ⟨hD,?_⟩
  intro f h
  let v:=2^(139*M+e)-6
  let A:=shiftBase M e (seed (237*M) (162*M+e) f v)
  have ea : base f e = A := by unfold base; rw [h,len]
  rw [ea]
  intro u
  have ⟨lo,hi,res,cr,ne⟩:=spec (seed (237*M) (162*M+e) f v) u
  have ⟨hr,ho,z⟩:=compile (e:=e) (x:=A+D*pattern u) f u (by rw [h,len] : (d+1)*f.length=M)
     v (by rw [h];exact res)
  refine ⟨conclude hp f u lo hi cr hr ho z, ho, ?_, ?_, ne⟩
  · intro good
    rw [(evaluate f u).2.1 good,offset,Nat.add_zero] at z
    rw [Nat.add_comm,add_same z]
    unfold v
    rw [Nat.add_sub_of_le (Nat.le_trans (by decide : 6≤2^3)
      (Nat.pow_le_pow_right (by decide) (by omega))),Nat.mod_self]
  · intro bad
    rw [(evaluate f u).2.2 bad,offset] at z
    unfold v at z
    rw [Nat.sub_add_cancel (Nat.le_trans (by decide : 6≤2^3)
      (Nat.pow_le_pow_right (by decide) (by omega))),Nat.mod_self] at z
    exact z

theorem truth_table {m M : Nat} (e : Nat) (len : (d+1)*m=M)
    (hp : 2≤M) :
    ∃ D : Nat, 0<D ∧ ∀ f : List (Row d), f.length=m →
      ∃ A : Nat, ∀ u : Assignment d,
        Test M e (A+D*pattern u) (Satisfies f u) := by
  have ⟨p,w⟩:=placed e len hp
  exact ⟨spacing d m e,p,fun f h => ⟨base f e,fun u => (w f h u).1⟩⟩

#print axioms truth_table
end FamilyDrop
end
