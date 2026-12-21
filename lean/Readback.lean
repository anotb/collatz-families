module

public import Tail

@[expose] public section
/-! Distinctness even after reducing to residue classes follows from
the fact that we can read any individual bit on a suitable translation. -/
namespace FamilyDrop

theorem clear_congr {x y k : Nat} (he : x%2^k=y%2^k) :
    Clear k x ↔ Clear k y := by
  have e (j : Nat) (a : j≤k) : odds j x=odds j y :=
    (track (k:=j) (t:=0) (keep (by omega) he)).1
  exact ⟨fun h j p q => (e j q) ▸ h j p q, fun h j p q => (e j q).symm ▸ h j p q⟩

variable {d : Nat}

def query (i : Fin d) : Row d := fun j => if j=i then .pos else .absent

theorem query_bit {c : Nat} (hc : 0<c) (i : Fin d) (u : Assignment d) :
    Satisfies (List.replicate c (query i)) u ↔ u i=true := by
  constructor
  · intro a
    obtain ⟨j,b⟩:=a _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt hc,rfl⟩)
    by_cases e : j=i
    · simpa [query,e,Mark.holds] using b
    · simp [query,e,Mark.holds] at b
  · intro h y p
    obtain ⟨_,rfl⟩:=List.mem_replicate.mp p
    exact ⟨i,by simp [query,Mark.holds,h]⟩

private theorem cancel_base {x y N A : Nat} (hn : 0<N) (e : (A+x)%N=(A+y)%N) :
    x%N=y%N := by
  let C:=N-A%N
  have g (v : Nat) : (C+(A+v))%N=v%N := by
    have h : (C+A)%N=0 := by
      rw [←Nat.add_mod_mod, show C+A%N=N by
        unfold C;have := Nat.mod_lt A hn;omega,Nat.mod_self]
    rw [← Nat.add_assoc, ← Nat.mod_add_mod,h,Nat.zero_add]
  exact (g x).symm.trans ((add_same e C).trans (g y))

theorem distinct_classes (c A : Nat) (h : 2≤(d+1)*c) (u v : Assignment d) :
    let M:=(d+1)*c
    let D:=spacing d c (400*M+1)
    (A+D*pattern u)%2^(399*M) = (A+D*pattern v)%2^(399*M) → u=v := by
  intro M D eq
  have e:=cancel_base (Nat.two_pow_pos _) eq
  have hc : 0<c := by
    cases c with
    | zero => simp at h
    | succ => omega
  funext i
  apply Bool.eq_iff_iff.mpr
  let f:=List.replicate c (query i)
  have l : f.length=c := List.length_replicate
  have g:= class_iff f (by rw [l];exact h) u
  have g':= class_iff f (by rw [l];exact h) v
  dsimp only at g g'
  rw [l] at g g'
  rw [←query_bit hc i u,←query_bit hc i v,←g,←g']
  exact clear_congr (add_same e _)

#print axioms distinct_classes
end FamilyDrop
end
