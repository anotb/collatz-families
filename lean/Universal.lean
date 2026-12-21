module

public import Height

@[expose] public section
/-! Every labeling of the same point set occurs by translation. -/
namespace FamilyDrop

def assignments : (d : Nat) → List (Assignment d)
  | 0 => [fun _ => false]
  | d+1 => (assignments d).map (fun u => Fin.cases false u) ++
           (assignments d).map (fun u => Fin.cases true u)

theorem enum_length (d : Nat) : (assignments d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [assignments,List.length_append,List.length_map,
      List.length_map,ih,Nat.pow_succ,Nat.mul_two]

theorem enum_full {d : Nat} (u : Assignment d) : u ∈ assignments d := by
  induction d with
  | zero =>
    have : u=fun _ => false := funext (fun i => Fin.elim0 i)
    simp [this,assignments]
  | succ d ih =>
    let v : Assignment d := fun i => u i.succ
    have de : Fin.cases (u 0) v = u := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [assignments,List.mem_append]
    cases c : u 0 with
    | false => exact .inl (List.mem_map.mpr ⟨v,ih v,c ▸ de⟩)
    | true => exact .inr (List.mem_map.mpr ⟨v,ih v,c ▸ de⟩)

private theorem map_left {d : Nat} (b : Bool) {a c : Assignment d}
    (h : (Fin.cases b a : Assignment (d+1))=Fin.cases b c) : a=c := by
  funext i
  exact congrFun h i.succ

theorem enum_once (d : Nat) : (assignments d).Nodup := by
  induction d with
  | zero => simp [assignments]
  | succ d ih =>
    rw [assignments,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (map_left false e)) ih
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h (map_left true e)) ih
    · intro a ha b hb eq
      obtain ⟨_,_,rfl⟩:=List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩:=List.mem_map.mp hb
      have p : false=true := congrFun eq 0
      cases p

theorem distinct_starts (d A D : Nat) (hd : 0<D) :
    ((assignments d).map (fun u => A+D*pattern u)).Nodup :=
  List.pairwise_map.mpr
    (List.Pairwise.imp (fun h e => h (distinct hd A e)) (enum_once d))

variable {d : Nat}

def forbid (g : Assignment d → Bool) (v : Assignment d) : Row d :=
  fun i => if g v then .always else if v i then .neg else .pos

theorem table (hd : 0<d) (g : Assignment d → Bool) (u : Assignment d) :
    Satisfies ((assignments d).map (forbid g)) u ↔ g u = true := by
  constructor
  · intro h
    obtain ⟨i,ok⟩ := h (forbid g u) (List.mem_map.mpr ⟨u,enum_full u,rfl⟩)
    cases h : g u with
    | true => rfl
    | false => cases z : u i <;> simp [forbid,h,z,Mark.holds] at ok
  · intro hu c hc
    obtain ⟨v,_,rfl⟩:=List.mem_map.mp hc
    by_cases hv : g v = true
    · exact ⟨⟨0,hd⟩,by simp [forbid,hv,Mark.holds]⟩
    have ex : ∃ i, u i ≠ v i := by
      apply Classical.byContradiction
      intro same
      have e : u=v := funext (fun i => Classical.byContradiction (fun b => same ⟨i,b⟩))
      exact hv (e ▸ hu)
    obtain ⟨i,b⟩ := ex
    refine ⟨i,?_⟩
    cases h : u i <;> cases k : v i <;> simp [forbid,hv,h,k,Mark.holds] at b ⊢

theorem translates (d : Nat) (hd : 0<d) :
    ∃ D : Nat, 0<D ∧ ∀ g : Assignment d → Bool,
      ∃ A : Nat, 0<A ∧ ∀ u : Assignment d,
        let x := A+D*pattern u
        Width x (900*((d+1)*2^d)+1) ∧
        (Slow x ↔ g u=true) ∧ (Output x ↔ g u=true) := by
  have two : 2≤(d+1)*2^d := by
    have h:=Nat.mul_le_mul_left (d+1) (Nat.two_pow_pos d); omega
  have ⟨hD,h⟩:=height_gap d (2^d) two
  let e0:=400*((d+1)*2^d)+1
  refine ⟨spacing d (2^d) e0,hD,?_⟩
  intro g
  let f:=(assignments d).map (forbid g)
  obtain ⟨p,e⟩:=h f (by unfold f; rw [List.length_map,enum_length])
  refine ⟨base f e0,p,?_⟩
  intro u
  have z:=e u
  simp only [f, table hd] at z
  exact ⟨z.1,z.2.2.2.1,z.2.2.2.2.1⟩

#print axioms translates
end FamilyDrop
end
