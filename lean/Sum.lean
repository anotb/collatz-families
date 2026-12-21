module

public import Universal

@[expose] public section
/-! Recovering the exact number of solutions by a single integer division
of the total height. -/

namespace FamilyDrop

/-- The per-start error allowance and the contribution of one success. -/
def allowance (M : Nat) := 3^(445*M-1) * 2^(437*M-2)
def unitHeight (M : Nat) := 2^(8*M) * allowance M

theorem normalize {M : Nat} (hp : 2≤M) :
    2^(455*M+2)*allowance M = 3^(445*M-1)*2^(892*M) ∧
    2^(455*M+2)*unitHeight M = 3^(445*M-1)*2^(900*M) := by
  have eq : 2^(455*M+2)*allowance M = 3^(445*M-1)*2^(892*M) := by
    unfold allowance
    rw [Nat.mul_left_comm,← Nat.pow_add,show 455*M+2+(437*M-2)=892*M by omega]
  exact ⟨eq,by
    unfold unitHeight
    rw [Nat.mul_left_comm,eq,Nat.mul_left_comm,← Nat.pow_add,
        show 8*M+892*M=900*M by omega]⟩

theorem large_unit {M : Nat} (hp : 2≤M) :
    2^(225*M+1) * 2^(900*M) < unitHeight M ∧
    2^(892*M) ≤ allowance M := by
  have lhs:=multiplier hp
  obtain ⟨a,b⟩:=normalize hp
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=2^(455*M+2))
    rw [b,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right lhs (Nat.two_pow_pos _)
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (455*M+2))
    rw [a]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_mul_of_pos_right _
      (Nat.two_pow_pos _)) (Nat.le_of_lt lhs))

private theorem tight {M x : Nat} (hp : 2≤M) (lo : 2^(900*M) ≤ x)
    (hi : x < 2^(900*M)+2^(890*M+1))
    (o : odds (455*M+2) x=445*M-1)
    (e : atStep (900*M+1) x = run (455*M+2) x) :
    unitHeight M ≤ atStep (900*M+1) x ∧
    atStep (900*M+1) x ≤ unitHeight M+allowance M := by
  rw [e]
  have g:=scale (455*M+2) x
  rw [o] at g
  obtain ⟨a,b⟩:=normalize hp
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (455*M+2))
    rw [b]
    exact Nat.le_trans (Nat.mul_le_mul_left _ lo) g.1
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (455*M+2))
    rw [Nat.mul_add,b,a,←Nat.mul_add]
    apply Nat.le_trans (Nat.le_of_lt g.2)
    apply Nat.mul_le_mul_left
    have w:=Nat.pow_le_pow_right (by decide : 0<2) (show 455*M+2 ≤ 890*M+1 by omega)
    have a1:=Nat.pow_le_pow_right (by decide : 0<2) (show 890*M+1+1 ≤ 892*M by omega)
    rw [Nat.pow_succ] at a1
    omega

private theorem miss {M x : Nat} (hp : 2≤M)
    (hi : x < 2^(900*M+1))
    (no : 2^(225*M+1)*atStep (900*M+1) x < x) :
    atStep (900*M+1) x ≤ allowance M := by
  have p:=Nat.lt_trans no hi
  apply Nat.le_trans _ (large_unit hp).2
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (225*M+1))
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_lt p) (Nat.pow_le_pow_right (by decide) (by omega))

variable {d : Nat}

/-- The total after t steps, over a translated pattern indexed by d bits. -/
def total (d A D t : Nat) :=
  ((assignments d).map (fun u => atStep t (A+D*pattern u))).sum

noncomputable def solutions (f : List (Row d)) : Nat := by
  classical
  exact ((assignments d).filter (fun u => decide (Satisfies f u))).length

private theorem sum_bands {α : Type} (l : List α) (p : α → Bool)
    (v : α → Nat) (Y E : Nat)
    (yes : ∀ u, p u=true → Y≤v u ∧ v u≤Y+E)
    (no : ∀ u, p u=false → v u≤E) :
    (l.filter p).length*Y ≤ (l.map v).sum ∧
    (l.map v).sum ≤ (l.filter p).length*Y+l.length*E := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a with
    | false =>
      have t:=no _ h
      simp only [List.map_cons,List.sum_cons,List.filter_cons,h,
        Bool.false_eq_true,↓reduceIte,List.length_cons,Nat.succ_mul]
      omega
    | true =>
      have t:=yes _ h
      simp only [List.map_cons,List.sum_cons,List.filter_cons,h,
        ↓reduceIte,List.length_cons,Nat.succ_mul]
      omega

theorem total_bounds (f : List (Row d)) (h : 2≤(d+1)*f.length) :
    let M:=(d+1)*f.length
    let e:=400*M+1
    let Z:=total d (base f e) (spacing d f.length e) (900*M+1)
    solutions f * unitHeight M ≤ Z ∧
    Z ≤ solutions f * unitHeight M + 2^d * allowance M := by
  classical
  intro M e Z
  let value (u : Assignment d) :=
    atStep (900*M+1) (base f e+spacing d f.length e*pattern u)
  have a:= (placed e rfl h).2 f rfl
  unfold solutions
  rw [←enum_length d]
  apply sum_bands _ (fun u=>decide (Satisfies f u)) value
  · intro u b
    have ok : Satisfies f u:=of_decide_eq_true b
    have ⟨p,o,yes,_,ne⟩:=a u
    have lo:=p.1
    rw [show 500*M+e-1=900*M by unfold e;omega] at lo ne
    rw [show 490*M+e=890*M+1 by unfold e;omega] at ne
    have at1:=large_at_length h (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo) o (yes ok)
    exact tight h lo ne at1.2.2.1 at1.2.2.2
  · intro u b
    have bad : ¬Satisfies f u:=of_decide_eq_false b
    have v:=(height_gap d _ h).2 f rfl |>.2 u
    exact miss h v.1.2 (v.2.2.2.2.2.2 bad).2

private theorem dim {a b : Nat} (h : 2≤(a+1)*b) : a≤(a+1)*b := by
  cases b with
  | zero => simp at h
  | succ b => rw [Nat.mul_succ];omega

/-- The ambient integer need only be divided by one known constant. -/
theorem count_from_total (f : List (Row d)) (h : 2≤(d+1)*f.length) :
    let M:=(d+1)*f.length
    let e:=400*M+1
    total d (base f e) (spacing d f.length e) (900*M+1) / unitHeight M =
      solutions f := by
  intro M e
  obtain ⟨lo,hi⟩:=total_bounds f h
  refine Nat.div_eq_of_lt_le lo (Nat.lt_of_le_of_lt hi ?_)
  rw [Nat.succ_mul (solutions f)]
  apply Nat.add_lt_add_left
  unfold unitHeight
  have hd:=dim h
  have p : 0<allowance M:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (large_unit h).2
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide) (by unfold M;omega)) p

theorem pos_solutions (f : List (Row d)) :
    0<solutions f ↔ ∃ u, Satisfies f u := by
  classical
  unfold solutions
  rw [List.length_filter_pos_iff]
  simp [enum_full]

private theorem upper {α : Type} (l : List α) (v : α → Nat) (U : Nat)
    (h : ∀ u, v u≤U) : (l.map v).sum≤l.length*U := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have t:=h a
    omega

private theorem below {α : Type} (l : List α) (v w : α → Nat) (L : Nat)
    (h : ∀ u, L*v u<w u) (hl : 0<l.length) :
    L*(l.map v).sum < (l.map w).sum := by
  induction l with
  | nil => simp at hl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    have t:=h a
    cases l with
    | nil => simpa
    | cons b l =>
      have p:=ih (by simp)
      omega

/-- Even coarse estimates of the total distinguish one solution from none. -/
theorem growth_gap (f : List (Row d)) (h : 2≤(d+1)*f.length) :
    let M:=(d+1)*f.length
    let e:=400*M+1
    let A:=base f e
    let D:=spacing d f.length e
    let Z:=total d A D (900*M+1)
    let I:=total d A D 0
    ((∃ u, Satisfies f u) → 2^(224*M)*I < Z) ∧
    (¬(∃ u, Satisfies f u) → 2^(225*M+1)*Z < I) := by
  intro M e A D Z I
  have g:=(height_gap d _ h).2 f rfl |>.2
  constructor
  · intro ok
    have hi : I ≤ 2^d*2^(900*M+1) := by
      rw [←enum_length d]
      apply upper
      intro u
      exact Nat.le_of_lt (g u).1.2
    have p : 1 ≤ solutions f := (pos_solutions f).mpr ok
    have low : unitHeight M ≤ Z :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ p) (total_bounds f h).1
    apply Nat.lt_of_lt_of_le _ low
    apply Nat.lt_of_le_of_lt _ (large_unit h).1
    apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    have hd:=dim h
    exact Nat.pow_le_pow_right (by decide) (by unfold M;omega)
  · intro no
    apply below
    · intro u
      exact ((g u).2.2.2.2.2.2 (fun a => no ⟨u,a⟩)).2
    · rw [enum_length];exact Nat.two_pow_pos _

#print axioms count_from_total
#print axioms growth_gap

end FamilyDrop
end
