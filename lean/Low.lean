module

public import Path

@[expose] public section
/-! Initial odd runs. -/
namespace FamilyDrop

theorem streak {r x : Nat} (h : (x+1) % 2^r=0) :
    odds r x=r ∧ 2^r*(run r x+1)=3^r*(x+1) := by
  induction r generalizing x with
  | zero => simp [odds, run]
  | succ r ih =>
    have eq := Nat.mod_add_div (x+1) (2^(r+1))
    rw [h, Nat.zero_add, Nat.pow_succ', Nat.mul_assoc] at eq
    have odd : x%2=1 := by omega
    have cou : 2*(T x+1)=3*(x+1) := by unfold T; split <;> omega
    have div : (T x+1)%2^r=0 := by
      have e : T x + 1 = 2^r*(3*((x+1)/2^(r+1))) := by
        rw [Nat.mul_left_comm (2^r) 3, Nat.pow_succ' (n:=r)]
        omega
      rw [e, Nat.mul_mod_right]
    obtain ⟨j,k⟩ := ih div
    rw [odds, run, odd, j, Nat.pow_succ', Nat.mul_assoc, k, Nat.mul_left_comm 2,
        cou, ← Nat.mul_assoc, ← Nat.pow_succ]
    exact ⟨by omega,rfl⟩

end FamilyDrop
end
