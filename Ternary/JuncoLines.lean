import Ternary.JuncoTheorem

/-! Exact line counts and a sharp linear estimate under a universal pivot. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

theorem orthogonal (d : I.Nodup) (p : ∀ i ∈ I, x i ≠ y i) :
    overlapN I x y = 1 := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [ov_cons d,ite_eq_right (p i List.mem_cons_self),Nat.one_mul]
    exact ih (List.nodup_cons.mp d).2 (fun k hk => p k (List.mem_cons_of_mem _ hk))

theorem Normal.line_eq (s : Normal I L) (h : Valid I L) (d : I.Nodup) (hi : i ∈ I) :
    line I L i + 2 = 2^I.length := by
  obtain ⟨a,u,_⟩ := s.2.2 i hi
  obtain ⟨x,y,w,g⟩ := ((Shape.complete (.inl s)) i hi).pair h d hi u
  have cap (t) : freq (I.erase i) (part L i a) t ≤ 2 := by
    have z := size_cap h d hi t;dsimp only at z
    have e : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ v : Z, v=0 ∨ v=1 ∨ v=2) a
    rcases e with rfl|rfl|rfl <;> omega
  have ord := identity (d.erase _) _ cap
  have ne (k) (hk : k ∈ I.erase i) := g _ (List.mem_of_mem_erase hk) (erase_ne d hk)
  have a1 := orthogonal (d.erase i) ne
  have a2 := orthogonal (d.erase i) (x:=y) (y:=x) (fun k hk => (ne k hk).symm)
  rw [line_value h d hi,w] at ord
  simp only [total_cons,total_nil,ov_self (d.erase i),a1,a2,List.length_cons,List.length_nil] at ord
  have len := (bring hi).length_eq
  rw [List.length_cons] at len
  rw [len,Nat.pow_succ];omega

theorem Normal.lines (s : Normal I L) (h : Valid I L) (d : I.Nodup) :
    full I L + 2*I.length = I.length*2^I.length := by
  have u : total I (fun i => line I L i + 2) = total I (fun _ => 2^I.length) :=
    total_eq fun _ hi => s.line_eq h d hi
  rw [total_plus,total_const,total_const,Nat.mul_comm (2^I.length)] at u
  exact u

theorem shape_lines (s : Shape I L) (h : Valid I L) (d : I.Nodup) :
    (Normal I L ∧ full I L + 2*I.length = I.length*2^I.length) ∨
    (Nine I L ∧ full I L = 72) := by
  rcases s with u|u
  · exact .inl ⟨u,u.lines h d⟩
  · have p := class4 h d u.1;have := u.2.1
    exact .inr ⟨u,by unfold Good4 at p;omega⟩

theorem core_bound (s : Shape I L) (h : Valid I L) (d : I.Nodup) :
    14 * full I L + 18 * 2^I.length ≤ 9 * (2^I.length * L.length) := by
  rcases shape_lines s h d with ⟨⟨n,m,_⟩,u⟩|⟨⟨n,m,_⟩,u⟩
  · rcases (show I.length=3 ∨ I.length=4 ∨ 5≤I.length by omega) with e|e|e
    · rw [e] at u m ⊢;omega
    · rw [e] at u m ⊢;omega
    · have v := Nat.mul_le_mul_right (2^I.length) e
      rw [m,Nat.mul_comm (2^I.length),Nat.mul_assoc 2]
      omega
  · rw [n,m,u];decide

theorem star_bound (h : Valid I L) (d : I.Nodup) (hi : i ∈ I)
    (n : 2 ≤ I.length) (s : Star I L i) :
    14 * supportLines I L + 18 * 2^I.length ≤ 9 * (2^I.length * L.length) := by
  rw [supportLines_eq h d];exact core_bound (universal h d hi n s).2 h d

end Ternary.Junco
