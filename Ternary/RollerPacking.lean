import Ternary.RollerRemove

/-! A deficiency needs six disjoint ordinary boxes or a one-coordinate change of partners. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem component_lists {n : Nat} (h : ¬Pack (n+1) L) (t : Twice L) (k : ¬Fork L) :
    ∃ A : List (List (Box j)), (∀ B∈A, AllMeet B ∧ Twice B) ∧ groups A≤n ∧
      A.flatten.length=L.length ∧ ∀ x, tally A.flatten x=tally L x := by
  induction n generalizing L with
  | zero =>
    by_cases e : L=[]
    · subst L;exact ⟨[],by simp,Nat.le_refl _,rfl,fun _ => rfl⟩
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil L e
    exact False.elim (h ⟨[b],by simpa using hb,rfl,by simp⟩)
  | succ n ih =>
    by_cases e : L=[]
    · subst L;exact ⟨[],by simp,Nat.zero_le _,rfl,fun _ => rfl⟩
    obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil L e
    obtain ⟨B,D,a,c,d,s,f,l,p⟩ := remove h t k _ hb
    obtain ⟨A,g,w,z,r⟩ := ih s d f
    refine ⟨B::A,?_,?_,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|u
      · exact ⟨a,c⟩
      exact g _ u
    · change Greylag.live B+groups A≤n+1
      unfold Greylag.live;split <;> omega
    · rw [List.flatten_cons,List.length_append,z,l]
    intro x
    rw [List.flatten_cons,joined,r,p]

theorem positive {A : List (List (Box j))} (n : A.flatten≠[]) : 0<groups A := by
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil A.flatten n
  obtain ⟨B,m,q⟩ := List.mem_flatten.mp hb
  exact live_mem m (List.ne_nil_of_mem q)

theorem six_or_fork (h : DawnMix.Mixed L M) (n : L≠[]) (z : L.length+M.length≤2^j) :
    Pack 6 L ∨ LocalFork L := by
  by_cases w : Pack 6 L
  · exact .inl w
  by_cases k : Fork L
  · exact .inr (fork_close (mixed_even h) k)
  obtain ⟨A,t,g,m,f⟩ := component_lists (n:=5) w (mixed_even h) k
  have h' : DawnMix.Mixed A.flatten M := by intro x; rw [f]; exact h x
  obtain ⟨W,ht,v⟩ := tags_cliques t
  have hp : A.flatten≠[] := by
    intro e
    rw [e,List.length_nil] at m
    exact n (List.length_eq_zero_iff.mp m.symm)
  have := strict_five h' (fun B hb => even (t _ hb).2) ht (by omega) (positive hp)
  omega

end Ternary.Roller
