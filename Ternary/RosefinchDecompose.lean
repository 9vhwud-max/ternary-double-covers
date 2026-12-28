import Ternary.RosefinchIsland

/-! An even partition into actual connected components. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem islands (t : Twice L) :
    ∃ A : List (List (Box j)), L.Perm A.flatten ∧ Solid A ∧ ∀ C∈A, Island L C := by
  suffices q : ∀ n, ∀ D : List (Box j), D.length=n → Twice D →
      ∃ A : List (List (Box j)), D.Perm A.flatten ∧ Solid A ∧ ∀ C∈A, Island D C from q _ _ rfl t
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B e w
    by_cases z : B=[]
    · subst B
      exact ⟨[],.refl _,by simp [Solid],by simp⟩
    by_cases h : Whole B
    · refine ⟨[B],by simp,?_,?_⟩
      · intro C hc
        rw [List.mem_singleton.mp hc]
        exact even w
      intro C hc
      rw [List.mem_singleton.mp hc]
      exact ⟨z,h,[],by simp,by simp [Apart]⟩
    obtain ⟨U,V,g,x,y,a⟩ : ∃ U V, B.Perm (U++V) ∧ U≠[] ∧ V≠[] ∧ Apart U V := by
      apply Classical.byContradiction
      intro k;exact h (fun U V p u v b => k ⟨U,V,p,u,v,b⟩)
    obtain ⟨p,r⟩ := Roller.untie w a (fun u => by rw [perm_hit g,joined])
    have s := g.length_eq
    rw [List.length_append] at s
    have := List.length_pos_iff.mpr x
    have := List.length_pos_iff.mpr y
    obtain ⟨C,u,l,m⟩ := ih U.length (by omega) U rfl p
    obtain ⟨D,v,o,f⟩ := ih V.length (by omega) V rfl r
    refine ⟨C++D,by rw [List.flatten_append];exact g.trans (u.append v),?_,?_⟩
    · intro X hx;exact (List.mem_append.mp hx).elim (l X) (o X)
    have b : Apart V U := fun c hc t ht ⟨i,ci,ti⟩ => a _ ht _ hc ⟨i,ti,ci⟩
    intro X hx;exact (List.mem_append.mp hx).elim (uni_left g a m _)
      (uni_left (g.trans List.perm_append_comm) b f _)

end Ternary.Rosefinch
