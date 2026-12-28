import Ternary.TrogonWord

/-! A price of at least six on a single star without a word-family hypothesis. -/
namespace Ternary.Trogon
open Lower Chart
set_option maxHeartbeats 2850000
set_option maxRecDepth 4096

open Poliolimnas Baldibis Greylag
open Rosella
variable {p : Quad → Nat}

theorem axis_sum (h : Rules p) (f : Cut → Nat) (X : Quad) (i : Fin 4)
    (v : Valid X) (s : Starred X) (r : Free X i)
    (e : ∀ a, f a=p ((i,a)::X)) : Greylag.four f=2*p X := by
  rw [funext e]
  exact h.two v s r

theorem measured (h : Rules p) (i j k l : Fin 4) (v : [i,j,k,l].Nodup)
    (q : Face) (t : ∀ a b c, q a b c=p [(i,a),(j,b),(k,c),(l,none)]) :
    OddFree q ∧ cost q = 8*p [(l,none)] := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at v
  have x (b c : Cut) : Greylag.four (fun a => q a b c)=2*p [(j,b),(k,c),(l,none)] := by
    exact axis_sum h _ _ i (by simp [Valid];grind) ⟨l,by simp⟩
      (by simp [Free];grind) fun a => t a b c
  have y (a c : Cut) : Greylag.four (fun b => q a b c)=2*p [(i,a),(k,c),(l,none)] := by
    exact axis_sum h _ _ j (by simp [Valid];grind) ⟨l,by simp⟩
      (by simp [Free];grind) fun b => (t a b c).trans (h.same (.swap _ _ _))
  have z (a b : Cut) : Greylag.four (q a b)=2*p [(i,a),(j,b),(l,none)] := by
    exact axis_sum h _ _ k (by simp [Valid];grind) ⟨l,by simp⟩
      (by simp [Free];grind) fun c => (t a b c).trans (h.same (back _ _ _ _))
  have yz (a : Cut) :
      Greylag.four (fun b => p [(i,a),(j,b),(l,none)])=2*p [(i,a),(l,none)] := by
    exact axis_sum h _ _ j (by simp [Valid];grind) ⟨l,by simp⟩
      (by simp [Free];grind) fun _ => h.same (.swap _ _ _)
  have xyz : Greylag.four (fun a => p [(i,a),(l,none)])=2*p [(l,none)] :=
    h.two (by simp [Valid]) ⟨l,by simp⟩ (by simp [Free];grind)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro b c;rw [x];omega
  · intro a c;rw [y];omega
  · intro a b;rw [z];omega
  simp only [cost,z,four_mul,yz,xyz];omega

theorem sixth (h : Rules p) : ∃ i, 6≤p [(i,none)] := by
  have a := measured h 1 2 3 0 (by decide) (sideA (fill p))
    (fun _ _ _ => h.same (fourth _ _ _ _))
  have b := measured h 0 2 3 1 (by decide) (sideB (fill p))
    (fun _ _ _ => h.same (.cons _ (back _ _ _ _).symm))
  have c := measured h 0 1 3 2 (by decide) (sideC (fill p))
    (fun _ _ _ => h.same (.cons _ (.cons _ (.swap _ _ _))))
  have d := measured h 0 1 2 3 (by decide) (sideD (fill p)) (fun _ _ _ => rfl)
  rcases exceeds (raise_all h) a.1 b.1 c.1 d.1 with w|w|w|w
  · exact ⟨0,by rw [a.2] at w;omega⟩
  · exact ⟨1,by rw [b.2] at w;omega⟩
  · exact ⟨2,by rw [c.2] at w;omega⟩
  exact ⟨3,by rw [d.2] at w;omega⟩

end Ternary.Trogon
