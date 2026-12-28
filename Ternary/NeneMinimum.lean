import Ternary.NeneView

/-! A single pair trigger alone cannot realize the seven-row obstruction. -/
namespace Ternary.Nene
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow

theorem from_panel {z : Pattern 3} {B : List (Box 3)}
    (h : Rich (V++atoms B) z) (s : capacity z=4) : Rich V z := by
  obtain ⟨P,m,p,x,t⟩ := h
  rcases List.mem_append.mp m with a|a
  · exact ⟨P,a,p,x,t⟩
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp a
  have := atom_price b z
  omega

/-- The nonlinear rows alone have to meet, even with arbitrary extra masks. -/
theorem eight {B : List (Box 3)} (h : Filled (V++atoms B))
    (s : ∀ a b c, total V (fun C => surface C a b c)≤1) :
    8≤V.length+B.length := by
  apply Nat.le_of_not_gt;intro k
  have n : (V++atoms B).length≤7 := by simp [atoms];omega
  have u : (Rich V t4 ∧ Rich V t5) ∨ (Rich V t4 ∧ Rich V t6) ∨ (Rich V t5 ∧ Rich V t6) := by
    rcases two_planes h n with ⟨r,t⟩|⟨r,t⟩|⟨r,t⟩
    · exact .inl ⟨from_panel r rfl,from_panel t rfl⟩
    · exact .inr (.inl ⟨from_panel r rfl,from_panel t rfl⟩)
    exact .inr (.inr ⟨from_panel r rfl,from_panel t rfl⟩)
  have v : ∃ a b c, 2≤total V (fun C => surface C a b c) := by
    rcases u with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
    · obtain ⟨P,m,x,a,f⟩ := plane4 r
      obtain ⟨B,l,y,b,g⟩ := plane5 s
      exact ⟨a,b,crossing (by intro e;cases e) m x l y (fun C k => surface C a b k)
        (f.rows b) (g.rows a)⟩
    · obtain ⟨P,m,x,a,f⟩ := plane4 r
      obtain ⟨B,l,y,c,g⟩ := plane6 s
      obtain ⟨b,q⟩ := crossing (by intro e;cases e) m x l y (fun C k => surface C a k c)
        (f.cols c) (g.rows a)
      exact ⟨a,b,c,q⟩
    obtain ⟨P,m,x,b,f⟩ := plane5 r
    obtain ⟨B,l,y,c,g⟩ := plane6 s
    obtain ⟨a,q⟩ := crossing (by intro e;cases e) m x l y (fun C k => surface C k b c)
      (f.cols c) (g.cols b)
    exact ⟨a,b,c,q⟩
  obtain ⟨a,b,c,w⟩ := v
  have := s a b c;omega

theorem first_star {G : List (List (Box 4))} {B : List (Box 4)}
    (h : Mixed G.flatten B) (e : Solid G) (p : ∀ C∈G, Panel C)
    (q : ∀ C∈G, DoubleSide C) :
    8≤G.length+(crop none B).length := by
  have r := eight (branch h e p q)
    (fun a b c => unshared h e q (a,b,c,()))
  simpa only [List.length_map] using r

end Ternary.Nene
