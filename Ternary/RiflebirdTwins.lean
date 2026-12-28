import Ternary.FantailMates

/-! Off-letter contacts in reciprocal pairs cannot have any emitter. -/
namespace Ternary.Riflebird
open Lower Chart
set_option maxHeartbeats 2780000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Fantail
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
variable {p : Path I → Nat} {a b c u' v' : Fin 3}

theorem opposite (h : Dense B p) (q : Quad i j k l) (b : ¬Arrow B j i) :
    ¬Arrow B l k := by
  have m := (mates h q b).1
  have x := (h.fork q.ab q.ac q.bc).resolve_left m
  have y := (h.fork q.ab.symm q.bc q.ac).resolve_left b
  intro z
  exact no_three h.toBoard x y z q.ab q.ad q.bd

theorem parts (h : Dense B p) (q : Quad i j k l) (b : ¬Arrow B j i) :
    ∃ a b c, (∀ x, Stars B i x → x j=.one a) ∧
      (∀ x, Stars B k x → x l=.one b) ∧ (∀ x, Stars B l x → x k=.one c) := by
  obtain ⟨_,a,f⟩ := mates h q b
  obtain ⟨e,b,g⟩ := mates h q.cb.ba.dc.cb (opposite h q b)
  obtain ⟨_,c,w⟩ := mates h q.cb.ba.dc.cb.ba e
  exact ⟨a,b,c,f,g,w⟩

theorem cannot (f : ∀ x, Stars B i x → x j=.one a) (r : u'≠a)
    (d : k≠i) (e : k≠j) (m : (i,none)∈X) (n : (j,some u')∈X) : ¬Emits B X k := by
  intro w
  obtain ⟨x,hx,_,y⟩ := w 0
  have z := f x (on_star.mpr ⟨hx,(Rosella.star _).mp (y _ m d.symm)⟩)
  have t : shows (some u') (x j)=1 := y _ n e.symm
  rw [z] at t
  exact (by decide : ∀ i j : Fin 3, i≠j → shows (some i) (.one j)≠1) _ _ r t

theorem no_contact (q : Quad i j k l)
    (f : ∀ x, Stars B i x → x j=.one a) (g : ∀ x, Stars B k x → x l=.one b)
    (r : u'≠a) (s : v'≠b) :
    ¬Spark B [(l,some v'),(k,none),(j,some u'),(i,none)] := by
  rintro ⟨w,hw,z⟩
  simp at hw
  rcases hw with rfl|rfl
  · exact cannot f r q.ac.symm q.bc.symm (by simp) (by simp) z
  exact cannot g s q.ac q.ad (by simp) (by simp) z

end Ternary.Riflebird
