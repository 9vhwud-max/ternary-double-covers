import Ternary.RailOld

/-! Price a line on a point-free cell and isolate the parity of the new ranks. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

theorem hit4_le (L : List (Box d)) (F : Box d → Nat) (i j k l : Fin d) (v w u x : Z) :
    hit4 L F i j k l v w u x≤cells L F i j k v w u := by
  unfold hit4 cells face tap
  apply total_le; intro b _
  rcases hit_bit b l x with m|m <;> simp [m]

theorem Early.minimum (H : Early L) (a : Four i j k l) (v w u : Z)
    (f : cells L (planar i j k) i j k v w u=0) :
    3*(cells L (arm i j k l) i j k v w u%2) ≤ cells L (arm i j k l) i j k v w u := by
  let F := low3 i j k
  let G := arm i j k l
  have e (x) : (hit4 L F i j k l v w u x+hit4 L G i j k l v w u x)%2=0 := by
    have t := H.upper a v w u x
    rw [funext (split_four a),tap_add] at t
    exact t
  have b := hit4_sum L (no_outside a) i j k v w u
  have c := hit4_sum L (exterior i j k l) i j k v w u
  have h : cells L (low3 i j k) i j k v w u≤cells L (planar i j k) i j k v w u := by
    unfold cells face tap; apply total_le; intro b _
    unfold low3; split <;> simp
  have g := hit4_le L G i j k l v w u
  have := e 0; have := e 1; have := e 2
  have := g 0; have := g 1; have := g 2
  simp only [sum3,F,G] at *
  omega

theorem Early.sheet (H : Early L) (h : Double L) (a : Distinct i j k) :
    Sheet L (cube i j k) i j k := by
  refine ⟨fun _ => cube_first,fun _ => cube_second,fun _ => cube_third,?_⟩
  have p : planar i j k=fun b => low3 i j k b+cube i j k b := by
    funext b
    have := wide3 b a.1 a.2.1 a.2.2
    have := wide_bit b i; have := wide_bit b j; have := wide_bit b k
    unfold low3 planar cube width; grind
  intro v w u
  have e := plane_even h a v w u
  rw [p,cell_add] at e
  have := H.lower a v w u
  omega

theorem Early.quadrant (H : Early L) (h : Double L) (a : Four i j k l)
    (v w u x : Z) :
    hit4 L (fun b => if pairs b≤2 then 0 else planar4 i j k l b) i j k l v w u x%2=0 := by
  have p : planar4 i j k l=fun b => low4 i j k l b+(if pairs b≤2 then 0 else planar4 i j k l b) := by
    funext b; unfold low4; split <;> simp
  have z := fourth_even h a v w u x
  rw [p,tap_add] at z
  have := H.upper a v w u x
  omega

end Ternary.Rail
