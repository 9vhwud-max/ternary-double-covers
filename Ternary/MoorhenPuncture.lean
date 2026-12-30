import Ternary.MoorhenPlane

/-! A hole off both live lines. -/
namespace Ternary.Moorhen
open Lower Chart
set_option maxHeartbeats 5870000
set_option maxRecDepth 5876

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}

theorem punctured (h : Double L) (ij : i≠j) (f : Firm L [i,j] v)
    (ai : tick L v i=1) (aj : tick L v j=1) : area (half2 L v i j)=8 := by
  obtain ⟨x,hx⟩ := letter (tick_live ai)
  obtain ⟨y,hy⟩ := letter (tick_live aj)
  have hp := two_plane h ij f
  have p (u : Ink) : half2 L v i j u y = 1 := by
    have e : 2 ≤ countAt L (square v i j u y) := by
      simpa only [square,child,←hy,put_back] using whole h (tick_live ai) u
    rw [raw h] at e
    have := hp.bit u y
    omega
  have q (u : Ink) : half2 L v i j x u = 1 := by
    have e : 2 ≤ countAt L (square v i j x u) := by
      unfold square child
      rw [put_comm _ j i _ _ (Ne.symm ij),←hx,put_back]
      exact whole h (tick_live aj) u
    rw [raw h] at e
    have := hp.bit x u
    omega
  exact hp.full_corner (x:=x) (y:=y)
    (by simp [horiz,sum3,q]) (by simp [vert,sum3,p])

theorem puncture (h : Double L) (ij : i≠j) (f : Firm L [i,j] v)
    (ai : tick L v i=1) (aj : tick L v j=1) :
    ∃ u w, some u≠axis v i ∧ some w≠axis v j ∧ countAt L (square v i j u w)=0 := by
  obtain ⟨w,u,g⟩ := (two_plane h ij f).vacant (punctured h ij f ai aj)
  have e : countAt L (square v i j u w)=0 := by rw [raw h,g,Nat.mul_zero]
  refine ⟨u,w,?_,?_,e⟩
  · intro a
    unfold square child at e
    rw [put_comm _ j i _ _ (Ne.symm ij),a,put_back] at e
    have t := whole h (tick_live aj) w
    unfold child at t; omega
  intro a
  unfold square child at e
  rw [a,put_back] at e
  have t := whole h (tick_live ai) u
  unfold child at t; omega

theorem swap_plane (ij : i≠j) (v : Window d) (a b : Ink) :
    square v i j a b = square v j i b a := by
  unfold square child
  exact put_comm _ _ _ _ _ (Ne.symm ij)

end Ternary.Moorhen
