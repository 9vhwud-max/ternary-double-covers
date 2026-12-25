import Ternary.MerlinLoss

/-! Enumerate shared triples in the order 124, 023, 123, 034, 012, 013, 014, 024, 234, 134. -/
namespace Ternary.Merlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

def cL : Ten := ⟨0,0,4,0,5,0,2,0,0,0⟩
def cR : Ten := ⟨0,0,5,0,4,0,2,0,0,0⟩
def eL : Ten := ⟨1,2,5,0,0,0,0,0,0,3⟩
def eR : Ten := ⟨2,1,5,0,0,0,0,0,0,3⟩
def eMid : Ten := ⟨2,2,4,0,0,0,0,0,0,3⟩
def eLow : Ten := ⟨2,2,5,0,0,0,0,0,0,2⟩

def survives (p q : Ten) :=
  (identical p spoke && (identical q cL || identical q cR)) ||
  (identical p bridge &&
    (identical q eL || identical q eR || identical q eMid || identical q eLow))

def visit (w : Nat → Nat) (n r : Nat) (f : Nat → Nat → Nat → Bool) :=
  Wren.upto (fun v => decide (r < w v) || f v (n-v) (r-w v)) n

def sweep (p : Ten) :=
  visit (cost 1 p.e p.g p.i) 11 (budget p) fun h n r =>
  visit (cost 0 p.b p.c p.h) n r fun d n r =>
  visit (cost 0 p.e p.f p.h) n r fun g n r =>
  visit (cost 1 p.c p.d p.j) n r fun f n r =>
  visit (cost 0 p.a p.b p.e) n r fun a n r =>
  visit (cost 0 p.a p.c p.f) n r fun b n r =>
  visit (cost 1 p.a p.d p.g) n r fun c n r =>
  visit (cost 1 p.b p.d p.i) n r fun e n r =>
  visit (cost 1 p.h p.i p.j) n r fun j n r =>
  let q : Ten := ⟨a,b,c,d,e,f,g,h,n,j⟩
  decide (r < cost 1 p.f p.g p.j n) || !rows p q || survives p q

theorem next_step {w : Nat → Nat} {n r x y b : Nat} {f : Nat → Nat → Nat → Bool}
    (h : visit w n r f=true) (u : x+y=n) (l : w x+b≤r) :
    y=n-x ∧ b≤r-w x ∧ f x (n-x) (r-w x)=true := by
  have t := Wren.upto_use (v:=x) h (by omega)
  rw [decide_eq_false (show ¬ (r<w x) by omega),Bool.false_or] at t
  exact ⟨by omega,by omega,t⟩

theorem sweep_use (p q : Ten) (ok : sweep p=true) (n : Spruce.mass q=11)
    (left : Spruce.mass (losses p q)≤budget p) (r : rows p q=true) :
    survives p q=true := by
  have a0 : q.h+(q.d+(q.g+(q.f+(q.a+(q.b+(q.c+(q.e+(q.j+(q.i)))))))))=11 := by
    unfold Spruce.mass at n; omega
  have b0 : cost 1 p.e p.g p.i q.h+(
    cost 0 p.b p.c p.h q.d+(
    cost 0 p.e p.f p.h q.g+(
    cost 1 p.c p.d p.j q.f+(
    cost 0 p.a p.b p.e q.a+(
    cost 0 p.a p.c p.f q.b+(
    cost 1 p.a p.d p.g q.c+(
    cost 1 p.b p.d p.i q.e+(
    cost 1 p.h p.i p.j q.j+(
    cost 1 p.f p.g p.j q.i))))))))) ≤ budget p := by
    simp only [Spruce.mass,losses] at left; omega
  unfold sweep at ok
  obtain ⟨a1,b1,u1⟩ := next_step ok a0 b0
  obtain ⟨a2,b2,u2⟩ := next_step u1 a1 b1
  obtain ⟨a3,b3,u3⟩ := next_step u2 a2 b2
  obtain ⟨a4,b4,u4⟩ := next_step u3 a3 b3
  obtain ⟨a5,b5,u5⟩ := next_step u4 a4 b4
  obtain ⟨a6,b6,u6⟩ := next_step u5 a5 b5
  obtain ⟨a7,b7,u7⟩ := next_step u6 a6 b6
  obtain ⟨a8,b8,u8⟩ := next_step u7 a7 b7
  obtain ⟨a9,b9,u9⟩ := next_step u8 a8 b8
  simp only [← a9] at u9
  have m := decide_eq_false (Nat.not_lt_of_le b9)
  simpa only [m,r,Bool.not_true,Bool.false_or] using u9

end Ternary.Merlin
