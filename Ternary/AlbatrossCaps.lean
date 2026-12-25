import Ternary.AlbatrossQuick

/-! A triple consumes a unit from each of its two omitted coordinates. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
def cap0 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.a+p.b+p.c+p.d)-15

def cap1 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.a+p.e+p.f+p.g)-15

def cap2 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.b+p.e+p.h+p.i)-15

def cap3 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.c+p.f+p.h+p.j)-15

def cap4 (p : Ten) (t : Nat) :=
  Spruce.mass p/2+t+(p.d+p.g+p.i+p.j)-(if p.d+p.g+p.i+p.j=0 then 12 else 14)

theorem bounds {p q : Ten} {t : Nat} (m : Spruce.mass q=t) (h : allRows p q=true) :
  q.g+q.h+q.i+q.j≤cap0 p t ∧
  q.d+q.e+q.f+q.j≤cap1 p t ∧
  q.b+q.c+q.f+q.i≤cap2 p t ∧
  q.a+q.c+q.e+q.h≤cap3 p t ∧
  q.a+q.b+q.d+q.g≤cap4 p t := by
  have u := early_ok h
  have z := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).1).1).1
  simp only [quick,cash0,cash1,cash2,cash3,early,Bool.and_eq_true] at u
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := u
  unfold pay4 central at z
  replace a := of_decide_eq_true a
  replace b := of_decide_eq_true b
  replace c := of_decide_eq_true c
  replace d := of_decide_eq_true d
  replace z := of_decide_eq_true z
  simp only [price,card1,card2] at a b c d z
  clear h
  unfold Spruce.mass at m
  refine ⟨?_,?_,?_,?_,?_⟩
  · clear b c d z
    unfold cap0 Spruce.mass; omega
  · clear a c d z
    unfold cap1 Spruce.mass; omega
  · clear a b d z
    unfold cap2 Spruce.mass; omega
  · clear a b c z
    unfold cap3 Spruce.mass; omega
  · clear a b c d
    unfold cap4 Spruce.mass; split <;> omega

def limited (lim : Nat) (w : Nat → Nat) (n r : Nat)
    (f : Nat → Nat → Nat → Bool) :=
  Wren.upto (fun v => decide (r < w v) || f v (n-v) (r-w v)) (min n lim)

theorem take_step {lim : Nat} {w : Nat → Nat} {n r x y b : Nat}
    {f : Nat → Nat → Nat → Bool}
    (h : limited lim w n r f=true) (u : x+y=n) (l : w x+b≤r) (e : x≤lim) :
    y=n-x ∧ b≤r-w x ∧ f x (n-x) (r-w x)=true := by
  have t := Wren.upto_use (v:=x) h (Nat.le_min.mpr ⟨by omega,e⟩)
  rw [decide_eq_false (show ¬ (r<w x) by omega),Bool.false_or] at t
  exact ⟨by omega,by omega,t⟩

theorem pass {a b : Bool} (h : (!a || b)=true) (e : a=true) : b=true := by
  simpa only [e,Bool.not_true,Bool.false_or] using h

end Ternary.Albatross
