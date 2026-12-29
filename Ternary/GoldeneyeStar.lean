import Ternary.GoldeneyeAlarm

/-! Star deficits follow by conservation, without being imposed as axioms. -/
namespace Ternary.Goldeneye
open Lower Chart
set_option maxHeartbeats 3130000
set_option maxRecDepth 4096

open Greylag Rosella
variable {n : Nat} {p : Crane.Cuts n → Nat} {H : Crane.Cuts n → Prop}
theorem total (w : Alarm p) (i : Fin n) :
    p [(i,some 0)]+p [(i,some 1)]+p [(i,some 2)]+p [(i,none)]=2*p [] :=
  w.rules.all (X:=[]) (by simp [Valid]) (by simp [Free])

theorem triple (w : Alarm p) (i : Fin n) (t : Full p) :
    p [(i,none)]+3≤2^(n-1) := by
  have z := w.pos
  have m := w.root
  have d : 2^n=2*2^(n-1) := by
    conv => lhs;rw [show n=(n-1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have := total w i
  have := t.first i 0;have := t.first i 1;have := t.first i 2
  omega

theorem digits (f : Fin 3 → Nat) (b : Nat) (l : ∀ v, b≤f v)
    (a c : Fin 3) (t : a≠c) (u : b+1≤f a) (v : b+1≤f c) :
    3*b+2≤f 0+f 1+f 2 := by
  have := l 0;have := l 1;have := l 2
  rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> omega

theorem discount (w : Alarm p) (i : Fin n) : p [(i,none)]+2≤2^(n-1) := by
  have z := w.pos
  have m : 2^n=2*2^(n-1) := by
    conv => lhs;rw [show n=(n-1)+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have := total w i
  have := w.root
  by_cases e : p []=2^n
  · rcases w.tie e with q|⟨G,q⟩
    · have := triple w i q;omega
    obtain ⟨a,c,t,u,v⟩ := q.next (i:=i) q.start (by simp [Free])
    have y := digits (fun x => p [(i,some x)]) (2^(n-1)) (w.first i) a c t
      (q.high u (by simp [Valid]) (by simp)).2 (q.high v (by simp [Valid]) (by simp)).2
    omega
  have := w.first i 0;have := w.first i 1;have := w.first i 2
  omega

theorem insecure (w : Alarm p) : ¬Crane.Standard n := by
  intro s
  obtain ⟨i,v⟩ := s p w.rules.toQuote
  have := discount w i;omega

theorem bound (w : Alarm p) : 5≤n := Pardalote.size_of_failure w.pos (insecure w)

theorem small (h : n≤4) : Secure n := by
  intro p w;have := bound w;omega

end Ternary.Goldeneye
