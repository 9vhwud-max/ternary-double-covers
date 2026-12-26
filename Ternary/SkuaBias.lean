import Ternary.SkuaDivide

/-! Changing from the ternary grid to a weighted census. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

theorem bias_step (P Q : Nat) (i : Fin d) (f : Weight d)
    (hf : ∀ v, axis v i = none → f v = 0) :
    Q*census P Q (inflate i f) = (P+3*Q)*census P Q f := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero =>
      rw [census,census,←census_mul,←census_mul]
      apply congrArg
      funext v
      let s := f (none,v)+(f (some 0,v)+f (some 1,v)+f (some 2,v))
      change Q*(P*s+Q*(s+s+s)) =
        (P+3*Q)*(P*f (none,v)+Q*(f (some 0,v)+f (some 1,v)+f (some 2,v)))
      have := hf (none,v) rfl
      unfold s
      rw [this]
      grind
    | succ i =>
      have he (a : Cut) : (fun t : Window d => inflate (d:=d+1) i.succ f (a,t)) =
          inflate i (fun t => f (a,t)) := by
        funext t
        rfl
      have e (a : Cut) := ih i (fun t => f (a,t)) (fun t ht => hf (a,t) ht)
      have e0 := e none; have e1 := e (some 0); have e2 := e (some 1); have e3 := e (some 2)
      rw [census,census]
      simp only [census_mul,census_add,he]
      grind

theorem bias_sweep (P Q : Nat) {f : Weight d} (hj : J.Nodup) (hs : NoStar J f) :
    Q^J.length*census P Q (sweep J f) = (P+3*Q)^J.length * census P Q f := by
  induction J generalizing f with
  | nil => simp [sweep]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hj
    have e := bias_step P Q i f (fun v hv => hs v _ List.mem_cons_self hv)
    have u := ih hl (hs.step hi)
    rw [sweep,List.length_cons,Nat.pow_succ,Nat.pow_succ]
    grind

theorem bias_total (P Q : Nat) {f : Weight d} (hj : J ⊆ I) (hn : J.Nodup)
    (hs : ∀ v, shares I c v → ∀ i∈J, axis v i=none → f v=0) :
    Q^J.length * panel P Q I c (room J f) = (P+3*Q)^J.length * panel P Q I c f := by
  have hh : NoStar J (fun w => gate I c w*f w) := by
    intro v i hi he
    by_cases g : shares I c v
    · simp [hs v g i hi he]
    · simp [gate,g]
  unfold panel
  simp only [←room_gate f hj]
  rw [room_eq hn hh,bias_sweep P Q hn hh]

end Ternary.Skua
