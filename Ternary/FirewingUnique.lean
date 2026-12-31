import Ternary.RiverlarkLayer

/-! Recovering every coefficient from the table. -/
namespace Ternary.Firewing
open Cycle Lift
set_option maxHeartbeats 6860000
set_option maxRecDepth 6866

open Rustywing Amberwing Sandwing Windhover Moonlark Icewing Riverlark
variable {d k : Nat} {x y : Pt} {g : Table}



theorem coefficients {B C : Hue → Nat} {us vs : Weights} {p q u v : Nat}
    (m : p=0 ∨ q=0) (n : u=0 ∨ v=0)
    (e : ∀ (a : Hue) (x : Pt), x.length=((p,q)::us).length →
      formula B ((p,q)::us) a x = formula C ((u,v)::vs) a x) :
    p=u ∧ q=v := by
  let x : Pt := List.replicate us.length 0
  have t : x.length=us.length := by simp [x]
  have i := e 0 (0::x) (by simp [t])
  have j := e 0 (1::x) (by simp [t])
  simp [formula] at i j
  omega

theorem identify {B C : Hue → Nat} {us vs : Weights} (l : us.length=vs.length)
    (m : normed us) (n : normed vs)
    (e : ∀ (a : Hue) (x : Pt), x.length=us.length → formula B us a x=formula C vs a x) :
    B=C ∧ us=vs := by
  induction us generalizing vs with
  | nil =>
    have k : vs=[] := List.eq_nil_of_length_eq_zero l.symm
    subst vs
    exact ⟨funext (fun a => e a [] rfl),rfl⟩
  | cons w us ih =>
    cases vs with
    | nil => cases l
    | cons y vs =>
      obtain ⟨p,q⟩ := w
      obtain ⟨u,v⟩ := y
      obtain ⟨r,s⟩ := coefficients m.1 n.1 e
      subst u v
      have t : ∀ (a : Hue) (x : Pt), x.length=us.length → formula B us a x=formula C vs a x := by
        intro a x h
        have k := e a (a::x) (by simp [h])
        simp [formula] at k
        exact k
      obtain ⟨f,g⟩ := ih (Nat.succ.inj l) m.2 n.2 t
      exact ⟨f,by rw [g]⟩

end Ternary.Firewing
