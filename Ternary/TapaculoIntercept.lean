import Ternary.SnowcockLoss

/-! Even a nonmonotone root reduction needs a unit loss in every binary point rectangle. -/
namespace Ternary.Tapaculo
open Lower Chart
set_option maxHeartbeats 3210000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
open Fieldfare
variable {q : Crane.Cuts n → Nat} {u : Cut}
open Seabird Piculet
variable {R : List (Row (Fin n))} {r : Row (Fin n)}
theorem continuation {X : Crane.Cuts n} (a : Twite.Regular p) (b : Twite.Regular q)
    (h : Boundary p q) (t : Points p q) (s : Valid X) (m : p X=q X+1)
    (w : unitBox c X=1) :
    ∃ Y : Crane.Cuts n, Valid Y ∧ Y.length=n ∧ unitBox c Y=1 ∧ p Y=q Y+1 := by
  have l := length_le s
  by_cases z : X.length=n
  · exact ⟨X,s,z,w,m⟩
  obtain ⟨i,e⟩ := can_grow (X:=X) (by omega)
  obtain ⟨_,u,v,d,y,r⟩ := Seabird.equality a b h t s m e
  by_cases z : u=c i
  · have f : v≠c i := fun g => d (z.trans g.symm)
    exact continuation a b h t (valid_more s e (some v)) r
      (by simp [unitBox,Fieldfare.flag,w,f])
  exact continuation a b h t (valid_more s e (some u)) y
    (by simp [unitBox,Fieldfare.flag,w,z])
termination_by n-X.length
decreasing_by all_goals simp only [List.length_cons];omega

theorem intercept (a : Twite.Regular p) (b : Twite.Regular q)
    (h : Boundary p q) (t : Points p q) (l : q []<p []) (c : Fin n → Fin 3) :
    ∃ Y : Crane.Cuts n, Valid Y ∧ Y.length=n ∧ unitBox c Y=1 ∧ p Y=q Y+1 := by
  have := Seabird.root a b h t
  exact continuation a b h t (X:=[]) (by simp [Valid]) (by omega) rfl

end Ternary.Tapaculo
