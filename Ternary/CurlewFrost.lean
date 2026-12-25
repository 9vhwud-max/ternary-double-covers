import Ternary.CurlewPins

/-! Two matching letters freeze all transverse incidences at their common centre. -/
namespace Ternary.Curlew
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Egret Stilt
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem frozen (ir : i≠r) (h : w≠v) (k : u≠v) (m : w≠u)
    (P : Post A i r w) (Q : Post A i r u) (j) (ij : i≠j) :
    edge A i r j v=Xij A r j := by
  by_cases rj : r=j
  · subst j; simp [edge,Xij]
  have e := edges A ir ij rj
  rw [perm3 _ h k m,P.clear,Q.clear] at e
  have := edge_cap A ir ij rj v
  omega

theorem Pins.solid (P : Pins A i) (ir : i≠r) (e : Xi A r+2*Xij A i r=9)
    (t : ∀ v, rows A i v=8) : spoke A r=Xij A i r := by
  have q (v) := P.post ir (P.all ir e v) (t v)
  rw [Xij_symm]
  apply spoke_of
  intro j ji
  exact (frozen ir (v:=0) (by decide : (1:Z)≠0) (by decide : (2:Z)≠0)
    (by decide) (q 1) (q 2) j ji.symm).symm.trans ((q 0).clear j)

theorem Pins.fork (P : Pins A i) (ir : i≠r) (e : Xi A r+2*Xij A i r=6)
    (t : ∀ v, rows A i v=8) :
    ∃ k, i≠k ∧ r≠k ∧ Xij A r k=4 ∧ spoke A r=Xij A i r+4 ∧
      ∀ j, j≠i → j≠k → Xij A r j=0 := by
  obtain ⟨v,w,u,h,g,m,z,p,q⟩ := P.twice ir e
  have W := P.post ir p (t w); have U := P.post ir q (t u)
  obtain ⟨s,y,off⟩ := star (restrict_double P.double i v) (P.point v) (P.three v)
  have n : drop i r≠s := by rw [← line A ir] at z; grind
  have L := light (restrict_double P.double i v) (P.point v) (P.three v) (t v) y
  obtain ⟨x,xr,_,four,rest⟩ := L.mate n
  obtain ⟨k,ik,hk⟩ := lift_axis i x
  subst x
  have rk : r≠k := fun h => xr (congrArg (drop i) h.symm)
  have f : Xij A r k=4 := (frozen ir h g m W U _ ik).symm.trans four
  have no (j) (ji : j≠i) (jk : j≠k) : Xij A r j=0 :=
    (frozen ir h g m W U _ ji.symm).symm.trans (rest _ (apart ji.symm ik jk))
  refine ⟨k,ik,rk,f,?_,no⟩
  unfold spoke
  rw [two_terms ik no,f,Xij_symm A r i]

end Ternary.Curlew
