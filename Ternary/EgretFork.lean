import Ternary.EgretCycle

/-! The two cuts at a matched pair cannot coexist with tight ray cuts. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem avoid (p : Post A i j v) (f : Frame r s i j a b) (F : Fork A r s)
    (z : ∃ w, Post A a s w) : edge A i a s v=0 := by
  obtain ⟨w,h⟩ := z
  have n := (F.classes (F.blank a f.ra.symm f.sa.symm)).1
  by_cases t : edge A i a s v=0
  · exact t
  have g := p.link f.ia f.si.symm f.sa.symm (Nat.pos_of_ne_zero t) n w
  rw [Egret.flip,h.clear] at g
  omega

theorem across (p : Post A i j v) (f : Frame r s i j a b) (F : Fork A r s)
    (x : ∃ w, Post A a s w) (y : ∃ w, Post A b s w) :
    edge A i a b v=4 := by
  have sa := avoid p f F x
  have sb := avoid p f.abFlip F y
  rcases p.pick f with ar|as'|ab
  · have br : edge A i b r v=0 := by
      rw [Egret.flip]
      rw [Egret.flip A i a r] at ar
      exact p.other f.ia f.ib f.ab.symm (by omega)
    have ba : edge A i b a v=0 := by
      rw [Egret.flip]
      exact p.other f.ri.symm f.ib f.rb.symm (by omega)
    have := p.pick f.abFlip
    omega
  · omega
  exact ab

theorem noSplit (F : Fork A r s) (f : Frame r s i j a b)
    (m : Mates A i j) (x : Ray A a r) (y : Ray A b r) (t : C A 3=19) : False := by
  have eq : spoke A r=4 := by
    unfold Petrel.spoke
    rw [f.sum,F.zero,Xij_symm A r i,m.away _ f.rj,Xij_symm A r j,
      m.back _ f.ri,Xij_symm A r a,x.two,Xij_symm A r b,y.two]
    simp [Xij]
  have cash := total6 F f t
  have hx : 98≤cost A s := F.upper_row.1
  have hy := (lowerCentre F).1 eq
  have l := x.limit F f.swap; have g := y.limit F f.swap.ijFlip
  have := m.floor F f; have := m.flip.floor F f.ijFlip
  obtain ⟨v,w,u,_,_,_,p,_,_⟩ := m.least F f (by omega)
  obtain ⟨d,e,h,_,_,_,q,_,_⟩ := m.flip.least F f.ijFlip (by omega)
  obtain ⟨xs,z,post⟩ := l.2 (by omega)
  have ys := (g.2 (by omega)).1
  have right := across p f F xs ys
  have left := across q f.ijFlip F xs ys
  have ab := x.away b f.rb.symm
  have s1 := p.link f.ia f.ib f.ab (by omega) ab z
  have s2 := q.link f.ja f.jb f.ab (by omega) ab z
  rw [Egret.flip A a i b] at s1
  rw [Egret.flip A a j b] at s2
  have := post.other f.ia.symm f.ja.symm f.ij.symm s1
  omega

theorem noRays (F : Fork A r s) (f : Frame r s i j a b)
    (mi : Ray A i r) (mj : Ray A j r) (ma : Ray A a r) (mb : Ray A b r)
    (t : C A 3=19) : False := by
  have eq : spoke A r=8 := by
    unfold Petrel.spoke
    rw [f.sum,F.zero,Xij_symm A r i,mi.two,Xij_symm A r j,
      mj.two,Xij_symm A r a,ma.two,Xij_symm A r b,mb.two]
    simp [Xij]
  have := total6 F f t
  have hx : 98≤cost A s := F.upper_row.1
  have := (lowerCentre F).2 eq
  have := (mi.limit F f).1
  have := (mj.limit F f.ijFlip).1
  have := (ma.limit F f.swap).1
  have := (mb.limit F f.swap.ijFlip).1
  omega

end Ternary.Egret
