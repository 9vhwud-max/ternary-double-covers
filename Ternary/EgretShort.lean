import Ternary.EgretMates

/-! A price of at most 118 caps each triple extending the matched pair. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem Mates.short (m : Mates A i j) (F : Fork A r s) (f : Frame r s i j a b)
    (lo : cost A i≤118) : tri A i j a<4 := by
  obtain ⟨v,w,u,p,q,t,_,l,y,z,h⟩ := m.matrix F f
  have := odd3 F m.left v; have := odd3 F m.left w; have := odd3 F m.left u
  have := bill3 A i p q t
  have ew : col A i w=3 → rows A i w=8 → edge A i j a w=0 :=
    fun g r => (post_of F m.left f.ij y g r).clear _
  have eu : col A i u=3 → rows A i u=8 → edge A i j a u=0 :=
    fun g r => (post_of F m.left f.ij z g r).clear _
  have ev : ((col A i v=5 ∧ rows A i v=7) ∨
      (col A i v=7 ∧ rows A i v=4)) → edge A i j a v<4 := by
    intro g
    have e := F.source m.left v
    rw [Harrier.src] at e
    have ha := F.blank a f.ra.symm f.sa.symm
    have za := zeroY A f.ia (m.away a f.ja.symm) ha v
    have nj := (line A f.ij v).trans l
    have na := (line A f.ia v).trans za
    rw [Egret.flip]
    unfold col Myrtle.first rows at g
    rw [sumY] at g
    exact reserve (restrict_double F.double i v) e g ⟨_,nj⟩ na
      (show Xi (restrictList A i v) (drop i j)≠0 by omega)
  have hq := edges A f.ij f.ia f.ja
  rw [perm3 _ p q t,m.back a f.ia.symm] at hq
  have he (w : Z) : edge A i j a w≤tri A i j a := by
    have k := edge_cap A f.ij f.ia f.ja w
    rw [m.back a f.ia.symm] at k
    omega
  have := he v; have := he w; have := he u
  rcases h with h|h|h <;> omega

end Ternary.Egret
