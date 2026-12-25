import Ternary.EgretRoom

/-! Two minimum cuts reflect crossed edges back to the heavy letter. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem relay (f : Frame r s i j a b) (m : Mates A a b) (ik : i≠k)
    (ak : a≠k) (kb : k≠b) (z : Xij A i k=0) (e : Xij A a k=0)
    (wv : w≠v) (uv : u≠v) (wu : w≠u)
    (pw : Post A i j w) (pu : Post A i j u) (lo : rows A i v=4)
    (inlet : ∃ t, Post A a b t) : edge A i a k w=0 := by
  obtain ⟨t,d⟩ := inlet
  by_cases o : edge A i a k w=0
  · exact o
  have h := pw.link f.ia ik ak (Nat.pos_of_ne_zero o) e t
  have g := d.link f.ia.symm ak ik h z
  have s := edges A f.ia f.ib f.ab
  rw [perm3 _ wv uv wu,m.four,pw.other ik f.ib kb.symm (g w),
    pu.other ik f.ib kb.symm (g u)] at s
  have r : edge A i a k v+edge A i a b v≤rows A i v :=
    room (apart ik f.ib kb)
  have := g v
  omega

theorem paired (f : Frame r s i j a b) (m : Mates A i j) (n : Mates A a b)
    (wv : w≠v) (uv : u≠v) (wu : w≠u)
    (pw : Post A i j w) (pu : Post A i j u) (lo : rows A i v=4)
    (inlet : ∃ t, Post A a b t) : edge A i a b w=4 := by
  have x := relay f n f.ri.symm f.ra.symm f.rb (m.away _ f.rj) (n.away _ f.rb)
    wv uv wu pw pu lo inlet
  have y := relay f n f.si.symm f.sa.symm f.sb (m.away _ f.sj) (n.away _ f.sb)
    wv uv wu pw pu lo inlet
  have := pw.pick f
  omega

theorem Mates.pay (m : Mates A i j) (n : Mates A a b)
    (F : Fork A r s) (f : Frame r s i j a b)
    (wv : w≠v) (uv : u≠v) (wu : w≠u)
    (pw : Post A i j w) (pu : Post A i j u) (hv : col A i v=7)
    (ew : edge A i a b w=4) (eu : edge A i a b u=4) :
    3≤edge A i a b v := by
  have off (k) (ik : i≠k) (ak : a≠k) (kb : k≠b) : edge A i a k v=0 :=
    vanished A f.ia ik ak (n.away _ kb) wv uv wu
      (pw.other f.ib ik kb (by omega)) (pu.other f.ib ik kb (by omega))
  have q (t) (ne : t≠drop i b) : Xij (restrictList A i v) (drop i a) t=0 := by
    rcases f.five t with e|e|e|e|e <;> subst t
    · exact off j f.ij f.ja.symm f.jb
    · simp [Xij]
    · exact off r f.ri.symm f.ra.symm f.rb
    · exact off s f.si.symm f.sa.symm f.sb
    · exact (ne rfl).elim
  have h0 := F.source m.left v
  rw [Harrier.src] at h0
  exact force (restrict_double F.double i v) h0 ((sumY A i v).symm.trans hv)
    ((line A f.ia v).trans (zeroY A f.ia (m.away _ f.ja.symm) n.left v))
    ((line A f.ib v).trans (zeroY A f.ib (m.away _ f.jb.symm) n.right v)) q

end Ternary.Egret
