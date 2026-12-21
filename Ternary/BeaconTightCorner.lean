import Ternary.BeaconTightRows
namespace Ternary.Active.Refine.Foot.Offset.BeaconT
open Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT FoldT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k l : Fin d}
set_option maxHeartbeats 1000000


theorem force (g : Cut → Nat) (bound : ∀ t, g t ≤ 1) (sum : sum4 g=2) {u v : Cut}
    (u0 : u≠none) (v0 : v≠none) (ne : v≠u) (z : g none=0) (h : g u=0) : g v≠0 := by
  have a := bound (some 0); have b := bound (some 1); have c := bound (some 2)
  rw [sum4,sum3] at sum
  cases u with
  | none => contradiction
  | some u =>
    cases v with
    | none => contradiction
    | some v =>
      rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;>
        rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> first | contradiction | omega

structure Bare (L : List (Box d)) (K : Window d → Nat) (a : Window d) (i j : Fin d) (x : Window d) : Prop where
  p : SpanT.area (dims L i j) (fix a j) x
  e : allAt j (occ L K) x=0

theorem ord (b : Bare L K a i j x) (ek : dims L i j k=1) : axis x k ≠ none :=
  by simpa [ek] using b.p k

theorem other (e : dims L i j k=1) : k ≠ j ∧ component L i k=1 := by
  have n : k≠j := by intro e';subst k;simp [dims] at e
  exact ⟨n,by simpa [dims,n] using e⟩

namespace Core
variable (f : Core L K a i j)
include f

theorem away (b : Bare L K a i j x) (ek : dims L i j k=1) (v) :
    holeAt L K j (put x k v)=0 := by
  apply Classical.byContradiction;intro nz
  obtain ⟨n,_,g⟩ := in_hole nz
  obtain ⟨ne,ck⟩ := other ek
  have t := f.across ne ck n g (axis x k) (ord b ek)
  rw [put_twice,put_back,b.e] at t;omega

theorem twin (ek : dims L i j k=1) {u v r : Cut}
    (u0 : u≠none) (v0 : v≠none) (ne : v≠u)
    (abs : holeAt L K j (put x k u)=0) (nz : holeAt L K j (put x k r)≠0) :
    holeAt L K j (put x k v)≠0 := by
  have p : allAt k (holeAt L K j) x≠0 := by
    intro z;simp only [allAt,sum4,sum3] at z
    cases r with
    | none => omega
    | some a => rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;>omega
  refine force (fun w => holeAt L K j (put x k w)) ?_ (f.paired ek _ p) u0 v0 ne ?_ abs
  · intro t
    have := f.s.binary (put x k t)
    unfold holeAt vote emptyAt
    (repeat' split) <;> simp <;>omega
  apply Classical.byContradiction;intro a
  have t := f.chart a k;simp [axis_put_self,ek] at t

theorem corner (b : Bare L K a i j x) (ek : dims L i j k=1) (el : dims L i j l=1)
    (dkl : k≠l) {u v : Cut} (u0 : u≠none) (v0 : v≠none)
    (un : u≠axis x k) (vn : v≠axis x l) :
    holeAt L K j (put (put x k u) l v) ≠ 0 := by
  obtain ⟨r,t,h⟩ := f.fullPlane ek el dkl b.p
  have b0 (v) : holeAt L K j (put (put x l v) k (axis x k))=0 := by
    rw [put_comm _ _ _ _ _ (Ne.symm dkl),put_back];exact f.away b el v
  have h' := f.twin ek (ord b ek) u0 un (b0 r) h
  rw [put_comm _ _ _ _ _ (Ne.symm dkl)] at h'
  refine f.twin el (ord b el) v0 vn ?_ h'
  rw [put_comm _ _ _ _ _ dkl,put_back];exact f.away b ek _
end Core

end Ternary.Active.Refine.Foot.Offset.BeaconT
