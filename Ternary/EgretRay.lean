import Ternary.EgretShort

/-! Two r-centred matching children would isolate the r direction in the third child. -/
namespace Ternary.Egret
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel Petrel
open Zinc (Keeps)
open Spruce (tri)
variable {B : List (Box 5)} {A : List (Box 6)} {r s i j a b k l : Fin 6} {v w u : Z}
theorem Ray.matrix (x : Ray A i r) (F : Fork A r s) :
    ∃ v w u : Z, w≠v ∧ u≠v ∧ w≠u ∧ Y A i s v=3 ∧ Y A i r w=3 ∧ Y A i r u=3 ∧
       col A i v=3 ∧ col A i w=3 ∧ col A i u=3 := by
  obtain ⟨v,w,u,p,q,t,y,z,h⟩ := orient F x.off
  have ir : i≠r := by intro k; subst i; have := x.off; have := F.two; omega
  have yr := Y_sum A i r ir
  rw [F.two,x.two,perm3 _ p q t] at yr
  have eq (w : Z) : col A i w=Y A i r w+Y A i s w ∧ col A i w%2=1 := by
    refine ⟨two_terms F.rs ?_,zero_odd F.double (F.source x.off w)⟩
    intro k kr ks
    by_cases e : i=k
    · subst k; rw [y_self]
    exact zeroY A e (x.away _ kr) (F.blank k kr ks) _
  have both (t : Z) : Y A i r t≠1 := Y_ne_one F.double F.a _ x.off _ t
  have := eq v; have := eq w; have := eq u
  have := both w; have := both u
  exact ⟨v,w,u,p,q,t,y,by omega⟩

theorem Ray.escape (x : Ray A i r) (F : Fork A r s) (f : Frame r s i j a b)
    (h : w≠v) (k : u≠v) (m : w≠u)
    (p : Post A i r w) (q : Post A i r u) (z : col A i v=3)
    (g : Y A i s v=3) : False := by
  have ir := f.ri.symm
  have is' := f.si.symm
  have small (t) (it : i≠t) (rt : r≠t) : edge A i r t v ≤ Xij A r t := by
    have e := edges A ir it rt
    rw [perm3 _ h k m,p.clear,q.clear] at e
    have := edge_cap A ir it rt v
    omega
  have h₀ := F.source x.off v
  rw [Harrier.src] at h₀
  have off (t) (it : i≠t) (st : s≠t) : Xi (restrictList A i v) (drop i t)=0 := by
    have e := sum_two_le (Xi (restrictList A i v)) (apart is' it st)
    rw [sum_Xi,line A is',g] at e
    have : C (restrictList A i v) 1=3 := (sumY A i v).symm.trans z
    omega
  have no (t) (it : i≠t) (rt : r≠t) (st : s≠t)
      (ht : shout (restrictList A i v) (drop i r) (drop i t)) : False := by
    have d := shout_cost ht (off t it st)
    change 3≤edge A i r t v at d
    have b := small t it rt
    rw [Xij_symm A r t] at b
    have := (F.classes (F.blank t rt.symm st.symm)).2
    omega
  have alone (t) (ht : shout (restrictList A i v) (drop i r) t) : t=drop i s := by
    rcases f.five t with e|e|e|e|e <;> subst t
    · exact (no _ f.ij f.rj f.sj ht).elim
    · exact (no _ f.ia f.ra f.sa ht).elim
    · exact ((call_edge ht).1 rfl).elim
    · rfl
    · exact (no _ f.ib f.rb f.sb ht).elim
  have l := lone_cost (restrict_double F.double i v) (by omega) (off r ir F.rs.symm)
    (apart ir is' F.rs) alone
  rw [line A is',g] at l
  have e := small s is' F.rs
  rw [F.zero] at e
  unfold edge at e
  omega

theorem Ray.limit (x : Ray A i r) (F : Fork A r s) (f : Frame r s i j a b) :
    114≤cost A i ∧ (cost A i≤114 →
      (∃ v, Post A i s v) ∧ (∃ w, Post A i r w)) := by
  obtain ⟨v,w,u,p,q,t,g,xw,xu,bv,bw,bu⟩ := x.matrix F
  have := bill3 A i p q t
  have := (odd3 F x.off v).1 bv
  have := (odd3 F x.off w).1 bw
  have := (odd3 F x.off u).1 bu
  have hw (e : rows A i w=8) := post_of F x.off f.ri.symm xw bw e
  have hu (e : rows A i u=8) := post_of F x.off f.ri.symm xu bu e
  have n : ¬(rows A i w=8 ∧ rows A i u=8) :=
    fun h => x.escape F f p q t (hw h.1) (hu h.2) bv g
  refine ⟨by omega,fun lo => ⟨⟨v,post_of F x.off f.si.symm g bv (show rows A i v=8 by omega)⟩,?_⟩⟩
  by_cases k : rows A i w=8
  · exact ⟨w,hw k⟩
  exact ⟨u,hu (by omega)⟩

end Ternary.Egret
