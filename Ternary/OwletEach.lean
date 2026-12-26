import Ternary.OwletMixed

/-! The actual per-axis count at equality, not just the sum over all axes. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

theorem zero_unique {u v : Word Bool d} (x : pop u = 0) (y : pop v = 0) : u = v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pop] at x y
    have e : u.1 = false := by
      cases b : u.1
      · rfl
      · rw [b,ite_eq_left rfl] at x;omega
    have f : v.1 = false := by
      cases b : v.1
      · rfl
      · rw [b,ite_eq_left rfl] at y;omega
    rw [e,ite_eq_right (by decide : false ≠ true)] at x
    rw [f,ite_eq_right (by decide : false ≠ true)] at y
    exact Prod.ext (e.trans f.symm) (ih x y)

theorem two_each {A M : List (Box d)} (k : 2 ≤ d) (h : DawnMix.Mixed A (dot r :: M))
    (e : ∀ a ∈ A, Root.agreement r a = 0) (f : ∀ b ∈ M, Root.agreement r b = 0)
    (p : 0 < A.length) (w : A.length+M.length = 2^d) (i : Fin d) :
    total A (fun a => if axis a i = .omitOne (axis r i) then 1 else 0) = 2 := by
  have t := puncture h e f
  have b : (tag A M).length = 2^d := by rw [tag_len,w]
  have o : Origin (tag A M) r := by
    apply Classical.byContradiction
    intro c
    have z := (sharpen k t).2
    rw [b,tag_ord,flag,ite_eq_right c,Nat.sub_self,Nat.mul_zero,Nat.mul_zero] at z
    omega
  obtain ⟨m,v,z⟩ := o
  have l := (tight_shape k t b z).2 i
  have u : ordinaryAt (tag A M) r (other m i) = 2 := by
    rw [leaf_ord l k t]
    have c := small_price k t (other m i)
    have g := entry (smallAt (tag A M) r) (other m i)
    change smallAt _ _ _ ≤ thin _ _ at g
    rw [(tight_free k t b).1] at g
    rw [rev_at t,l.odd t,ite_eq_right (by decide : (1:Nat) ≠ 0)] at c
    omega
  rw [← u,ordinaryAt,tag,Lapwing.join_sum,Lapwing.map_sum,Lapwing.map_sum]
  simp only [Bool.false_eq_true,ite_false,ite_true,total_const,Nat.zero_mul,Nat.add_zero]
  apply eq_total
  intro a j
  have y : (a,false) ∈ tag A M := by simp [tag,j]
  have x : axis a i = .omitOne (axis r i) ↔ 0 < bid r (other m i) (a,false) := by
    constructor
    · intro q
      have c : 0 < bid r (base r a) (a,false) :=
        Int.mul_pos (price_ge _) (base_bid r a)
      have a' : Center (tag A M) r (other (base r a) i) := by
        refine ⟨i,?_⟩
        rw [(toggle (base r a) i).2.1]
        exact ⟨(a,false),y,c,q⟩
      have d := zero_unique v (tight_shape k t b a').1
      rw [d,(toggle (base r a) i).2.1]
      exact c
    intro q
    exact l.blocks y (sharp_pos k t b y q) k t
  unfold pos
  simp only [x]

end Ternary.Owlet
