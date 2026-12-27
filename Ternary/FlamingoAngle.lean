import Ternary.FlamingoTransfer

namespace Ternary.Flamingo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider

/-! Integrating by successive uniform ternary resamplings. -/

section
/-- A set of clean ternary directions with an integral invariant under
letter resampling. All our inequalities use natural-number weights. -/
structure Field (L : List (Box d)) (J : List (Fin d)) where
  sum : Weight d → Nat
  nodup : J.Nodup
  le : ∀ {f g}, (∀ v, Cell L J v → f v ≤ g v) → sum f ≤ sum g
  add : ∀ f g, sum (fun v => f v+g v)=sum f+sum g
  mul : ∀ n f, sum (fun v => n*f v)=n*sum f
  shift : ∀ i∈J, ∀ f, sum (lineSum i f)=3*sum f

theorem grid_shift (hj : J.Nodup) (hi : i∈J) (f : Weight d) (v : Window d) :
    room J (lineSum i f) v=3*room J f v := by
  have step (a : Ink) :
      room (J.erase i) (lineSum i f) (child v i a)=room J f v := by
    have st (x : Row) (b : Ink) :
        child (stamp (J.erase i) (child v i a) x) i b=stamp (J.erase i) (child v i b) x := by
      rw [←Skua.section_stamp hj hi,←stamp_change hi,←Skua.section_stamp hj hi]
      have hp : FiberPair.put (FiberPair.put x i.val a) i.val b=FiberPair.put x i.val b := by
        funext t; unfold FiberPair.put; by_cases e : i.val=t <;> simp [e]
      rw [hp]
    rw [←Skua.section_sum hj hi f]
    simp only [room,lineSum,sum3,st,FiberPair.wt_add]
  rw [←Skua.section_sum hj hi (lineSum i f)]
  simp only [sum3,step]; omega

def grid (h : Double L) (hj : J.Nodup) (v : Window d) (hc : ∀ i∈J, Clean L J v i) :
    Field L J where
  sum f := room J f v
  nodup := hj
  le := by
    intro f g a
    apply row_le
    intro x
    exact a _ ⟨h,fun i hi w hw => hc i hi w ((stamp_shares J v x).trans hw),
      fun i hi => ⟨_,by rw [read_stamp,ite_eq_left hi]⟩⟩
  add := by intro f g; simp only [room,FiberPair.wt_add]
  mul := by intro n f; simp only [room,FiberPair.wt_scale]
  shift i hi f := grid_shift hj hi f v

variable (P : Field L J)

theorem Field.eqSum {f g : Weight d} (e : ∀ w, Cell L J w → f w=g w) : P.sum f=P.sum g :=
  Nat.le_antisymm (P.le fun w h => Nat.le_of_eq (e w h)) (P.le fun w h => Nat.le_of_eq (e w h).symm)

theorem Field.right (f : Weight d) (n : Nat) :
    P.sum (fun w => f w*n)=P.sum f*n := by simp only [Nat.mul_comm _ n,P.mul]

theorem Field.zero : P.sum (fun _ => 0)=0 := by
  have h := P.add (fun _ => 0) (fun _ => 0)
  simp only [Nat.zero_add] at h
  omega

theorem Field.swap {α : Type} (X : List α) (f : Window d → α → Nat) :
    P.sum (fun w => total X (f w))=total X (fun a => P.sum (fun w => f w a)) := by
  induction X with
  | nil => simp [P.zero]
  | cons a X ih => simp only [total_cons,P.add,ih]

theorem line_add (i : Fin d) (f g : Weight d) (v : Window d) :
    lineSum i (fun w => f w+g w) v=lineSum i f v+lineSum i g v := by
  simp only [lineSum,sum3]; omega

theorem line_scale (i : Fin d) (f : Weight d) (n : Nat) (v : Window d) :
    lineSum i (fun w => n*f w) v=n*lineSum i f v := by
  simp only [lineSum,sum3,Nat.mul_add]

theorem Field.transfer {f g : Weight d} (hi : i∈J)
    (e : ∀ v, Cell L J v → lineSum i f v≤lineSum i g v) : P.sum f≤P.sum g := by
  have h := P.le e
  rw [P.shift i hi,P.shift i hi] at h
  omega
end

/-! The price for a fixed ordered triple, retaining diagonals. -/

section
variable (P : Field L J)

theorem match_price (hi : i∈J) (hj : j∈J) (hk : k∈J)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    P.sum (fun v => unitCost (Matched L v i j k)) ≤
    P.sum (fun v => 2*(arm L v k*unitCost (Swollen L v i j) +
      rim L v i*door L v j k + rim L v j*door L v i k)) := by
  have first : P.sum (fun v => unitCost (Matched L v i j k)) ≤
      P.sum (fun v => 2*(arm L v k*unitCost (Swollen L v i j) +
        unitCost (Pivot L v i j k) + unitCost (Pivot L v j i k))) := by
    apply P.transfer hk
    intro v h
    rw [line_scale,line_add,line_add]
    exact first_sweep h hi hj hk ij ik jk
  have left : P.sum (fun v => unitCost (Pivot L v i j k)) ≤
      P.sum (fun v => rim L v i*door L v j k) :=
    P.transfer hi (fun _ _ => second_sweep ik ij jk)
  have right : P.sum (fun v => unitCost (Pivot L v j i k)) ≤
      P.sum (fun v => rim L v j*door L v i k) :=
    P.transfer hj (fun _ _ => second_sweep jk ij.symm ik)
  rw [P.mul,P.add,P.add] at first ⊢
  omega

noncomputable def arc (L : List (Box d)) (v : Window d) (i k : Fin d) :=
  if i=k then 0 else unitCost (Slender L v i k)

noncomputable def bad (L : List (Box d)) (v : Window d) (i k : Fin d) :=
  if i=k then 0 else unitCost (Swollen L v i k)

noncomputable def angle (L : List (Box d)) (v : Window d) (k i j : Fin d) :=
  if colour L v i k=colour L v j k then arc L v i k * arc L v j k else 0

def diagonal (L : List (Box d)) (v : Window d) (k i j : Fin d) :=
  if j=i then arm L v i * arm L v k else 0

noncomputable def invoice (L : List (Box d)) (v : Window d) (k i j : Fin d) :=
  2*(arm L v k*bad L v i j+rim L v i*door L v j k+rim L v j*door L v i k)+
    diagonal L v k i j

theorem arc_sum (L : List (Box d)) (v : Window d) (i k : Fin d) :
    arc L v i k+bad L v i k+(if i=k then arm L v k else 0)=arm L v i*arm L v k := by
  by_cases e : i=k
  · subst i; simp only [arc,bad,arm,ite_true]; split <;> decide
  unfold arc bad Slender Swollen unitCost arm
  rw [ite_eq_right e,ite_eq_right e,ite_eq_right e]
  by_cases u : loadAt L v i=3
  · by_cases z : loadAt L v k=3
    · rcases Nat.lt_or_ge 8 (sizeAt L v i k) with s|s
      · simp [u,z,s,Nat.not_le_of_lt s]
      simp [u,z,s,Nat.not_lt_of_ge s]
    simp [u,z]
  simp [u]

theorem angle_diag (L : List (Box d)) (v : Window d) (i k : Fin d) :
    angle L v k i i≤diagonal L v k i i := by
  simp only [angle,diagonal,ite_true]
  have he := arc_sum L v i k
  have hh := Nat.mul_le_mul (arm_bound L v i) (arm_bound L v k)
  rcases (show arc L v i k=0 ∨ arc L v i k=1 by omega) with e|e <;> rw [e] <;> omega

theorem angle_payment (hk : k∈J) (hi : i∈J) (hj : j∈J) :
    P.sum (fun v => angle L v k i j) ≤ P.sum (fun v => invoice L v k i j) := by
  by_cases ij : i=j
  · subst j
    exact P.le (fun v _ => Nat.le_trans (angle_diag L v i k) (Nat.le_add_left _ _))
  by_cases ik : i=k
  · subst i; apply P.le; intro v _; simp [angle,arc]
  by_cases jk : j=k
  · subst j; apply P.le; intro v _; simp [angle,arc]
  have e (w : Window d) : angle L w k i j=unitCost (Matched L w i j k) := by
    simp only [angle,arc,ik,jk,ite_false,Matched,unitCost]
    (repeat split) <;> first | decide | grind
  simp only [e,invoice,bad,diagonal,ite_eq_right ij,ite_eq_right (Ne.symm ij),Nat.add_zero]
  exact match_price P hi hj hk ij ik jk
end

end Ternary.Flamingo
