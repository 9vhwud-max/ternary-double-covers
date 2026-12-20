import Ternary.RealMixed

/-! An exact cover with a five-axis strong component and a binary blank
subcube. Five disjoint ternary lines realize every internal arrow. -/
namespace Ternary.Active.Refine.Cascade.Wall
open Lower Chart SupportCode

/-- The rotations of (*,2,1,0,0), with letter v omitted at the star. -/
private def spoke (v : Fin 3) : List (Box 5) :=
  [(.omitOne v,.one 2,.one 1,.one 0,.one 0,()),
   (.one 0,.omitOne v,.one 2,.one 1,.one 0,()),
   (.one 0,.one 0,.omitOne v,.one 2,.one 1,()),
   (.one 1,.one 0,.one 0,.omitOne v,.one 2,()),
   (.one 2,.one 1,.one 0,.one 0,.omitOne v,())]

def seed := spoke 0 ++ spoke 1 ++ spoke 2

def blankPt (p : Point 5) := ∀ j, axis p j ≠ 2

instance (p : Point 5) : Decidable (blankPt p) := by unfold blankPt; infer_instance

private def deficit (p : Point 5) := if blankPt p then 0 else 2 - tally seed p
def core := seed ++ Wheel.fill deficit
def cover := Foot.Mixed.completion core

private theorem add_deficit (n : Nat) (q : Prop) [Decidable q]
    (h : n ≤ if q then 0 else 2) :
    n + (if q then 0 else 2 - n) = if q then 0 else 2 := by
  by_cases a : q <;> simp [a] at h ⊢ <;> omega

set_option maxHeartbeats 1000000 in
theorem core_tally (p : Point 5) : tally core p = if blankPt p then 0 else 2 := by
  have k : ∀ a b c d e : Fin 3,
      let q : Point 5 := (a,b,c,d,e,())
      tally seed q ≤ if blankPt q then 0 else 2 := by
    decide +kernel
  have h : tally seed p ≤ if blankPt p then 0 else 2 :=
    k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
  have eq : tally core p = tally seed p + tally (Wheel.fill deficit) p := by simp [core,tally]
  rw [eq,Wheel.tally_fill,deficit]
  exact add_deficit _ _ h

theorem «exact» : Double cover := by
  apply Foot.Mixed.completion_double
  intro p
  rw [core_tally]
  split <;> simp

theorem internal (u : Cut) (x : Window 5) (i : Fin 5) :
    field cover i.succ (u,x) % 2 = field seed i x % 2 := by
  have z : field (Wheel.fill deficit) i x = 0 := by
    have hx : (Wheel.fill deficit).map (fun b => markAt x b i) =
        (Wheel.fill deficit).map (fun _ => 0) :=
      List.map_congr_left (fun b h => (Wheel.atom deficit x b h).2 i)
    unfold field total
    rw [hx]
    exact (total_const _ 0).trans (Nat.zero_mul _)
  have eq : field core i x = field seed i x + field (Wheel.fill deficit) i x := by
    simp [core,field,total]
  rw [cover,Foot.Mixed.completion_field,eq,z,Nat.add_zero]

set_option maxHeartbeats 1000000 in
theorem quiet (p : Point 5) (a : blankPt p) (i : Fin 5) :
    field seed i (Foot.Mixed.pointWindow p) % 2 = 0 := by
  have k : ∀ (b c d e f : Fin 3) (j : Fin 5),
      let q : Point 5 := (b,c,d,e,f,())
      (if blankPt q then field seed j (Foot.Mixed.pointWindow q) % 2 else 0) = 0 := by
    decide +kernel
  have h : (if blankPt p then field seed i (Foot.Mixed.pointWindow p) % 2 else 0) = 0 :=
    k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 i
  rwa [ite_eq_left a] at h

private def stars : Window 5 := (none,none,none,none,none,())

set_option maxHeartbeats 1000000 in
theorem arrows (i j : Fin 5) (e : i ≠ j) : changes cover i.succ j.succ := by
  have f : ∀ b c : Fin 5, b ≠ c → ∃ v : Fin 3,
      field seed c (put stars b (some v)) % 2 ≠ field seed c stars % 2 := by decide +kernel
  have h : ∀ b : Fin 5, field seed b stars % 2 = 1 := by decide +kernel
  obtain ⟨v,hv⟩ := f i j e
  refine ⟨(none,stars),some v,?_,?_⟩
  · rw [internal,h]
  · change field cover j.succ (none,put stars i (some v)) % 2 ≠
      field cover j.succ (none,stars) % 2
    rw [internal,internal]
    exact hv

set_option maxHeartbeats 1000000 in
theorem size_cover : cover.length = 910 := by
  have e : Foot.Mixed.blank core = fun p => if blankPt p then 1 else 0 := by
    funext p
    rw [Foot.Mixed.blank,core_tally]
    split <;> simp
  have w : (Wheel.fill (Foot.Mixed.blank core)).length = 32 := by
    rw [e]
    decide +kernel
  have k : core.length = 407 := by decide +kernel
  have len (s : Side) (L : List (Box 5)) : (Foot.Mixed.slab s L).length = L.length :=
    List.length_map (fun b => (s,b))
  simp only [cover,Foot.Mixed.completion,List.length_append,len,w,k]

end Ternary.Active.Refine.Cascade.Wall
