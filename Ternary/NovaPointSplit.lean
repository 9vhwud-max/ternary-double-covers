import Ternary.NovaPointFree

/-! Split the Hamming-weighted mark count into the fee on the first
coordinate and three unscaled fees on the surviving boxes. -/
namespace Ternary.NovaPoint
open Lower Chart CometCore HaloAxis KiteFace Beacon SupportCode
open Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2600000
variable {d : Nat} {A : List (Box (d+1))}

private theorem lift (i : Fin (d+1)) (j : Fin d) :
    ∃ k : Fin (d+1), ∀ b : Box (d+1), axis (shrink b i) j = axis b k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨j.succ,fun _ => rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ j =>
        obtain ⟨k,e⟩ := ih i j
        exact ⟨k.succ,fun b => e b.2⟩

theorem child (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    (i : Fin (d+1)) (v : Fin 3) :
    ∀ j, ∀ b ∈ restrictList A i v, ∃ w, axis b j = .omitOne w := by
  intro j b m
  obtain ⟨k,t⟩ := lift i j
  obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
  rw [t]
  exact a k c (List.mem_filter.mp u).1

theorem lengths (i : Fin (d+1)) (a : ∀ b ∈ A, ∃ v, axis b i = .omitOne v) :
    sum3 (fun v => (restrictList A i v).length) = 2*A.length := by
  have s := divide i a (fun _ => 1)
  simp only [total_const,Nat.one_mul] at s
  have c (v) := LimeHue.complement i a v
  have := c 0;have := c 1;have := c 2;simp only [sum3];omega

def price (b c : Box d) := dist b c * jointSize b c

private theorem term {b c : Box (d+1)} (p : ∃ v, axis b 0 = .omitOne v)
    (q : ∃ v, axis c 0 = .omitOne v) :
    price b c = gap 0 b c + sum3 (fun v => (axis b 0).hit v *
      ((axis c 0).hit v * price (shrink b 0) (shrink c 0))) := by
  obtain ⟨v,r⟩ := p
  obtain ⟨w,t⟩ := q
  change b.1 = .omitOne v at r
  change c.1 = .omitOne w at t
  have u : dist b c = (if b.1=c.1 then 0 else 1) + dist b.2 c.2 := rfl
  have sh (a : Box (d+1)) : shrink a 0 = a.2 := by cases d <;> rfl
  have s : gap 0 b c = (if b.1=c.1 then 0 else jointSize b.2 c.2) := by
    rw [gap,sh,sh];rfl
  have k : overlapSize b.1 c.1 =
      sum3 (fun v => b.1.hit v * c.1.hit v) ∧
      overlapSize b.1 c.1 = (if b.1=c.1 then 2 else 1) := by
    rw [r,t]
    clear r t;revert v w;decide
  rw [s,price,u,together]
  simp only [sh]
  change _ = _ + sum3 (fun v => b.1.hit v*(c.1.hit v*price b.2 c.2))
  simp only [sum3,←Nat.mul_assoc,←Nat.add_mul,price]
  unfold sum3 at k
  rw [←k.1,k.2]
  split <;> grind

private theorem sumRule (v : Fin 3) (L : List (Box (d+1))) :
    duos (restrictList L 0 v) price =
      duos L (fun b c => (axis b 0).hit v * ((axis c 0).hit v *
        price (shrink b 0) (shrink c 0))) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have a : (axis b 0).hit v = 0 ∨ (axis b 0).hit v = 1 := by
      cases axis b 0 <;> simp [Side.hit] <;> grind
    rw [duos,←ih]
    rcases a with a|a
    · have k : restrictList (b::L) 0 v = restrictList L 0 v := by simp [restrictList,a]
      simp only [k,a,Nat.zero_mul,total_const,Nat.zero_add]
    have k : restrictList (b::L) 0 v = shrink b 0 :: restrictList L 0 v := by
      simp [restrictList,a]
    rw [k,duos,restrict_total]
    simp only [a,Nat.one_mul]

theorem split (a : ∀ b ∈ A, ∃ v, axis b 0 = .omitOne v) :
    duos A price = duos A (gap 0) + sum3 (fun v => duos (restrictList A 0 v) price) := by
  simp only [sumRule,sum3]
  induction A with
  | nil => rfl
  | cons b A ih =>
    have h := fun c m => a c (List.mem_cons_of_mem b m)
    specialize ih h
    have t : total A (price b) = total A (gap 0 b) + sum3 (fun v => total A
        (fun c => (axis b 0).hit v * ((axis c 0).hit v * price (shrink b 0) (shrink c 0)))) := by
      simp only [sum3,←total_plus]
      unfold total
      apply congrArg List.sum
      apply List.map_congr_left
      intro c m;exact term (a b List.mem_cons_self) (h c m)
    simp only [sum3] at t
    simp only [duos]
    omega

end Ternary.NovaPoint
