import Ternary.RayAggregate

/-! The same pair slack controls the volume of every fixed face.
With the chosen letter present, there are only two possible pair
sides, hence at most a quarter-square differing pairs. -/
namespace Ternary.Ray
open Lower Chart DawnMix CometCore HaloAxis KiteFace SupportCode Beacon CometInd
open Active Active.Refine.Foot.Offset.Carrier
open NovaDistance
set_option maxHeartbeats 3400000
variable {d : Nat} {A : List (Box d)}

theorem child {A : List (Box (d+1))} (p : Twice A) (i : Fin (d+1)) (v : Fin 3) :
    Twice (restrictList A i v) := by
  intro t
  have w : tally (restrictList A i v) t = tally A (extendAt t i v) := by
    change total (restrictList A i v) (fun b => hit b t) =
      total A (fun b => hit b (extendAt t i v))
    rw [restrict_total]
    apply congrArg (total A);funext c;rw [Peak.hitExtend]
  rw [w];exact p _

theorem factor (i : Fin (d+1)) (b c : Box (d+1)) :
    jointSize b c = overlapSize (axis b i) (axis c i) *
      jointSize (shrink b i) (shrink c i) := by
  induction d with
  | zero => rw [show i=0 by omega];exact together b c
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact together b c
    | succ j =>
      rw [together,together (shrink b j.succ),ih j b.2 c.2]
      exact Nat.mul_left_comm ..

private theorem pair (i : Fin (d+1)) {b c : Box (d+1)}
    (u : ∃ v, axis b i=.omitOne v) (v : ∃ v, axis c i=.omitOne v) :
    32*jointSize (shrink b i) (shrink c i) ≤
      2^(d+1) + 2^(d+1)*delta i b c + slack b c := by
  obtain ⟨x,p⟩ := u
  obtain ⟨y,q⟩ := v
  have h : overlapSize (axis b i) (axis c i) = if axis b i=axis c i then 2 else 1 := by
    rw [p,q];clear p q;revert x y;decide
  have t := jointCap b c
  rw [factor i,h] at t
  unfold delta
  split at t <;> rename_i z <;> simp only [z,ite_true,ite_false,Nat.mul_one,Nat.mul_zero] <;> omega

private theorem cut {α : Type} (B : List α) (c : α → Bool) :
    4*duos B (fun b e => if c b = c e then 0 else 1) ≤ B.length*B.length := by
  let a (b : α) := if c b then 1 else 0
  let g (b : α) := if c b then 0 else 1
  have h : total B a+total B g=B.length ∧
      duos B (fun b e => if c b=c e then 0 else 1) = total B a*total B g := by
    induction B with
    | nil => simp [duos]
    | cons b L ih =>
      have y : (fun e => if c b=c e then 0 else 1) = if c b then g else a := by
        funext e;cases t : c b <;> cases w : c e <;> simp [w,a,g]
      rw [duos,y,List.length_cons,total_cons,total_cons,ih.2]
      have := ih.1
      have eq : a b+g b=1 := by simp [a,g];split <;> omega
      constructor
      · omega
      cases u : c b <;> simp only [u,a,g,ite_true,Bool.false_eq_true,ite_false] <;> grind
  rw [h.2,←h.1]
  generalize total B a=x
  generalize total B g=y
  rcases Nat.le_total x y with l|l
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le l;grind
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le l;grind

private theorem colors (B : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3)
    (t : ∀ b ∈ B, (∃ j, axis b i=.omitOne j) ∧ (axis b i).hit v=1) :
    4*duos B (delta i) ≤ B.length*B.length := by
  obtain ⟨w,q⟩ : ∃ w : Fin 3, w ≠ v := (by decide : ∀ z : Fin 3, ∃ y, y ≠ z) v
  let c (b : Box (d+1)) := decide (axis b i=.omitOne w)
  have p : duos B (delta i) ≤ duos B (fun b e => if c b=c e then 0 else 1) := by
    apply duos_le;intro b m e n
    obtain ⟨⟨j,y⟩,a⟩ := t b m
    obtain ⟨⟨k,z⟩,r⟩ := t e n
    simp only [delta,c,y,z] at a r ⊢
    exact (by decide : ∀ v w j k : Fin 3, w≠v →
      (Side.omitOne j).hit v=1 → (Side.omitOne k).hit v=1 →
      (if Side.omitOne j=Side.omitOne k then 0 else 1) ≤
        if decide (Side.omitOne j=Side.omitOne w) = decide (Side.omitOne k=Side.omitOne w)
        then 0 else 1) v w j k q a r
  exact Nat.le_trans (Nat.mul_le_mul_left _ p) (cut B c)

theorem filterBound (A : List (Box d)) (f : Box d → Bool) :
    strength (A.filter f) ≤ strength A := by
  unfold strength
  induction A with
  | nil => simp
  | cons b L ih =>
    have t : total (L.filter f) (slack b) ≤ total L (slack b) := by
      clear ih
      induction L with
      | nil => simp
      | cons c L ih => rw [List.filter_cons,total_cons];split <;> (try rw [total_cons]) <;> omega
    rw [List.filter_cons,duos];split <;> (try rw [duos]) <;> omega

theorem mapJoint (B : List (Box (d+1))) (i : Fin (d+1)) :
    duos (B.map (fun b => shrink b i)) jointSize =
      duos B (fun b c => jointSize (shrink b i) (shrink c i)) := by
  induction B with
  | nil => rfl
  | cons b L ih => simp [duos,total,List.map_map,ih,Function.comp_def]

theorem cost {A : List (Box (d+1))} (p : Twice A) (q : Pairs A)
    (i : Fin (d+1)) (v : Fin 3) :
    let n := (restrictList A i v).length
    2^(d+1)*(32*n+2*n) ≤ 2^(d+1)*(3*(n*n)) + 4*strength A := by
  let f := fun b : Box (d+1) => decide ((axis b i).hit v=1)
  let B := A.filter f
  have t (b) (m : b ∈ B) : (∃ j, axis b i=.omitOne j) ∧ (axis b i).hit v=1 :=
    ⟨q i b (List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  have a := colors B i v t
  have e := NovaPoint.joint (child p i v) (NovaPoint.child q i v)
  have n : restrictList A i v = B.map (fun b => shrink b i) := rfl
  rw [n,List.length_map,mapJoint] at e
  have y := duos_le B (fun b c => 32*jointSize (shrink b i) (shrink c i))
    (fun b c => 2^(d+1)+2^(d+1)*delta i b c+slack b c)
    (fun b m c w => pair i (t b m).1 (t c w).1)
  rw [duos_scale,duos_add,duos_add,duos_scale] at y
  have z := duos_const B (2^(d+1))
  have u := Nat.mul_le_mul_left (2^(d+1)) a
  have w : duos B slack ≤ strength A := filterBound A f
  dsimp only;rw [n,List.length_map]
  rw [Nat.pow_succ] at y z u ⊢
  grind

end Ternary.Ray
