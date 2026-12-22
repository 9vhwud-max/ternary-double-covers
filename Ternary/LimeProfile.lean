import Ternary.LimeAxis
import Ternary.LimeCore

/-! The three child counts on a tricolour axis, allowing arbitrary singleton classes. -/
namespace Ternary.LimeProfile
open Lower Chart DawnMix CometCore HaloAxis KiteCore KiteFace
set_option maxHeartbeats 1800000
variable {d : Nat} {A : List (Box (d+1))}

private theorem hueCount (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    (hue A i v).length = (bucket A i (.omitOne v)).length := by
  have e : (fun b : Box (d+1) => axis b i == Side.omitOne v) =
      (fun b => decide (axis b i = Side.omitOne v)) := by
    funext b
    by_cases p : axis b i = Side.omitOne v <;> simp [p]
  simp only [hue,bucket,List.length_map,e]

theorem balance (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    (hue A i v).length + (restrictList A i v).length + total A (flag i) =
      A.length + amount A i v := by
  have e (s) : (bucket A i s).length = total A (fun b => if axis b i=s then 1 else 0) := by
    simpa only [total_const,Nat.one_mul] using bucketSum A i s (fun _ => 1)
  have z : (restrictList A i v).length = total A (fun b => (axis b i).hit v) := by
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using restrict_total A i v (fun _ => 1)
  rw [hueCount,amount,e,e,z,show A.length=total A (fun _ => 1) by rw [total_const,Nat.one_mul]]
  simp only [←total_plus]
  apply congrArg (total A); funext b
  clear z
  unfold flag
  cases axis b i with
  | one j | omitOne j => revert j v;decide +kernel

theorem general (i : Fin (d+1)) (present : ∀ v, ∃ b ∈ A, axis b i = .omitOne v) :
    (∀ v, 0 < (KiteFace.hue A i v).length) ∧
    (∀ v, (KiteFace.hue A i v).length + (restrictList A i v).length + total A (HaloAxis.flag i)
      = A.length + KiteCore.amount A i v) ∧
    sum3 (fun v => (KiteFace.hue A i v).length) + total A (HaloAxis.flag i) = A.length ∧
    sum3 (KiteCore.amount A i) = total A (HaloAxis.flag i) := by
  refine ⟨?_,balance A i,?_,classLength A i⟩
  · intro v
    obtain ⟨b,m,e⟩ := present v
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨m, by simp [e]⟩)
  simp only [hueCount]
  exact LimeCore.split A i

theorem profile {a b c : Box (d+1)} {R : List (Box (d+1))}
    (i : Fin (d+1)) (p : A.Perm (a::b::c::R))
    (tri : Lime.Tricolor (axis a i) (axis b i) (axis c i)) :
    (∀ v, 0 < (KiteFace.hue A i v).length) ∧
    (∀ v, (KiteFace.hue A i v).length + (restrictList A i v).length + total A (HaloAxis.flag i)
      = A.length + KiteCore.amount A i v) ∧
    sum3 (fun v => (KiteFace.hue A i v).length) + total A (HaloAxis.flag i) = A.length ∧
    sum3 (KiteCore.amount A i) = total A (HaloAxis.flag i) := by
  obtain ⟨u,v,w,x,y,z,h,k,l⟩ := Lime.colors tri
  apply general i
  intro j
  rcases (show j=u ∨ j=v ∨ j=w by omega) with rfl|rfl|rfl
  · exact ⟨a,p.mem_iff.mpr (by simp),x⟩
  · exact ⟨b,p.mem_iff.mpr (by simp),y⟩
  · exact ⟨c,p.mem_iff.mpr (by simp),z⟩

theorem singles (A : List (Box (d+1))) (i : Fin (d+1)) :
    (HaloLiftAxis.singles A i).length = total A (HaloAxis.flag i) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    unfold HaloLiftAxis.singles at ih ⊢
    simp only [List.flatMap_cons,List.length_append,List.length_replicate,ih,total_cons]

private theorem extend (x : Box (d+1)) (p : Point d) (i : Fin (d+1)) (v : Fin 3) :
    hit x (extendAt p i v) = (axis x i).hit v * hit (shrink x i) p := by
  induction d with
  | zero => rw [show i = 0 by omega];rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change x.1.hit p.1 * hit x.2 (extendAt p.2 j v) =
        (axis x.2 j).hit v * (x.1.hit p.1 * hit (shrink x.2 j) p.2)
      rw [ih,Nat.mul_left_comm]

theorem fixed (p : ∀ t, tally A t % 2 = 0) (i : Fin (d+1)) (v : Fin 3) :
    ∀ t, tally (restrictList A i v) t % 2 = 0 := by
  intro t
  change total (restrictList A i v) (fun b => hit b t) % 2 = 0
  rw [restrict_total]
  simp only [←extend]
  exact p (extendAt t i v)

end Ternary.LimeProfile
