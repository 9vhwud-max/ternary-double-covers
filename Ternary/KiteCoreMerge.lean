import Ternary.KiteCore
import Ternary.JadeDistLocal
import Ternary.HaloLiftAxis
import Ternary.JadeStrict

/-! One or two singletons on an ordinary axis are impossible at optimality.
The two projected boxes need only be equal as incidence functions. -/
namespace Ternary.KiteCore
open Lower Chart DawnMix CometCore HaloAxis
open scoped Classical
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))} {i : Fin (d+1)}

private theorem factor (b : Box (d+1)) (t : Point (d+1)) (i : Fin (d+1)) :
    hit b t = (axis b i).hit (axis t i) * hit (shrink b i) (shrink t i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change b.1.hit t.1 * hit b.2 t.2 =
        (axis b.2 j).hit (axis t.2 j) * (b.1.hit t.1 * hit (shrink b.2 j) (shrink t.2 j))
      rw [ih b.2 t.2 j,Nat.mul_left_comm]

private theorem newBox (b : Box d) (t : Point (d+1)) (i : Fin (d+1)) (w : Side) :
    hit (extendAt b i w) t = w.hit (axis t i) * hit b (shrink t i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change b.1.hit t.1 * hit (extendAt b.2 j w) t.2 =
        w.hit (axis t.2 j) * (b.1.hit t.1 * hit b.2 (shrink t.2 j))
      rw [ih b.2 t.2 j,Nat.mul_left_comm]

private theorem mergeable {b c : Box (d+1)}
    (u : flag i b=1) (v : flag i c=1)
    (same : ∀ p, hit (shrink b i) p=hit (shrink c i) p) :
    JadeSlice.Saves [b,c] [] 1 := by
  have side (a : Box (d+1)) (h : flag i a=1) : ∃ x, axis a i=.one x := by
    unfold flag at h
    cases z : axis a i with
    | one x => exact ⟨x,rfl⟩
    | omitOne x =>
      rw [z] at h
      have e : size (.omitOne x)=2 := side_mass (.omitOne x)
      omega
  obtain ⟨x,e⟩ := side _ u
  obtain ⟨y,f⟩ := side _ v
  by_cases t : x=y
  · have p (z) : hit b z=hit c z := by rw [factor b z i,factor c z i,e,f,t,same]
    refine ⟨[],[c],?_,rfl⟩
    intro z;simp [tally,p];omega
  have join : ∃ z, ∀ w, (Side.one x).hit w+(Side.one y).hit w=(Side.omitOne z).hit w := by
    clear e f
    revert x y;decide
  obtain ⟨z,k⟩ := join
  have eq (p : Point (d+1)) : hit b p+hit c p=hit (extendAt (shrink c i) i (.omitOne z)) p := by
    rw [factor b p i,factor c p i,e,f,same,←Nat.add_mul,k,newBox]
  exact ⟨_,_,(JadeSlice.twins eq).1⟩

private theorem selected (A : List (Box (d+1))) (i : Fin (d+1)) :
    let B := A.filter (fun b => decide (flag i b=1))
    B.length=total A (flag i) ∧ B.map (fun b => shrink b i)=HaloLiftAxis.singles A i := by
  induction A with
  | nil => exact ⟨rfl,rfl⟩
  | cons b L ih =>
    have r : flag i b = 0 ∨ flag i b = 1 := by
      have := Flare.sizes (axis b i);unfold flag;omega
    rcases r with e|e <;> simp [e,HaloLiftAxis.singles] at ih ⊢ <;>
      simp [ih.1,ih.2,Nat.add_comm]

theorem notTwo (h : JadeDist.Optimal A M) (i : Fin (d+1)) (s : total A (flag i) ≤ 2) :
    total A (flag i)=0 := by
  by_cases l : total A (flag i) ≤ 1
  · exact (Jade.thin h.1 i l).1
  let y := fun b : Box (d+1) => decide (flag i b=1)
  have eq : (A.filter y).length=2 := by
    have k : (A.filter y).length=total A (flag i) := (selected A i).1
    omega
  have w {L : List (Box (d+1))} (sz : L.length=2) : ∃ b c, L=[b,c] := by
    cases L with
    | nil => contradiction
    | cons b K =>
      cases K with
      | nil => simp at sz
      | cons c J =>
        have : J.length=0 := by simpa using sz
        exact ⟨b,c,by rw [List.length_eq_zero_iff.mp this]⟩
  obtain ⟨b,c,m⟩ := w eq
  have sel (x) (u : x ∈ [b,c]) : flag i x=1 := by
    rw [←m] at u
    exact of_decide_eq_true (List.mem_filter.mp u).2
  have p : (A.filter y).map (fun a => shrink a i)=HaloLiftAxis.singles A i := (selected A i).2
  rw [m] at p
  have same (x) : hit (shrink b i) x=hit (shrink c i) x := by
    have e := HaloLiftAxis.balanced h.1 i x
    rw [←p] at e
    simp [tally] at e
    have := hitBit (shrink b i) x;have := hitBit (shrink c i) x
    omega
  have a := mergeable (sel b (by simp)) (sel c (by simp)) same
  have j := (List.filter_append_perm y A).symm
  rw [m] at j
  obtain ⟨C,N,z⟩ := a.join (show JadeSlice.Saves (A.filter (fun a => !y a)) M 0 from
    ⟨_,_,JadeSlice.unchanged _ _⟩)
  have f := (JadeSlice.reorder j (List.Perm.refl M)).comp z
  have h' : Mixed C N := by intro x;rw [←f.profile];exact h.1 x
  have := h.2 _ _ h'
  have := f.count
  omega

end Ternary.KiteCore
