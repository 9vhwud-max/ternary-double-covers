import Ternary.LyrebirdTail

/-! The signal budget is attained in every dimension. -/
namespace Ternary.Lyrebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea DawnDim CometCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def fan : (d : Nat) → Box d × List (Box d)
  | 0 => ((),[()])
  | d+1 => (pad 1 (fan d).1,pad 2 (fan d).1::(fan d).2.map (pad 0))

def tree (d : Nat) := (fan d).1::(fan d).2

theorem tree_step (d : Nat) : tree (d+1)=grow (fan d).1 (fan d).2 := rfl

theorem full_score (d : Nat) :
    FlareCut.Balanced (tree d) ∧ (tree d).length=d+2 ∧ ∀ i, Signal (tree d) i := by
  induction d with
  | zero =>
    refine ⟨?_,rfl,fun i => Fin.elim0 i⟩
    rintro ⟨⟩;rfl
  | succ d ih =>
    obtain ⟨p,u,t⟩ := ih
    rw [tree_step]
    refine ⟨grow_even p,?_,?_⟩
    · simp only [tree,List.length_cons] at u
      simp only [grow,List.length_cons,List.length_map]
      omega
    intro i
    cases i using Fin.cases with
    | zero => exact head_hot p
    | succ k =>
      obtain ⟨w,h⟩ := t k
      exact ⟨_,still_hot (A:=(fan d).2) (b:=(fan d).1) h⟩

theorem sharp (d : Nat) : score (tree d)+2=(tree d).length := by
  have q (i) : lamp (tree d) i=1 := ite_eq_left ((full_score d).2.2 i)
  have t : sumI (fun _ : Fin d => 1)=d := by
    clear q
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [sumI]
      simp [ih,Nat.add_comm]
  rw [(full_score d).2.1,score,show lamp (tree d)=(fun _ => 1) from funext q,t]

end Ternary.Lyrebird
