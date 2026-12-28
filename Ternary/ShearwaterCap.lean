import Ternary.ShearwaterVisible

/-! Close the pure case by the all-pair spectrum and the fixed case by the free bound. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem cap_pair (q : ∀ i, total L (HaloAxis.flag i)=0)
    (h : Heavy L) : CometCore.weight L≤2^(d+1)*L.length := by
  have ap {n : Nat} (b : Box n) (u : ∀ i, ∃ v, axis b i=.omitOne v) : Wall.AllPair b := by
    induction n with
    | zero => trivial
    | succ m ih =>
      obtain ⟨v,g⟩ := u 0
      change b.1=.omitOne v at g
      obtain ⟨s,r⟩ := b
      change s=.omitOne v at g
      subst s
      exact ih r (fun i => u i.succ)
  have c := Tilia.safe (G:=L) (fun b m => ap b (fun i => Mint.pairs (q i) b m))
    h.1 (.inr h.2.1)
  rw [Nat.mul_comm,CometCore.weight,funext (Greylag.same_bit h.1)]
  exact c

theorem cap_one (ih : Bound d) (h : Heavy L)
    (i : Fin (d+1)) (a : total L (HaloAxis.flag i)=L.length) :
    CometCore.weight L≤2^(d+1)*L.length := by
  have e := NovaCover.lengths L i
  rw [LimeProfile.singles,a] at e
  have g : sum3 (fun v => (restrictList L i v).length)=L.length := by omega
  have k (v) := (ih _ (fixed_twice h.1 i v) (Nat.le_trans
    (show (restrictList L i v).length≤L.length by
      unfold restrictList;rw [List.length_map];apply List.length_filter_le) h.2.1)).1
  have w := congrArg (fun y => 2^d*y) g
  have t := LimeCore.twiceStar h.1 i
  have u := LimeHue.splitWeight L i
  simp only [KiteFace.star,sum3,Nat.mul_add] at w u
  rw [Nat.pow_succ,Nat.mul_right_comm]
  have := k 0;have := k 1;have := k 2;omega

end Ternary.Shearwater
