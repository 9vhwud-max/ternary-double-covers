import Ternary.OpalShape
import Ternary.OpalTriple
import Ternary.OpalResidue
import Ternary.OpalCollision

/-! Rigidity at the joint price forces a collision in a saturated omitted-letter class. -/
namespace Ternary.Opal
open Lower Chart DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+1))}

theorem saturated (h : Mixed A M) (s : A.length=15)
    (bad : A.length+M.length < 2^(d+1)) (i : Fin (d+1))
    (f : total A (flag i)=3)
    (u : ∀ v, amount A i v=1 ∧ (hue A i v).length=4 ∧ (restrictList A i v).length=9) :
    9*2^d ≤ CometCore.weight (restrictList A i 0) ∧
    ∀ x : Window d, Active.count (bucket A i (.omitOne 1)) x ≤ 1 := by
  have p : ∀ t, tally A t % 2=0 := fun t => by have := h t;omega
  have y (v) : CometCore.weight (restrictList A i v) ≤ 9*2^d := by
    have a := Nova.rate d (LimeProfile.fixed p i v) (by rw [(u v).2.2];decide)
    rw [(u v).2.2,show MintDual.basic 9=144 by rfl] at a
    have := NovaCover.dominates (restrictList A i v);omega
  have k (v) : (bucket A i (.omitOne v)).length=4 := by
    rw [LimeFree.hueSize,(u v).2.1]
  have a (v) := cap (bucket A i (.omitOne v))
  have b := a 0;have c := a 1;have e := a 2
  rw [k] at b c e
  have r := (residues p i).1
  have o (v) : oddMass (bucket A i (.one v))=2^d := one (u v).1
  simp only [classes,sum3,o,MintChain.freeBill] at r
  have tr := OpalTriple.bound (LimeFree.evenSingles p i) (by rw [LimeProfile.singles,f])
  have g := Lime.demand h (k:=1) (by omega)
  rw [LimeHue.splitWeight A i,Nat.pow_succ,s] at g
  simp only [sum3] at g
  have := y 0;have := y 1;have := y 2
  refine ⟨by omega,fun x => ?_⟩
  have t := refund (bucket A i (.omitOne 1)) x
  rw [k] at t
  omega

theorem impossible (h : Mixed A M) (s : A.length=15)
    (bad : A.length+M.length < 2^(d+1)) (lo : KiteCore.Local A M) : False := by
  have f (j) : total A (flag j) ≤ 3 := by
    have := shape h s bad lo j;omega
  have all (i) : total A (flag i)=0 := by
    rcases shape h s bad lo i with y|⟨p,q⟩
    · exact y
    obtain ⟨l,r⟩ := saturated h s bad i p q
    obtain ⟨x,w⟩ := OpalCollision.exists_mark h f i (q 0).2.2 l (q 1).2.1
    have := r x;omega
  have t := Wall.barrier A M (by intro z;rw [z] at s;contradiction)
    (fun b m => NovaChangeTwo.allPair b (fun i => Mint.pairs (all i) b m)) h
  omega

theorem throughFifteen : Mint.FloorThrough 15 := by
  intro D
  induction D with
  | zero =>
    intro L U h _
    apply Nat.le_of_not_gt;intro bad
    have := Nova.fifteen h bad;omega
  | succ n ih =>
    intro L U h s
    apply Nat.le_of_not_gt;intro bad
    have := Nova.fifteen h bad
    refine impossible h (by omega) bad (KiteCore.faces ?_)
    intro i v
    have y : (restrictList L i v).length ≤ L.length := by
      unfold restrictList;rw [List.length_map];apply List.length_filter_le
    exact ih _ _ (sliceMixed h i v) (by omega)

theorem sixteen {D : Nat} {L U : List (Box D)} (h : Mixed L U)
    (bad : L.length+U.length < 2^D) : 16 ≤ L.length := by
  apply Nat.le_of_not_gt;intro s
  exact Nat.not_lt_of_ge (throughFifteen D L U h (by omega)) bad

theorem no8176 : Mint.Test 13 15 8176 := by
  rintro ⟨L,U,h,s,m⟩
  have := throughFifteen 13 L U h (by omega)
  omega

end Ternary.Opal
