import Ternary.TinamousTree

/-! Any violation descends through actual ordinary cuts into the original three-patch core. -/
namespace Ternary.Tinamous
open Lower Chart
set_option maxHeartbeats 3150000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill Woodswallow
variable {j : Fin (d+1)} {u : Cut} {k n : Nat} {f : Fin n → Fin d}
open Malkoha
open Bullfinch
variable {e : Nat} {D Q : List (Box e)} {g : Fin e → Fin d}
def NoTrace (d : Nat) := ∀ A M : List (Box d), FlareCut.Balanced A →
  Fills A M → ¬Danger A 3 → Enough A M 0

theorem buy (ih : NoTrace d) (p : FlareCut.Balanced L) (h : Fills L U)
    (w : ¬Danger L 3) (t : Patch L j 3) :
    Enough (singles L j) (singles U j) 3 := by
  obtain ⟨Q,y,f⟩ := Woodswallow.glue p (fills_zero h) t
  have z := ih _ _ (LimeFree.evenSingles p j) f (fun e => w (lift (j:=j) (u:=none) e))
  unfold Enough at *
  rw [List.length_append] at z;omega

theorem step (ih : NoTrace d) : NoTrace (d+1) := by
  intro L U p h w
  by_cases b : ∃ i, Solo L i ∧ Patch L i 3
  · obtain ⟨i,s,t⟩ := b
    have y (v) : Enough (restrictList L i v) (restrictList U i v) 0 :=
      ih _ _ (LimeProfile.fixed p i v) (fun x => pay_fixed L U i v x (h _))
        (fun e => w (lift (j:=i) (u:=some v) e))
    by_cases e : Tri L i
    · apply settle i y (buy ih p h w t)
      have := reach_all e s
      have : live L≤1 := by unfold live;split <;> decide
      omega
    have f : Fills (singles L i) (singles U i) :=
      fun x => fresh p (each (fills_zero h) i) e x (.inl rfl)
    apply settle i y (ih _ _ (LimeFree.evenSingles p i) f (fun e => w (lift (j:=i) (u:=none) e)))
    have := reach_base L i;omega
  have q : ¬Danger L 2 := fun t => w (upgrade t b)
  exact (Weka.tree_iff.mp (tree p q)).1.plain U 0 (by decide) (fills_zero h)

theorem all (d : Nat) : NoTrace d := by
  induction d with
  | zero =>
    intro A M p h _
    exact (Monal.pure p (fun i => Fin.elim0 i)).plain _ _ (by decide) (fills_zero h)
  | succ d ih => exact step ih

theorem descent (p : FlareCut.Balanced A) (h : Fills A M)
    (z : A.length+M.length<2^d+live A) : Danger A 3 := by
  apply Classical.byContradiction
  intro v
  exact Nat.not_le.mpr z (all d A M p h v)

theorem double (h : Double A) (z : A.length≤2^d) : Danger A 3 := by
  have m : Mixed A [] := by intro x;rw [h x];rfl
  apply descent (fun x => by rw [h x]) (Quartz.fills m)
  have := Nat.two_pow_pos d
  simp only [List.length_nil,live]
  split <;> omega

end Ternary.Tinamous
