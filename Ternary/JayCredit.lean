import Ternary.JayThree

/-! Keep two units of credit on every occupied child. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


/-- A point exemption still leaves strict surplus on every nonempty pure list. -/
def Test (d : Nat) :=
  ∀ A M : List (Box d), FlareCut.Balanced A → Pairs A → CheckAt A M 1 →
    2^d+2*live A≤A.length+M.length+1

theorem credit_step (ih : Test d) (p : FlareCut.Balanced L)
    (q : Pairs L) (h : CheckAt L U 1) {e : Nat} (s : e≤1)
    (w : CheckAt (singles L i) (singles U i) e) :
    2*2^(d+1)+2*reach L i≤2*(L.length+U.length)+3+e := by
  have u (v) := ih _ _ (LimeProfile.fixed p i v) (pass_pairs (child_fixed L i v) q)
    (fixed_check h i v)
  have g := (all_levels d).basic _ _ (LimeFree.evenSingles p i)
    (narrow_child (child_free L i) (fun j a => (q j a).elim)) e s w
  have a : live (singles L i)=0 := by simp [live,no_free q]
  have y := NovaCover.lengths L i
  have z := NovaCover.lengths U i
  have := u 0
  have := u 1
  have := u 2
  simp only [reach,sum3,Enough,Nat.pow_succ] at *
  omega

theorem first_credit : Test 0 := by
  intro A M p _ _
  have t := p ()
  change total A (fun _ => 1)%2=0 at t
  rw [total_const,Nat.one_mul] at t
  simp only [Nat.pow_zero,live]
  split <;> omega

end Ternary.Jay
