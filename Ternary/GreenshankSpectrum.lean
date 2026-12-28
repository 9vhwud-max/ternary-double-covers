import Ternary.GreenshankLedger

/-! Rigidity at one unit of surplus, without any point tests. -/
namespace Ternary.Greenshank
open Lower Chart
set_option maxHeartbeats 2590000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}

def origin : (d : Nat) → Point d
  | 0 => ()
  | n+1 => (0,origin n)

theorem point_price (p : Pure L) (e : Even L) (t : Test [L] M 1)
    (a : L≠[]) (x : Point d) :
    2^d+1 ≤ L.length+M.length ∧ 2*2^d+tally L x ≤ 2*(L.length+M.length) := by
  have b := ledger p e t x
  have y := Rosefinch.at_point e x
  have g : live L=1 := by simp [live,a]
  unfold peakAt at b
  omega

theorem unit_twice (p : Pure L) (e : Even L) (t : Test [L] M 1)
    (k : L.length+M.length ≤ 2^d+1) : Twice L := by
  intro x
  by_cases z : L=[]
  · subst L;exact Or.inl rfl
  have c := (point_price p e t z x).2
  have g := Rosefinch.at_point e x
  omega

/-- At unit surplus a relaxed test forces the actual numerical spectrum. -/
theorem unit_spectrum (p : Pure L) (e : Even L) (t : Test [L] M 1)
    (a : L≠[]) (k : L.length+M.length ≤ 2^d+1) :
    L.length+M.length=2^d+1 ∧ L.length≤Tilia.ceiling d ∧
    ∃ r, Tilia.Atlas d L.length r ∧ 2*CometCore.bill L=L.length*2^d+2*r := by
  have z := unit_twice p e t k
  have b := (point_price p e t a (origin d)).1
  exact ⟨by omega,(Tilia.maxima p z).1,Tilia.profile p z (List.length_pos_iff.mpr a)⟩

end Ternary.Greenshank
