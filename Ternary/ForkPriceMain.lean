import Ternary.ForkPrice
import Ternary.RealMixedIsland

/-! A short parent certificate verifies connectivity of the entire
408-window main region. Four bits per field per tail window. -/
namespace Ternary.Active.Refine.Cascade.Crossing.Test
open Chart Lower Foot.Mixed
attribute [local instance] eachCut

private def label (n : Nat) (x : Window 5) := (n >>> (4 * index x)) &&& 15

private def distance := label 0x56005600000000005600000045000000000045003400000000000000000000605060060045000060060056504000000045504040040000000000000000000005050540003400000540004504040000003404040300000000000000000000000045004500000000000000450034000000440000002300000045004500000000004500450000004500450045003400340034003400230000500550400034004555455545003450055005554544344030443440303323000004400404002300344434443400230430043044343323030343330303221200000000000000000000004500000044000000450045000000000000003400230000000000450034004500450045003400450045004500340000000000340023000000455005403050055545500544345040554555454030003400344434332300000034043003030440443404304333040444344434030300230023332322120000000000000000000000000045003400000045000000340000003400340000000000450000004500450045004500340000004500000034004500340034003400005040004550055040504055454434004555450045443450054434443440040000040400340420040404044434332300344434003433230420332333230310

private def stepCode := label 0x11001100000000000000110011000000110000001100000022002200000000002100210000003300230021001100330033003300110000200220200022003344344434002230033003342344243030443430304414000002200202002200334434443400220330033044344424030343030303440400000000000000000000001100000011000000110011000000000000001100110000000000220022003300310032002200330031003100220000000000110011000000222002202030033423300344243030443444342020003300334434441400000022022002020330442402204202030344244424020200330033443444040000000000000000000000000011001100000011000000110000001100110000000000220000002200330033003300110000001100000011003300110011000000002020002220023030303044344414003344340033441430034414441400000000020200220220030303034323442400334434003344240330443444340000

private def letterCode := label 0x1100000000000000000000000000000000000000000000000000000000000010010000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011011101000000000000010011010000110100001101000000000000000000001101110100000000000011011101000010000000113100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000011010000110111010000000000001101110100000000000000000000110100001000000011011101000000000000110111310000000000000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000001100000000001100000000000010010000000011011101000011010000110110011101110110010000000000000100000000001000110100001101000011010100110111010130

private def step (x : Window 5) : Fin 5 := ⟨stepCode x % 5,Nat.mod_lt _ (by decide)⟩

private def symbol (x : Window 5) : Cut :=
  match letterCode x with
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | _ => none

private def parent (x : Window 5) := put x (step x) (symbol x)

private abbrev zeroPt (x : Window 5) := x.1 = none ∧ x.2.1 = some 0 ∧
  x.2.2.1 = some 0 ∧ x.2.2.2.1 = some 0 ∧ x.2.2.2.2.1 = some 1

private theorem origin (x : Window 5) (h : zeroPt x) : x = point 0 := by
  obtain ⟨a,b,c,d,e,⟨⟩⟩ := x
  simp only [zeroPt] at *
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
  rfl

private abbrev row (x : Window 5) := region (none,x) ≠ 0 →
  distance x ≤ 6 ∧ (zeroPt x ∨
    (region (none,parent x) ≠ 0 ∧ distance (parent x) < distance x ∧
      Foot.Mixed.flag (step x) x = 1))



set_option maxHeartbeats 3000000 in
private theorem certified (x : Window 5) : row x := by
  refine every row ?_ x
  intro a
  cases a with
  | none => decide +kernel
  | some u =>
    rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with h|h|h <;> subst u <;> decide +kernel

theorem region_walk (x : Window 5) (m : region (none,x) ≠ 0) :
    Walk realCover (w 0) (none,x) := by
  suffices ∀ n y, distance y = n → region (none,y) ≠ 0 →
      Walk realCover (w 0) (none,y) from this _ x rfl m
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y d h
    rcases (certified y h).2 with a|⟨e,l,b⟩
    · rw [origin y a]; exact .here
    have walk := ih (distance (parent y)) (by rw [←d]; exact l) (parent y) rfl e
    rw [flag_eq] at b
    have paid : allAt (step y) (count B) y = 6 := by
      split at b
      · next yes => exact yes
      exact False.elim (Nat.zero_ne_one b)
    have p : serves realCover (step y).succ (none,parent y) :=
      keep (tail_serves _ _ paid) (symbol y)
    have t := Walk.step walk p (axis y (step y))
    change Walk realCover (w 0) (none,put (put y (step y) (symbol y)) (step y) (axis y (step y))) at t
    rwa [put_twice,put_back] at t

theorem region_island : Island realCover region (w 0) root := by
  have b (x : Window 6) : region x ≤ 1 := by
    rcases x with ⟨_|v,y⟩
    · simp only [region,Foot.mask]; cases U y <;> cases mainPart y <;> decide
    exact Nat.zero_le _
  have walk (x : Window 6) (p : region x ≠ 0) : Walk realCover (w 0) x := by
    rcases x with ⟨_|v,y⟩
    · exact region_walk _ p
    exact False.elim (p rfl)
  refine ⟨b,region_closed,by decide +kernel,(alone 0).1,service 0,walk,
    fun x p => (fixed_outside (service 0) (walk x p)).1,?_⟩
  rw [region_cost.1,root,Adapt.Example.size_tail 0]
  decide

theorem actual :
    Island realCover region (w 0) root ∧
    census 1 1 region = 408 ∧ subtotal region (count realCover) = 384 ∧
    Foot.Deficient realCover region ∧
    ∀ i : Fin 5, region (w i) = 1 ∧ Deep realCover region root i.succ (w i) ∧
      incomeAt realCover region i.succ (w i) = bill i := by
  refine ⟨region_island,region_cost.1,region_cost.2.1,?_,fun i =>
    ⟨member_all region_island i,simultaneous region_island i,ledger region_island i⟩⟩
  unfold Foot.Deficient
  rw [region_cost.1,region_cost.2.1]
  decide

end Ternary.Active.Refine.Cascade.Crossing.Test
