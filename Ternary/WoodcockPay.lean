import Ternary.WoodcockSingle

/-! Simultaneous prices on the actual list, followed by the numerical cut. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


open MintDual

/-- Cost of the three letter children at a chosen coordinate. -/
def outlay (m : Fin 3 → Nat) := sum3 (fun v => peak (m v))

theorem paid (ih : Priced d) (p : Twice L) (s : L.length≤13)
    (i : Fin (d+1)) (v : Fin 3) :
    16*CometCore.weight L≤2^d*(basic (total L (HaloAxis.flag i))+
      outlay (fun j => (restrictList L i j).length)+16*(hue L i v).length) := by
  have r := Shearwater.partial_even p
  have e := NovaCover.lengths L i
  rw [LimeProfile.singles] at e
  obtain ⟨_,j,_⟩ := Nova.profile _ _ _ _ _ (LimeProfile.balance L i) e (classLength L i)
  have b := NovaCover.charge r i v
  have u : census 1 1 (fun t => bit L (KiteFace.star i t))≤NovaCover.free L i :=
    census_mono 1 1 (fun t => (NovaCover.range L (KiteFace.star i t)).1)
  have a := Nova.rate d (LimeFree.evenSingles r i) (by rw [LimeProfile.singles];omega)
  rw [LimeProfile.singles] at a
  have q := children ih p s i
  have k := LimeHue.splitWeight L i
  simp only [KiteFace.star,sum3] at k u
  simp only [outlay,sum3,Nat.mul_add,Nat.mul_left_comm (2^d) 16]
  have := q 0;have := q 1;have := q 2
  omega

theorem mixed_thirteen (ih : Priced d) (h : Minimal L) (s : L.length=13)
    (i : Fin (d+1)) (x : total L (HaloAxis.flag i)≠0)
    (l : total L (HaloAxis.flag i)≠L.length) :
    16*CometCore.weight L≤2^(d+1)*peak L.length := by
  have p := Shearwater.partial_even h.1
  have e := NovaCover.lengths L i
  rw [LimeProfile.singles] at e
  have z := Mint.noUnit (LimeFree.evenSingles p i)
  rw [LimeProfile.singles] at z
  have a := not_two h i
  obtain ⟨y,u,m⟩ := Shearwater.limits (LimeProfile.balance L i) (classLength L i) e
    (coloured h i) (fun v => Mint.noUnit (LimeProfile.fixed p i v))
  have t := at13 s (by omega) (by omega) u e (m 0) (m 1) (m 2)
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact Nat.le_trans (paid ih h.1 (by omega) i y) (Nat.mul_le_mul_left _ t)

end Ternary.Woodcock
