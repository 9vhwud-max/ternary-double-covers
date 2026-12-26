import Ternary.GannetSigns

/-! Each occurrence has a unique account, including repetitions. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


theorem nick_eq (h : Root.agreement r a.1=0) (m : Word Bool d) :
    nick (money r m a) = pos (raw r a.1 m) := by
  rw [money,ite_eq_left h,bid,price]
  unfold nick pos
  split <;> split <;> split <;> omega

theorem oneNeg_eq (h : Root.agreement r a.1=1) (m : Word Bool d) :
    oneNeg r m a = pos (-raw r a.1 m) := by
  simp only [oneNeg,h,true_and,bid,price,pos]
  split <;> split <;> split <;> omega

def high (r : Point d) (a : Item d) :=
  if 2 ≤ Root.agreement r a.1 then 1 else 0

theorem exact_account (r : Point d) (a : Item d) :
    maskSum d (fun m => nick (money r m a)) +
      maskSum d (fun m => oneNeg r m a) + high r a = 1 := by
  have ⟨ht,hp⟩ := count r a.1
  by_cases he : Root.agreement r a.1=0
  · rw [he] at hp
    simp only [nick_eq he,oneNeg,he,show (0:Nat)≠1 by decide,false_and,ite_false,
      mask_zero,high,show ¬2≤(0:Nat) by decide,Nat.add_zero]
    exact hp
  have hz (m : Word Bool d) : nick (money r m a) = 0 := by
    rw [money,ite_eq_right he]; decide
  simp only [hz,mask_zero,Nat.zero_add]
  by_cases hl : Root.agreement r a.1=1
  · rw [hl] at hp ht
    have ht' : tallyNeg r a.1 = 1 := by omega
    simp only [oneNeg_eq hl,high,hl,show ¬2≤(1:Nat) by decide,ite_false,Nat.add_zero]
    exact ht'
  simp only [oneNeg,hl,false_and,ite_false,mask_zero,high,
    ite_eq_left (show 2≤Root.agreement r a.1 by omega),Nat.zero_add]

end Ternary.Gannet
