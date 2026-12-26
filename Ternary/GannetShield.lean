import Ternary.GannetCount

/-! A protected negative forces a one-dimensional source for any deficit. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}


/-- For every free bit, all negative occurrences at the corresponding
two vertices are themselves free in that bit. -/
def Shield (L : List (Item d)) (r : Point d) (m : Word Bool d) (a : Item d) :=
  ∀ i, Free r a.1 i → Clear L r m i

def oneNeg (r : Point d) (m : Word Bool d) (a : Item d) :=
  if Root.agreement r a.1=1 ∧ bid r m a<0 then 1 else 0

def revenue (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (money r m)
def headcount (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (fun a => nick (money r m a))
def tickets (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  total L (oneNeg r m)

theorem shielded (h : Covers L) (ha : a∈L) (hn : bid r m a<0)
    (hs : Shield L r m a) :
    revenue L r m ≤ 2*headcount L r m + 2*tickets L r m := by
  unfold revenue headcount tickets
  obtain ⟨i,hi⟩ := negative_match hn
  have hc := cap h (hs i hi)
  by_cases he : 2*total L (fun u => nick (money r m u)) < total L (money r m)
  · have hp := nick_pos he
    have hz : total L (fun u => nick (money r m u)) = 1 := by omega
    obtain ⟨u,hu,hb⟩ := nick_unit hz
    have hh : 2 < money r m u := by omega
    have ht (j) (hj : Free r a.1 j) := forced h (hs j hj) hu hh
    have hm : 0 < bid r m u ∧ bid r m u ≤ 4 := by
      by_cases hu' : Root.agreement r u.1=0
      · rw [money,ite_eq_left hu'] at hb
        omega
      rw [money,ite_eq_right hu'] at hh
      omega
    have heq := only_one (u:=u) hn ht hm.1 hm.2
    have hx := member_le ha (oneNeg r m)
    rw [oneNeg,ite_eq_left ⟨heq,hn⟩] at hx
    omega
  omega

end Ternary.Gannet
