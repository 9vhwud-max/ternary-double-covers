import Ternary.MockingbirdLists

/-! An exact shared-hole certificate on the flags of one occurrence. -/
namespace Ternary.Mockingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def edgeFee (k i : Nat) :=
  3*Kestrel.mark k 0+6*(if k=1 then i else 0)+
    2*(if k=1 ∧ i=0 then 1 else 0)+4*(if k=2 ∧ i=1 then 1 else 0)

def Bill (y b i p r k : Nat) : Prop :=
  8*(p+y+k)+16*Kestrel.mark k 6+
    4*(2*(Kestrel.mark p 3*Kestrel.mark r 0)+Kestrel.mark p 2*Kestrel.mark r 0)+
    3*edgeFee k i+16*(Kestrel.mark p 0*Kestrel.mark r 1)+
    4*(if p=y ∧ r=1 then 1 else 0)+20*(Kestrel.mark p 0*Kestrel.mark r 2)+
    8*highFee y p r ≤
    32+2^k+24*(Kestrel.mark p 3*Kestrel.mark r 0)+12*(if k=2 then i*b else 0)

theorem verify {y b i p r k : Nat} (d : Valid y p r)
    (x : b≤1) (z : i≤1) (n : p=y+b+i) (m : p+r=k) :
    Bill y b i p r k := by
  have q : ∀ (u v w : Fin 2) (l : Fin 4),
      Valid u.val (u.val+v.val+w.val) l.val →
      Bill u.val v.val w.val (u.val+v.val+w.val) l.val (u.val+v.val+w.val+l.val) := by
    unfold Valid Bill
    decide +kernel
  subst p k
  have := d
  unfold Valid at this
  exact q ⟨y,by omega⟩ ⟨b,by omega⟩ ⟨i,by omega⟩ ⟨r,by omega⟩ d

theorem sum_bill (h : Double L) (d : Band L s t j α) (e : Six s t j a b c) :
    8*(P L s t j+S L s+total L pairs)+16*C L 6+
      4*(2*total L (core s t j)+total L (sparePoint s t j))+
      3*(3*C L 0+6*Xi L j+2*nGap L j 1+4*nPair L j 2)+
      16*total L (frontZero s t j 1)+4*total L (parallelLow s t j)+
      20*total L (frontZero s t j 2)+8*total L (H s t j) ≤
      32*L.length+1458+24*total L (core s t j)+12*Xij L j t := by
  have n : j≠t := e.2.2.2.2.2.1.symm
  have v : total L (fun x => 2^pairs x)=1458 := volume h
  rw [← v,← total_const L 32]
  simp only [P,Goldfinch.S,C,Xi,nGap,nPair,Xij,n,ite_false,← total_scale,← total_plus]
  apply total_le
  intro x p
  exact verify (valid_entry d e p) (bits x t) (bits x j) rfl (combine e x)

end Ternary.Mockingbird
