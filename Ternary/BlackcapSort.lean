import Ternary.BlackcapOrder

/-! Sorted marginal keys and invariance of the debit. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
open Auk Eider
variable (s t : Order3) (A B : Map2)

theorem change_row (x : Ink) :
    horiz (relabel s t A) x=horiz A (s.atOld x) := t.sum _

theorem change_col (y : Ink) :
    vert (relabel s t A) y=vert A (t.atOld y) :=
  s.sum (fun x => A x (t.atOld y))

theorem change_area : area (relabel s t A)=area A := by
  rw [area,area]
  have hu : horiz (relabel s t A) = (fun x => horiz A (s.atOld x)) := funext (change_row s t A)
  rw [hu]
  exact s.sum _

theorem change_debit (m : Nat) (P G Z : Map2) :
    debit m (relabel s t P) (relabel s t G) (relabel s t Z)=
      relabel s t (debit m P G Z) := by
  funext x y
  simp only [debit,forkBit,change_row,change_col]
  rfl

theorem change_page (m : Nat) :
    pageFee m (relabel s t A) (relabel s t B)=pageFee m A B := by
  unfold pageFee
  exact (congrArg area (change_debit s t m (joinPage A B) (shade2 A) (tie A B))).trans
    (change_area s t _)

def combine (A B : Map2) : Map2 := fun x y => 32*A x y+B x y
def Ordered (A : Map2) : Prop := rising (horiz A) ∧ rising (vert A)

theorem sorted_form (G : Map2) : ∃ p q : Order3, Ordered (relabel p q G) := by
  obtain ⟨p,hp⟩ := arrange (horiz G)
  obtain ⟨q,hq⟩ := arrange (vert G)
  exact ⟨p,q,by simpa only [Ordered,rising,change_row,change_col] using And.intro hp hq⟩

theorem prefix_order (h : Ordered (combine A B)) (hb : ∀ i j, B i j ≤ 8) : Ordered A := by
  have hr := bounded3 (B 0) (hb 0)
  have hr' := bounded3 (B 1) (hb 1)
  have hr'' := bounded3 (B 2) (hb 2)
  have hc := bounded3 (fun x => B x 0) (fun x => hb x 0)
  have hc' := bounded3 (fun x => B x 1) (fun x => hb x 1)
  have hc'' := bounded3 (fun x => B x 2) (fun x => hb x 2)
  simp only [Ordered,rising,horiz,vert,combine,sum3] at *
  omega

/-- Rows and columns are sorted independently. One relabelling suffices
for the two or three sheets, including when some counts agree. -/
theorem order_triple (C : Map2) (hb : ∀ i j, B i j ≤ 8) (hc : ∀ i j, C i j ≤ 8) :
    ∃ p q : Order3, Ordered (relabel p q A) ∧
      Ordered (combine (relabel p q A) (relabel p q B)) ∧
      Ordered (combine (combine (relabel p q A) (relabel p q B)) (relabel p q C)) := by
  obtain ⟨p,q,e⟩ := sorted_form (combine (combine A B) C)
  have hu : Ordered (combine (relabel p q A) (relabel p q B)) :=
    prefix_order _ (relabel p q C) e (fun _ _ => hc _ _)
  exact ⟨p,q,prefix_order _ _ hu (fun _ _ => hb _ _),hu,e⟩

def inOrder (f : Ink → Nat) : Bool := Nat.ble (f 0) (f 1) && Nat.ble (f 1) (f 2)
def ready (A : Map2) : Bool := inOrder (horiz A) && inOrder (vert A)

theorem ready_of (h : Ordered A) : ready A=true := by
  unfold Ordered rising at h
  simpa only [ready,inOrder,Bool.and_eq_true,Nat.ble_eq] using h

end Ternary.Blackcap
