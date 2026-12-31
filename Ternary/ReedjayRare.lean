import Ternary.RainjayRead

/-! An underrepresented letter in each five-slot column. -/
namespace Ternary.Reedjay
open Cycle Lift
set_option maxHeartbeats 7070000
set_option maxRecDepth 7076

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay

def Rare (f : Slot → Hue) (c : Hue) :=
  ∀ i j : Slot, f i=c → f j=c → i=j

def tally5 (f : Slot → Hue) (c : Hue) : Nat :=
  five fun i => if f i=c then 1 else 0

theorem cheap (f : Slot → Hue) (c : Hue) (h : tally5 f c≤1) : Rare f c := by
  intro i j p q
  by_cases e : i=j
  · exact e
  have z : five (fun l => (if l=i then 1 else 0)+(if l=j then 1 else 0))≤tally5 f c := by
    apply five_le
    intro l
    by_cases r : l=i
    · subst l
      simp [e,p]
    by_cases s : l=j
    · subst l
      simp [r,q]
    simp [r,s]
  have m (i : Slot) : five (fun l => if l=i then 1 else 0)=1 := by
    revert i; decide
  have a (u v : Slot → Nat) : five (fun l => u l+v l)=five u+five v := by
    simp only [five]
    omega
  rw [a,m,m] at z
  omega

theorem rare_letter (f : Slot → Hue) : ∃ c, Rare f c := by
  have p (x : Hue) : (if x=0 then 1 else 0)+(if x=1 then 1 else 0)+
      (if x=2 then 1 else 0)=1 := by revert x; decide
  have s : tally5 f 0+tally5 f 1+tally5 f 2=5 := by
    simp only [tally5,five]
    have a := p (f 0)
    have b := p (f 1)
    have c := p (f 2)
    have u := p (f 3)
    have v := p (f 4)
    omega
  by_cases a : tally5 f 0≤1
  · exact ⟨0,cheap _ _ a⟩
  by_cases b : tally5 f 1≤1
  · exact ⟨1,cheap _ _ b⟩
  exact ⟨2,cheap _ _ (by omega)⟩

end Ternary.Reedjay
