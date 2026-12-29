import Ternary.PintailNext

/-! Choose one set of columns before the additional deleting list is specified. -/
namespace Ternary.Pintail
open Lower Chart
set_option maxHeartbeats 3510000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
/-- For every nonempty subset, there is a surviving row
with exactly one entry in the subset. -/
def Isolates (A D : List (Box d)) (q : Nat) (J : List (Fin d)) :=
  ∀ K : List (Fin d), K ⊆ J → K≠[] → ∀ Q : List (Box d), Q.length≤q →
    ∃ x, Active.count D x=0 ∧ Active.count Q x=0 ∧ ∃ i∈K,
      Pressure A i x ∧ ∀ k∈K, Pressure A k x → k=i

theorem insert_one (h : Isolates A D q J) (t : Stays A D J q i) :
    Isolates A D q (i::J) := by
  intro K l b Q e
  by_cases m : i∈K
  · obtain ⟨x,⟨p,u,v⟩,z⟩ := t Q e
    refine ⟨x,u,z,i,m,p,?_⟩
    intro k g a
    rcases List.mem_cons.mp (l g) with rfl|y
    · rfl
    exact False.elim (v k y a)
  have f : K ⊆ J := by
    intro k g
    rcases List.mem_cons.mp (l g) with rfl|y
    · exact False.elim (m g)
    exact y
  exact h K f b Q e

def Room (A D : List (Box d)) (q r : Nat) :=
  ∃ b, Floor r b ∧ A.length+2*(D.length+(d-r)*q)<b*2^(d-r)

theorem select (h : Lit A) (t : ∀ k<r, Room A D q k) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=r ∧ Isolates A D q J := by
  induction r with
  | zero =>
    refine ⟨[],by simp,rfl,?_⟩
    intro K l b
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ b
    exact False.elim (List.not_mem_nil (l m))
  | succ r ih =>
    obtain ⟨J,s,e,y⟩ := ih (fun k g => t k (by omega))
    obtain ⟨b,f,a⟩ := t J.length (by omega)
    obtain ⟨i,u⟩ := Pintail.next f h s a
    exact ⟨i::J,List.nodup_cons.mpr ⟨fresh u,s⟩,by rw [List.length_cons,e],insert_one y u⟩

end Ternary.Pintail
