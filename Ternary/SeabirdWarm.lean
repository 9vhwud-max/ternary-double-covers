import Ternary.SeabirdCompare

/-! An adjacent one-star zero forces the price at any changed high point. -/
namespace Ternary.Seabird
open Lower Chart
set_option maxHeartbeats 3170000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p q : Crane.Cuts n → Nat} {X : Crane.Cuts n}
/-- Each point price above one equals two and has a one-star zero as a neighbour. -/
def Warm (p : Crane.Cuts n → Nat) :=
  ∀ X, Valid X → X.length=n → ¬Trogon.Starred X → 2≤p X →
    p X=2 ∧ ∃ (i : Fin n) (v : Fin 3) (Y : Crane.Cuts n),
      X.Perm ((i,some v)::Y) ∧ p ((i,none)::Y)=0

def Keeps (p q : Crane.Cuts n → Nat) :=
  ∀ (i : Fin n) (Y : Crane.Cuts n), Valid ((i,none)::Y) →
    Y.length+1=n → ¬Trogon.Starred Y → p ((i,none)::Y)=0 → q ((i,none)::Y)=0

theorem protected_point (b : Twite.Regular q) (w : Warm p) (k : Keeps p q)
    (s : Valid X) (l : X.length=n) (y : ¬Trogon.Starred X) (t : 2≤p X) : 2≤q X := by
  obtain ⟨_,i,v,Y,e,z⟩ := w X s l y t
  have h : Valid ((i,some v)::Y) := ((e.map Prod.fst).nodup_iff).mp s
  have r : Valid ((i,none)::Y) := h
  have f : Free Y i := (List.nodup_cons.mp h).1
  have j : Y.length+1=n := e.length_eq.symm.trans l
  have g : ¬Trogon.Starred Y := by
    rintro ⟨a,u⟩
    exact y ⟨a,e.mem_iff.mpr (List.mem_cons_of_mem _ u)⟩
  obtain ⟨m,t,u⟩ := b.high r j ⟨i,List.mem_cons_self⟩ (k i Y r j g z)
  rcases List.mem_cons.mp t with o|o
  · have r' := (Prod.mk.inj o).1
    subst i
    have a := u v
    change 2≤q ((if m=m then (m,some v) else (m,none))::Trogon.replaceStar Y m v) at a
    rw [ite_eq_left rfl,Piculet.unused f] at a
    rw [b.same e];omega
  exact (g ⟨m,o⟩).elim

theorem transfer (b : Twite.Regular q) (w : Warm p) (k : Keeps p q) :
    Points p q := by
  intro X s l y
  by_cases t : 2≤p X
  · have := (w X s l y t).1
    have := protected_point b w k s l y t;omega
  omega

theorem separation (a : Twite.Regular p) (b : Twite.Regular q) (w : Warm p)
    (h : Boundary p q) (k : Keeps p q) : p []≤q []+1 :=
  root a b h (transfer b w k)

end Ternary.Seabird
