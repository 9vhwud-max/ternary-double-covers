import Ternary.FantailshrikeTransfer

/-! Bound the debt at one target, retaining a spare square. -/
namespace Ternary.Desertlark
open Lower Chart
set_option maxHeartbeats 3990000
set_option maxRecDepth 4096

open scoped Classical
open Fantailshrike Longbill Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
theorem two_below {V : List α} {k : α → Int}
    (m : V.Nodup) (h : ∀ a∈V, 0≤k a) (i : a∈V) (j : b∈V)
    (e : a≠b) : k a+k b≤value V k := by
  let l (c : α) := if c=a ∨ c=b then k c else 0
  have v := Crowtit.mono V (f:=l) (g:=k) (by
    intro c u
    unfold l
    split
    · exact Int.le_refl _
    exact h c u)
  rw [exactly_two m i j e (fun c _ p q => by simp [l,p,q])] at v
  simpa [l] using v

def Extra (q : Window d) (G E B : Window d → Prop) (t : Window d → α) : Prop :=
  ∀ y, G y → (∃ z, Private q G E t y z) ∧
    ((∃ z, B z ∧ Step q z y) →
      ∃ u v, u≠v ∧ Private q G E t y u ∧ Private q G E t y v)

def Scarce (q : Window d) (G B : Window d → Prop) : Prop :=
  ∀ y, G y → ∀ u v, B u → B v → Step q u y → Step q v y → u=v

theorem funded (h : Sparse f G) (a : Extra q G E B t) (b : Scarce q G B)
    (y : Window d) : value (grid d) (debt q G B f y)+f y*f y ≤
        value (grid d) (gain q G E t f y) := by
  have p (z) (_ : z∈grid d) : 0≤gain q G E t f y z := by
    unfold gain
    split
    · exact square_nonneg _
    exact Int.le_refl _
  by_cases m : G y
  · by_cases s : ∃ z, B z ∧ Step q z y
    · obtain ⟨u,v,k,i,j⟩ := (a y m).2 s
      have l := two_below (grid_nodup d) p (grid_mem u) (grid_mem v) k
      obtain ⟨z,n,r⟩ := s
      rw [alone (grid_nodup d) (grid_mem z) (by
        intro w _ e
        have g : ¬ (B w ∧ Notice G q w y) :=
          fun d => e (b y m w z d.1 n d.2.1 r)
        simp [debt,g])]
      simpa [gain,debt,i,j,n,Notice,r,m] using l
    obtain ⟨z,v⟩ := (a y m).1
    rw [Crowtit.empty _ (f:=debt q G B f y) (by
      intro w _
      have g : ¬ (B w ∧ Notice G q w y) := fun d => s ⟨w,d.1,d.2.1⟩
      simp [debt,g]),Int.zero_add]
    simpa [gain,v] using below p (grid_mem z)
  rw [Crowtit.empty _ (f:=debt q G B f y) (fun _ _ => by simp [debt,h y m]),h y m]
  exact Crowtit.order _ p

end Ternary.Desertlark
