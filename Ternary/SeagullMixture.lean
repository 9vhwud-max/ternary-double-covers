import Ternary.SeagullClose

/-! Choose the applicable test independently for each occurrence. -/
namespace Ternary.Seagull
open Lower Chart
set_option maxHeartbeats 4320000
set_option maxRecDepth 4326

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
open Owlfinch
def MixedRule (L : List (Box d)) :=
  ∀ (b : Box d) (A : List (Box d)), L.Perm (b::A) →
    Fairywren.Cascade b [] A ∨ Close b A

theorem admissible (h : Double L) (m : MixedRule L) : Efficient L := by
  intro b A w
  rcases m b A w with a|z
  · obtain ⟨_,q,_,s,_⟩ := Fairywren.certificate a
    rw [Silverwing.start,width] at s
    omega
  exact near_cap h w z

theorem degree (h : Double L) (m : MixedRule L)
    (u : 5*CometInd.edges L≤13*L.length) : 2^d≤L.length :=
  Waterthrush.sufficient h (admissible h m) u

theorem forced (h : Double L) (u : 5*CometInd.edges L≤13*L.length) (e : L.length<2^d) :
    ∃ b A, L.Perm (b::A) ∧ ¬Fairywren.Cascade b [] A ∧
      ∃ c∈A, ∃ a∈A, live b c ∧ live b a ∧ 3≤distance [] b c a := by
  apply Classical.byContradiction
  intro f
  apply Nat.not_le_of_gt e
  apply Seagull.degree h _ u
  intro b A w
  by_cases z : Fairywren.Cascade b [] A
  · exact Or.inl z
  exact Or.inr fun c t a j r s => Nat.le_of_not_gt fun q => f ⟨b,A,w,z,c,t,a,j,r,s,q⟩

end Ternary.Seagull
