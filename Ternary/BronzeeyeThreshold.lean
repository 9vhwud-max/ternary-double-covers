import Ternary.BronzeeyeLimit

/-! Combine reachable width and the seven-edge theorem. -/
namespace Ternary.Bronzeeye
open Lower Chart
set_option maxHeartbeats 4200000
set_option maxRecDepth 4206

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
theorem eliminate (h : Double L) (a : Limited L k) :
    (12+18*k)*4^d+4*k*DawnCut.pairsSaved L+2*k*census 1 1 (Flowerpiercer.surplus L) ≤
      2^d*((8+8*k)*L.length+(1+4*k)*CometInd.edges L) := by
  have t := joint h a
  have r := Nat.mul_le_mul_left (2*k) (Flowerpiercer.global_bound h)
  grind

theorem degree (h : Double L) (a : Limited L k)
    (u : (1+4*k)*CometInd.edges L≤(4+10*k)*L.length) : 2^d≤L.length := by
  have t := eliminate h a
  have s := Nat.mul_le_mul_left (2^d) u
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  apply Nat.le_of_mul_le_mul_left _ (show 0<12+18*k by omega)
  rw [← Nat.mul_pow,show 2*2=4 by decide]
  grind


theorem eight (h : Double L) (a : Limited L 0)
    (u : CometInd.edges L≤4*L.length) : 2^d≤L.length :=
  degree h a (by simpa using u)

theorem forced (h : Double L) (u : CometInd.edges L≤4*L.length)
    (q : L.length<2^d) :
    ∃ b∈L, ∃ c∈L, supply b c≠0 ∧
      ∃ i, samePair (axis b i) (axis c i)=1 ∧ Route L i b := by
  apply Classical.byContradiction
  intro w
  apply Nat.not_le_of_gt q
  apply eight h _ u
  intro b t c m r
  have e : (fun i => active L i b c)=(fun _ : Fin d => 0) := by
    funext i
    apply ite_eq_right
    exact fun j => w ⟨b,t,c,m,r,i,j⟩
  rw [width,e]
  have a : ∀ n, sumI (fun _ : Fin n => 0)=0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumI,ih,Nat.zero_add]
  exact Nat.le_of_eq (a d)

end Ternary.Bronzeeye
