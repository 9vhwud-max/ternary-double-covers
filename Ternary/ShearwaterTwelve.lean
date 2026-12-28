import Ternary.ShearwaterCap

/-! Twelve-box parity bound, including rigidity at equality. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem large (ih : Bound d) (h : Heavy L) (s : 10≤L.length) : ReadyGroup L := by
  constructor
  · by_cases f : ∀ i, total L (HaloAxis.flag i)=0
    · exact cap_pair f h
    obtain ⟨i,m⟩ : ∃ i, total L (HaloAxis.flag i)≠0 :=
      Classical.byContradiction (fun no => f (fun i => Classical.byContradiction (fun x => no ⟨i,x⟩)))
    exact cap_one ih h i (visible ih h s i m).1
  intro _ i
  by_cases a : total L (HaloAxis.flag i)=0
  · left;intro b m;obtain ⟨v,e⟩ := Mint.pairs a b m
    rw [e];rfl
  exact .inr (visible_one ih h s i a)

theorem twelve (d) : Bound d := by
  induction d with
  | zero =>
    intro A p _
    have u := p ()
    change total A (fun _ => 1)=0 ∨ total A (fun _ => 1)=2 at u
    rw [total_const,Nat.one_mul] at u
    exact nine_ready (even p) (by omega)
  | succ d ih =>
    intro L p q
    by_cases z : L.length≤9
    · exact nine_ready (even p) z
    by_cases a : 2^(d+1)*L.length≤CometCore.weight L
    · exact large ih ⟨p,q,a⟩ (by omega)
    exact ⟨by omega,fun h => False.elim (a h)⟩

end Ternary.Shearwater
