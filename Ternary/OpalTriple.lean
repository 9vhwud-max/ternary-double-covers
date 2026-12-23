import Ternary.Nova

/-! An even triple either has no tricolour axis or pays its entire
covered statistic with the second bit alone. -/
namespace Ternary.OpalTriple
open Lower Chart DawnMix CometCore HaloAxis KiteFace SupportCode Active
set_option maxHeartbeats 2200000
variable {d : Nat}

theorem two {L : List (Box d)} (h : ∀ t, tally L t % 2 = 0) (s : L.length=2) :
    NovaCover.weight L = CometCore.weight L := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, L=[a,b] := by
    cases L with
    | nil => contradiction
    | cons a L =>
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (show L.length=1 by simpa using s)
      exact ⟨a,b,rfl⟩
  have e : hit a = hit b := by
    funext x
    have y := h x
    simp [tally] at y
    have := hitBit a x;have := hitBit b x;omega
  unfold NovaCover.weight CometCore.weight
  apply congrArg (census 1 1);funext x
  have v : vol x a = vol x b := by rw [←mass_hit,←mass_hit,e]
  simp only [NovaCover.mark,CometCore.bit,count,oddHit,total_cons,total_nil,v]
  split <;> omega

theorem tricolour {S : List (Box (d+1))} (h : ∀ t, tally S t % 2 = 0)
    (s : S.length=3) (i : Fin (d+1))
    (tri : ∀ v, ∃ b ∈ S, axis b i=.omitOne v) :
    NovaCover.weight S = CometCore.weight S := by
  obtain ⟨pos,_,n,_⟩ := LimeProfile.general i tri
  have := pos 0;have := pos 1;have := pos 2
  simp only [sum3] at n
  have u := Mint.pairs (A:=S) (i:=i) (by omega)
  have z (v) : NovaCover.weight (restrictList S i v) =
      CometCore.weight (restrictList S i v) := by
    apply two (LimeProfile.fixed h i v)
    have a := LimeHue.complement i u v
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  rw [NovaCover.split S i,LimeHue.splitWeight S i,NovaCover.pure i u]
  simp only [z,MintChain.freeBill]

theorem bound {S : List (Box d)} (h : ∀ t, tally S t % 2=0) (s : S.length=3) :
    4*NovaCover.weight S ≤ 6*2^d + CometCore.weight S := by
  by_cases no : ∀ i, ∃ v, ∀ b ∈ S, axis b i ≠ .omitOne v
  · have u := NovaCover.checker h no
    rw [s] at u;omega
  obtain ⟨i,t⟩ : ∃ i, ∀ v, ∃ b ∈ S, axis b i=.omitOne v := by
    apply Classical.byContradiction;intro m
    exact no fun i => Classical.byContradiction fun k => m ⟨i,fun v =>
      Classical.byContradiction fun l => k ⟨v,fun b e z => l ⟨b,e,z⟩⟩⟩
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have a := Nova.rate (d+1) h (by omega)
    rw [s,show MintDual.basic 3=32 by rfl] at a
    have := tricolour h s i t
    omega

end Ternary.OpalTriple
