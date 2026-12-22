import Ternary.NovaChange
import Ternary.NovaCover
import Ternary.MintChain

/-! Joint upper bounds for marked or odd second-bit windows. -/
namespace Ternary.NovaChain
open MintChain
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteFace MintPure MintDual
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2900000

private theorem root {D : Nat} (L : List (Box D)) (h : ∀ t, tally L t % 2 = 0) :
    Allow L 0 := by
  cases D with
  | zero => trivial
  | succ d =>
    intro i p
    have k := census_mono 1 1 (MintJoint.paid h i p 0)
    rw [census_mul,census_count] at k
    have v := LimeHue.complement i p 0
    have l := Nat.mul_le_mul_left (2^d)
      (show (restrictList L i 0).length ≤ L.length by omega)
    unfold freeBill
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_left_comm (2^d) 2];omega

theorem chain {D : Nat} {L : List (Box D)} (p : ∀ t, tally L t % 2 = 0)
    (clean : Clean L) (small : L.length ≤ 14) (W : Nat) (c : 2*W ≤ 2^D*L.length)
    (k : Allow L W) : Bound L.length (2^D) (NovaCover.weight L) W := by
  induction D generalizing W with
  | zero =>
    exact terminal _ _ _ _ small (NovaCover.checker p (fun i => Fin.elim0 i)) c
  | succ d ih =>
    by_cases u : ∃ i, ∀ v, ∃ b ∈ L, axis b i=.omitOne v
    · obtain ⟨i,t⟩ := u
      have a := clean i t
      obtain ⟨s,r⟩ := MintChain.size p i a t
      have h (v : Fin 3) :=
        ih (LimeProfile.fixed p i v) (MintPure.child clean i v)
          (Nat.le_trans (Nat.le_of_lt (r v).1.2) small) (freeBill L i)
          (carry p i a v).1 (carry p i a v).2
      have b := k i a
      rw [Nat.pow_succ] at b ⊢
      have sp := NovaCover.split L i
      rw [NovaCover.pure i a] at sp
      exact combine _ _ _ _ _ _ _ _ _ _ _ small s (r 0).1 (r 1).1 (r 2).1
        (h 0) (h 1) (h 2) (r 0).2 (r 1).2 (r 2).2 sp b
    refine terminal _ _ _ _ small (NovaCover.checker p ?_) c
    intro i
    apply Classical.byContradiction;intro z
    exact u ⟨i,fun v => Classical.byContradiction fun l => z ⟨v,fun b m e => l ⟨b,m,e⟩⟩⟩

theorem upper {D : Nat} {L : List (Box D)} (p : ∀ t, tally L t % 2 = 0)
    (clean : Clean L) (small : L.length ≤ 14) :
    16*NovaCover.weight L ≤ 2^D*basic L.length :=
  (chain p clean small 0 (Nat.zero_le _) (root L p)).1

end Ternary.NovaChain
