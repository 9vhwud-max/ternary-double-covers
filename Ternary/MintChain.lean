import Ternary.MintPure
import Ternary.MintDual
import Ternary.MintJoint

/-! A child must pay simultaneously for its own bit and for the
parent's free bit. At the root no payment is required for a parent. -/
namespace Ternary.MintChain
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteFace MintPure MintDual
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2900000
variable {d : Nat} {A : List (Box (d+1))}

def freeBill (A : List (Box (d+1))) (i : Fin (d+1)) :=
  census 1 1 (fun x => bit A (KiteFace.star i x))

def Allow : {D : Nat} → List (Box D) → Nat → Prop
  | 0, _, _ => True
  | d+1, L, W => ∀ i, (∀ b ∈ L, ∃ v, axis b i=.omitOne v) →
      2*W + 2*freeBill L i ≤ 2^(d+1)*L.length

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

theorem carry (p : ∀ t, tally A t % 2 = 0) (i : Fin (d+1))
    (pure : ∀ b ∈ A, ∃ v, axis b i=.omitOne v) (v : Fin 3) :
    2*freeBill A i ≤ 2^d*(restrictList A i v).length ∧
    Allow (restrictList A i v) (freeBill A i) := by
  constructor
  · have k := census_mono 1 1 (MintJoint.paid p i pure v)
    rw [census_mul,census_count] at k;exact k
  cases d with
  | zero => trivial
  | succ d =>
    intro j u
    rw [Nat.mul_comm (2^(d+1))]
    exact MintJoint.trade p i v j pure u

theorem size (p : ∀ t, tally A t % 2 = 0) (i : Fin (d+1))
    (pure : ∀ b ∈ A, ∃ v, axis b i=.omitOne v) (tri : ∀ v, ∃ b ∈ A, axis b i=.omitOne v) :
    let m := fun v => (restrictList A i v).length
    sum3 m = 2*A.length ∧ ∀ v, (2 ≤ m v ∧ m v < A.length) ∧
      freeBill A i ≤ 2^d*(A.length-m v) := by
  obtain ⟨x,_,_,_⟩ := LimeProfile.general i tri
  have s := divide i pure (fun _ => 1)
  simp only [total_const,Nat.one_mul] at s
  have q (v) := LimeHue.complement i pure v
  have := q 0;have := q 1;have := q 2
  have := x 0;have := x 1;have := x 2
  dsimp only [sum3]
  refine ⟨by omega,fun v => ⟨?_,?_⟩⟩
  · rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
  rw [show A.length-(restrictList A i v).length=(hue A i v).length by have := q v;omega,
    ←(counts (hue A i v) i).1]
  apply census_mono;intro z
  have k : K (hue A i v) i z %2 = score (hue A i v) i z %2 := totalMod _ _
  have := FlareCut.evenTotal (LimeProfile.fixed p i v) z
  obtain ⟨a,b⟩ := counts3 i pure v z
  unfold bit;omega

theorem chain {D : Nat} {L : List (Box D)} (p : ∀ t, tally L t % 2 = 0)
    (clean : Clean L) (small : L.length ≤ 14) (W : Nat) (c : 2*W ≤ 2^D*L.length)
    (k : Allow L W) : Bound L.length (2^D) (CometCore.weight L) W := by
  induction D generalizing W with
  | zero =>
    exact terminal _ _ _ _ small (LimeChecker.bound p (fun i => Fin.elim0 i)) c
  | succ d ih =>
    by_cases u : ∃ i, ∀ v, ∃ b ∈ L, axis b i=.omitOne v
    · obtain ⟨i,t⟩ := u
      have a := clean i t
      obtain ⟨s,r⟩ := size p i a t
      have h (v : Fin 3) :=
        ih (LimeProfile.fixed p i v) (MintPure.child clean i v)
          (Nat.le_trans (Nat.le_of_lt (r v).1.2) small) (freeBill L i)
          (carry p i a v).1 (carry p i a v).2
      have b := k i a
      rw [Nat.pow_succ] at b ⊢
      exact combine _ _ _ _ _ _ _ _ _ _ _ small s (r 0).1 (r 1).1 (r 2).1
        (h 0) (h 1) (h 2) (r 0).2 (r 1).2 (r 2).2 (LimeHue.splitWeight L i) b
    refine terminal _ _ _ _ small (LimeChecker.bound p ?_) c
    intro i
    apply Classical.byContradiction;intro z
    exact u ⟨i,fun v => Classical.byContradiction fun l => z ⟨v,fun b m e => l ⟨b,m,e⟩⟩⟩

theorem upper {D : Nat} {L : List (Box D)} (p : ∀ t, tally L t % 2 = 0)
    (clean : Clean L) (small : L.length ≤ 14) :
    16*CometCore.weight L ≤ 2^D*basic L.length :=
  (chain p clean small 0 (Nat.zero_le _) (root L p)).1

end Ternary.MintChain
